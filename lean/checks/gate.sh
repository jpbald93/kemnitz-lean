#!/bin/bash
# gate.sh — layer 1 gate for PaperKemnitz (Kemnitz's conjecture + rank-two zero-sum constants).
# On success prints exactly one line:  PASS (<n> declarations, standard axioms only)
# On failure prints                    FAIL: <reason>  and exits non-zero.
# Evidence of the last run: checks/evidence/gate_last.log
set -u
export PATH="$HOME/.elan/bin:$PATH"
HERE="$(cd "$(dirname "$0")" && pwd)"
PROJ="$(cd "$HERE/.." && pwd)"
LEAN="$PROJ/lean"
SRC="$PROJ/src/kemnitz-lean"
mkdir -p "$HERE/evidence"
LOG="$HERE/evidence/gate_last.log"
: > "$LOG"
log()  { printf '%s\n' "$*" >> "$LOG"; }
fail() { log "FAIL: $*"; echo "FAIL: $*"; exit 1; }
log "gate.sh $(date -u '+%Y-%m-%d %H:%M:%S UTC') in $LEAN"

REQUIRED="sgn_eq_zero alon_dubiner reiher zmod_prime int_kemnitz zmod_kemnitz lattice
kemnitz_sharp kemnitzNumber_eq int_eta etaNumber_eq int_rank_two zmod_rank_two
int_eta_rank_two rank_two_sharp eta_rank_two_sharp sConst_eq etaConst_eq
sConst_eq_etaConst_add dav_prime int_dav_sq int_dav_rank_two dav_sharp davConst_eq
etaConst_eq_davConst_add"

[ -e "$LEAN/.lake/packages/mathlib" ] || fail "Mathlib packages missing"
ls "$LEAN"/Segre/*.lean >/dev/null 2>&1 || fail "no Segre/*.lean sources"
SOURCES="$LEAN/Segre.lean $(ls "$LEAN"/Segre/*.lean | tr '\n' ' ')"
MODULES=$(for f in "$LEAN"/Segre/*.lean; do b=$(basename "$f" .lean); echo "Segre.$b"; done | tr '\n' ' ')
log "sources: $SOURCES"

# --- stage 0: forbidden tokens -------------------------------------------------------------
FORBID='\bsorry\b|\badmit\b|native_decide|\baxiom\b|#eval|#exit|\brun_cmd\b|\brun_tac\b|\binitialize\b|\bdebug\.|\bmacro_rules\b|\belab_rules\b|implemented_by|@\[extern|\bunsafe\b|@\[csimp|ofReduceBool|\bsimproc\b'
hits=$(grep -nE "$FORBID" $SOURCES | grep -v '^[^:]*:[0-9]*: *--' || true)
if [ -n "$hits" ]; then log "$hits"; fail "forbidden token: $(printf '%s\n' "$hits" | head -1 | cut -c1-160)"; fi
log "forbidden tokens: none"

# --- stage 1: build -------------------------------------------------------------------------
cd "$LEAN" || fail "cannot cd to $LEAN"
if ! lake build > "$HERE/evidence/build_last.log" 2>&1; then
  tail -20 "$HERE/evidence/build_last.log" >> "$LOG"
  fail "lake build failed"
fi
jobs=$(grep -oE '[0-9]+ jobs' "$HERE/evidence/build_last.log" | tail -1)
log "build: ${jobs:-ok}"

# --- stage 2: #check the 24 headline statements ---------------------------------------------
if ! lake env lean Check.lean > "$HERE/evidence/check_last.log" 2>&1; then
  fail "#check file failed"
fi
ncheck=$(grep -c '^@Kemnitz\.' "$HERE/evidence/check_last.log")
[ "$ncheck" -ge 24 ] || fail "only $ncheck #check lines"
for t in $REQUIRED; do
  grep -q "Kemnitz\.$t :" "$HERE/evidence/check_last.log" || fail "missing #check Kemnitz.$t"
done
log "#check: $ncheck declarations, 24 required present"

# --- stage 3: axioms of every headline -------------------------------------------------------
if ! lake env lean Check.lean 2>&1 | grep -q "depends on axioms"; then fail "no axiom report"; fi
bad=$(lake env lean Check.lean 2>&1 | grep "depends on axioms" | grep -v "\[propext, Classical.choice, Quot.sound\]" || true)
[ -z "$bad" ] || { log "$bad"; fail "nonstandard axiom"; }
log "axioms: 12 headline theorems on propext, Classical.choice, Quot.sound"

# --- stage 4: axiom audit of every declaration ----------------------------------------------
if [ -f "$PROJ/checks/Axioms.lean" ]; then
  cp "$PROJ/checks/Axioms.lean" "$LEAN/Axioms.lean"
  lake env lean Axioms.lean > "$HERE/evidence/axioms_last.log" 2>&1 || fail "axiom audit failed to elaborate"
  total=$(grep -cE "depends on axioms|does not depend on any axioms" "$HERE/evidence/axioms_last.log")
  odd=$(grep -E "depends on axioms" "$HERE/evidence/axioms_last.log" \
        | grep -vE "\[propext, Classical.choice, Quot.sound\]|\[propext, Quot.sound\]|\[propext\]|\[Quot.sound\]" || true)
  [ -z "$odd" ] || { log "$odd"; fail "nonstandard axiom in the tree"; }
  log "axiom audit: $total declarations, all standard"
fi

echo "PASS ($ncheck declarations, standard axioms only)"
