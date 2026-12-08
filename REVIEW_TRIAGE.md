# REVIEW_TRIAGE — PaperKemnitz

Every finding of every reviewer, with its disposition. A finding is **applied** when the text
changed for it (the change is re-read after the revision), **declined** when it is wrong or when
applying it would make the paper say something untrue, with the reason in one line.

Reviewers read `PAPER.md`, the statement sheet, and (in round 2) the Lean source of the statements
they were checking. Model families: Astra (`gpt-6.2-astra`), Argon (`gemini-4-argon`), Grok
(`grok-4.7`), Opus 5.5 (`claude-opus-5-5`). Round 1 ran on the first complete draft (v3 of the
pipeline's text); round 2 on the revised text after round 1 was applied.

## Round 1 — Astra, Argon, Grok

| id | family | severity | finding | disposition |
|---|---|---|---|---|
| A1 | Astra | BLOCKER | Theorem 1.2 says "1 ≤ n ∣ m", but the Lean needs `1 ≤ m` as well; at m = 0 the formula is false (`sConst 2 0 = 0 ≠ 1`) | **applied** — Theorem 1.2 now reads "Let n ≥ 1 and m ≥ 1 with n ∣ m"; §4 "let n ≥ 1 and k ≥ 1"; the abstract and §1.2 likewise |
| A2 | Astra | MINOR | Theorem 1.1 should say "at least 4n−3" and "exactly n" | **applied** |
| A3 | Astra | MINOR | the 90 s in the abstract is not a wall-clock measurement; give command, conditions, log; give the inventory behind "96 declarations" | **applied** — "on this two-core machine (57 s, 13 s and 20 s …, Mathlib prebuilt at the pin)"; `NUMBERS.md` holds the commands |
| A4 | Astra | MAJOR | §5 says "eight" mutations but lists seven, and calls rejection a tightness result | **applied** — all eight are now listed, and the paragraph says it is a sensitivity test on the proof term, with falsity established separately |
| A5 | Astra | MAJOR | ablation counts inconsistent ("4 hypotheses", "three hypotheses") | **applied** — now "two … with a machine-checked counterexample", one constructed but not formalised, two empty |
| A6 | Astra | MINOR | "the one numbered claim that does not rest on the kernel" overstates | **applied** — now "the paper's one computational (rather than kernel) result" |
| A7 | Astra | MINOR | "degrees add up to 3(p−1)" should be "at most" | **applied** in both places |
| A8 | Astra | MINOR | the superset-count identity needs m ≤ r ≤ |X| | **applied** |
| A9 | Astra | MINOR | "the m chosen points cannot all be copies of the origin" — they can, if an original point is zero | **applied** — the sentence now says they cannot all be the m−1 adjoined indices |
| A10 | Astra | MAJOR | the Davenport square case needs variable-length blocks; the prose omits how enough points remain | **applied** — the paragraph now gives the 2y−2 short blocks, the one extra by D(ℤₓ²), and the induction for y |
| A11 | Astra | MINOR | "hence Theorem 1.2" covers only the s and η halves | **applied** |
| A12 | Astra | MAJOR | the novelty sentences claim categorical absence rather than a search finding | **applied** — abstract and §6 now say "we did not find … in any of the archives we searched" and "a search finding, not a theorem" |
| A13 | Astra | MINOR | no search manifest; escape the divisibility bars in the table | **applied** — `SCOUT.md` is named in §6, bars escaped |
| A14 | Astra | MAJOR | citations [7], [8, 11], [11, Theorem 5.8.3] point at the wrong entries; [11] is Lean Pool | **applied** — [5], [6, 7], [7, Theorem 5.8.3], and §7's [11] → [7] |
| A15 | Astra | MINOR | [2], [3], [4], [19], [20] are never cited | **applied** — each is now cited where it belongs |
| A16 | Astra | MINOR | §1.3 says "the references in §6 name the papers that prove them" — §6 is the formal-library comparison | **applied** — now "the bibliography names the papers that prove them, while §6 records what is already formalised where" |
| A17 | Astra | MINOR | References [12]: "CADA-28" | **applied** — CADE-28 |
| G1 | Argon | MAJOR | same citation scramble as A14 | **applied** (same fix) |
| G2 | Argon | MINOR | several bibliography entries never cited | **applied** (same fix as A15) |
| K1 | Grok | BLOCKER | same `1 ≤ n ∣ m` defect as A1 | **applied** (same fix) |
| K2 | Grok | MAJOR | "eight" mutations but seven listed | **applied** (same fix as A4) |
| K3 | Grok | MAJOR | ablation counts disagree | **applied** (same fix as A5) |
| K4 | Grok | MAJOR | "hence Theorem 1.2" covers only s and η | **applied** (same fix as A11) |
| K5 | Grok | MAJOR | the Davenport general case says "as before" and gives no count | **applied** — the invariants are now written out (j ≤ k−2, ≥ 3n−1 left, then ≥ 2n−1) in both the square and the general case |
| K6 | Grok | MINOR | novelty should say "general formulae for s and η" | **applied** |
| K7–K10 | Grok | MAJOR | citation numbering ([7] → [5], [11, Thm 5.8.3] → [7], [8,11] → [6,7], [1] vs [2] for the linear bound) | **applied** (same fixes as A14; the linear-bound sentence now cites [2]) |
| K11 | Grok | MINOR | CADA-28 | **applied** |
| K12 | Grok | MINOR | uncited entries | **applied** |

### Grok

`grok-4.7` answered on the third attempt (6 533 characters, after two silent runs of 40 minutes).
Its BLOCKER is the same `1 ≤ m` defect Astra found, and its two MAJOR counts findings are Astra's;
the novel findings are K5 (the Davenport general case: "as before" is misleading and the point
counts are missing) and K6 (novelty wording), both applied.

## Round 1b — Opus 5.5

`claude-opus-5-5` returned empty completions at 6 000- and 8 000-token caps (the model's reasoning
consumed the budget and no content was emitted) and answered the full prompt at a 32 000-token cap:
9 483 characters. Its report and the disposition of each finding are below. That is a round-2 read
of the revised text, so several of its findings coincide with round-1 items already applied; the
new ones are O11 (the "not found" row overclaims, because PaperLib's (ℤ/2^a)^r and (ℤ/3)^r values
give Kemnitz's conjecture at n = 2^a and n = 3), O13 (the header contradicts the deposit
references) and O16 (Theorem 5.8.3 may not contain D).

| id | severity | finding | disposition |
|---|---|---|---|
| O1 | MAJOR | abstract "1 ≤ n \| m" admits m = 0 | **applied** (already: "for positive n and m with n \| m") |
| O2 | MINOR | "there are exactly n" reads as a count of points, not a subfamily size | **applied** — "there are n of them — a subfamily of size exactly n" |
| O3 | MINOR | "these are the usual constants" needs n \| m so that exp = m | **applied** |
| O4 | MINOR | Alon–Dubiner lemma needs p ≥ 3 | **applied** — "for odd p" in the abstract |
| O5 | MINOR | "five headline statements" vs "12 headline theorems" | **applied** — the twelve are now named |
| O6 | MINOR | only one of the eight bridges named | **applied** — all eight listed in the §5 table |
| O7 | MINOR | the AFP's "993 entries" looks like a copy of the 993-line count | **applied** — it is the archive's own count, now stated as such and dated |
| O8 | MINOR | "one computational result" — the p = 3 counterexample is a second | **applied** — "the paper's two computational results" |
| O9 | MINOR | `s` and `t` overloaded in §3 with s(G) and with Finset variables | **declined** — Reiher's own letters are the section's notation and the paper says so ("the numbering is Reiher's"); renaming would break the correspondence with [14]. Recorded, not applied |
| O11 | MAJOR | the row "Kemnitz's conjecture … **not found**" overclaims: PaperLib's (ℤ/2^a)^r and (ℤ/3)^r at r = 2 give n = 2^a and n = 3 | **applied** — the table row, the abstract and the closing claim are now scoped to general n; the special cases PaperLib covers are named |
| O12 | MINOR | "Our §4 is an independent proof of a theorem already formalised" covers all of §4 | **applied** — scoped to the Davenport paragraph |
| O13 | MAJOR | the header says no deposit exists while §5 and §6 point at one | **applied** — "the deposit that accompanies this version is not published; no repository, upload or DOI exists yet" |
| O14 | MINOR | archives named without locators | **applied** — repository names and commits added for atlas-lean, formal-conjectures and LeanAPAP |
| O15 | MINOR | "; We" | **applied** (already) |
| O16 | MINOR | [7, Theorem 5.8.3] may not contain D | **applied** — the citation is now "for s and η", with a sentence saying D is quoted from [13, 17] and citing those directly |
| O17 | MINOR | [3], [4] not in alphabetical position | **declined** — the list is alphabetical by author, and [3], [4] (Ramos et al.) follow [2] because [2] is also Alon–Dubiner; moving them would renumber [3]–[16] and break the order of first citation. Recorded |
| O18 | MINOR | "Two hypotheses carry content" implies the others are vacuous | **applied** — "Two hypotheses were ablated with machine-checked counterexamples" |
| O19 | MINOR | "on this two-core machine" has no referent | **applied** — "on a two-core machine" |

## Round 2 — on the revised text

After round 1 was applied, the paper was re-read by Astra and Argon (round 2 prompt
`reviews/prompt_r2.md`); every round-1 fix was checked in the new text, and any new finding is
listed here.

| id | family | severity | finding | disposition |
|---|---|---|---|---|
| A18 | Astra | MINOR | abstract still says "for 1 ≤ n ∣ m" | **applied** — "for positive n and m with n ∣ m" |
| A19 | Astra | MINOR | "empty cases" mislabels p = 2, where the conclusion is true with its own proof | **applied** — reworded to "boundary cases where the conclusion survives" |
| A20 | Astra | MAJOR | the general Davenport step divides **pairs** by n and invokes D(ℤₖ); the cyclic bound applies to the second coordinate only | **applied** — the sentence now applies D(ℤₖ) to the second-coordinate quotients, with the first sums already divisible by n |
| A21 | Astra | MINOR | the §6 table's "PaperLib has the cases …" hides restrictions | **applied** — each equality is now stated with its module, restriction (m even ≥ 2; a, r ≥ 1) and declaration |
| G3 | Argon | MINOR | `lattice` is a finite set of distinct points, not a family with repetitions | **applied** — "a finite set of distinct lattice points" |
| G4 | Argon | MINOR | "; We" after a semicolon | **applied** |
