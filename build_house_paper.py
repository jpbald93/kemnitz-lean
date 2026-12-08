#!/usr/bin/env python3
"""PAPER.md -> paper.tex -> paper.pdf in the published AFM house format.

    python3 build_house_paper.py PAPER.md --date "8 December 2026" [options]

The output is the look of the published papers (A, B, C, K, L, M, N, R2Q, Snevily, Singer):
`article` 11 pt, 1 in margins, Latin Modern Roman, a title page with the author block and
ORCID, the abstract, then the numbered sections.  xelatex runs twice.

The markdown stays the working source.  The build strips the H1 title and the italic
provenance paragraph (`*Final version, ...*` / `*Draft vX.Y ...*`) from the body: the
provenance is a record in PAPER.md and on the title page's date line, never a printed
paragraph in a final paper.

Options
  --out NAME          output .tex (default paper.tex); the PDF takes the same stem
  --tree DIR          the Lean tree for `File.lean:NN` anchors (default: lean)
  --module-prefix P   prefix tried when a bare module name is not at the tree root
  --subtitle TEXT     the \\large line under the title
  --date TEXT         date printed on the title page, e.g. "8 December 2026"
  --title TEXT        override the H1 (LaTeX allowed; needed when the title has maths)
  --no-build          write the .tex only
"""
import argparse
import hashlib
import os
import re
import subprocess
import sys

TREE = 'lean'
PREFIX = ''

UNICODE = [
    # set letters
    ('ℂ', r'$\mathbb{C}$'), ('ℕ', r'$\mathbb{N}$'), ('ℚ', r'$\mathbb{Q}$'), ('ℝ', r'$\mathbb{R}$'),
    ('ℙ', r'$\mathbb{P}$'), ('ℤ', r'$\mathbb{Z}$'),
    # arrows and relations
    ('⇄', r'$\rightleftarrows$'), ('↔', r'$\leftrightarrow$'), ('⇒', r'$\Rightarrow$'),
    ('→', r'$\to$'), ('←', r'$\leftarrow$'), ('↑', r'$\uparrow$'), ('↦', r'$\mapsto$'),
    ('⟶', r'$\longrightarrow$'), ('⇔', r'$\Leftrightarrow$'),
    ('⊤', r'$\top$'), ('⊥', r'$\bot$'), ('⊆', r'$\subseteq$'), ('⊂', r'$\subset$'),
    ('⊇', r'$\supseteq$'), ('⊃', r'$\supset$'), ('∪', r'$\cup$'), ('∩', r'$\cap$'),
    ('⊔', r'$\sqcup$'), ('⊓', r'$\sqcap$'), ('∅', r'$\varnothing$'),
    ('∀', r'$\forall$'), ('∃', r'$\exists$'), ('∧', r'$\land$'), ('∨', r'$\lor$'),
    ('¬', r'$\neg$'), ('∈', r'$\in$'), ('∉', r'$\notin$'),
    ('≤', r'$\le$'), ('≥', r'$\ge$'), ('≠', r'$\ne$'), ('≡', r'$\equiv$'), ('≢', r'$\not\equiv$'),
    ('≈', r'$\approx$'), ('∼', r'$\sim$'), ('≃', r'$\simeq$'), ('≅', r'$\cong$'),
    ('≔', r'$:=$'), ('∝', r'$\propto$'),
    # operators and delimiters
    ('∘', r'$\circ$'), ('·', r'$\cdot$'), ('•', r'$\bullet$'), ('−', r'$-$'),
    ('×', r'$\times$'), ('∞', r'$\infty$'), ('⊗', r'$\otimes$'), ('⊕', r'$\oplus$'),
    ('⊙', r'$\odot$'), ('∑', r'$\sum$'), ('∏', r'$\prod$'), ('∫', r'$\int$'),
    ('⟨', r'$\langle$'), ('⟩', r'$\rangle$'), ('‖', r'$\|$'), ('√', r'$\surd$'),
    ('⌊', r'$\lfloor$'), ('⌋', r'$\rfloor$'), ('⌈', r'$\lceil$'), ('⌉', r'$\rceil$'),
    ('⋯', r'$\cdots$'), ('⋮', r'$\vdots$'),
    # Greek, lower case
    ('α', r'$\alpha$'), ('β', r'$\beta$'), ('γ', r'$\gamma$'), ('δ', r'$\delta$'),
    ('ε', r'$\varepsilon$'), ('ζ', r'$\zeta$'), ('η', r'$\eta$'), ('θ', r'$\theta$'),
    ('ι', r'$\iota$'), ('κ', r'$\kappa$'), ('λ', r'$\lambda$'), ('μ', r'$\mu$'),
    ('ν', r'$\nu$'), ('ξ', r'$\xi$'), ('π', r'$\pi$'), ('ρ', r'$\rho$'),
    ('σ', r'$\sigma$'), ('τ', r'$\tau$'), ('υ', r'$\upsilon$'), ('φ', r'$\varphi$'),
    ('χ', r'$\chi$'), ('ψ', r'$\psi$'), ('ω', r'$\omega$'),
    # Greek, upper case
    ('Γ', r'$\Gamma$'), ('Δ', r'$\Delta$'), ('Θ', r'$\Theta$'), ('Λ', r'$\Lambda$'),
    ('Ξ', r'$\Xi$'), ('Π', r'$\Pi$'), ('Σ', r'$\Sigma$'), ('Φ', r'$\Phi$'),
    ('Ψ', r'$\Psi$'), ('Ω', r'$\Omega$'),
    # digits and marks
    ('⁰', r'$^0$'), ('¹', r'$^1$'), ('²', r'$^2$'), ('³', r'$^3$'), ('⁴', r'$^4$'),
    ('₀', r'$_0$'), ('₁', r'$_1$'), ('₂', r'$_2$'), ('₃', r'$_3$'), ('₄', r'$_4$'),
    ('₅', r'$_5$'), ('₆', r'$_6$'), ('₇', r'$_7$'), ('₈', r'$_8$'), ('₉', r'$_9$'),
    ('ᵢ', r'$_i$'), ('ⱼ', r'$_j$'), ('′', r"$'$"), ('″', r"$''$"),
    ('—', '---'), ('–', '--'), ('…', r'\ldots{}'), ('§', r'\S{}'),
    ('ℓ', r'$\ell$'), ('𝔭', r'$\mathfrak{p}$'), ('ı', r'\i{}'),
    ('∓', r'$\mp$'), ('∤', r'$\nmid$'), ('⁺', r'$^{+}$'),
]


def module_exists(name):
    """True when `name` (or PREFIX/name) is a module in the paper's Lean tree."""
    return (os.path.exists(os.path.join(TREE, name))
            or (PREFIX and os.path.exists(os.path.join(TREE, PREFIX, name))))


SUB = {'₀':'0','₁':'1','₂':'2','₃':'3','₄':'4','₅':'5','₆':'6','₇':'7','₈':'8','₉':'9',
       'ᵢ':'i','ⱼ':'j','ₙ':'n','ₖ':'k','ᵣ':'r'}
OPS = [('Σ', r'\sum'), ('∑', r'\sum'), ('⊗', r'\otimes'), ('·', r'\cdot'), ('∈', r'\in'),
       ('≤', r'\le'), ('≥', r'\ge'), ('≠', r'\ne'), ('→', r'\to'), ('⇒', r'\Rightarrow'),
       ('Π', r'\Pi'), ('Σ', r'\sum'), ('σ', r'\sigma'), ('ρ', r'\rho'), ('κ', r'\kappa'),
       ('ℂ', r'\mathbb{C}'), ('−', '-'), ('⌊', r'\lfloor'), ('⌋', r'\rfloor'),
       ('…', r'\ldots'), ('′', "'"), ('|', '|'), ('⟨', r'\langle'), ('⟩', r'\rangle')]


def formula_line(text):
    """Unicode formula -> LaTeX math for a single-line display (no Lean in it)."""
    out = []
    i = 0
    while i < len(text):
        ch = text[i]
        if ch in SUB:
            # a run of subscripts after a symbol becomes a TeX subscript
            run = ''
            while i < len(text) and text[i] in SUB:
                run += SUB[text[i]]
                i += 1
            out.append('_{' + run + '}')
            continue
        rep = dict(OPS).get(ch)
        if not rep:
            out.append(ch)
        elif rep.startswith('\\') and rep[-1].isalpha():
            out.append(rep + ' ')          # a control word must not glue to the next token
        else:
            out.append(rep)
        i += 1
    body = ''.join(out)
    # `\sum_{i=1}^{r}` written as `\sum_{i=1}^{r}` is already TeX; braces of the source stay literal
    return body


LEAN_WORDS = re.compile(r'\b(KRank|IsType|EssentiallyEqual|triple|def|theorem|lemma|simp|by|'
                        r'fun|Prop|Type|Gen|Core)\b')


def is_formula_span(inner):
    if len(inner) > 70 or ' : ' in inner or ':=' in inner or '_' in inner or '#' in inner:
        return False
    if not re.search(r'[⊗Σ·≤≥−→⌊⌋|]', inner):
        return False
    if LEAN_WORDS.search(inner):
        return False
    if re.search(r'[A-Za-z]{5,}', inner.replace('col', '').replace('max', '')):
        return False
    return True


def mathsify(text):
    """A bare fenced block that is one line of a display formula becomes a display equation."""
    def repl(m):
        block = m.group(1).strip('\n')
        if ('\n' in block or not re.search(r'[Σ⊗]', block)
                or re.search(r'\b(def|theorem|lemma|instance|structure|fun|by|:=|∃|∀)\b', block)):
            return m.group(0)
        return '\n$$\n' + formula_line(block).strip() + '\n$$\n'
    return re.sub(r'```\n(.*?)```', repl, text, flags=re.S)


def mathsify_spans(text):
    """A backticked expression in running text (`M1(:,i) x M2(:,i)`) is math, not code."""
    def repl(m):
        inner = m.group(1)
        if not is_formula_span(inner):
            return m.group(0)
        tex = formula_line(inner).strip()
        tex = re.sub(r'\bmax\b', r'\\max', tex)
        tex = re.sub(r'\bcol\b', r'\\mathrm{col}', tex)
        return '$' + tex + '$'
    return re.sub('`([^`\n]+)`', repl, text)


def strip_source(text):
    text = re.sub(r'\A# .*?\n', '', text, count=1)
    # the final-version block names commits and checks, not mathematics: it lives on the title page
    text = re.sub(r'\n\*Final version,[^*]*\*\n', '\n', text, count=1)
    text = re.sub(r'\n\*Draft v[^*]*\*\n', '\n', text, count=1)
    m = re.search(r'\n## Abstract\n\n(.*?)\n\n(?=## )', text, flags=re.S)
    abstract = m.group(1) if m else None
    if m:
        text = text[:m.start()] + text[m.end():]
    return text, abstract


def convert(text):
    body = subprocess.run(['pandoc', '-f', 'markdown', '-t', 'latex', '--wrap=preserve',
                           '--no-highlight'], input=text, capture_output=True, text=True,
                          check=True).stdout
    body = body.replace('\\subsubsection{', '\\PAPERKSUB{')
    body = body.replace('\\subsection{', '\\section{')
    body = body.replace('\\PAPERKSUB{', '\\subsection{')
    body = re.sub(r'\\(section|subsection)\{(\d+(?:\.\d+)?)[. ]+\s*', r'\\\1{', body)
    body = body.replace('\\section{References}', '\\clearpage\n\\section*{References}\n\\small')
    body = body.replace('\\section{Appendix A.', '\\section*{Appendix A.')
    body = body.replace('\\begin{center}\\rule{0.5\\linewidth}{0.5pt}\\end{center}\n', '')
    body = body.replace('\\textasciitilde{}', '\\textasciitilde')
    body = body.replace('\\begin{verbatim}', '\\begin{Verbatim}')
    body = body.replace('\\end{verbatim}', '\\end{Verbatim}')
    body = body.replace('\\begin{longtable}', '{\\scriptsize\\begin{longtable}')
    body = body.replace('\\end{longtable}', '\\end{longtable}}')

    # `Kruskal/Bridge.lean:22` and bare `IndexSetCasePos.lean:66` -> linked \src at the pin
    def anchor(m):
        path, ln = m.group(1), m.group(2)
        if '/' not in path and PREFIX and module_exists(PREFIX + '/' + path):
            path = PREFIX + '/' + path
        return r'\src{' + path + '}{' + ln + '}'
    body = re.sub(r'\\texttt\{([A-Za-z0-9_][A-Za-z0-9_./-]*\.lean)\s*:\s*(\d+)(?:,\s*\d+)*\}', anchor, body)

    # a backticked module name without a line -> a link into the pinned tree
    def link_module(m):
        # no public repository yet: keep the module name as plain typewriter text
        return m.group(0)
    body = re.sub(r'\\texttt\{([A-Za-z0-9_][A-Za-z0-9_./-]*\.lean)\}', link_module, body)

    def chunk_hash(m):
        h = m.group(1)
        return '\\texttt{' + '\\allowbreak '.join(h[i:i + 8] for i in range(0, len(h), 8)) + '}'
    body = re.sub(r'\\texttt\{([0-9a-f]{64})\}', chunk_hash, body)
    return body


def breakable_texttt(text):
    def repl(m):
        inner = m.group(1)
        # only long paths, module names and hashes need breaking; a formula span must stay as typed
        if ('\\seqsplit' in inner or '\\allowbreak' in inner
                or not re.search(r'/|\.lean|[0-9a-f]{32,}', inner)):
            return m.group(0)
        inner = inner.replace('\\_', '\\_\\allowbreak ').replace('.', '.\\allowbreak ')
        inner = inner.replace('/', '/\\allowbreak ').replace(':', '\\allowbreak :')

        def chunk(tok):
            # a long identifier with no breakpoint still has to fit its column
            if len(tok) < 22 or '\\allowbreak' in tok:
                return tok
            out, run = [], 0
            for ch in tok:
                out.append(ch)
                run += 1
                if run >= 12 and ch not in '\\{}':
                    out.append('\\allowbreak ')
                    run = 0
            return ''.join(out)
        inner = ' '.join(chunk(t) for t in inner.split(' '))
        inner = ' '.join(chunk(t) for t in inner.split(' '))
        return '\\texttt{' + inner + '}'
    return re.sub(r'\\texttt\{([^{}]*)\}', repl, text)


SUP = str.maketrans('⁰¹²³⁴⁵⁶⁷⁸⁹', '0123456789')


def sup_runs(text):
    """Superscript runs (10⁻⁴, 3⁸) become one math span each."""
    text = re.sub(r'⁻([⁰¹²³⁴⁵⁶⁷⁸⁹]+)', lambda m: '$^{-%s}$' % m.group(1).translate(SUP), text)
    return re.sub(r'([⁰¹²³⁴⁵⁶⁷⁸⁹]+)', lambda m: '$^{%s}$' % m.group(1).translate(SUP), text)


def latexify_unicode(text):
    parts = re.split(r'(\\begin\{Verbatim\}.*?\\end\{Verbatim\}|\\\[.*?\\\]|\\\(.*?\\\)'
                     r'|\$[^$]*\$|\\texttt\{[^{}]*\})', text, flags=re.S)
    out = []
    for part in parts:
        if (part.startswith('\\begin{Verbatim}') or part.startswith('\\texttt{')
                or part.startswith('\\[') or part.startswith('\\(')
                or (part.startswith('$') and part.endswith('$'))):
            out.append(part)
            continue
        part = sup_runs(part)
        for ch, rep in UNICODE:
            part = part.replace(ch, rep)
        out.append(part)
    return ''.join(out)

AUTHOR = r"""\author{Josh Bald\\[2pt]
Independent researcher, Ontario, Canada\\
\texttt{jpbald93@gmail.com}\\
ORCID: 0009-0002-1317-6489
\thanks{\textcopyright\ 2026 Josh Bald. This paper is released under the Creative Commons Attribution 4.0 International licence (CC BY 4.0), \url{https://creativecommons.org/licenses/by/4.0/}; the code of the supplementary archive is released under the Apache License 2.0, \url{https://www.apache.org/licenses/LICENSE-2.0}.}}"""


PREAMBLE = r"""\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb,amsthm}
\usepackage{fontspec}
\setmainfont{Latin Modern Roman}
\setsansfont{Latin Modern Sans}
\setmonofont{DejaVu Sans Mono}[Scale=0.86]
\usepackage{xcolor}
\usepackage{booktabs}
\usepackage{array}
\usepackage{calc}
\usepackage{longtable}
\usepackage{seqsplit}
\usepackage{fancyvrb}
\usepackage{fvextra}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}
\usepackage[hidelinks]{hyperref}
\usepackage{url}
\usepackage{newunicodechar}
% subscript and superscript letters that appear in Lean notation inside \\texttt
\newunicodechar{ₐ}{\ensuremath{_{a}}}\newunicodechar{ₑ}{\ensuremath{_{e}}}
\newunicodechar{ₕ}{\ensuremath{_{h}}}\newunicodechar{ᵢ}{\ensuremath{_{i}}}
\newunicodechar{ⱼ}{\ensuremath{_{j}}}\newunicodechar{ₖ}{\ensuremath{_{k}}}
\newunicodechar{ₗ}{\ensuremath{_{l}}}\newunicodechar{ₘ}{\ensuremath{_{m}}}
\newunicodechar{ₙ}{\ensuremath{_{n}}}\newunicodechar{ₒ}{\ensuremath{_{o}}}
\newunicodechar{ₚ}{\ensuremath{_{p}}}\newunicodechar{ᵣ}{\ensuremath{_{r}}}
\newunicodechar{ₛ}{\ensuremath{_{s}}}\newunicodechar{ₜ}{\ensuremath{_{t}}}
\newunicodechar{ₓ}{\ensuremath{_{x}}}\newunicodechar{ᵏ}{\ensuremath{^{k}}}
\newunicodechar{ⁿ}{\ensuremath{^{n}}}\newunicodechar{∏}{\ensuremath{\prod}}
\newunicodechar{∑}{\ensuremath{\sum}}\newunicodechar{∅}{\ensuremath{\varnothing}}
\newunicodechar{∀}{\ensuremath{\forall}}\newunicodechar{∃}{\ensuremath{\exists}}
\newunicodechar{∈}{\ensuremath{\in}}\newunicodechar{≤}{\ensuremath{\le}}
\newunicodechar{≥}{\ensuremath{\ge}}\newunicodechar{≠}{\ensuremath{\ne}}
\newunicodechar{⇒}{\ensuremath{\Rightarrow}}\newunicodechar{→}{\ensuremath{\to}}
\newunicodechar{↦}{\ensuremath{\mapsto}}\newunicodechar{⟨}{\ensuremath{\langle}}
\newunicodechar{⟩}{\ensuremath{\rangle}}\newunicodechar{‖}{\ensuremath{\|}}
\newunicodechar{∘}{\ensuremath{\circ}}\newunicodechar{≃}{\ensuremath{\simeq}}
\newunicodechar{≅}{\ensuremath{\cong}}\newunicodechar{⊆}{\ensuremath{\subseteq}}

\providecommand{\textquotesingle}{'}
\providecommand{\textquotedbl}{"}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

\newtheorem{theorem}{Theorem}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}

% A declaration of the development; the anchors resolve against the pinned tree.
\urlstyle{tt}
\newcommand{\src}[2]{\texttt{#1}:#2}

"""


def preamble(title, subtitle, date):
    head = PREAMBLE + '\\title{' + title
    if subtitle:
        head += '\\\\[2pt]\n\\large ' + subtitle
    head += '}\n' + AUTHOR + '\n\\date{' + date + '}\n'
    head += ('\\emergencystretch=3em\n\\begin{document}\n\\sloppy\n\\maketitle\n\n')
    return head


def build(src, out, date, subtitle=None, title_override=None, do_build=True):
    raw = open(src, encoding='utf-8').read()
    m = re.match(r'^# (.*?)\n', raw)
    if not m:
        sys.exit('build_house_paper: PAPER.md must open with "# <title>"')
    title = title_override or m.group(1).strip()
    raw = mathsify_spans(mathsify(raw))
    text, abstract = strip_source(raw)
    body = latexify_unicode(breakable_texttt(convert(text)))
    abstract_tex = latexify_unicode(breakable_texttt(convert(abstract))).strip() if abstract else ''
    doc = preamble(title, subtitle, date)
    if abstract_tex:
        doc += '\\begin{abstract}\n' + abstract_tex + '\n\\end{abstract}\n\n'
    doc += body + '\n\\end{document}\n'
    open(out, 'w', encoding='utf-8').write(doc)
    print('wrote', out, len(doc), 'bytes')
    if not do_build:
        return
    pdf = os.path.splitext(out)[0] + '.pdf'
    for run in (1, 2):
        r = subprocess.run(['xelatex', '-interaction=nonstopmode', '-halt-on-error',
                            os.path.basename(out)], capture_output=True, text=True)
        if r.returncode != 0:
            sys.exit('xelatex failed on run %d; see the log' % run)
    log = os.path.splitext(out)[0] + '.log'
    logtext = open(log, encoding='utf-8', errors='replace').read()
    bad = [l for l in logtext.splitlines() if 'Missing character' in l or 'Undefined control sequence' in l]
    if bad:
        sys.exit('build_house_paper: %d glyph/control-sequence failures, first: %s' % (len(bad), bad[0]))
    txt = subprocess.run(['pdftotext', '-f', '1', '-l', '1', pdf, '-'],
                         capture_output=True, text=True).stdout
    for needle in ('Josh Bald', 'ORCID', 'Abstract'):
        if needle not in txt:
            sys.exit('build_house_paper: page 1 lacks %r — the title page is not the house title page' % needle)
    pages = subprocess.run(['pdfinfo', pdf], capture_output=True, text=True).stdout
    pages = re.search(r'^Pages:\s+(\d+)', pages, re.M)
    print('built %s: %s pages, page 1 title page OK' % (pdf, pages.group(1) if pages else '?'))
    print('text sha256', hashlib.sha256(open(pdf, 'rb').read()).hexdigest()[:16], '(pdf hash is random per build)')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('src', nargs='?', default='PAPER.md')
    ap.add_argument('--out', default='paper.tex')
    ap.add_argument('--tree', default='lean')
    ap.add_argument('--module-prefix', default='')
    ap.add_argument('--subtitle')
    ap.add_argument('--date', required=False)
    ap.add_argument('--title')
    ap.add_argument('--no-build', action='store_true')
    a = ap.parse_args()
    global TREE, PREFIX
    TREE, PREFIX = a.tree, a.module_prefix
    if not a.date:
        sys.exit('build_house_paper: --date "8 December 2026" is required (the title page date)')
    build(a.src, a.out, a.date, a.subtitle, a.title, not a.no_build)


if __name__ == '__main__':
    main()
