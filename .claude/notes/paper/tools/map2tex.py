#!/usr/bin/env python3
"""Generate LaTeX from the proof map (docs/explorer/map.json).

    python3 .claude/notes/paper/tools/map2tex.py [--map PATH] [--out DIR]

Writes into paper/gen/ (default):

  defs.tex        \\mapblock{id}, \\mapblockdf{id}, \\mapblocklf{id},
                  \\maprule{Name}, \\maptable{id} for every block of the map
  appendix.tex    every section and block of the map as a display
  notes.tex       the signature of every note, as an index
  examples/ID.tex the code of each example as a Verbatim listing
  unicode.tex     \\newunicodechar for the characters of the listings

Formulas keep the map's TeX. \\sym{key}{X} becomes X. \\inmode{lf}{X}
becomes \\lfadd{X}, \\inmodeplain{lf}{X} becomes X, and a deadlock-free
replacement \\inmodeplain{df}{X}\\inmode{lf}{Y} becomes \\lfalt{X}{Y}.
The combined form (\\mapblock, \\maprule) shows both instances at once,
with the lock-free additions coloured. \\mapblockdf drops the lock-free
parts (or uses the map's df variant) and \\mapblocklf drops the
deadlock-free replacements.

Rerun after every change of the map. The output is deterministic.
"""

import argparse
import json
import os
import re
import sys

# This file lives in .claude/notes/paper/tools, the paper in paper/.
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
PAPER = os.path.join(ROOT, 'paper')


# ---------------------------------------------------------------- TeX scanning

def close(s, i):
    """Index just past the group that opens at s[i] == '{'."""
    d, k = 1, i + 1
    while k < len(s) and d:
        c = s[k]
        if c == '\\':
            k += 2
            continue
        if c == '{':
            d += 1
        elif c == '}':
            d -= 1
        k += 1
    if d:
        raise ValueError('unbalanced group: ' + s[i:i + 80])
    return k


def arg(s, i):
    """(content, end) of the braced argument at or after i, or (None, i)."""
    while i < len(s) and s[i] == ' ':
        i += 1
    if i >= len(s) or s[i] != '{':
        return None, i
    k = close(s, i)
    return s[i + 1:k - 1], k


MODE_RE = re.compile(r'\\(inmode|inmodeplain)\s*\{')


def highlight(body):
    """\\lfadd around body, keeping a leading ^ or _ attached to its base."""
    b = body.strip()
    if not b:
        return body
    if b[0] in '^_':
        op = b[0]
        rest = b[1:].lstrip()
        if rest.startswith('{'):
            k = close(rest, 0)
            first, tail = rest[1:k - 1], rest[k:]
        elif rest.startswith('\\'):
            m = re.match(r'\\[A-Za-z]+|\\.', rest)
            first, tail = m.group(0), rest[m.end():]
        else:
            first, tail = rest[0], rest[1:]
        out = op + '{\\lfadd{' + first + '}}'
        if tail.strip():
            out += highlight(tail)
        return out
    return '\\lfadd{' + body + '}'


def resolve(s, mode):
    """Resolve the mode markers. mode is 'df', 'lf' or 'both'."""
    out, i = [], 0
    while True:
        m = MODE_RE.search(s, i)
        if not m:
            out.append(s[i:])
            return ''.join(out)
        ms, k1 = arg(s, m.end() - 1)
        body, k2 = arg(s, k1)
        out.append(s[i:m.start()])
        modes = [x.strip() for x in ms.split(',')]
        kind = m.group(1)
        inner_df = resolve(body, mode)
        if kind == 'inmode':
            # coloured, lock-free only in the map
            if 'lf' in modes and 'df' not in modes:
                if mode == 'df':
                    pass
                else:
                    out.append(highlight(inner_df))
            else:
                out.append(inner_df)
            i = k2
            continue
        # inmodeplain
        if modes == ['lf']:
            if mode != 'df':
                out.append(inner_df)
            i = k2
            continue
        if modes == ['df']:
            if mode == 'df':
                out.append(inner_df)
                i = k2
                continue
            if mode == 'lf':
                i = k2
                continue
            # both: a replacement when an \inmode{lf} follows at once
            m2 = re.compile(r'\s*\\inmode(?:plain)?\s*\{lf\}\s*\{').match(s, k2)
            if m2:
                lfbody, k3 = arg(s, m2.end() - 1)
                out.append('\\lfalt{' + inner_df + '}{' + resolve(lfbody, mode) + '}')
                i = k3
                continue
            print('warning: lone \\inmodeplain{df} kept in combined view', file=sys.stderr)
            out.append(inner_df)
            i = k2
            continue
        out.append(inner_df)
        i = k2


SYM_RE = re.compile(r'\\sym\s*\{([^}]*)\}\s*\{')


def strip_sym(s):
    """\\sym{key}{X} -> X, or {X} where dropping the braces is unsafe."""
    while True:
        m = SYM_RE.search(s)
        if not m:
            return s
        open_ = m.end() - 1
        k = close(s, open_)
        inner = s[open_ + 1:k - 1]
        before = s[:m.start()]
        keep = bool(re.search(r'([\^_]\s*|\\[A-Za-z]+\s*)$', before))
        rep = '{' + inner + '}' if keep else inner
        s = before + rep + s[k:]




# The map uses the letters of the paper: type variables alpha, ordinal
# indices beta and gamma, and a beta step is the label \mathsf{beta}.


def tex(s, mode):
    return colour(strip_sym(resolve(s or '', mode)))


# Syntax colouring of the first paper (notation.tex): terms in cTm, types and
# type metavariables in cTy. The map's constructors become the coloured paper
# macros. Words in \text, \mathsf and the like are copied, except the term
# keywords and the session types Close and Skip. Lock-free parts keep their
# shade (\lfadd), which sets no text colour.
TERM_KW = {'let', 'in', 'new', 'spawn', 'send', 'recv', 'close', 'select', 'branch', 'link', 'force', 'case', 'inj'}
TYPE_KW = {'Close', 'Skip'}
VERBATIM = re.compile(r'\\(text|textsf|textit|texttt|mathrm|mathit|mathcal|mathbb|operatorname|label|ref|begin|end)\s*\{')
MATHSF = re.compile(r'\\mathsf\s*\{')
TM_LETTER = re.compile(r"(?<![\\A-Za-z_^])(?<!_\{)(?<!\^\{)([evw])(?![A-Za-z])")
TY_LETTER = re.compile(r"(?<![\\A-Za-z_^])(?<!_\{)(?<!\^\{)([TUS])(?![A-Za-z])(?!\^\{N)")
SUBS = [
    (re.compile(r'\\Box((?:\s*\^\{[^{}]*\})?(?:\s*\\lfadd\{[^{}]*\})?)\s*\(\s*\\forall'), r'\\tyBox\1(\\tyforall '),
    (re.compile(r'\\Box((?:\s*\^\{[^{}]*\})?(?:\s*\\lfadd\{[^{}]*\})?)\s*\('), r'\\tyBox\1('),
    (re.compile(r'\\exists\s*\^'), r'\\tyexists^'),
    (re.compile(r'\\exists\s*_'), r'\\tyexists_'),
    (re.compile(r'\\otimes(?![A-Za-z])'), r'\\tyotimes '),
    (re.compile(r'\\oplus(?![A-Za-z_])(?!\s*_)'), r'\\tyoplus '),
    (re.compile(r'\\multimap(?![A-Za-z])'), r'\\tymultimap '),
    (re.compile(r'\\mu(?=\s*\\alpha)'), r'\\tymu'),
    (re.compile(r'\\alpha(?![A-Za-z])'), r'{\\tvar}'),
    (re.compile(r'\\Gamma(?![A-Za-z])'), r'{\\cGamma}'),
    (re.compile(r'\\Delta(?![A-Za-z])'), r'{\\lenv}'),
    (re.compile(r'\\Sigma(?![A-Za-z])'), r'{\\senv}'),
    (re.compile(r'\\Theta(?![A-Za-z])'), r'{\\cTheta}'),
    (re.compile(r'\\Phi(?![A-Za-z])'), r'{\\cPhi}'),
    (re.compile(r'\\lambda(?![A-Za-z])'), r'{\\color{cTm}\\lambda}'),
    (re.compile(r'\\langle(?![A-Za-z])'), r'\\mathopen{{\\color{cTm}\\langle}}'),
    (re.compile(r'\\rangle(?![A-Za-z])'), r'\\mathclose{{\\color{cTm}\\rangle}}'),
]


def colour_plain(t):
    for pat, rep in SUBS:
        t = pat.sub(rep, t)
    t = TM_LETTER.sub(r'{\\color{cTm}\1}', t)
    t = TY_LETTER.sub(r'{\\color{cTy}\1}', t)
    return t


def colour(s):
    out, i, last = [], 0, 0
    while i < len(s):
        m = VERBATIM.match(s, i) or MATHSF.match(s, i)
        if m:
            k = close(s, m.end() - 1)
            out.append(colour_plain(s[last:i]))
            word = s[m.end():k - 1]
            if m.re is MATHSF and word in TERM_KW:
                out.append('\\kw{' + word + '}')
            elif m.re is MATHSF and word in TYPE_KW:
                out.append('\\tyc{' + word + '}')
            elif m.group(0).startswith('\\begin') or m.group(0).startswith('\\end'):
                # \begin{array}{cols}: keep the column spec too
                j = k
                if m.group(0).startswith('\\begin') and j < len(s) and s[j] == '{':
                    j = close(s, j)
                out.append(s[i:j])
                k = j
            else:
                out.append(s[i:k])
            i = last = k
            continue
        if s[i] == '\\':
            i += 2
            continue
        i += 1
    out.append(colour_plain(s[last:]))
    return ''.join(out)


# ---------------------------------------------------------------- splitting

ARRAY_OPEN = re.compile(r'\s*\\begin\{array\}\{[^}]*\}')


def top_level_split(s, sep_re):
    """Split s at matches of sep_re that sit outside groups and environments."""
    parts, depth, env, last, i = [], 0, 0, 0, 0
    while i < len(s):
        c = s[i]
        if c == '\\':
            if s.startswith('\\begin{', i):
                env += 1
            elif s.startswith('\\end{', i):
                env -= 1
            elif depth == 0 and env == 0:
                m = sep_re.match(s, i)
                if m:
                    parts.append(s[last:i])
                    last = m.end()
                    i = m.end()
                    continue
            i += 2
            continue
        if c == '{':
            depth += 1
        elif c == '}':
            depth -= 1
        i += 1
    parts.append(s[last:])
    return parts


def unwrap_array(s):
    """The body of s when s is exactly one array environment, else None."""
    m = ARRAY_OPEN.match(s)
    if not m:
        return None
    t = s.strip()
    if not t.endswith('\\end{array}'):
        return None
    body = s[m.end():s.rstrip().rfind('\\end{array}')]
    # the closing \end{array} must match the opening one
    depth = 0
    for mm in re.finditer(r'\\(begin|end)\{', body):
        depth += 1 if mm.group(1) == 'begin' else -1
        if depth < 0:
            return None
    return body if depth == 0 else None


ROWSEP = re.compile(r'\\\\(\s*\[[^\]]*\])?')
QQUAD = re.compile(r'\\qquad')
NAME_RE = re.compile(r'\\;\s*\{?\\textsf\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}\}?\s*$')


def rules_of(formula):
    """[(name, raw tex)] for each named rule of a block formula."""
    found = []

    def named(s):
        return NAME_RE.search(strip_sym(s).strip())

    def walk(s):
        t = s.strip()
        if t.startswith('{') and close(t, 0) == len(t):
            walk(t[1:-1])
            return
        body = unwrap_array(s)
        if body is not None:
            for row in top_level_split(body, ROWSEP):
                walk(row)
            return
        cols = top_level_split(s, QQUAD)
        if len(cols) > 1 and sum(bool(named(c)) for c in cols) > 1:
            for c in cols:
                walk(c)
            return
        m = named(s)
        if m:
            found.append((m.group(1), s.strip()))
            return
        # a row that starts with an environment and goes on: walk the environments
        for env in top_level_envs(s):
            if env.strip() != t and env.startswith('\\begin{array}'):
                walk(env)
    walk(formula or '')
    return found


def top_level_envs(s):
    """The array environments of s that sit outside groups and other environments."""
    out, depth, env, i, start = [], 0, 0, 0, None
    while i < len(s):
        if s.startswith('\\begin{', i):
            if env == 0 and depth == 0:
                start = i
            env += 1
            i = s.index('}', i) + 1
            continue
        if s.startswith('\\end{', i):
            env -= 1
            j = s.index('}', i) + 1
            if env == 0 and depth == 0 and start is not None:
                out.append(s[start:j])
                start = None
            i = j
            continue
        c = s[i]
        if c == '\\':
            i += 2
            continue
        if c == '{':
            depth += 1
        elif c == '}':
            depth -= 1
        i += 1
    return out


def rule_key(name):
    return re.sub(r'[^A-Za-z0-9-]+', '', name.replace(', ', '-').replace('$^{n}$', '-n'))


# ---------------------------------------------------------------- prose cells

def prose(s, mode='both'):
    """Map prose (table cells) to LaTeX text."""
    s = resolve(s or '', mode)
    s = strip_sym(s)
    s = re.sub(r'\[\[([^\]|]*)\|([^\]]*)\]\]', r'\2', s)
    s = re.sub(r'\[\[([^\]]*)\]\]', r'\1', s)
    out = []
    for j, part in enumerate(re.split(r'(\$[^$]*\$)', s)):
        if j % 2:
            out.append(colour(part))
        else:
            part = re.sub(r'`([^`]*)`', lambda m: '\\texttt{' + m.group(1).replace('_', '\\_') + '}', part)
            part = part.replace('&', '\\&').replace('%', '\\%').replace('#', '\\#')
            part = re.sub(r'(?<!\\)_', r'\\_', part)
            out.append(part)
    return shade_words(''.join(out))


def split_words(s):
    """Split at spaces that sit outside $...$ and outside braces."""
    words, cur, depth, math = [], '', 0, False
    for i, ch in enumerate(s):
        if ch == '$' and (i == 0 or s[i - 1] != '\\'):
            math = not math
        elif ch == '{' and (i == 0 or s[i - 1] != '\\'):
            depth += 1
        elif ch == '}' and (i == 0 or s[i - 1] != '\\'):
            depth -= 1
        if ch == ' ' and depth == 0 and not math:
            if cur:
                words.append(cur)
            cur = ''
        else:
            cur += ch
    if cur:
        words.append(cur)
    return words


def shade_words(s):
    """A lock-free part of running text gets the grey box word by word, so
    that the line can still break. Lock-free parts are marked only by the
    shade, never by a text colour."""
    out, i, math = [], 0, False
    while i < len(s):
        if s[i] == '$' and (i == 0 or s[i - 1] != '\\'):
            math = not math
            out.append(s[i]); i += 1
            continue
        if not math and s.startswith('\\lfadd{', i):
            k = close(s, i + len('\\lfadd'))
            body = s[i + len('\\lfadd{'):k - 1]
            lead = ' ' if body[:1] == ' ' else ''
            tail = ' ' if body[-1:] == ' ' else ''
            out.append(lead + ' '.join('\\lfw{' + w + '}' for w in split_words(body)) + tail)
            i = k
            continue
        out.append(s[i]); i += 1
    return ''.join(out)


# ---------------------------------------------------------------- output

def define(lines, kind, key, body):
    if '#' in body.replace('\\#', ''):
        raise ValueError(f'{kind}:{key} contains #')
    lines.append(f'\\expandafter\\gdef\\csname map@{kind}@{key}\\endcsname{{{body}}}%')


def table_tex(b):
    t = b['table']
    rows = t['rows']
    out = []
    if 'header' in t:
        ncol = len(t['header'])
        out.append('\\begin{tabular}{l' + 'l' * (ncol - 1) + '}')
        out.append(' & '.join('\\textit{' + prose(h) + '}' for h in t['header']) + ' \\\\ \\hline')
        for r in rows:
            cells = [prose(r.get('label', ''))]
            for c in r['cells']:
                cells.append('$' + tex(c['formula'], 'both') + '$' if 'formula' in c else prose(c.get('text', '')))
            out.append(' & '.join(cells) + ' \\\\')
        out.append('\\end{tabular}')
        return '\n'.join(out)
    if rows and 'cells' in rows[0]:
        ncol = max(len(r['cells']) for r in rows)
        out.append('\\begin{tabular}{' + 'l' * ncol + '}')
        for r in rows:
            cells = []
            for c in r['cells']:
                cells.append('$\\displaystyle ' + tex(c['formula'], 'both') + '$' if 'formula' in c else prose(c.get('text', '')))
            cells += [''] * (ncol - len(cells))
            out.append(' & '.join(cells) + ' \\\\[0.5ex]')
        out.append('\\end{tabular}')
        return '\n'.join(out)
    out.append('\\begin{tabular}{lp{0.45\\linewidth}}')
    for r in rows:
        f = '$\\displaystyle ' + tex(r['formula'], 'both') + '$'
        if r.get('modes') == ['lf']:
            f = '\\lfadd{' + f + '}'
        out.append(f + ' & ' + prose(r.get('text', '')) + ' \\\\[0.5ex]')
    out.append('\\end{tabular}')
    return '\n'.join(out)


# The example helpers signal and wait are set as keywords, in the term colour.
HELPER_KEYWORDS = ['signal', 'wait']

UNICODE = {
    'µ': r'\ensuremath{\mu}', '·': r'\ensuremath{\cdot}', 'ā': r'\ensuremath{\bar a}',
    'ō': r'\ensuremath{\bar o}', '\u0304': r'\ensuremath{^{-}}', 'Ω': r'\ensuremath{\Omega}',
    'α': r'\ensuremath{\alpha}', 'β': r'\ensuremath{\beta}', 'δ': r'\ensuremath{\delta}',
    'ζ': r'\ensuremath{\zeta}', 'η': r'\ensuremath{\eta}', 'ι': r'\ensuremath{\iota}',
    'κ': r'\ensuremath{\kappa}', 'λ': r'\ensuremath{\lambda}', 'π': r'\ensuremath{\pi}',
    'ρ': r'\ensuremath{\rho}', 'σ': r'\ensuremath{\sigma}', '…': r'\ensuremath{\ldots}',
    'ᾱ': r'\ensuremath{\bar\alpha}', '⊕': r'\ensuremath{\oplus}', '⊤': r'\ensuremath{\top}',
    'Φ': r'\ensuremath{\Phi}', '∅': r'\ensuremath{\varnothing}', '₄': r'\ensuremath{_4}', '₅': r'\ensuremath{_5}', 'ₖ': r'\ensuremath{_k}',
    'ᵢ': r'\ensuremath{_i}', 'ḡ': r'\ensuremath{\bar g}', '∈': r'\ensuremath{\in}', '∧': r'\ensuremath{\wedge}',
    '′': r'\ensuremath{{}^{\prime}}', '‾': r'\ensuremath{^{-}}', '⁺': r'\ensuremath{^{+}}',
    '⁻': r'\ensuremath{^{-}}', '₀': r'\ensuremath{_0}', '₁': r'\ensuremath{_1}',
    '₂': r'\ensuremath{_2}', '₃': r'\ensuremath{_3}', '⇒': r'\ensuremath{\Rightarrow}', '∀': r'\ensuremath{\forall}',
    '∃': r'\ensuremath{\exists}', '∗': r'\ensuremath{\ast}', '∥': r'\ensuremath{\parallel}',
    '∪': r'\ensuremath{\cup}', '≈': r'\ensuremath{\approx}', '≺': r'\ensuremath{\prec}',
    '⊗': r'\ensuremath{\otimes}', '⊢': r'\ensuremath{\vdash}', '⊥': r'\ensuremath{\bot}',
    '⊸': r'\ensuremath{\multimap}', '□': r'\ensuremath{\Box}', '⟨': r'\ensuremath{\langle}',
    '⟩': r'\ensuremath{\rangle}',
}


def highlight_code(code, keywords):
    """Code of an example as the body of a highlighted maplisting.

    Keywords become \\lstkw{..}, comments (-- to the end of the line, or
    (* .. *)) become \\lstcmt{..}, and the TeX specials \\ { } are escaped
    for a Verbatim with commandchars=\\\\\\{\\}."""
    specials = {'\\': '\\textbackslash{}', '{': '\\textbraceleft{}', '}': '\\textbraceright{}'}

    def esc(t):
        t = re.sub(r'[\\{}]', lambda mm: specials[mm.group(0)], t)
        # a letter with a combining macron is the dual end, set as \bar
        return re.sub('(.)̄', lambda mm: '\\ensuremath{\\bar{' + mm.group(1) + '}}', t)
    kw = re.compile(r'(?<![\w′])(' + '|'.join(sorted(map(re.escape, keywords), key=len, reverse=True)) + r')(?![\w′])')
    out = []
    for line in code.split('\n'):
        m = re.search(r'--|\(\*', line)
        body, cmt = (line[:m.start()], line[m.start():]) if m else (line, '')
        parts = []
        for j, piece in enumerate(kw.split(body)):
            parts.append('\\lstkw{' + esc(piece) + '}' if j % 2 else esc(piece))
        if cmt:
            parts.append('\\lstcmt{' + esc(cmt) + '}')
        out.append(''.join(parts))
    return '\n'.join(out)


# The appendix holds the definitions and rules the body refers to and does not
# state itself. Blocks the body states in full (syntax, points and worlds, the
# grammar of types, the annotations, ranked worlds, the typing rules and their
# side definitions, the process typing rules, the value, term and process
# relations, the bind lemma, the theorems, the oracles) are left out. The typing
# rule blocks r-base, r-fun, r-data, r-boxes, r-ex, r-act, r-threads, r-new,
# t-subs and p-typing are stated in paper/figures/typing-*.tex and
# process-typing.tex, and acyc, conserv, rankable, pairs and tk in def:creation
# and def:proc-judgment. Blocks no part of the paper needs go to the supplement
# (paper/supplement.tex).
# Revision of 2026-11-28: every rule is in the body. The body states the
# semantics (fig:reduction from sem-labels, sem-head, sem-ctx, sem-proc,
# syn-csub), session types and payloads (fig:types), worlds with restriction
# and the join lemma (fig:worlds from w-wf, w-ext), contexts, facts and side
# conditions (fig:side from t-contexts, t-side), lowering (fig:lowering from
# t-agecap), step costs (fig:term-rel from ct-costs), readiness
# (def:readiness from rd), the process obligations (fig:proc-obl from
# p-obls), the semantic judgments (def:sem-judgments from sj-all) and the
# algorithmic rules (fig:alg-a, fig:alg-b, generated from alg-leaves,
# alg-elim, alg-intro, alg-struct). syn-fends and syn-procs are stated in
# words in def:rel-anatomy and def:runs, sem-props in def:df.
APPENDIX = {
    'sem-events',
    'ty-dual', 'ty-equiv',
    'sr-ord',
    'alg-annot', 'alg-judgment',
}
SUPPLEMENT = {'t-consts', 't-lemmas', 'sr-reading', 'fu-vs', 'ty-kinds', 'alg-infer'}


def rocq_names():
    """Names that paper/rocqrefs.tex declares, so that each \\rocq link resolves."""
    try:
        txt = open(os.path.join(PAPER, 'rocqrefs.tex'), encoding='utf-8').read()
    except OSError:
        return set()
    return set(re.findall(r'\\rocqdef\{([^}]*)\}', txt))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--map', default=os.path.join(ROOT, 'docs', 'explorer', 'map.json'))
    ap.add_argument('--out', default=os.path.join(PAPER, 'gen'))
    a = ap.parse_args()
    m = json.load(open(a.map, encoding='utf-8'))
    os.makedirs(os.path.join(a.out, 'examples'), exist_ok=True)

    defs = ['% Generated by .claude/notes/paper/tools/map2tex.py from docs/explorer/map.json. Do not edit.',
            f"% map source revision {m.get('source', {}).get('revision', '?')}", '']
    app = ['% Generated by .claude/notes/paper/tools/map2tex.py from docs/explorer/map.json. Do not edit.', '']
    rules_seen = {}

    sup = ['% Generated by .claude/notes/paper/tools/map2tex.py from docs/explorer/map.json. Do not edit.',
           '% Blocks of the map that the paper does not need, set in the supplement.', '']
    refs = rocq_names()
    for s in m['sections']:
        if any(b['id'] in APPENDIX for b in s['blocks']):
            app.append(f"\\section{{{prose(s['title'])}}}\\label{{app:{s['id']}}}")
            app.append('')
        for b in s['blocks']:
            bid = b['id']
            out = app if bid in APPENDIX else sup if bid in SUPPLEMENT else []
            lfonly = b.get('modes') == ['lf']
            title = prose(b['title'])
            kind = 'appfig' if rules_of(b.get('formula') or '') else 'appdef'
            names = [n for x in b.get('source', []) for n in x.get('names', []) if n in refs]
            icons = ''.join(f'\\rocq{{{n}}}' for n in names[:2]) if out is app else ''
            out.append(f"\\mapblockhead{{{title}}}{{{bid}}}{{{'lf' if lfonly else ''}}}{{{kind}}}{{{icons}}}")
            if 'table' in b:
                define(defs, 'table', bid, table_tex(b))
                out.append(f'\\mapfittext{{\\maptable{{{bid}}}}}')
            if b.get('formula'):
                f = b['formula']
                both = tex(f, 'both')
                df = tex(b.get('variants', {}).get('df', f), 'df')
                lf = tex(f, 'lf')
                define(defs, 'block', bid, both)
                define(defs, 'blockdf', bid, df)
                define(defs, 'blocklf', bid, lf)
                out.append(f'\\mapfit{{\\mapblock{{{bid}}}}}')
                stripped = tex(f, 'df')
                if 'variants' in b and 'df' in b['variants'] and \
                        re.sub(r'\s+', '', df) != re.sub(r'\s+', '', stripped):
                    out.append('\\mapdfvariant')
                    out.append(f'\\mapfit{{\\mapblockdf{{{bid}}}}}')
                for name, raw in rules_of(f):
                    key = rule_key(name)
                    if key in rules_seen:
                        raise ValueError(f'rule {name} in {bid} and {rules_seen[key]}')
                    rules_seen[key] = bid
                    define(defs, 'rule', key, tex(raw, 'both'))
                    define(defs, 'ruledf', key, tex(raw, 'df'))
            out.append('')

    defs.append('')
    defs.append('% rules: ' + ', '.join(f'{k} ({v})' for k, v in rules_seen.items()))
    with open(os.path.join(a.out, 'defs.tex'), 'w', encoding='utf-8') as fh:
        fh.write('\n'.join(defs) + '\n')
    with open(os.path.join(a.out, 'appendix.tex'), 'w', encoding='utf-8') as fh:
        fh.write('\n'.join(app) + '\n')
    with open(os.path.join(a.out, 'supplement-blocks.tex'), 'w', encoding='utf-8') as fh:
        fh.write('\n'.join(sup) + '\n')

    # notes index
    notes = ['% Generated by .claude/notes/paper/tools/map2tex.py. Do not edit.',
             '\\begin{longtable}{p{0.38\\linewidth}p{0.56\\linewidth}}']
    for k in sorted(m['notes']):
        v = m['notes'][k]
        if 'signature' not in v:
            continue
        sig = tex(v['signature'], 'both')
        notes.append(prose(v['title']) + f' & $\\displaystyle {sig}$ \\\\')
    notes.append('\\end{longtable}')
    with open(os.path.join(a.out, 'notes.tex'), 'w', encoding='utf-8') as fh:
        fh.write('\n'.join(notes) + '\n')

    # examples
    missing = set()
    for e in m['examples']:
        code = e['code']
        # a combining macron is set as \bar by highlight_code
        for ch in code:
            if ord(ch) > 127 and ch not in UNICODE and ch != '\u0304':
                missing.add(ch)
        with open(os.path.join(a.out, 'examples', e['id'] + '.tex'), 'w', encoding='utf-8') as fh:
            fh.write(f"% Generated from map example {e['id']} ({e['title']}). Do not edit.\n")
            body = highlight_code(code.rstrip('\n'), m.get('syntax', {}).get('keywords', []) + HELPER_KEYWORDS)
            fh.write('\\leavevmode\\par\\nobreak\\noindent\n\\begin{minipage}{\\linewidth}\n\\begin{maplisting}\n' + body + '\n\\end{maplisting}\n\\end{minipage}\n')
    exapp = ['% Generated by .claude/notes/paper/tools/map2tex.py. Do not edit.']
    for e in m['examples']:
        exapp.append(f"\\mapexamplehead{{{prose(e['title'])}}}{{{e['id']}}}")
        exapp.append(f"\\input{{gen/examples/{e['id']}}}")
        exapp.append('')
    with open(os.path.join(a.out, 'examples.tex'), 'w', encoding='utf-8') as fh:
        fh.write('\n'.join(exapp) + '\n')
    if missing:
        sys.exit('no \\newunicodechar for: ' + ' '.join(f'{c} U+{ord(c):04X}' for c in sorted(missing)))
    with open(os.path.join(a.out, 'unicode.tex'), 'w', encoding='utf-8') as fh:
        fh.write('% Generated by .claude/notes/paper/tools/map2tex.py. Do not edit.\n')
        for ch in sorted(UNICODE):
            if ch == '\u0304':
                continue  # combining macron, set as \bar per base letter
            fh.write(f'\\newunicodechar{{{ch}}}{{{UNICODE[ch]}}}\n')
    print(f"wrote {a.out}: {sum(len(s['blocks']) for s in m['sections'])} blocks, "
          f"{len(rules_seen)} rules, {len(m['examples'])} examples", file=sys.stderr)


if __name__ == '__main__':
    main()
