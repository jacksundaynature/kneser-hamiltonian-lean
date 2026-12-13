# Further shrinking of the single file, after minify_names.py and minify_ws.py (and minify_indent.py).
#   python3 scripts/minify_extra.py <in.lean> <out.lean> [stage,...]     stages (default all; applied in the order merge, alias, ascii, lemma)
# merge: `end N` + `namespace N` + the same `open`/`variable` header (consecutive modules of one namespace)
#        are dropped, when the closed scope used no `local`/`scoped` and its opens are among the new ones and
#        its variable lines are exactly the new ones; only the newly opened names are kept in an `open`.
# ascii: → -> , ← <- , ≤ <= , ≥ >= , ∧ /\ , ∨ \/ (Lean's ASCII spellings of the same syntax), unless the result
#        would straddle a token of min/tokens.txt or start a comment.
# lambda: `fun x` -> `λx`.
# lemma: `theorem` -> `lemma` (Mathlib's synonym), except `theorem OMA.solution`.
# alias: long Mathlib theorem names (min/alias_info.txt: <name> <constant> <kind> <#universes>, from
#        min/t/AliasInfo.lean) used often enough get a short root-level copy
#        `theorem Z.{u..}:type_of% @C.{u..}:=@C.{u..}` placed after the imports; occurrences `C` and `C.x`
#        (not after `-`, i.e. not simp erasures) become `Z`, `Z.x`. Only theorems; only when it saves bytes.
import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from minify_ws import merges


def merge(lines):
    out = []
    depth = [0]
    scope = None  # (name, index in out of its namespace line, opens set, variable lines)
    i, n, dropped = 0, len(lines), 0
    while i < n:
        l = lines[i]
        m = re.match(r'^end (\S+)$', l)
        if m and scope and scope[0] == m.group(1) and i + 1 < n and lines[i + 1] == 'namespace ' + m.group(1):
            j = i + 2
            opens, vars_ = [], []
            while j < n and (lines[j].startswith('open ') and not re.search(r'\bin\b', lines[j])
                             or lines[j].startswith('variable ')):
                if lines[j].startswith('open '): opens += lines[j].split()[1:]
                else: vars_.append(lines[j])
                j += 1
            body = '\n'.join(out[scope[1]:])
            if (not re.search(r'\b(local|scoped)\b', body) and scope[2] <= set(opens)
                    and sorted(scope[3]) == sorted(vars_)):
                new = [o for o in opens if o not in scope[2]]
                k = len(l) + len(lines[i + 1]) + sum(len(x) + 1 for x in lines[i + 2:j]) + 2
                if new:
                    out.append('open ' + ' '.join(new)); k -= len(out[-1]) + 1
                    scope[2].update(new)
                dropped += k
                i = j
                continue
        if scope and depth[0]:
            # inside a section/namespace nested in the scope: its opens and variables end with it
            if re.match(r'^(noncomputable )?section\b|^namespace ', l): depth[0] += 1
            elif re.match(r'^end\b', l): depth[0] -= 1
        elif l.startswith('namespace ') and not scope:
            scope = [l.split()[1], len(out), set(), []]
        elif scope and re.match(r'^(noncomputable )?section\b|^namespace ', l):
            depth[0] += 1
        elif scope and l.startswith('open ') and not re.search(r'\bin\b', l):
            scope[2].update(l.split()[1:])
        elif scope and l.startswith('variable '):
            scope[3].append(l)
        elif re.match(r'^end\b', l):
            scope = None
        elif l.startswith('namespace ') or re.match(r'^(noncomputable )?section\b', l):
            scope = None
        out.append(l)
        i += 1
    return out, dropped


ASCII = [('→', '->'), ('←', '<-'), ('≤', '<='), ('≥', '>='), ('∧', '/\\'), ('∨', '\\/')]


def ascii_(s):
    out, i, saved = [], 0, 0
    table = dict(ASCII)
    for i, ch in enumerate(s):
        r = table.get(ch)
        if r:
            left = ''.join(out[-8:]).split(' ')[-1].split('\n')[-1]
            right = s[i + 1:i + 9].split(' ')[0].split('\n')[0]
            line = s[s.rfind('\n', 0, i) + 1:i]
            q = max(line.rfind('∀'), line.rfind('∃'))
            binder = ch in '≤≥' and q >= 0 and ',' not in line[q:]  # binder predicate ∀ x ≤ n, : no ASCII form
            bad = binder or (merges(left, r) or merges(r, right) or merges(left + r, right)
                   or (left[-1:] + r[:1]) in ('--', '/-', '-/') or (r[-1:] + right[:1]) in ('--', '/-', '-/'))
            if not bad:
                out.append(r); saved += len(ch.encode()) - len(r); continue
        out.append(ch)
    return ''.join(out), saved


def alias(s):
    from minify_names import tokens
    MIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'min')
    comps = set(open(os.path.join(MIN, 'components.txt')).read().split('\n'))
    toks = set(open(os.path.join(MIN, 'tokens.txt')).read().split('\n'))
    present = {s[a:b] for a, b in tokens(s)}
    info = {}
    for l in open(os.path.join(MIN, 'alias_info.txt')):
        f = l.split()
        if len(f) == 4 and f[2] == 'thm': info[f[1]] = int(f[3])
    def occ(c):
        return [m for m in re.finditer(r"(?<![\w.'!?₀-₉-])" + re.escape(c) + r"(?![\w'!?₀-₉])", s)]
    alpha = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    def fresh():
        import itertools
        for L in range(1, 5):
            for t in itertools.product(alpha, repeat=L):
                w = ''.join(t)
                if w not in comps and w not in toks and w not in present: yield w
    gen = fresh()
    plan = sorted(((len(occ(c)) * len(c), c) for c in info), reverse=True)
    decls, reps = [], []
    for _, c in plan:
        ms = occ(c)
        z = next(gen)
        u = info[c]
        us = ('.{' + ','.join('u%d' % i for i in range(u)) + '}') if u else ''
        d = f'theorem {z}{us}:type_of% @{c}{us}:=@{c}{us}'
        if len(ms) * (len(c) - len(z)) - len(d) - 1 <= 0:
            present.add(z)  # keep the name unused
            continue
        present.add(z)
        decls.append(d)
        reps += [(m.start(), m.end(), z) for m in ms]
    reps.sort()
    out, last = [], 0
    for a, b, z in reps:
        if a < last: continue
        out.append(s[last:a]); out.append(z); last = b
    out.append(s[last:])
    s2 = ''.join(out)
    k = 0
    while s2.startswith('import ', k): k = s2.index('\n', k) + 1
    return s2[:k] + ''.join(d + '\n' for d in decls) + s2[k:]


def lambda_(s):
    # `fun x` -> `λx` (Lean's other spelling of the same binder); the space after λ is not needed (λ is a symbol)
    from minify_ws import is_id
    out, i, n = [], 0, len(s)
    while i < n:
        if s.startswith('fun ', i) and (i == 0 or not (is_id(s[i - 1]) or s[i - 1] in ".'!?")):
            left = ''.join(out[-8:]).split(' ')[-1].split('\n')[-1]
            if not merges(left, 'λ'):
                out.append('λ'); i += 4; continue
        out.append(s[i]); i += 1
    return ''.join(out)


def main(src, dst, stages):
    s = open(src).read()
    b0 = len(s.encode())
    if 'merge' in stages:
        lines, d = merge(s.split('\n'))
        s = '\n'.join(lines)
        print('merge: saved', b0 - len(s.encode()))
    if 'alias' in stages:
        b = len(s.encode()); s = alias(s); print('alias: saved', b - len(s.encode()))
    if 'ascii' in stages:
        b = len(s.encode()); s, _ = ascii_(s); print('ascii: saved', b - len(s.encode()))
    if 'lambda' in stages:
        b = len(s.encode()); s = lambda_(s); print('lambda: saved', b - len(s.encode()))
    if 'lemma' in stages:
        b = len(s.encode())
        s = re.sub(r'(?m)^((?:@\[[^\]\n]*\] *)?(?:private |protected |noncomputable )*)theorem (?!OMA\.solution\b)', r'\1lemma ', s)
        print('lemma: saved', b - len(s.encode()))
    open(dst, 'w').write(s)
    print('total', b0, '->', len(s.encode()))


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], (sys.argv[3] if len(sys.argv) > 3 else 'merge,alias,ascii,lambda,lemma').split(','))
