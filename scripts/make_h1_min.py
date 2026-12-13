# Minimal single-file form of the H1 development.
#   python3 scripts/make_h1_min.py lib  <reach.json>  -> lib_min/<M>.lean for every module of the import
#                                                       closure of lib/O23Final.lean: declarations not used by
#                                                       MMN.Final.kneser_hamiltonian removed (reach.json from
#                                                       min/Reach.lean + min/closure.py), comments, blank lines,
#                                                       #print lines and `example`s removed, `attribute [local simp]`
#                                                       replaced by local copies `@[local simp] theorem ... :
#                                                       type_of% @lemma := @lemma`.
#   python3 scripts/make_h1_min.py dev                -> lib_min/H1_min_dev.lean (import Mathlib, ends with
#                                                       theorem H1_dev)
#   python3 scripts/make_h1_min.py step               -> oeis-a354568.R2.H1.lean (the step file)
#   python3 scripts/make_h1_min.py step|dev <dir> <out> -> the same from another module directory (e.g. min/snap/<t>)
# Full pipeline (each Lean step through ./lko.sh; ~1-2 min each):
#   ./lko.sh min/Reach.lean   (SHOWALL=1; writes consts.tsv to the scratch path in the file; copy to min/)
#   python3 min/closure.py min/ lib      -> min/reach.json (roots: kneser_hamiltonian, all @[simp] decls,
#                                           min/extra_roots.txt); python3 min/textcheck.py adds removed names
#                                           still mentioned in the text (rerun closure.py if it adds any)
#   python3 scripts/make_h1_min.py lib min/reach.json && python3 scripts/make_h1_min.py step
#   Minified variant (alpha-renaming + whitespace; needs min/components.txt, min/tokens.txt, min/keep_names.txt):
#   python3 scripts/minify_names.py oeis-a354568.R2.H1.lean min/H1_nm0.lean
#   python3 scripts/minify_ws.py min/H1_nm0.lean oeis-a354568.R2.H1.min.lean   (names BEFORE whitespace)
# Declarations to keep in spite of the reachability are listed in min/extra_keep.txt (<module> <start line>).
import sys, os, re, json
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..')
LIB = os.path.join(ROOT, 'lib')
MIN = os.path.join(ROOT, 'lib_min')


def module_order(d):
    order, seen = [], set()
    def visit(m):
        if m in seen: return
        seen.add(m)
        p = os.path.join(d, m + '.lean')
        if not os.path.exists(p): return
        for x in re.findall(r'^import (\S+)', open(p).read(), re.M): visit(x)
        order.append(m)
    visit('O23Final')
    return order


def strip_comments(s):
    out, i, n = [], 0, len(s)
    while i < n:
        if s.startswith('/-', i):
            d, i = 1, i + 2
            while i < n and d:
                if s.startswith('/-', i): d, i = d + 1, i + 2
                elif s.startswith('-/', i): d, i = d - 1, i + 2
                else: i += 1
            continue
        if s.startswith('--', i):
            j = s.find('\n', i); i = j if j >= 0 else n; continue
        out.append(s[i]); i += 1
    return ''.join(out)


def drop_commands(lines, pred):
    # Drop top-level commands (first line at column 0) whose first line satisfies pred, up to the next
    # line at column 0.
    out, skip = [], False
    for l in lines:
        if l and not l[0].isspace():
            skip = pred(l)
        if not skip: out.append(l)
    return out


# Source patches (module, old, new), needed because all modules share one file: names that were
# unambiguous in a module's own import closure.
PATCHES = [
    ('N8Copy1', 'have hadj := adjacent_of_no_between zs', 'have hadj := MMN.N8Step.adjacent_of_no_between zs'),
]
ATTR = re.compile(r'^attribute \[local simp\] (.*)$')


def make_lib(reach_path):
    R = json.load(open(reach_path))
    extra = set()
    ek = os.path.join(ROOT, 'min', 'extra_keep.txt')
    if os.path.exists(ek):
        extra = {tuple(l.split()) for l in open(ek) if l.strip() and not l.startswith('#')}
    os.makedirs(MIN, exist_ok=True)
    nk = nd = 0
    for m in module_order(LIB):
        src = open(os.path.join(LIB, m + '.lean')).read().split('\n')
        r = R.get(m, {'keep': [], 'all': []})
        keep = {tuple(x) for x in r['keep']}
        dead = set()
        for a, b in r['all']:
            if (a, b) in keep or (m, str(a)) in extra:
                nk += 1; continue
            nd += 1
            for i in range(a - 1, b): dead.add(i)
        lines = [l for i, l in enumerate(src) if i not in dead]
        text = strip_comments('\n'.join(lines))
        for pm, old, new in PATCHES:
            if pm == m:
                assert text.count(old) == 1, (m, old)
                text = text.replace(old, new)
        lines = [l.rstrip() for l in text.split('\n') if l.strip()]
        lines = drop_commands(lines, lambda l: l.startswith('#') or l.startswith('example'))
        out, k = [], 0
        for l in lines:
            mm = ATTR.match(l)
            if mm:
                for nm in mm.group(1).split():
                    k += 1
                    out.append(f'@[local simp] private theorem {m}_ls{k} : type_of% @{nm} := @{nm}')
                continue
            out.append(l)
        open(os.path.join(MIN, m + '.lean'), 'w').write('\n'.join(out) + '\n')
    print('declarations kept', nk, 'removed', nd)


def clean(m, text):
    # comments, blank lines, trailing spaces, #print and example commands; attribute [local simp] -> copies
    text = strip_comments(text)
    lines = [l.rstrip() for l in text.split('\n') if l.strip()]
    lines = drop_commands(lines, lambda l: l.startswith('#') or l.startswith('example'))
    out, k = [], 0
    for l in lines:
        mm = ATTR.match(l)
        if mm:
            for nm in mm.group(1).split():
                k += 1
                out.append(f'@[local simp] private theorem {m}_ls{k} : type_of% @{nm} := @{nm}')
            continue
        out.append(l)
    return out


def concat(step, src=MIN, dst=None):
    order = module_order(src)
    out = ['import OMAReductions.R_oeis_a354568_R2\n' if step else 'import Mathlib\n']
    for m in order:
        for l in clean(m, open(os.path.join(src, m + '.lean')).read()):
            if l.startswith('import '): continue
            out.append(l.replace('"', "'") + '\n')
    if step:
        out.append('theorem OMA.solution : OMA.R_oeis_a354568_R2.H1 :=\n  MMN.Final.kneser_hamiltonian\n')
        dst = dst or os.path.join(ROOT, 'oeis-a354568.R2.H1.lean')
    else:
        out.append('theorem H1_dev : ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian :=\n'
                   '  MMN.Final.kneser_hamiltonian\n#print axioms H1_dev\n')
        dst = dst or os.path.join(src, 'H1_min_dev.lean')
    s = ''.join(out)
    open(dst, 'w').write(s)
    print(dst, s.count('\n'), 'lines,', len(s.encode()), 'bytes,', len(order), 'modules')


mode = sys.argv[1]
if mode == 'lib': make_lib(sys.argv[2])
elif mode in ('dev', 'step'):
    # optional: <source dir> <output file>
    concat(mode == 'step', os.path.abspath(sys.argv[2]) if len(sys.argv) > 2 else MIN,
           os.path.abspath(sys.argv[3]) if len(sys.argv) > 3 else None)
