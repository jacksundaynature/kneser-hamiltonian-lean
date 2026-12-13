# Concatenate the H1 development (import closure of lib/MMNFinal.lean, topological order) into one file.
#   python3 scripts/make_h1.py dev   -> lib/H1_all.lean          (import Mathlib; for lko.sh)
#   python3 scripts/make_h1.py step  -> oeis-a354568.R2.H1.lean  (draft step file; O2, O3 remain
#                                       hypotheses of H1_of, so it is NOT yet a solution)
#   python3 scripts/make_h1.py solution O23Final   (O2/O3 done: `OMA.solution := MMN.Final.kneser_hamiltonian`)
#   python3 scripts/make_h1.py solution <Module> <O2thm> <O3thm>
#                                    -> oeis-a354568.R2.H1.lean with `theorem OMA.solution`, where
#                                       <Module> (in lib/ or h1/o23/) proves `<O2thm> : MMN.Final.O2` and
#                                       `<O3thm> : MMN.Final.O3`
# FlipVertex (order N8) is proved: root module lib/MMNFinalN8.lean (`MMN.Final.kneser_ham_of_O23`).
# Transformations as in make_step.py: drop imports and #print lines, drop leading '#' of markdown
# headers inside doc comments, replace double quotes.
import sys, os, re
HERE = os.path.dirname(os.path.abspath(__file__))
LIB = os.path.join(HERE, '..', 'lib')
DIRS = [LIB, os.path.join(HERE, '..', 'h1', 'o23')]
order, seen = [], set()
def path_of(m):
    for d in DIRS:
        p = os.path.join(d, m + '.lean')
        if os.path.exists(p): return p
    return None
def visit(m):
    if m in seen: return
    seen.add(m)
    p = path_of(m)
    if p is None: return
    for d in re.findall(r'^import (\S+)', open(p).read(), re.M): visit(d)
    order.append(m)
mode = sys.argv[1] if len(sys.argv) > 1 else 'dev'
# Complete development: lib/O23Final.lean (`MMN.Final.kneser_hamiltonian`, no hypotheses).
COMPLETE = path_of('O23Final') is not None
if mode == 'step' and COMPLETE:
    mode = 'solution'
visit('O23Final' if COMPLETE else 'MMNFinalN8')
if mode == 'solution' and len(sys.argv) > 2:
    visit(sys.argv[2])
step = mode in ('step', 'solution')
out = ['import OMAReductions.R_oeis_a354568_R2\n' if step else 'import Mathlib\n']
if step:
    tail = ('Two statements about the glider dynamics (`MMN.Final.O2`, `MMN.Final.O3`) are still hypotheses\nof `H1_of`; flip-vertex (`MMN.Final.flipVertex`) is proved.'
            if mode == 'step' else 'All statements are proved; the final theorem is `OMA.solution`.')
    out.append(f'''
/-!
Proof of the hypothesis `H1` of the reduction `oeis-a354568.R2` (n >= 2k + 3), following
A. Merino, T. Mütze and Namrata, Kneser graphs are Hamiltonian, arXiv:2212.03918.
{tail}
-/
''')
for f in order:
    src = open(path_of(f)).read().split('\n')
    out.append(f'\n-- ===== {f}.lean =====\n')
    for line in src:
        if line.startswith('import ') or line.startswith('#print'):
            continue
        if line.startswith('#'):
            line = line.lstrip('#').lstrip()
        out.append(line.replace('"', "'") + '\n')
if mode == 'step':
    out.append('''
theorem H1_of (hO2 : MMN.Final.O2) (hO3 : MMN.Final.O3) : OMA.R_oeis_a354568_R2.H1 :=
  MMN.Final.kneser_ham_of_O23 hO2 hO3
''')
elif mode == 'solution':
    body = ('MMN.Final.kneser_hamiltonian' if len(sys.argv) < 5
            else f'MMN.Final.kneser_ham_of_O23 {sys.argv[3]} {sys.argv[4]}')
    out.append(f'''
theorem OMA.solution : OMA.R_oeis_a354568_R2.H1 :=
  {body}
''')
elif COMPLETE:
    out.append('''
theorem H1_dev : ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian :=
  MMN.Final.kneser_hamiltonian

#print axioms H1_dev
''')
else:
    out.append('''
theorem H1_dev_of (hO2 : MMN.Final.O2) (hO3 : MMN.Final.O3) :
    ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian :=
  MMN.Final.kneser_ham_of_O23 hO2 hO3

#print axioms H1_dev_of
''')
dst = 'oeis-a354568.R2.H1.lean' if step else 'lib/H1_all.lean'
open(os.path.join(HERE, '..', dst), 'w').write(''.join(out))
print(dst, sum(s.count('\n') for s in out), 'lines,', len(order), 'modules')
