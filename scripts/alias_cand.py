# Candidates for the alias stage: dotted names starting with a capital, frequent enough that a copy pays off,
# from the given (indented) files, merged with the current min/alias_cand.txt.
#   python3 scripts/alias_cand.py <file.lean> ...   then: min/withlock.sh bash <oma-tools>/leanrun.sh $PWD/min/t/AliasInfo.lean
import re, collections, sys, os
P = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'min', 'alias_cand.txt')
cnt = collections.Counter()
for f in sys.argv[1:]:
    for m in re.finditer(r"(?<![\w.'!?₀-₉@-])([A-Z][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_'!?₀-₉]*)+)", open(f).read()):
        cnt[m.group(1)] += 1
old = set(open(P).read().split()) if os.path.exists(P) else set()
new = {k for k, n in cnt.items() if len(k) > 6 and n * (len(k) - 3) - (2 * len(k) + 30) > 0}
open(P, 'w').write('\n'.join(sorted(old | new)) + '\n')
print(len(old | new), 'candidates,', len(new - old), 'new')
