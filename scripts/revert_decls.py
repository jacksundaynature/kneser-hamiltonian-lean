# Repair a shrinking stage from the compiler's log: every top-level command (a block starting at column 0)
# of <out> that has an error in <log> is replaced by the same command of <in> (the stage's input).
#   python3 scripts/revert_decls.py <in.lean> <out.lean> <log> <result.lean>
# Stages must keep the top-level commands in the same order; extra leading commands of <out> that are not
# in <in> (the alias declarations after the imports) are matched by skipping them.
import sys, re


def blocks(text):
    bs, cur = [], []
    for l in text.split('\n'):
        if l and not l[0].isspace() and cur:
            bs.append(cur); cur = []
        cur.append(l)
    if cur: bs.append(cur)
    return bs


def main(fin, fout, log, res):
    bi, bo = blocks(open(fin).read()), blocks(open(fout).read())
    extra = len(bo) - len(bi)
    assert extra >= 0, (len(bi), len(bo))
    # the import block is first in both; the extra blocks follow it in <out>
    start, line = [], 1
    for b in bo:
        start.append(line); line += len(b)
    bad = set()
    for m in re.finditer(r'^[^\n]*?:(\d+):\d+: error', open(log).read(), re.M):
        L = int(m.group(1))
        k = max(j for j in range(len(bo)) if start[j] <= L)
        bad.add(k)
    out = []
    for j, b in enumerate(bo):
        if j in bad and j > extra:
            out.extend(bi[j - extra])
        else:
            if j in bad: print('error in an added block', j, b[0][:80])
            out.extend(b)
    open(res, 'w').write('\n'.join(out))
    print('reverted', len([j for j in bad if j > extra]), 'commands')


main(*sys.argv[1:5])
