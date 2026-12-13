# Re-indent: every line keeps its order relations (<, =, >) with the token starts of all lines that enclose it
# (the lines on its indentation stack), which is all that Lean's column checks (checkColGe / checkColGt /
# block alignment) can compare; but a deeper line is put only one column past the last token start of
# its parent that it was past before, so indentation steps of 2 or more become 1.
#   python3 scripts/minify_indent.py <in.lean> <out.lean>
# Per top-level command: if the new layout breaks a relation with a token start of the parent line or with
# the first token of a farther enclosing line (all of their token starts with INDENT_STRICT=1), the
# command keeps its old layout (counted as "fallback"). The compiler is the final check.
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from minify_ws import is_id

BR = set('()[]{}⟨⟩,·')
STRICT = os.environ.get('INDENT_STRICT') == '1'
ALL = os.environ.get('INDENT_ALL') == '1'


def starts(l, c):
    # token starts of line l at or after its indentation c (over-approximated at class changes and brackets)
    r = []
    for p in range(c, len(l)):
        ch = l[p]
        if ch == ' ': continue
        if p == c or l[p - 1] == ' ' or ch in BR or l[p - 1] in BR or is_id(ch) != is_id(l[p - 1]):
            r.append(p)
    return r


def ind(l):
    return len(l) - len(l.lstrip(' '))


def layout(block):
    # block: lines of one top-level command (first at column 0). Returns new indents or None.
    n = len(block)
    c = [ind(l) for l in block]
    parent = [-1] * n
    stack = []
    for i in range(n):
        while stack and c[stack[-1]] >= c[i]: stack.pop()
        parent[i] = stack[-1] if stack else -1
        stack.append(i)
    st = [starts(block[i], c[i]) for i in range(n)]
    kids = {}
    for i in range(n):
        if parent[i] >= 0: kids.setdefault(parent[i], set()).add(c[i])
    new = [0] * n
    cmap = {}  # parent -> {orig child indent: new indent}
    for i in range(n):
        p = parent[i]
        if p < 0:
            new[i] = c[i]; continue
        if p not in cmap:
            sh = new[p] - c[p]
            m, prev = {}, None
            for ci in sorted(kids[p]):
                if ci in st[p]:
                    v = ci + sh
                else:
                    below = [t for t in st[p] if t < ci]
                    v = (max(below) + sh + 1) if below else new[p] + 1
                if prev is not None and v <= prev: v = prev + 1
                m[ci] = v; prev = v
            cmap[p] = m
        new[i] = cmap[p][c[i]]
    # verify against all enclosing lines
    for i in range(n):
        a = parent[i]
        while a >= 0:
            sh = new[a] - c[a]
            # all token starts of the parent; of farther ancestors only the first token (their indentation)
            shi = new[i] - c[i]
            for t in (st[a] if a == parent[i] or STRICT else st[a][:1]):
                # the first token of this line (INDENT_ALL=1: every token start of it; far too strict in
                # practice: almost every command falls back; scripts/revert_decls.py repairs from the log)
                for u in (st[i] if a == parent[i] and ALL else st[i][:1]):
                    o = (u > t) - (u < t)
                    w = (u + shi > t + sh) - (u + shi < t + sh)
                    if o != w: return None
            a = parent[a]
    return new


def main(src, dst):
    lines = open(src).read().split('\n')
    out, blk, fb, saved = [], [], 0, 0
    def flush():
        nonlocal fb, saved
        if not blk: return
        nw = layout(blk)
        if nw is None:
            fb += 1; out.extend(blk)
        else:
            for l, k in zip(blk, nw):
                saved += ind(l) - k
                out.append(' ' * k + l.lstrip(' '))
        blk.clear()
    for l in lines:
        if l and not l[0].isspace(): flush()
        blk.append(l)
    flush()
    s = '\n'.join(out)
    open(dst, 'w').write(s)
    print('saved', saved, 'bytes; fallbacks', fb, '->', len(s.encode()))


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
