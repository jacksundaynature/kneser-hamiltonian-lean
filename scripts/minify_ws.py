# Remove spaces inside lines where Lean does not need them.
#   python3 scripts/minify_ws.py <in.lean> <out.lean>
# A space is removed only between an identifier character and a symbol character (never between two
# identifier characters, never between two symbols, which could merge tokens such as `< -` or `/ -`),
# also between a bracket or comma and anything (`( `, ` )`, `, `, `) (`), never next to `.`, `'`, `!`, `?`, `@`, `%`, `#`, `$`, backquote, «, », and never before `[` (indexing).
# Leading indentation is kept, and so is every prefix of a line up to the column at which a later,
# deeper-indented line starts (a block opened mid-line, e.g. `· tac` with continuation lines, is
# aligned with that column). After the end of a term (identifier, closing bracket) a space is removed only
# before an infix or closing symbol: Lean needs whitespace before an application argument.
import sys, unicodedata

LETTERLIKE = ((0x3b1, 0x3c9), (0x391, 0x3a9), (0x3ca, 0x3fb), (0x1f00, 0x1ffe), (0x2100, 0x214f),
              (0x1d49c, 0x1d59f), (0xc0, 0xff), (0x100, 0x17f))
SUBSCRIPT = ((0x2080, 0x2089), (0x2090, 0x209c), (0x1d62, 0x1d6a), (0x2c7c, 0x2c7c))
OPEN, CLOSE = set("([{⟨,"), set(")]}⟩,")
AFTER_TERM = set(',)]}⟩:=+*/<>|&^;-→↔∧∨≤≥≠∈∉⊆⊂∣∘×•▸∩∪≃≫≪∑') - {'∑'}
NEVER = set(".'!?@%#$`«»\"\\|‖")
TOKENS = [t for t in open(__import__('os').path.join(__import__('os').path.dirname(__file__), '..', 'min', 'tokens.txt')).read().split('\n') if len(t) > 1]


def merges(ls, rs):
    # would some token of the table straddle the join of ls and rs?
    j = ls + rs
    for t in TOKENS:
        k = j.find(t, max(0, len(ls) - len(t) + 1))
        while k != -1 and k < len(ls):
            if k + len(t) > len(ls):
                return True
            k = j.find(t, k + 1)
    return False



def is_id(c):
    v = ord(c)
    if c.isascii():
        return c.isalnum() or c == '_'
    if v in (0x3bb, 0x3a0, 0x3a3, 0xd7, 0xf7):
        return False
    return any(a <= v <= b for a, b in LETTERLIKE) or any(a <= v <= b for a, b in SUBSCRIPT)


def indent(l):
    return len(l) - len(l.lstrip(' '))


def main(src, dst):
    lines = open(src).read().split('\n')
    prot = [indent(l) for l in lines]
    stack = []  # indices of previous lines with strictly increasing indentation
    for i, l in enumerate(lines):
        if not l.strip():
            continue
        c = indent(l)
        while stack and indent(lines[stack[-1]]) >= c:
            stack.pop()
        if stack:
            p = stack[-1]
            if c < len(lines[p]):
                prot[p] = max(prot[p], c + 1)
        stack.append(i)
    out, removed = [], 0
    for i, l in enumerate(lines):
        if l.startswith('import '):
            out.append(l); continue
        k = prot[i]
        head, tail = l[:k], l[k:]
        res = list(head)
        j = 0
        while j < len(tail):
            ch = tail[j]
            if ch == ' ':
                # collapse runs; decide on the characters around the run
                e = j
                while e < len(tail) and tail[e] == ' ':
                    e += 1
                left = res[-1] if res else ''
                right = tail[e] if e < len(tail) else ''
                keep = 1
                ls = ''.join(res[-8:]).split(' ')[-1]
                rs = tail[e:e + 8].split(' ')[0]
                if left and right and merges(ls, rs):
                    pass
                elif '·' in (left, right) and not (left == '·' and ''.join(res).strip() == '·'):
                    pass  # `(f · b)`: a term cdot keeps its spaces; only a bullet `· tac` at line start loses it
                elif left and right and (is_id(left) or left in ')]}⟩›⌋⌉') and right not in AFTER_TERM:
                    pass  # an application argument needs whitespace before it
                elif not right:
                    keep = 0
                elif left and left not in NEVER and right not in NEVER and right != '[' \
                        and is_id(left) != is_id(right) and not left.isspace():
                    keep = 0
                elif left and right != '[' and (left in OPEN or right in CLOSE or (left in CLOSE and right in OPEN)):
                    keep = 0
                res.append(' ' * keep)
                removed += (e - j) - keep
                j = e
                continue
            res.append(ch)
            j += 1
        out.append(''.join(res))
    s = '\n'.join(out)
    open(dst, 'w').write(s)
    print('removed', removed, 'bytes ->', len(s.encode()))


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
