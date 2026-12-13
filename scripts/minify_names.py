# Rename identifier components that occur nowhere in the environment of Mathlib + the reduction
# (min/components.txt, dumped by min/t/Comp.lean) to short fresh names, consistently in the whole file.
#   python3 scripts/minify_names.py <in.lean> <out.lean> [min_len]
# A renamed component is a name declared in this file (theorem, def, structure field, constructor) or a
# local name (hypothesis, bound variable); the renaming is a bijection onto fresh names, so the file is
# the same up to alpha-renaming. Kept as they are: Lean keywords and tokens (min/tokens.txt), option
# names after set_option, the words in min/keep_names.txt, and the import lines.
import sys, os, re, collections
HERE = os.path.dirname(os.path.abspath(__file__))
MIN = os.path.join(HERE, '..', 'min')
LETTERLIKE = ((0x3b1, 0x3c9), (0x391, 0x3a9), (0x3ca, 0x3fb), (0x1f00, 0x1ffe), (0x2100, 0x214f),
              (0x1d49c, 0x1d59f), (0xc0, 0xff), (0x100, 0x17f))
SUBSCRIPT = ((0x2080, 0x2089), (0x2090, 0x209c), (0x1d62, 0x1d6a), (0x2c7c, 0x2c7c))


def letterlike(c):
    v = ord(c)
    if v in (0x3bb, 0x3a0, 0x3a3, 0xd7, 0xf7): return False
    return any(a <= v <= b for a, b in LETTERLIKE)


def id_first(c):
    return ('a' <= c <= 'z') or ('A' <= c <= 'Z') or c == '_' or (ord(c) > 127 and letterlike(c))


def id_rest(c):
    return id_first(c) or ('0' <= c <= '9') or c in "'!?" or (ord(c) > 127 and any(a <= ord(c) <= b for a, b in SUBSCRIPT))


def tokens(s):
    # yields (start, end) of identifier components (a component starts with id_first)
    i, n = 0, len(s)
    while i < n:
        c = s[i]
        if id_first(c) and not (i > 0 and (id_rest(s[i - 1]) and s[i - 1] not in '.')):
            j = i + 1
            while j < n and id_rest(s[j]): j += 1
            yield i, j
            i = j
            continue
        if '0' <= c <= '9':  # a numeral, possibly with letters (0x1f): skip it whole
            j = i + 1
            while j < n and id_rest(s[j]): j += 1
            i = j
            continue
        i += 1


def main(src, dst, min_len):
    s = open(src).read()
    # import lines are not renamed; everything else is (OMA, R_..., H1 are constants of the reduction and
    # stay, `solution` is in the keep list)
    k = 0
    while s.startswith('import ', k):
        k = s.index('\n', k) + 1
    tail, body = s[:k], s[k:]
    comps = set(open(os.path.join(MIN, 'components.txt')).read().split('\n'))
    toks = set(open(os.path.join(MIN, 'tokens.txt')).read().split('\n'))
    keep = set()
    kp = os.path.join(MIN, 'keep_names.txt')
    if os.path.exists(kp):
        keep = {l.strip() for l in open(kp) if l.strip() and not l.startswith('#')}
    keep |= set(re.findall(r'set_option\s+([\w.]+)', body))
    keep |= {'this', 'OMA', 'solution', 'type_of', 'sorry'}
    # words in tactic position (line start, after ; <;> · by =>) that are not declared in the file: tactic
    # names that are neither tokens nor constants (casesm, ...); hypotheses kept by this only cost bytes
    declared = set(n.split('.')[-1] for n in re.findall(
        r'^(?:@\[[^\]\n]*\] *)?(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev|structure|inductive|instance|class) +([^\s(:{\[]+)',
        body, re.M))
    declared |= set(re.findall(r'^\s*\| *([A-Za-z_][\w\']*)', body, re.M)) - set()  # constructors/fields after |
    tacpos = set(re.findall(r"(?:^[ \t]*|;[ \t]*|<;>[ \t]*|·[ \t]*|\bby[ \t]+|=>[ \t]*)([a-z_][\w'!?]*)", body, re.M))
    keep |= tacpos - declared
    cnt = collections.Counter()
    spans = list(tokens(body))
    for a, b in spans: cnt[body[a:b]] += 1
    present = set(cnt)
    cand = [w for w in cnt if w not in comps and w not in toks and w not in keep and len(w) >= min_len
            and not w.startswith('_')]
    # fresh names: letters then base-62 digits, not a component/token/word of the file
    alpha = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    alnum = alpha + '0123456789'
    def gen():
        L = 1
        while True:
            def rec(prefix, k):
                if k == 0:
                    yield prefix; return
                for c in alnum: yield from rec(prefix + c, k - 1)
            for f in alpha:
                yield from rec(f, L - 1)
            L += 1
    # never produce a word that tools/lint.py refuses (IO, dbg..., meta, elab..., ...)
    banned = re.compile(r'^(IO|EIO|BaseIO|dbg.*|meta|elab.*|macro.*|syntax.*|notation.*|infix[lr]?|prefix|postfix|export|'
                        r'extern|partial|unsafe.*|opaque|sorry|admit|axioms?|initialize|attribute|run_.*|declare_.*|'
                        r'simproc.*|dsimproc.*|register_.*|addDecl.*|withOptions|skipKernel.*|debug|sorryAx|Elab|'
                        r'reduceBool|reduceNat|ofReduceBool|ofReduceNat|trustCompiler|by_elab|MetaM|CoreM|TacticM|'
                        r'TermElabM|CommandElabM|MessageData|MonadLog|logMessage|implemented_by|native_decide)$')
    fresh = (w for w in gen() if w not in comps and w not in toks and w not in present and w not in keep
             and not banned.match(w))
    cand.sort(key=lambda w: -cnt[w] * len(w))
    mp = {}
    for w in cand:
        f = next(fresh)
        if len(f) < len(w): mp[w] = f
    out, last = [], 0
    for a, b in spans:
        w = body[a:b]
        if w in mp:
            out.append(body[last:a]); out.append(mp[w]); last = b
    out.append(body[last:])
    res = tail + ''.join(out)
    open(dst, 'w').write(res)
    open(dst + '.map', 'w').write('\n'.join(f'{v} {k}' for k, v in mp.items()) + '\n')
    print('renamed', len(mp), 'names; bytes', len(s.encode()), '->', len(res.encode()))


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 2)
