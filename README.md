# Kneser graphs are Hamiltonian for n ≥ 2k + 3: a Lean 4 formalization

**Readable report, evidence ledger and citation information:** <https://jacksundaynature.github.io/kneser/>

A Lean 4 / Mathlib formalization of the main case of the theorem of Merino, Mütze and Namrata:

```lean
theorem MMN.Final.kneser_hamiltonian :
    ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian
```

Here `KneserFactor.kneser n k` is the Kneser graph on the `k`-subsets of `Fin n` (adjacent = disjoint), as a
Mathlib `SimpleGraph`.

**Source followed.** A. Merino, T. Mütze and Namrata, *Kneser graphs are Hamiltonian*, STOC 2023,
arXiv:2212.03918: the cycle factor from cyclic parenthesis matching, the glider analysis of its cycles, the
flip-vertex lemma, the nine connector rules, and the gluing along a spanning tree. The mathematics is theirs; this
repository only formalizes it.

## Status — read this first

- **Checked by the Lean kernel.** `single-file/H1_standalone.lean` (imports only Mathlib; 18,795 lines) compiles
  with Lean `v4.33.1` and a Mathlib built for it, and `#print axioms` shows `propext`, `Classical.choice`,
  `Quot.sound`. No `sorry`, no `native_decide`.
- **Written by AI systems.** The Lean text was produced by Claude (Anthropic) and OpenAI Codex sessions on
  2026-12-12 and 2026-12-13. **No human has read the proofs.** What is trusted is the kernel check of the final
  statement, and the reader's own reading of that statement and of the definition of `KneserFactor.kneser`
  (in `lib/KneserFactor.lean`).
- **No novelty is claimed.** The theorem is known. We have not surveyed whether other formalizations of it exist,
  so nothing here should be read as "the first".
- **Not merged anywhere.** The proof was written for hypothesis `H1` of the reduction `oeis-a354568.R2` in the
  *Left to Solve* repository (`lefttosolve2/open-math-agents`). That repository caps a proof file at 512 KiB and this
  proof is 902 KiB as one file (749 KiB minified), so it has not been submitted there at the time of writing.

## Contents

| Path | What |
|---|---|
| `lib/` | The development as 200 modules with comments (23,901 lines). Root: `lib/O23Final.lean`. |
| `single-file/H1_standalone.lean` | The same development as one file importing only Mathlib; unused declarations and comments removed. |
| `single-file/oeis-a354568.R2.lean` | The reduction: target = H1 (n ≥ 2k+3) + H2 (odd graphs, k ≥ 3) + H3 (n = 2k+2). |
| `single-file/oeis-a354568.R2.H1.lean`, `.H1.min.lean` | H1 as a step file for that reduction (readable and minified forms). |
| `single-file/oeis-a354568.R2.H2.lean`, `.H3.lean` | Proofs of H2 (after Mütze–Nummenpalo–Walczak, arXiv:1711.01636) and H3 (case s = 2 of Johnson, Electron. J. Combin. 18 (2011) P189, Thm 1). The step files import modules of the *Left to Solve* repository and do not compile on their own. |
| `lib-short/` | The same development after proof shortening: 122 modules, 671 KB as one file (statements of the main theorem unchanged; duplicated lemmas removed, modules merged). Root: `lib-short/O23Final.lean`. |
| `single-file/oeis-a354568.R2.H1.submitted.lean` | H1 as submitted to *Left to Solve* (pull request 278698, closed unmerged on 2026-12-18 after pull request 300665, a proof of the full statement by another participant, was merged): `lib-short/` concatenated and mechanically minimized to 513,897 bytes so that it fits the 512 KiB limit for step files. Not meant to be read. sha256 `2b0bf6a6dca9f25c9b347f932f205510a2a3d0b2bf47ffeafa622165e8ea5622`. |
| `scripts/` | Generation of the single files from `lib/`, the minifier (`shrink.sh` runs the stages `minify_names.py`, `minify_ws.py`, `minify_indent.py`, `minify_extra.py`; `revert_decls.py` puts back declarations that a stage broke; the alias stage needs a table of Mathlib names that is generated separately and is not included), and `mmn_model.py`, a Python model of the construction used to test statements for small `n` before proving them. |

Module families in `lib/`: `Kneser*` (graph, cycle factor, words), `MMNGlider*` (gliders), `MMNPart*` (partition
lemma), `N8*`, `MMNFlip*` (flip-vertex lemma), `MMNRules*` (rules α1–α9), `MMNDisj*` (disjointness and
exhaustiveness of the rules), `O23*` (two statements on the α2/α4 choice and on α9), `MMNGlue*`, `MMNFinal*`
(gluing and the final theorem).

## Where the formal proof deviates from the text of the paper

These are places where, as we read arXiv:2212.03918, the written argument did not go through literally and the
formalization does something slightly different. They were found by AI sessions while formalizing and have not been
checked by a human or communicated to the authors; they may be misreadings on our side.

1. **Rule α7.** The side condition `b ≥ 2` appeared too strong in our model (vertices with `b = 1` that have to be
   covered were excluded); the formalization uses `b = v2 < v3 ∧ (b ≥ 2 ∨ c ≥ 1)` and redoes the two affected cases.
2. **A side claim in the lemma on the pairs S.** The remark that the 1 of the pair is the A-part of a single glider
   fails in our model for `n = 2k + 3`; the formal proof does not use it.
3. **Case 3 against Y4 in the disjointness argument.** In the subcase `a = 2`, `t = -` we could not follow the
   written argument; the formal proof closes it by a different observation (the vertex has a single mountain).

## Reproducing

Use Lean `v4.33.1` with a Mathlib built for that toolchain (we used the Mathlib pinned by the *Left to Solve*
repository at the time), then compile `single-file/H1_standalone.lean`
(about two minutes and 8 GB of memory on our machine). The modules in `lib/` compile one by one in import order.

## Credits

Mathematics: A. Merino, T. Mütze, Namrata (H1); T. Mütze, J. Nummenpalo, B. Walczak (H2); J. R. Johnson (H3).
Formalization: Claude (Anthropic) and Codex (OpenAI) sessions, directed by the repository owner.
