import O23Push

/-! # O2/O3, part R: what the rules α₂, α₄, α₉ produce (symbol strings and soliton counts)

For `x ∈ X₂ ∪ X₄` (resp. `X₉`) the image `y` carries a new open speed-1 block `1 0 -` at some `q`
(the paper's γ), and the second variant is `y' = sw q y` (resp. `sw q y` is the paper's
`h_γ(y)`, which has a train of two speed-1 blocks). `cnt1` is the number of speed-1 gliders,
read from the soliton counts. Model: `o23_check.py` (part Q). -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

/-! ## Invariance along the factor cycle -/

theorem Vl_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    Vl (MMN.word (fac x)) = Vl (MMN.word x) := by
  have hg : ∀ s, gap (MMN.word (fac x)) s = gap (MMN.word x) s := fun s => by
    simp only [gap, MMN.Q_word_fac x hx]
  have hl : (MMN.word (fac x)).length = (MMN.word x).length := by simp [MMN.word]
  unfold Vl
  simp only [hg, hl]

theorem Vl_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    Vl (MMN.word (fac^[t] w)) = Vl (MMN.word w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Vl_fac _ (by rw [card_iter w hw]; exact hw), ih]

theorem nuV_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    nuV (fac^[t] w) = nuV w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [nuV, gap, MMN.Q_word_fac (fac^[t] w) (by rw [card_iter w hw]; exact hw)]

theorem inv_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    (fac^[t] w).card = w.card ∧ psiX (fac^[t] w) = psiX w ∧ cnt1 (fac^[t] w) = cnt1 w ∧
      v1 (fac^[t] w) = v1 w ∧ nuV (fac^[t] w) = nuV w ∧ (V23 (fac^[t] w) ↔ V23 w) ∧
      vv (fac^[t] w) 1 = vv w 1 := by
  have hvv : ∀ j, vv (fac^[t] w) j = vv w j := fun j => by
    simp only [vv, Vl_iter w hw t, nuV_iter w hw t]
  refine ⟨card_iter w hw t, by simp only [psiX, Vl_iter w hw t], cnt1_iter w hw t,
    v1_iter w hw t, nuV_iter w hw t, ?_, hvv 1⟩
  simp only [V23, hvv, nuV_iter w hw t]

end MMN.O23
