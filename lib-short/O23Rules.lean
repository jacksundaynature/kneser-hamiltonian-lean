import O23Push
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem Vl_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    Vl (MMN.word (fac^[t] w)) = Vl (MMN.word w) := by
  have hg : ∀ s, gap (MMN.word (fac^[t] w)) s = gap (MMN.word w) s := fun s => by
    simp only [gap, Q_iter w hw]
  have hl : (MMN.word (fac^[t] w)).length = (MMN.word w).length := by simp [MMN.word]
  unfold Vl
  simp only [hg, hl]
theorem nuV_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    nuV (fac^[t] w) = nuV w := by
  simp only [nuV, gap, Q_iter w hw]
theorem inv_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    (fac^[t] w).card = w.card ∧ psiX (fac^[t] w) = psiX w ∧ cnt1 (fac^[t] w) = cnt1 w ∧
      v1 (fac^[t] w) = v1 w ∧ nuV (fac^[t] w) = nuV w ∧ (V23 (fac^[t] w) ↔ V23 w) ∧
      vv (fac^[t] w) 1 = vv w 1 := by
  have hvv : ∀ j, vv (fac^[t] w) j = vv w j := fun j => by
    simp only [vv, Vl_iter w hw t, nuV_iter w hw t]
  exact ⟨card_iter w hw t, by simp only [psiX, Vl_iter w hw t], cnt1_iter w hw t,
    v1_iter w hw t, nuV_iter w hw t, by simp only [V23, hvv, nuV_iter w hw t], hvv 1⟩
end MMN.O23
