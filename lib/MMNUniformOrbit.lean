import MMNUniformRuns

/-! The uniform-run sector is a union of whole factor cycles. This prevents the
remaining obligation from silently reintroducing the already proved sector. -/
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem card_translate (x : Finset (Fin n)) (q : Fin n) :
    (translate x q).card = x.card := by
  classical
  exact Finset.card_image_of_injective x (fun _ _ h => add_right_cancel h)

theorem uniformRuns_of_fac {x : Finset (Fin n)} {a : ℕ}
    (hx : 2*x.card < n) (h : UniformRuns a (fac x)) : UniformRuns a x := by
  have hcard : 2*(translate (fac x) (-(a : Fin n))).card < n := by
    rw [card_translate, card_fac x hx]
    exact hx
  have he : x = translate (fac x) (-(a : Fin n)) := by
    apply fac_inj hx hcard
    rw [fac_translate, h.fac, translate_add]
    simp
  rw [he]
  exact h.translate _

theorem uniformRuns_iterate_iff (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a t : ℕ) : UniformRuns a (fac^[t] x) ↔ UniformRuns a x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    constructor
    · intro h
      apply ih.mp
      apply uniformRuns_of_fac (by rw [card_iterate_fac x hx]; exact hx)
      simpa only [Function.iterate_succ_apply'] using h
    · intro h
      exact h.iterate _

#print axioms card_translate
#print axioms uniformRuns_of_fac
#print axioms uniformRuns_iterate_iff
end MMN.Flip
