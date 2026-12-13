import N8Moving
import N8Base
import N8Copy13
namespace MMN.N8Step
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem minimum_stationary_base (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st) (hi : st ∉ x)
    (h0 : hY (fac x) st = 0) : SlowBlock (fac x) (v1 x) st :=
  stationary_base x hx (v1 x) st hs hi h0
theorem minimum_forward (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card) :
    MinimumForward x := by
  intro st hs
  by_cases hm : st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0
  · exact .inr (minimum_moving' x hx hpos st hs hm.1 hm.2)
  by_cases hb : st ∉ x ∧ hY (fac x) st = 0
  · exact .inl (stationary_base x hx _ st hs hb.1 hb.2)
  · exact .inl (minimum_stationary_copy x hx hpos st hs hm hb)
end MMN.N8Step
