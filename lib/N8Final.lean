import N8Moving
import N8Base

/-! N8 step assembly: `MinimumForward` from the proved cases S2–S4a, with the remaining
stationary case S4b (`minimum_stationary_copy` in `N8Step.lean`) as a hypothesis. -/

namespace MMN.N8Step

open KneserW KneserFactor MMN.Glider Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- The statement of S4b, exactly as in `N8Step.lean`. -/
def StationaryCopy (x : Finset (Fin n)) : Prop :=
  ∀ st : Fin n, SlowBlock x (v1 x) st →
    ¬ (st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0) →
    ¬ (st ∉ x ∧ hY (fac x) st = 0) → SlowBlock (fac x) (v1 x) st

theorem minimum_forward_of_copy (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) (hcopy : StationaryCopy x) : MinimumForward x := by
  intro st hs
  by_cases hm : st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0
  · exact Or.inr (minimum_moving' x hx hpos st hs hm.1 hm.2)
  · left
    by_cases hb : st ∉ x ∧ hY (fac x) st = 0
    · exact stationary_base x hx (v1 x) st hs hb.1 hb.2
    · exact hcopy st hs hm hb

/-- S2d with the exact skeleton statement. -/
theorem sibling_mountain' (x : Finset (Fin n)) (hx : 2 * x.card < n) (st : Fin n)
    (hs : SlowBlock x (v1 x) st) (hn : st ∈ x)
    (h1 : ∀ j < v1 x, st + ((2 * v1 x + j : ℕ) : Fin n) ∈ x)
    (hz : ∀ j < v1 x, st + ((3 * v1 x + j : ℕ) : Fin n) ∈ fac x) :
    SlowBlock x (v1 x) (st + ((2 * v1 x : ℕ) : Fin n)) :=
  sibling_slow hx hs hn h1 hz

end MMN.N8Step

#print axioms MMN.N8Step.minimum_forward_of_copy
#print axioms MMN.N8Step.sibling_mountain'
#print axioms MMN.N8Step.peak_run
#print axioms MMN.N8Step.valley_run
#print axioms MMN.N8Step.baseMountain_slowBlock
