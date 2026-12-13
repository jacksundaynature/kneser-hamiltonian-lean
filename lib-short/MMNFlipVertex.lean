import MMNFlip
import MMNFinalDefs
namespace MMN.Final
theorem flipVertex : FlipVertex := by
  intro n _ k hk hn x hx p h2
  exact MMN.Flip.flip_vertex hk hn x hx p h2
end MMN.Final
namespace MMN.N8Step
open KneserW KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem minimum_stay (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st)
    (hm : ¬ (st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0)) :
    SlowBlock (fac x) (v1 x) st := by
  by_cases hb : st ∉ x ∧ hY (fac x) st = 0
  · exact minimum_stationary_base x hx hpos st hs hb.1 hb.2
  · exact minimum_stationary_copy x hx hpos st hs hm hb
theorem minimum_predecessor (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) (t : Fin n) (ht : SlowBlock (fac x) (v1 x) t) :
    ∃ s, SlowBlock x (v1 x) s ∧ (t = s ∨ t = s + (v1 x : Fin n)) :=
  MMN.Flip.minimumForward_predecessor x hx hpos (minimum_forward x hx hpos) t ht
end MMN.N8Step
