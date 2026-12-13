import MMNFlip
import MMNFinalDefs

/-! The N8 result in the form used by the final assembly (`MMN.Final.FlipVertex`, OrderN12),
and the N8 interfaces used by O2/O3. The N8 chain is built on the finished N7 (`MMNGliderAll`),
not on the skeleton `OrderN7`, so the skeleton's duplicate `Gl` is never imported. -/

namespace MMN.Final

theorem flipVertex : FlipVertex := by
  intro n _ k hk hn x hx p h2
  exact MMN.Flip.flip_vertex hk hn x hx p h2

end MMN.Final

namespace MMN.N8Step

open KneserW KneserFactor Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- S4a + S4b in one statement (the `HStay` interface of O2/O3). -/
theorem minimum_stay (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st)
    (hm : ¬ (st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0)) :
    SlowBlock (fac x) (v1 x) st := by
  by_cases hb : st ∉ x ∧ hY (fac x) st = 0
  · exact minimum_stationary_base x hx hpos st hs hb.1 hb.2
  · exact minimum_stationary_copy x hx hpos st hs hm hb

/-- Codex's predecessor theorem in the `N8Step` vocabulary (the `HPred` interface of O2/O3). -/
theorem minimum_predecessor (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) (t : Fin n) (ht : SlowBlock (fac x) (v1 x) t) :
    ∃ s, SlowBlock x (v1 x) s ∧ (t = s ∨ t = s + (v1 x : Fin n)) :=
  MMN.Flip.minimumForward_predecessor x hx hpos (minimum_forward x hx hpos) t ht

end MMN.N8Step

#print axioms MMN.Flip.flip_vertex
#print axioms MMN.Final.flipVertex
#print axioms MMN.N8Step.baseMountain_slowBlock
#print axioms MMN.N8Step.minimum_moving
#print axioms MMN.N8Step.minimum_stay
#print axioms MMN.N8Step.minimum_predecessor
