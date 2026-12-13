import O23Main
import MMNFlipVertex
import N8Moving

/-! # The N8 input `N8In`, discharged by the proved N8 lemmas (minimum forward). -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step

theorem n8In : N8In :=
  ⟨fun _ _ y hy a ha t h0 h1 hz => baseMountain_slowBlock y hy a ha t h0 h1 hz,
   fun _ _ x hx hpos st hs hn h0 => minimum_moving' x hx hpos st hs hn h0,
   fun _ _ x hx hpos st hs hm => minimum_stay x hx hpos st hs hm,
   fun _ _ x hx hpos t ht => minimum_predecessor x hx hpos t ht⟩

theorem O23 : MMN.Final.O2 ∧ MMN.Final.O3 := O23_of n8In

end MMN.O23

#print axioms MMN.O23.O23
