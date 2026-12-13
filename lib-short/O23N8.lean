import O23Main
import MMNFlipVertex
import N8Moving
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step
theorem n8In : N8In :=
  ⟨fun _ _ => baseMountain_slowBlock, fun _ _ => minimum_moving', fun _ _ => minimum_stay,
    fun _ _ => minimum_predecessor⟩
end MMN.O23
