import MMNGliderAll
namespace MMN.Glider
open KneserW
theorem root_bits (D : List Bool) (hD : IsDyck D) :
    (∀ p ∈ ups D, p < D.length ∧ D.getD p false = true) ∧
    (∀ p ∈ dns D, p < D.length ∧ D.getD p false = false) := by
  constructor <;> intro p hp
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hs := lastUp_spec D (by omega : 1 ≤ j+1) (by simp at hj; omega)
    grind
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hs := lastDown_spec D hD.1 (by omega : 1 ≤ j+1) (by simp at hj; omega)
    grind
end MMN.Glider
