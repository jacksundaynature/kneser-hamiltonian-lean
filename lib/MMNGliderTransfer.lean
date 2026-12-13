import MMNGliderCounts
import MMNGliderBlocks

namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing

/-- All positions inside the blocks at the chosen cut, expressed cyclically. -/
noncomputable def blockPositions {n : ℕ} [NeZero n] (x : Finset (Fin n)) : List (Fin n) :=
  (blocks ((word x).rotate (cut0 x).val)).flatMap fun oD =>
    (List.range oD.2.length).map fun j => cut0 x + ((oD.1+j : ℕ) : Fin n)

/-- T7.2 transfers to the block positions without any additional glider assumptions. -/
theorem glider_positions_perm_blocks {n : ℕ} [NeZero n]
    (x : Finset (Fin n)) (hx : 2*x.card < n) :
    ((gliders x).flatMap fun g => g.A ++ g.B).Perm (blockPositions x) := by
  classical
  rw [gliders, List.flatMap_assoc]
  unfold blockPositions
  apply List.Perm.flatMap_left
  intro oD hoD
  have hp := (gamma_partition oD.2 (cut_blocks_dyck x hx oD hoD)).map
    (fun j => cut0 x + ((oD.1+j : ℕ) : Fin n))
  simpa only [List.flatMap_map, List.map_flatMap, List.map_append, Function.comp_apply] using hp

/-- Exact remaining interface for T7.4. -/
theorem gliders_partition_of_blocks {n : ℕ} [NeZero n]
    (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hblocks : (blockPositions x).Nodup ∧
      ∀ j, j ∈ blockPositions x ↔ (j ∈ x ∨ j ∈ fac x)) :
    ((gliders x).flatMap fun g => g.A ++ g.B).Nodup ∧
      ∀ j, j ∈ (gliders x).flatMap (fun g => g.A ++ g.B) ↔ (j ∈ x ∨ j ∈ fac x) := by
  have hp := glider_positions_perm_blocks x hx
  exact ⟨hp.nodup_iff.mpr hblocks.1, fun j => hp.mem_iff.trans (hblocks.2 j)⟩

#print axioms glider_positions_perm_blocks
#print axioms gliders_partition_of_blocks

end MMN.Glider
