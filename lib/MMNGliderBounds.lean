import MMNGliderPartition

namespace MMN.Glider
open KneserW

/-- No position is repeated anywhere in the glider list. -/
theorem gamma_positions_nodup (D : List Bool) (hD : IsDyck D) :
    ((gamma D).flatMap fun g => g.A ++ g.B).Nodup :=
  (gamma_partition D hD).nodup_iff.mpr List.nodup_range

/-- All glider indices lie in the input word. -/
theorem gamma_positions_lt (D : List Bool) (hD : IsDyck D) :
    ∀ g ∈ gamma D, ∀ p ∈ g.A ++ g.B, p < D.length := by
  intro g hg p hp
  exact List.mem_range.mp ((gamma_partition D hD).mem_iff.mp
    (List.mem_flatMap.mpr ⟨g,hg,hp⟩))

#print axioms gamma_positions_nodup
#print axioms gamma_positions_lt

end MMN.Glider
