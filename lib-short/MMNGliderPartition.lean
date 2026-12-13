import MMNGliderFrame
namespace MMN.Glider
open KneserW
theorem positions_shift (gs : List Gl) (o : ℕ) :
    positions (gs.map (Gl.shift o)) = (positions gs).map (o+·) := by
  simp [positions, Gl.shift, List.flatMap_map, List.map_flatMap, List.map_append]
theorem positions_flatMap {α : Type*} (xs : List α) (f : α → List Gl) :
    positions (xs.flatMap f) = xs.flatMap fun x => positions (f x) := by
  simp only [positions, List.flatMap_assoc]
theorem hills_length_le {D : List Bool} {o : ℕ} {h : List Bool}
    (hh : (o,h) ∈ hills D) : h.length ≤ D.length := by
  obtain ⟨b, rfl, -⟩ := mem_hills hh
  simp [seg] <;> omega
theorem gammaF_partition (fuel : ℕ) (D : List Bool) (hD : IsDyck D) (hf : D.length < fuel) :
    (positions (gammaF fuel D)).Perm (List.range D.length) := by
  induction fuel generalizing D with
  | zero => omega
  | succ fuel ih =>
    rw [gammaF_succ, positions_flatMap]
    apply List.Perm.trans (l₂ := (hills D).flatMap fun oh => List.range' oh.1 oh.2.length)
    · refine List.Perm.flatMap_left _ fun oh ho => ?_
      have hh := hills_spec hD ho
      have hlen := hills_length_le ho
      rw [positions_shift, List.range'_eq_map_range]
      refine List.Perm.map _ (List.Perm.trans (List.Perm.append_left (ups oh.2 ++ dns oh.2) ?_)
        (hill_frame_partition oh.2 hh.1 hh.2 (hills_primitive hD ho)))
      change (positions _).Perm _
      rw [positions_flatMap]
      refine List.Perm.flatMap_left _ fun oE hE => ?_
      rw [positions_shift, List.range'_eq_map_range]
      exact (ih _ (children_dyck oh.2 hh.1 hh.2 oE hE)
        (by have := children_short oh.2 hh.1 hh.2 oE hE; omega)).map _
    · rw [hills_ranges D hD]
theorem gamma_partition (D : List Bool) (hD : IsDyck D) :
    ((gamma D).flatMap fun g => g.A ++ g.B).Perm (List.range D.length) :=
  gammaF_partition _ D hD (by omega)
end MMN.Glider
