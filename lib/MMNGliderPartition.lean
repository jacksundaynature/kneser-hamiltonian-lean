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
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  rw [← he.2]
  simp only [seg, List.length_take, List.length_drop]
  omega

/-- With more fuel than input steps, the recursive partition covers every position once. -/
theorem gammaF_partition (fuel : ℕ) (D : List Bool) (hD : IsDyck D) (hf : D.length < fuel) :
    (positions (gammaF fuel D)).Perm (List.range D.length) := by
  induction fuel generalizing D with
  | zero => omega
  | succ fuel ih =>
    rw [gammaF_succ, positions_flatMap]
    apply List.Perm.trans (l₂ := (hills D).flatMap fun oh => List.range' oh.1 oh.2.length)
    · apply List.Perm.flatMap_left
      intro oh ho
      have hh := hills_spec hD ho
      have hlen := hills_length_le ho
      rw [positions_shift]
      have hp : (positions (⟨ups oh.2,dns oh.2⟩ ::
          ((children oh.2).flatMap fun oE => (gammaF fuel oE.2).map (Gl.shift oE.1)))).Perm
          (List.range oh.2.length) := by
        change ((ups oh.2 ++ dns oh.2) ++ positions
          ((children oh.2).flatMap fun oE => (gammaF fuel oE.2).map (Gl.shift oE.1))).Perm _
        rw [positions_flatMap]
        apply List.Perm.trans (l₂ := (ups oh.2 ++ dns oh.2) ++
          ((children oh.2).flatMap fun oE => List.range' oE.1 oE.2.length))
        · apply List.Perm.append_left
          apply List.Perm.flatMap_left
          intro oE hE
          rw [positions_shift, List.range'_eq_map_range]
          apply List.Perm.map
          exact ih _ (children_dyck oh.2 hh.1 hh.2 oE hE)
            (by have := children_short oh.2 hh.1 hh.2 oE hE; omega)
        · exact hill_frame_partition oh.2 hh.1 hh.2 (hills_primitive hD ho)
      rw [List.range'_eq_map_range]
      exact hp.map _
    · rw [hills_ranges D hD]

/-- T7.2: the statement from the work order, unchanged. -/
theorem gamma_partition (D : List Bool) (hD : IsDyck D) :
    ((gamma D).flatMap fun g => g.A ++ g.B).Perm (List.range D.length) :=
  gammaF_partition _ D hD (by omega)

#print axioms gamma_partition

end MMN.Glider
