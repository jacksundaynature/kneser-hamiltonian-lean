import MMNRulesQ

/-! Elementary cut words used in the partition calculations. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing

@[simp] theorem dyck_nil : IsDyck [] := by simp [IsDyck]

theorem dyck_hill (u : List Bool) (hu : IsDyck u) : IsDyck (true :: (u ++ [false])) := by
  refine ⟨by simp [ht_append, hu.1], ?_⟩
  intro i
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.take_succ_cons, ht_cons, if_true]
    by_cases hi : i ≤ u.length
    · rw [List.take_append_of_le_length hi]
      have := hu.2 i
      omega
    · rw [List.take_of_length_le (by simp; omega)]
      simp [ht_append, hu.1]

@[simp] theorem xU_append (A B : List (List Bool)) : xU (A ++ B) = xU A ++ xU B := by
  simp [xU]
@[simp] theorem xU_empties (m : ℕ) : xU (List.replicate m []) = List.replicate m false := by
  induction m with
  | zero => simp [xU]
  | succ m ih => simp [List.replicate_succ, MMN.xU_cons, ih]

@[simp] theorem bq_empty (s : ℕ) : MMN.bq s [] = 0 := by simp [MMN.bq, MMN.iterate_r10_nil]

/-- Count the two Dyck blocks separated by zeros, with a final zero available as a cut. -/
theorem Q_two_blocks (s : ℕ) (u w : List Bool) (hu : IsDyck u) (hw : IsDyck w) (m : ℕ) :
    Q s (u ++ [false] ++ w ++ List.replicate m false ++ [false]) =
      MMN.bq s u + MMN.bq s w := by
  have hr := Q_isRotated s (List.isRotated_append (l := u ++ [false] ++ w ++
    List.replicate m false) (l' := [false]))
  rw [hr]
  have he : [false] ++ (u ++ [false] ++ w ++ List.replicate m false) =
      xU ([u, w] ++ List.replicate m []) := by
    simp [MMN.xU_cons, xU, List.append_assoc]
  rw [he, Q_xU s _ (by simp)]
  · simp [MMN.bq, List.map_replicate, MMN.iterate_r10_nil]
  · intro D hD
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.mem_replicate, List.not_mem_nil, or_false] at hD
    rcases hD with (rfl | rfl) | ⟨_, rfl⟩
    · exact hu
    · exact hw
    · exact dyck_nil

/-- One Dyck block and a nonempty run of free zeros. -/
theorem Q_one_block (s : ℕ) (u : List Bool) (hu : IsDyck u) (m : ℕ) :
    Q s (u ++ List.replicate (m + 1) false) = MMN.bq s u := by
  have hr := Q_isRotated s (List.isRotated_append (l := u) (l' := List.replicate (m + 1) false))
  rw [hr]
  have he : List.replicate (m + 1) false ++ u = xU (List.replicate m [] ++ [u]) := by
    rw [xU_append, xU_empties]
    simp [xU, List.replicate_succ', List.append_assoc]
  rw [he, Q_xU s _ (by simp)]
  · simp [MMN.bq, List.map_replicate, MMN.iterate_r10_nil]
  · intro D hD
    simp only [List.mem_append, List.mem_singleton, List.mem_replicate, List.not_mem_nil, or_false] at hD
    rcases hD with ⟨_, rfl⟩ | rfl
    · exact dyck_nil
    · exact hu

/-- The N6b height characterization implies extinction exactly at the height. -/
theorem iterate_at_height (u : List Bool) (hu : IsDyck u) : r10^[hgt u] u = [] := by
  have hh := hillOn_iff u hu (hgt u + 1)
  by_contra h
  have hon : MMN.hillOn u (hgt u + 1) := Or.inr (by simpa using h)
  have := hh.mp hon
  omega

theorem height_pos (u : List Bool) (hu : Dp u) : 0 < hgt u := by
  by_contra h
  have hh := iterate_at_height u hu.1
  have hz : hgt u = 0 := by omega
  simp [hz] at hh
  exact hu.2 hh

theorem bq_zero_of_height_le (u : List Bool) (hu : IsDyck u) (s : ℕ) (hs : hgt u ≤ s) :
    MMN.bq s u = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm]
  simp [MMN.bq, Function.iterate_add_apply, iterate_at_height u hu, MMN.iterate_r10_nil]

end MMN.Rules
