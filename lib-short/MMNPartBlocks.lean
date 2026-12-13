import MMNPartDefs
namespace MMN.Part
open KneserW
theorem dyck_hill {u : List Bool} (hu : IsDyck u) : IsDyck (true :: (u ++ [false])) := by
  refine ⟨by simp [ht_append, hu.1], fun i => ?_⟩
  rcases i with _ | i
  · simp
  have h := hu.2 i
  simp only [List.take_succ_cons, ht_cons, Bool.true_eq, if_true, List.take_append, ht_append]
  rcases he : i - u.length with _ | j <;> simp [he] <;> omega
theorem maxH_le_length (D : List Bool) : MMN.Glider.maxH D ≤ D.length := MMN.Glider.maxH_le_of_bound _ _ fun t _ => by
  have : ∀ D : List Bool, ht D ≤ D.length := fun D => by
    induction D with
    | nil => simp
    | cons b D ih => cases b <;> simp at * <;> omega
  have := this (D.take t)
  have : (D.take t).length ≤ D.length := by simp
  unfold MMN.Glider.hAt
  omega
theorem filter_range_lt (N h : ℕ) :
    ((List.range N).filter fun s => decide (s < h)) = List.range (min N h) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hN : N < h
    · simp [hN, Nat.min_eq_left hN.le, Nat.min_eq_left hN, List.range_succ]
    grind
theorem hillOn_iff (u : List Bool) (hu : IsDyck u) (s : ℕ) : MMN.hillOn u s ↔ s ≤ hgt u := by
  have hw := MMN.Glider.iterate_r10_empty u hu _ (maxH_le_length u)
  have hex : ∃ t, r10^[t] u = [] := ⟨_, hw⟩
  have hb := Nat.find_min' hex hw
  have he : ∀ t, r10^[t] u ≠ [] ↔ t < Nat.find hex := fun t =>
    ⟨fun hn => by
      by_contra h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [Nat.add_comm, Function.iterate_add_apply, Nat.find_spec hex, MMN.iterate_r10_nil] at hn
      exact hn rfl, Nat.find_min hex⟩
  have : hgt u = Nat.find hex := by
    simp_rw [hgt, he]; rw [filter_range_lt, List.length_range]; omega
  rw [this, MMN.hillOn, he]
  omega
end MMN.Part
