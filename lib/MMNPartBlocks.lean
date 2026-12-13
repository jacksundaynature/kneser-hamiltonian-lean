import MMNPartDefs

namespace MMN.Part
open KneserW KneserFactor Fin.CommRing

theorem dyck_hill {u : List Bool} (hu : IsDyck u) : IsDyck (true :: (u ++ [false])) := by
  constructor
  · simp [ht_append, hu.1]
  · intro i
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, ht_cons, Bool.true_eq, if_true, List.take_append, ht_append]
      have h := hu.2 i
      cases he : i - u.length with
      | zero => simp [he]; omega
      | succ j => simp [he]; omega

theorem Q_hill (s : ℕ) (L1 L2 : List (List Bool)) (A u B : List Bool)
    (h1 : ∀ D ∈ L1, IsDyck D) (h2 : ∀ D ∈ L2, IsDyck D) (hA : IsDyck A) (hu : IsDyck u)
    (hB : IsDyck B) :
    Q s (xU (L1 ++ [A ++ (true :: (u ++ [false])) ++ B] ++ L2)) =
      Q s (xU (L1 ++ [A, u, B] ++ L2)) + if MMN.hillOn u s then 1 else 0 := by
  have hh := dyck_hill hu
  have hwhole := MMN.dyck_append (MMN.dyck_append hA hh) hB
  rw [Q_xU s _ (by simp) (by intro D hD; simp only [List.mem_append, List.mem_singleton] at hD; rcases hD with (hD | rfl) | hD; exact h1 D hD; exact hwhole; exact h2 D hD),
    Q_xU s _ (by simp) (by intro D hD; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hD; rcases hD with (hD | rfl | rfl | rfl) | hD; exact h1 D hD; exact hA; exact hu; exact hB; exact h2 D hD)]
  change ((L1 ++ [A ++ (true :: (u ++ [false])) ++ B] ++ L2).map (MMN.bq s)).sum =
    ((L1 ++ [A,u,B] ++ L2).map (MMN.bq s)).sum + _
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, MMN.bq_append (MMN.dyck_append hA hh) hB s, MMN.bq_append hA hh s,
    MMN.bq_hill hu s]
  omega

theorem ht_le_length (D : List Bool) : ht D ≤ (D.length : ℤ) := by
  induction D with
  | nil => simp
  | cons b D ih => cases b <;> simp at * <;> omega

theorem maxH_le_length (D : List Bool) : MMN.Glider.maxH D ≤ D.length := by
  apply MMN.Glider.maxH_le_of_bound
  intro t ht
  have h := ht_le_length (D.take t)
  have hl : (D.take t).length ≤ D.length := by simp
  unfold MMN.Glider.hAt
  omega

theorem iterate_empty_mono (u : List Bool) {i j : ℕ} (hij : i ≤ j)
    (hi : r10^[i] u = []) : r10^[j] u = [] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm i d, Function.iterate_add_apply, hi, MMN.iterate_r10_nil]

theorem filter_range_lt (N h : ℕ) :
    ((List.range N).filter fun s => decide (s < h)) = List.range (min N h) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hN : N < h
    · simp [hN, Nat.min_eq_left (by omega : N ≤ h), Nat.min_eq_left (by omega : N+1 ≤ h), List.range_succ]
    · simp [hN, Nat.min_eq_right (by omega : h ≤ N), Nat.min_eq_right (by omega : h ≤ N+1)]

theorem hillOn_iff (u : List Bool) (hu : IsDyck u) (s : ℕ) : MMN.hillOn u s ↔ s ≤ hgt u := by
  have hex : ∃ t, r10^[t] u = [] :=
    ⟨u.length, MMN.Glider.iterate_r10_empty u hu _ (maxH_le_length u)⟩
  let h := Nat.find hex
  have hh : r10^[h] u = [] := Nat.find_spec hex
  have hb : h ≤ u.length := Nat.find_min' hex (MMN.Glider.iterate_r10_empty u hu _ (maxH_le_length u))
  have he : ∀ t, r10^[t] u ≠ [] ↔ t < h := by
    intro t
    constructor
    · intro hn
      by_contra hlt
      exact hn (iterate_empty_mono u (by omega) hh)
    · intro hlt
      exact Nat.find_min hex hlt
  have hheight : hgt u = h := by
    unfold hgt
    simp_rw [he]
    rw [filter_range_lt, List.length_range, Nat.min_eq_right (by omega)]
  rw [hheight, MMN.hillOn, he]
  omega

#print axioms Q_hill
#print axioms hillOn_iff
end MMN.Part
