import MMNPartDefs

namespace MMN.Part

open KneserW

private theorem r10_sublist : ∀ w : List Bool, (r10 w).Sublist w
  | [] => by simp
  | [a] => by simp
  | true :: false :: t => by
      rw [r10_tf]
      exact ((r10_sublist t).cons false).cons true
  | true :: true :: t => by
      rw [r10_tt]
      exact (r10_sublist (true :: t)).cons_cons true
  | false :: b :: t => by
      rw [r10_f]
      exact (r10_sublist (b :: t)).cons_cons false
termination_by w => w.length

private theorem rc_sublist (w : List Bool) : (rc w).Sublist w := by
  unfold rc
  split
  · exact (r10_sublist w.tail.dropLast).trans
      ((List.dropLast_sublist w.tail).trans (List.tail_sublist w))
  · exact r10_sublist w

/-- A round of cyclic deletion cannot increase the number of ones. -/
theorem Q_step_le (w : List Bool) (s : ℕ) : Q (s + 1) w ≤ Q s w := by
  simpa only [Q, Function.iterate_succ_apply'] using (rc_sublist (rc^[s] w)).count_le true

private theorem rc_fixed_of_length_le (s : ℕ) (w : List Bool) (h : w.length ≤ s) :
    rc (rc^[s] w) = rc^[s] w := by
  induction s generalizing w with
  | zero =>
      have hw : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      subst w
      simp [rc]
  | succ s ih =>
      by_cases hw : rc w = w
      · rw [Function.iterate_fixed hw, hw]
      · rw [Function.iterate_succ_apply]
        have hs := rc_sublist w
        have hlt : (rc w).length < w.length := by
          by_contra! hge
          exact hw (hs.eq_of_length_le hge)
        exact ih (rc w) (by omega)

/-- No deletion occurs after at least as many rounds as the word length. -/
theorem gap_eq_zero_of_length_le (w : List Bool) (s : ℕ) (h : w.length ≤ s) :
    gap w s = 0 := by
  rw [gap, Q, Q, Function.iterate_succ_apply', rc_fixed_of_length_le s w h, Nat.sub_self]

theorem Vl_pairwise (w : List Bool) : (Vl w).Pairwise (· ≥ ·) := by
  rw [Vl, List.pairwise_map]
  refine List.pairwise_lt_range.imp ?_
  intro i j hij
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  intro s _ h
  exact hij.trans h

theorem Vl_pos (w : List Bool) (hw : 0 < w.length) (v : ℕ) (hv : v ∈ Vl w) :
    0 < v := by
  rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
  rw [← List.countP_eq_length_filter, List.countP_pos_iff]
  exact ⟨0, List.mem_range.mpr hw, decide_eq_true_eq.mpr (List.mem_range.mp hi)⟩

private theorem filter_range_lt_conj (n k : ℕ) :
    ((List.range n).filter fun j => decide (j < k)) = List.range (min n k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases h : n < k
      · have hn : n ≤ k := by omega
        have hs : n + 1 ≤ k := by omega
        simp [h, Nat.min_eq_left hn, Nat.min_eq_left hs, ← List.range_succ]
      · have hn : k ≤ n := by omega
        have hs : k ≤ n + 1 := by omega
        simp [h, Nat.min_eq_right hn, Nat.min_eq_right hs]

private theorem lt_column_length_iff (w : List Bool) (hg : Antitone (gap w)) (i s : ℕ) :
    s < ((List.range w.length).filter fun t => decide (i < gap w t)).length ↔
      i < gap w s := by
  constructor
  · intro h
    by_contra! hge
    have hle :
        (List.range w.length).countP (fun t => decide (i < gap w t)) ≤
          (List.range w.length).countP (fun t => decide (t < s)) := by
      apply List.countP_mono_left
      simp only [decide_eq_true_eq]
      intro t _ ht
      by_contra! hs
      have hts := hg hs
      omega
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, filter_range_lt_conj,
      List.length_range] at hle
    exact (not_lt_of_ge (hle.trans (min_le_right _ _))) h
  · intro h
    have hs : s + 1 ≤ w.length := by
      by_contra! hs
      have hz := gap_eq_zero_of_length_le w s (by omega)
      omega
    have hsub := (List.range_sublist.mpr hs).filter (fun t => decide (i < gap w t))
    have hall :
        ((List.range (s + 1)).filter fun t => decide (i < gap w t)) = List.range (s + 1) := by
      apply List.filter_eq_self.mpr
      intro t ht
      exact decide_eq_true_eq.mpr (h.trans_le (hg (by have := List.mem_range.mp ht; omega)))
    rw [hall] at hsub
    simpa only [List.length_range, Nat.succ_le_iff] using hsub.length_le

/-- The number of entries of the conjugate list above level `s` is the gap at `s`. -/
theorem Vl_count_gt (w : List Bool) (hw : ∀ s, gap w (s + 1) ≤ gap w s) (s : ℕ) :
    (Vl w).countP (fun v => decide (s < v)) = gap w s := by
  have hg := antitone_nat_of_succ_le hw
  rw [Vl, List.countP_map]
  trans (List.range (gap w 0)).countP (fun i => decide (i < gap w s))
  · apply List.countP_congr
    intro i _
    simpa only [Function.comp_apply, decide_eq_true_eq] using lt_column_length_iff w hg i s
  · rw [List.countP_eq_length_filter, filter_range_lt_conj, List.length_range,
      Nat.min_eq_right (hg (Nat.zero_le s))]

theorem count_succ_add_count_gt (V : List ℕ) (s : ℕ) :
    V.count (s + 1) + V.countP (fun v => decide (s + 1 < v)) =
      V.countP (fun v => decide (s < v)) := by
  induction V with
  | nil => simp
  | cons v V ih =>
      simp only [List.count_cons, List.countP_cons, beq_iff_eq, decide_eq_true_eq]
      split_ifs <;> omega

/-- For lists of positive speeds, the tail counts determine each multiplicity. -/
theorem perm_of_count_gt {V W : List ℕ} (hV : ∀ v ∈ V, 0 < v) (hW : ∀ w ∈ W, 0 < w)
    (h : ∀ s, V.countP (fun v => decide (s < v)) = W.countP (fun w => decide (s < w))) :
    V.Perm W := by
  apply List.perm_iff_count.mpr
  intro t
  cases t with
  | zero =>
      rw [List.count_eq_zero_of_not_mem (by intro ht; exact (Nat.lt_irrefl 0) (hV 0 ht)),
        List.count_eq_zero_of_not_mem (by intro ht; exact (Nat.lt_irrefl 0) (hW 0 ht))]
  | succ s =>
      have h₁ := count_succ_add_count_gt V s
      have h₂ := count_succ_add_count_gt W s
      have h₃ := h s
      have h₄ := h (s + 1)
      omega

#print axioms Q_step_le
#print axioms Vl_pairwise
#print axioms Vl_pos
#print axioms Vl_count_gt
#print axioms perm_of_count_gt

end MMN.Part
