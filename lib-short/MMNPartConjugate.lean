import MMNPartDefs
namespace MMN.Part
open KneserW
private theorem r10_sublist : ∀ w : List Bool, (r10 w).Sublist w
  | [] | [_] => by simp
  | true :: false :: t => by rw [r10_tf]; exact ((r10_sublist t).cons _).cons _
  | true :: true :: t => by rw [r10_tt]; exact (r10_sublist _).cons_cons _
  | false :: b :: t => by rw [r10_f]; exact (r10_sublist _).cons_cons _
private theorem rc_sublist (w : List Bool) : (rc w).Sublist w := by
  unfold rc
  split
  exacts [(r10_sublist _).trans ((List.dropLast_sublist _).trans (List.tail_sublist w)), r10_sublist w]
theorem Q_step_le (w : List Bool) (s : ℕ) : Q (s + 1) w ≤ Q s w := by
  simpa only [Q, Function.iterate_succ_apply'] using (rc_sublist (rc^[s] w)).count_le true
private theorem rc_fixed_of_length_le (s : ℕ) (w : List Bool) (h : w.length ≤ s) :
    rc (rc^[s] w) = rc^[s] w := by
  induction s generalizing w with
  | zero => simp_all [rc]
  | succ s ih =>
    by_cases hw : rc w = w
    · rw [Function.iterate_fixed hw, hw]
    · exact ih _ (by have := mt (rc_sublist w).eq_of_length_le hw; omega)
theorem gap_eq_zero_of_length_le (w : List Bool) (s : ℕ) (h : w.length ≤ s) :
    gap w s = 0 := by
  rw [gap, Q, Q, Function.iterate_succ_apply', rc_fixed_of_length_le s w h, Nat.sub_self]
theorem Vl_pairwise (w : List Bool) : (Vl w).Pairwise (· ≥ ·) := by
  rw [Vl, List.pairwise_map]
  exact List.pairwise_lt_range.imp fun hij => (List.monotone_filter_right _ fun s h => by grind).length_le
theorem Vl_pos (w : List Bool) (hw : 0 < w.length) (v : ℕ) (hv : v ∈ Vl w) :
    0 < v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  aesop
private theorem filter_range_lt_conj (n k : ℕ) :
    ((List.range n).filter fun j => decide (j < k)).length = min n k := by
  induction n with
  | zero => simp
  | succ n ih => by_cases h : n < k <;> simp [List.range_succ, List.filter_singleton, h, ih] <;> omega
private theorem lt_column_length_iff (w : List Bool) (hg : Antitone (gap w)) (i s : ℕ) :
    s < ((List.range w.length).filter fun t => decide (i < gap w t)).length ↔
      i < gap w s := by
  constructor <;> intro h <;> by_contra! hge
  · have := (List.monotone_filter_right (List.range w.length) (p := fun t => decide (i < gap w t))
      (q := fun t => decide (t < s)) fun t h => by simp at h ⊢; by_contra! hs; have := hg hs; omega).length_le
    rw [filter_range_lt_conj] at this; omega
  · have := (List.monotone_filter_right (List.range w.length) (p := fun t => decide (t < s + 1))
      (q := fun t => decide (i < gap w t)) fun t h => by simp at h ⊢; have := hg (show t ≤ s by omega); omega).length_le
    rw [filter_range_lt_conj] at this
    have := gap_eq_zero_of_length_le w s (by omega); omega
theorem Vl_count_gt (w : List Bool) (hw : ∀ s, gap w (s + 1) ≤ gap w s) (s : ℕ) :
    (Vl w).countP (fun v => decide (s < v)) = gap w s := by
  have hg := antitone_nat_of_succ_le hw
  rw [Vl, List.countP_map, List.countP_congr (q := fun i => decide (i < gap w s)) fun i _ => by simpa using lt_column_length_iff w hg i s, List.countP_eq_length_filter, filter_range_lt_conj]
  aesop
theorem count_succ_add_count_gt (V : List ℕ) (s : ℕ) :
    V.count (s + 1) + V.countP (fun v => decide (s + 1 < v)) =
      V.countP (fun v => decide (s < v)) := by
  induction V <;> grind [List.count_cons, List.countP_cons]
theorem perm_of_count_gt {V W : List ℕ} (hV : ∀ v ∈ V, 0 < v) (hW : ∀ w ∈ W, 0 < w)
    (h : ∀ s, V.countP (fun v => decide (s < v)) = W.countP (fun w => decide (s < w))) :
    V.Perm W := List.perm_iff_count.mpr fun t => by
  rcases t with _ | s
  · rw [List.count_eq_zero_of_not_mem fun h => (hV 0 h).false, List.count_eq_zero_of_not_mem fun h => (hW 0 h).false]
  · have := count_succ_add_count_gt V s; have := count_succ_add_count_gt W s; have := h s; have := h (s + 1); omega
end MMN.Part
