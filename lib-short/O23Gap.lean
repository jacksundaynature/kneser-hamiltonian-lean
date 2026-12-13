import O23Pair
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem filter_len_lt (l : List ℕ) (p q : ℕ → Bool) (hpq : ∀ x ∈ l, p x = true → q x = true)
    (x : ℕ) (hx : x ∈ l) (hqx : q x = true) (hpx : p x = false) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have hle : (l.filter p).length ≤ (l.filter q).length := by
      simpa only [← List.countP_eq_length_filter] using
        List.countP_mono_left fun y hy => hpq y (by simp [hy])
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [List.filter_cons, hqx, hpx]; omega
    · have h1 := ih (fun y hy => hpq y (by simp [hy])) hx'
      have h2 := hpq a (by simp)
      cases hpa : p a <;> cases hqa : q a <;> simp [List.filter_cons, hpa, hqa] at h2 ⊢ <;> omega
theorem V23_of_gap (w : Finset (Fin n)) (h3 : 3 ≤ gap (MMN.word w) 0) (s : ℕ) (hsn : s < n)
    (hg : gap (MMN.word w) s + 2 = gap (MMN.word w) 0) : V23 w := by
  have hG : nuV w = gap (MMN.word w) 0 := rfl
  refine ⟨by rw [hG]; exact h3, ?_⟩
  unfold vv Vl
  rw [hG, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  apply filter_len_lt _ _ _ (fun t _ ht => by simp only [decide_eq_true_eq] at ht ⊢; omega) s
    (by simp [MMN.word]; omega) (by simp only [decide_eq_true_eq]; omega)
  simp only [decide_eq_false_iff_not]; omega
theorem gap_low (w : Finset (Fin n)) (hw : 2 * w.card < n) (hne : w.Nonempty) (s : ℕ)
    (hs : s < vv w 1) : gap (MMN.word w) s = gap (MMN.word w) 0 := by
  rw [vv_one_of_nonempty w hw hne] at hs
  have hant : Antitone (gap (MMN.word w)) := antitone_nat_of_succ_le (gap_antitone w hw)
  have hG : nuV w = gap (MMN.word w) 0 := rfl
  by_contra hne'
  have hlt : gap (MMN.word w) s < gap (MMN.word w) 0 :=
    lt_of_le_of_ne (hant (Nat.zero_le s)) hne'
  have hsub : ((List.range n).filter
      (fun t => decide (gap (MMN.word w) t = nuV w))) ⊆ List.range s := by
    intro t ht
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, hG] at ht
    simp only [List.mem_range]
    by_contra h
    have := hant (show s ≤ t by omega)
    omega
  have := (List.nodup_range.filter _).length_le_of_subset hsub
  simp only [List.length_range] at this
  omega
end MMN.O23
