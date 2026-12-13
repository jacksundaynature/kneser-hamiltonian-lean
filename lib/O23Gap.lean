import O23Pair

/-! # O2/O3, part R2: the mountain `1^a 0^a - - -` cut by rules 2 and 4

`mountain_data`: from the symbol strings of `x`, `y = α(x)` (variant `1 0 -`) and `y'` (variant
`- 1 0`) we read the tracked open block at `q`, `y' = sw q y`, and, for `a ≥ 2`, `V23` and the
number of speed-1 gliders (one, or two when `a = 2`, the second at `q - 3` followed by `q`). -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem filter_len_lt (l : List ℕ) (p q : ℕ → Bool) (hpq : ∀ x ∈ l, p x = true → q x = true)
    (x : ℕ) (hx : x ∈ l) (hqx : q x = true) (hpx : p x = false) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have hpq' : ∀ y ∈ l, p y = true → q y = true := fun y hy hp => hpq y (List.mem_cons_of_mem _ hy) hp
    have hle : (l.filter p).length ≤ (l.filter q).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      exact List.countP_mono_left (fun y hy hp => hpq' y hy hp)
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [hqx, hpx]; omega
    · have := ih hpq' hx'
      by_cases hpa : p a = true
      · simp [hpa, hpq a (by simp) hpa]; omega
      · by_cases hqa : q a = true <;> simp [hpa, hqa] <;> omega

/-- `V23` from the gaps: `ν ≥ 3` and some level has exactly two gliders fewer than level `0`. -/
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

/-- Levels below the minimum speed have the full number of gliders. -/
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
