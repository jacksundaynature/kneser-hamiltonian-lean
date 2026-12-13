import N8Copy1

/-! N8 step, S4b part 2 (lists only): where a primitive window lands among the children of a hill.
A valley window after the peak with nothing higher after it is a hill of a dent or of the top dent;
a mountain window before the peak with nothing lower before the peak is a hill of a bulge. -/

namespace MMN.N8Copy

open KneserW MMN.Glider MMN.N8Step

theorem hAt_one_of_dyck {w : List Bool} (hw : IsDyck w) (hne : w ≠ []) : hAt w 1 = 1 := by
  obtain ⟨m, hm⟩ := hw.shape hne
  rw [hm]; simp [hAt]

theorem hAt_in_not (Y w : List Bool) {s : ℕ} (hsl : s + w.length ≤ Y.length)
    (hseg : seg Y s (s + w.length) = w.map not) {t : ℕ} (ht : t ≤ w.length) :
    hAt Y (s+t) = hAt Y s - hAt w t := by
  have h1 := hAt_seg_le Y (a := s) (b := s + w.length) (t := t) (by omega)
  rw [hseg, hAt_not] at h1
  linarith

theorem hAt_in (Y w : List Bool) {s : ℕ} (hsl : s + w.length ≤ Y.length)
    (hseg : seg Y s (s + w.length) = w) {t : ℕ} (ht : t ≤ w.length) :
    hAt Y (s+t) = hAt Y s + hAt w t := by
  have h1 := hAt_seg_le Y (a := s) (b := s + w.length) (t := t) (by omega)
  rw [hseg] at h1
  linarith

theorem map_not_not (w : List Bool) : (w.map not).map not = w := by
  simp [List.map_map, Function.comp_def]

/-- A valley window after the peak, with no higher point after it, is a hill of a dent child. -/
theorem dent_mem (Y w : List Bool) (hY : IsDyck Y) (hYne : Y ≠ [])
    (hw : IsDyck w) (hwne : w ≠ []) (hwpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t)
    {s : ℕ} (hps : peak Y ≤ s) (hsl : s + w.length ≤ Y.length)
    (hseg : seg Y s (s + w.length) = w.map not)
    (hle : ∀ t, s ≤ t → t ≤ Y.length → hAt Y t ≤ hAt Y s) :
    ∃ oE ∈ children Y, ∃ o', (o', w) ∈ hills oE.2 ∧ oE.1 + o' = s := by
  have hH := maxH_pos hY hYne
  have hp := peak_spec Y
  have hwl : 0 < w.length := List.length_pos_iff.mpr hwne
  have hin : ∀ t, t ≤ w.length → hAt Y (s+t) = hAt Y s - hAt w t :=
    fun t ht => hAt_in_not Y w hsl hseg ht
  have hwe : hAt w w.length = 0 := by rw [hAt_length]; exact hw.1
  have h1 := hin 1 (by omega)
  rw [hAt_one_of_dyck hw hwne] at h1
  have hs1 := hY.2 (s+1)
  change 0 ≤ hAt Y (s+1) at hs1
  have hsH : hAt Y s ≤ maxH Y := hAt_le_maxH Y (by omega)
  have hYl : hAt Y Y.length = 0 := by rw [hAt_length]; exact hY.1
  have hend := hin w.length le_rfl
  rw [hwe, sub_zero] at hend
  obtain ⟨k, hk⟩ : ∃ k : ℕ, hAt Y s = k := ⟨(hAt Y s).toNat, by omega⟩
  -- the window, read inside a child starting at `b` at level `k`
  have hwin : ∀ (b B : ℕ), b ≤ s → s + w.length ≤ B → B ≤ Y.length → hAt Y b = k →
      (s - b, w) ∈ hills ((seg Y b B).map not) := by
    intro b B hbs hsB hB hb
    have hD : ∀ t, b + t ≤ B → hAt ((seg Y b B).map not) t = k - hAt Y (b+t) := by
      intro t ht; rw [hAt_not, hAt_seg_le Y ht, hb]; ring
    have hmem := hill_of_zeros ((seg Y b B).map not) (o := s - b) (e := s - b + w.length)
      (by omega) (by simp [length_seg' Y hB]; omega)
      (by rw [hD _ (by omega), show b + (s-b) = s by omega, hk]; ring)
      (by rw [hD _ (by omega), show b + (s - b + w.length) = s + w.length by omega, hend, hk]; ring)
      (by
        intro t ht1 ht2
        rw [hD _ (by omega), show b + t = s + (t - (s-b)) by omega, hin _ (by omega), hk]
        have := hwpr (t - (s-b)) (by omega) (by omega)
        omega)
    have hsegw : seg ((seg Y b B).map not) (s-b) (s-b+w.length) = w := by
      rw [seg_map_not, seg_seg Y b B _ _ (by omega) (by omega),
        show b + (s-b) = s by omega, show b + (s - b + w.length) = s + w.length by omega, hseg,
        map_not_not]
    rwa [hsegw] at hmem
  rcases Nat.lt_or_ge k (maxH Y) with hkH | hkH
  · -- a dent between the last descents from `k+1` and from `k`
    have hk1 : 1 ≤ k := by omega
    have hs1' := lastDown_spec Y hY.1 (by omega : 1 ≤ k+1) (by omega : k+1 ≤ maxH Y)
    have hs0 := lastDown_spec Y hY.1 hk1 (by omega : k ≤ maxH Y)
    have hB1 : lastDown Y (k+1) < s := by
      by_contra hc
      have := hle (lastDown Y (k+1)) (by omega) (by omega)
      rw [hs1'.2.2.2.1, hk] at this; push_cast at this; omega
    have hB0 : s + w.length ≤ lastDown Y k := by
      obtain ⟨t, ht1, ht2, ht3, ht4⟩ := down_cross Y (s + w.length) Y.length k (by omega) le_rfl
        (by rw [hend, hk]) (by rw [hYl]; omega)
      have := hs0.2.2.2.2 t ht2 (by omega) ht3 ht4
      omega
    have hstep := hAt_step Y (lastDown Y (k+1)) hs1'.2.1 true
    rw [hs1'.2.2.1, hs1'.2.2.2.1] at hstep
    simp only [Bool.false_eq_true, ite_false] at hstep
    refine ⟨(lastDown Y (k+1) + 1, (seg Y (lastDown Y (k+1) + 1) (lastDown Y k)).map not), ?_,
      s - (lastDown Y (k+1) + 1), hwin _ _ (by omega) hB0 (by omega) (by rw [hstep]; push_cast; ring),
      by simp only; omega⟩
    simp only [children, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨_, down_pair_mem Y hk1 (by omega), rfl⟩)
  · -- the top dent
    have hkH' : k = maxH Y := by have := hsH; rw [hk] at this; push_cast at this; omega
    have hsB := lastDown_spec Y hY.1 hH le_rfl
    have hB : s + w.length ≤ lastDown Y (maxH Y) := by
      obtain ⟨t, ht1, ht2, ht3, ht4⟩ := down_cross Y (s + w.length) Y.length (maxH Y) (by omega)
        le_rfl (by rw [hend, hk, hkH']) (by rw [hYl]; omega)
      have := hsB.2.2.2.2 t ht2 (by omega) ht3 ht4
      omega
    refine ⟨(peak Y, (seg Y (peak Y) (lastDown Y (maxH Y))).map not), ?_, s - peak Y,
      hwin _ _ hps hB (by omega) (by rw [hp.2, hkH']), by simp only; omega⟩
    simp only [children, List.mem_append, List.mem_singleton]
    right
    unfold dns
    rw [down_head Y hH]

/-- A mountain window before the peak, with nothing lower up to the peak, is a hill of a bulge. -/
theorem bulge_mem (Y w : List Bool) (hY : IsDyck Y) (hYne : Y ≠ [])
    (hYpr : ∀ t, 0 < t → t < Y.length → 0 < hAt Y t)
    (hw : IsDyck w) (hwne : w ≠ []) (hwpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t)
    {s : ℕ} (hsp : s + w.length ≤ peak Y)
    (hseg : seg Y s (s + w.length) = w)
    (hge : ∀ t, s ≤ t → t ≤ peak Y → hAt Y s ≤ hAt Y t) :
    ∃ oE ∈ children Y, ∃ o', (o', w) ∈ hills oE.2 ∧ oE.1 + o' = s := by
  have hH := maxH_pos hY hYne
  have hp := peak_spec Y
  have hwl : 0 < w.length := List.length_pos_iff.mpr hwne
  have hin : ∀ t, t ≤ w.length → hAt Y (s+t) = hAt Y s + hAt w t :=
    fun t ht => hAt_in Y w (by omega) hseg ht
  have hwe : hAt w w.length = 0 := by rw [hAt_length]; exact hw.1
  have hend := hin w.length le_rfl
  rw [hwe, add_zero] at hend
  have hYl : hAt Y Y.length = 0 := by rw [hAt_length]; exact hY.1
  have hspos : 0 < hAt Y s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · exfalso
      subst h0
      rw [zero_add, hAt_zero] at hend
      rcases Nat.lt_or_ge w.length Y.length with hl | hl
      · have := hYpr w.length hwl hl; omega
      · have hpl : peak Y = Y.length := by omega
        have := hp.2; rw [hpl, hYl] at this; omega
    · exact hYpr s h0 (by omega)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, hAt Y s = k := ⟨(hAt Y s).toNat, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have h1 := hin 1 (by omega)
  rw [hAt_one_of_dyck hw hwne] at h1
  have hkH : k + 1 ≤ maxH Y := by
    have := hAt_le_maxH Y (t := s+1) (by omega); rw [h1, hk] at this; push_cast at this; omega
  have hA0 := lastUp_spec Y hk1 (by omega : k ≤ maxH Y)
  have hA1 := lastUp_spec Y (by omega : 1 ≤ k+1) hkH
  have hlt0 : lastUp Y k + 1 ≤ s := by
    by_contra hc
    have hstep := hAt_step Y (lastUp Y k) (by omega) false
    rw [hA0.2.1, hA0.2.2.1] at hstep
    simp only [ite_true] at hstep
    have := hge (lastUp Y k) (by omega) (by omega)
    rw [hk] at this; omega
  have hlt1 : s + w.length ≤ lastUp Y (k+1) := by
    obtain ⟨t, ht1, ht2, ht3, ht4⟩ := up_cross Y (s + w.length) (peak Y) ((k+1 : ℕ) : ℤ) hsp hp.1
      (by rw [hend, hk]; push_cast; omega) (by rw [hp.2]; exact_mod_cast hkH)
    have := hA1.2.2.2 t ht2 ht3 ht4
    omega
  have hD : ∀ t, lastUp Y k + 1 + t ≤ lastUp Y (k+1) →
      hAt (seg Y (lastUp Y k + 1) (lastUp Y (k+1))) t = hAt Y (lastUp Y k + 1 + t) - k := by
    intro t ht; rw [hAt_seg_le Y ht, hA0.2.2.1]
  set a := lastUp Y k + 1 with ha
  have hmem := hill_of_zeros (seg Y a (lastUp Y (k+1))) (o := s - a) (e := s - a + w.length)
    (by omega) (by rw [length_seg' Y (by omega)]; omega)
    (by rw [hD _ (by omega), show a + (s-a) = s by omega, hk]; ring)
    (by rw [hD _ (by omega), show a + (s - a + w.length) = s + w.length by omega, hend, hk]; ring)
    (by
      intro t ht1 ht2
      rw [hD _ (by omega), show a + t = s + (t - (s-a)) by omega, hin _ (by omega), hk]
      have := hwpr (t - (s-a)) (by omega) (by omega)
      omega)
  have hsegw : seg (seg Y a (lastUp Y (k+1))) (s-a) (s-a+w.length) = w := by
    rw [seg_seg Y a _ _ _ (by omega) (by omega), show a + (s-a) = s by omega,
      show a + (s - a + w.length) = s + w.length by omega, hseg]
  rw [hsegw] at hmem
  refine ⟨(a, seg Y a (lastUp Y (k+1))), ?_, s - a, hmem, by simp only; omega⟩
  simp only [children, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨_, up_pair_mem Y hk1 hkH, rfl⟩)

end MMN.N8Copy
