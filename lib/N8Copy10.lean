import N8Copy9

/-! N8 step, S4b part 10: the dents of a moving mountain are copied into bulges of `y`. -/

namespace MMN.N8Copy

open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- Bits of `y` on a hill of a complemented window of a mountain read as `y = not h`. -/
theorem bits_notseg (y : Finset (Fin n)) (s : Fin n) (h : List Bool)
    (hbits : ∀ i < h.length, (s + (i : Fin n) ∈ y ↔ h.getD i false = false))
    {a b : ℕ} (hb : b ≤ h.length) {o' : ℕ} {w : List Bool}
    (hw : (o', w) ∈ hills ((seg h a b).map not)) :
    ∀ i < w.length, (s + ((a + o' : ℕ) : Fin n) + (i : Fin n) ∈ y ↔ w.getD i false = true) := by
  obtain ⟨-, hol, hsg⟩ := hills_mem_spec hw
  rw [List.length_map, length_seg' h hb] at hol
  intro i hi
  rw [add_assoc, ← Nat.cast_add, hbits _ (by omega), ← hsg]
  simp only [seg, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    List.getElem?_map]
  rw [if_pos (by omega), if_pos (by omega), show a + o' + i = a + (o' + i) by omega]
  rcases hx : h[a + (o' + i)]? with _ | c
  · simp at hx; omega
  · cases c <;> simp

section Moving

variable (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (h : List Bool)
  (hh : IsDyck h) (hne : h ≠ []) (hpr : ∀ i, 0 < i → i < h.length → 0 < hAt h i)
  (hbits : ∀ i < h.length, (s + (i : Fin n) ∈ y ↔ h.getD i false = false))
  (hmov : hY y (s + (peak h : Fin n)) = 0)
  (E : ℕ) (hE : h.length ≤ E) (hE0 : hY y (s + (E : Fin n)) = 0)
  (hU : ∀ j, j ≤ E → wsum y s j ≤ 0)

include hy hh hne hpr hbits hmov hE hE0 hU in
/-- The hills of a dent of a moving mountain are hills of bulges of `y`. -/
theorem copy_dent {k : ℕ} (hk : 1 ≤ k) (hkH : k + 1 ≤ maxH h) {o' : ℕ} {w : List Bool}
    (hw : (o', w) ∈ hills ((seg h (lastDown h (k+1) + 1) (lastDown h k)).map not))
    (q : Gl) (hq : q ∈ gamma w) :
    ∃ g ∈ gliders y,
      g.A = q.A.map (fun a : ℕ => s + ((lastDown h (k+1) + 1 + o' : ℕ) : Fin n) + (a : Fin n)) ∧
      g.B = q.B.map (fun b : ℕ => s + ((lastDown h (k+1) + 1 + o' : ℕ) : Fin n) + (b : Fin n)) := by
  have hH := maxH_pos hh hne
  have hP := peak_spec h
  have hBs := lastDown_spec h hh.1 hH le_rfl
  have hB1 := lastDown_spec h hh.1 (by omega : 1 ≤ k+1) hkH
  have hBk := lastDown_spec h hh.1 hk (by omega : k ≤ maxH h)
  have hord := lastDown_order h hh.1 hk hkH
  set B := lastDown h (maxH h) with hBdef
  set B1 := lastDown h (k+1) with hB1def
  have hBB1 : B ≤ B1 := by
    by_contra hc
    have := lastDown_ceiling h hh.1 (by omega : 1 ≤ k+1) hkH (t := B) (by omega) (by omega)
    rw [hBs.2.2.2.1] at this; push_cast at this; omega
  have hW := wsum_mtn y s h hbits
  have hcp := carry_post y hy s h hbits hmov
  have hhl : 0 < h.length := List.length_pos_iff.mpr hne
  have hpk1 : 1 ≤ peak h := by
    rcases Nat.eq_zero_or_pos (peak h) with h0 | h0
    · have := hP.2; rw [h0, hAt_zero] at this; omega
    · exact h0
  -- the dent and the window
  have hDk := dent_dyck h hh.1 hk hkH
  obtain ⟨hz, hol, hsg⟩ := hills_mem_spec hw
  rw [List.length_map, length_seg' h (by omega)] at hol
  have hstep := hAt_step h B1 hB1.2.1 true
  rw [hB1.2.2.1, hB1.2.2.2.1] at hstep
  simp only [Bool.false_eq_true, ite_false] at hstep
  have hlev : hAt h (B1 + 1 + o') = k := by
    have := hz
    rw [hAt_not, hAt_seg_le h (by omega), hstep] at this
    push_cast at this; linarith
  -- the excursion starting at the last descent from the top
  set t0 := s + (B : Fin n) with ht0
  have hsh : ∀ j : ℕ, t0 + (j : Fin n) = s + ((B + j : ℕ) : Fin n) := by
    intro j; rw [ht0, Nat.cast_add, add_assoc]
  have h0 : hY y t0 = 0 := by
    have := hcp B hBs.1 (by omega); rw [hBs.2.2.2.1] at this
    have h' : (hY y (s + (B : Fin n)) : ℤ) = 0 := by rw [this]; ring
    exact_mod_cast h'
  have hpost : ∀ j : ℕ, 1 ≤ j → B + j ≤ h.length → 0 < hY y (t0 + (j : Fin n)) := by
    intro j hj1 hj2
    rw [hsh]
    have := hcp (B + j) (by omega) hj2
    have := lastDown_ceiling h hh.1 hH le_rfl (t := B + j) (by omega) hj2
    omega
  have hex : ∃ j : ℕ, 1 ≤ j ∧ hY y (t0 + (j : Fin n)) = 0 :=
    ⟨E - B, by omega, by rw [hsh, show B + (E - B) = E by omega]; exact hE0⟩
  have hm := Nat.find_spec hex
  have hmE : Nat.find hex ≤ E - B :=
    Nat.find_min' hex ⟨by omega, by rw [hsh, show B + (E - B) = E by omega]; exact hE0⟩
  have hmin : ∀ i, i < Nat.find hex → ¬(1 ≤ i ∧ hY y (t0 + (i : Fin n)) = 0) :=
    fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = m at hm hmE hmin
  have hmh : h.length - B < m := by
    by_contra hc
    have := hpost m hm.1 (by omega)
    omega
  have hpos : ∀ i, 0 < i → i < m → 0 < hY y (t0 + (i : Fin n)) := by
    intro i hi1 hi2
    have := hmin i hi2
    push_neg at this
    exact Nat.pos_of_ne_zero (this hi1)
  obtain ⟨hYd, hYpr, hYh⟩ := excursion_word y hy t0 m h0 hm.2 (by omega) hpos
  -- the peak of the excursion is the end of the hill
  have hval : ∀ j, j ≤ h.length - B → hAt (bitsAt y t0 m) j = maxH h - hAt h (B + j) := by
    intro j hj
    rw [hYh j (by omega), hsh, hcp (B + j) (by omega) (by omega)]
  have hpeak : peak (bitsAt y t0 m) = h.length - B := by
    apply peak_eq _ (by rw [bitsAt_length]; omega)
    · intro t ht
      rw [bitsAt_length] at ht
      rw [hval _ le_rfl, show B + (h.length - B) = h.length by omega, hAt_length, hh.1]
      rcases le_or_gt t (h.length - B) with hle | hlt
      · rw [hval t hle]
        have := hh.2 (B + t); change 0 ≤ hAt h (B + t) at this; omega
      · rw [hYh t ht, hsh]
        have hexact := hY_exact_pos y hy (s + (h.length : Fin n)) (B + t - h.length) (fun i hi => by
          have := hpos (h.length - B + i) (by omega) (by omega)
          rwa [hsh, show B + (h.length - B + i) = h.length + i by omega, Nat.cast_add,
            ← add_assoc] at this)
        rw [add_assoc, ← Nat.cast_add, show h.length + (B + t - h.length) = B + t by omega,
          wsum_shift, show h.length + (B + t - h.length) = B + t by omega,
          hW _ le_rfl, hAt_length, hh.1, hcp _ hP.1 le_rfl, hAt_length, hh.1] at hexact
        have := hU (B + t) (by omega)
        push_cast at hexact ⊢
        omega
    · intro t ht
      rw [hval t (by omega), hval _ le_rfl, show B + (h.length - B) = h.length by omega,
        hAt_length, hh.1]
      have := hpr (B + t) (by omega) (by omega)
      omega
  -- the dent hill is a hill of a bulge of the excursion
  set r := B1 + 1 + o' - B with hr
  have hrr : t0 + (r : Fin n) = s + ((B1 + 1 + o' : ℕ) : Fin n) := by
    rw [hsh, show B + r = B1 + 1 + o' by omega]
  have hseg : seg (bitsAt y t0 m) r (r + w.length) = w := by
    rw [seg_bitsAt y t0 m r _ (by omega), hrr]
    exact bitsAt_eq y _ w (bits_notseg y s h hbits (by omega) hw)
  obtain ⟨oE, hE', o'', hw', ho''⟩ := bulge_mem (bitsAt y t0 m) w hYd
    (by intro he; have := bitsAt_length y t0 m; rw [he] at this; simp at this; omega)
    (fun i h1 h2 => hYpr i h1 (by rwa [bitsAt_length] at h2))
    (hills_spec hDk hw).1 (hills_spec hDk hw).2 (hills_primitive hDk hw)
    (by rw [hpeak]; omega) hseg
    (by
      intro t ht1 ht2
      rw [hpeak] at ht2
      rw [hval r (by omega), hval t ht2, show B + r = B1 + 1 + o' by omega, hlev]
      have := lastDown_ceiling h hh.1 (by omega : 1 ≤ k+1) hkH (t := B + t) (by omega) (by omega)
      push_cast at this ⊢
      omega)
  obtain ⟨g, hg, hA, hB⟩ := child_transfer y hy t0 m h0 hYd (by omega) hYpr hE' hw' q hq
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hA, ho'', hrr]
  · rw [hB, ho'', hrr]

end Moving

end MMN.N8Copy
