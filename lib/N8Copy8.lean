import N8Copy7

/-! N8 step, S4b part 8: the mountain copy lemma (base cases of a stationary normal hill). -/

namespace MMN.N8Copy

open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem wsum_shift (y : Finset (Fin n)) (s : Fin n) (i k : ℕ) :
    wsum y (s + (i : Fin n)) k = wsum y s (i + k) - wsum y s i := by
  have := wsum_add y s i k; omega

/-- A mountain window `w` (the bits of `y` are `not w`), whose peak has positive carry, and after
whose start the `y`-walk stays `≤ 0` until a zero of the carry, is a hill of a dent of `y`. -/
theorem copy_mtn (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (w : List Bool)
    (hw : IsDyck w) (hne : w ≠ []) (hpr : ∀ i, 0 < i → i < w.length → 0 < hAt w i)
    (hbits : ∀ i < w.length, (s + (i : Fin n) ∈ y ↔ w.getD i false = false))
    (hpk : 0 < hY y (s + (peak w : Fin n)))
    (E : ℕ) (hE : w.length ≤ E) (hE0 : hY y (s + (E : Fin n)) = 0)
    (hU : ∀ j, j ≤ E → wsum y s j ≤ 0) (q : Gl) (hq : q ∈ gamma w) :
    ∃ g ∈ gliders y, g.A = q.A.map (fun a : ℕ => s + (a : Fin n)) ∧
      g.B = q.B.map (fun b : ℕ => s + (b : Fin n)) := by
  have hwl : 0 < w.length := List.length_pos_iff.mpr hne
  have hbn : ∀ i < (w.map not).length, (s + (i : Fin n) ∈ y ↔ (w.map not).getD i false = true) := by
    intro i hi
    rw [List.length_map] at hi
    rw [hbits i hi]
    simp [List.getD_eq_getElem?_getD, hi]
  have hW : ∀ j, j ≤ w.length → wsum y s j = - hAt w j := by
    intro j hj
    rw [wsum_eq_hAt y s (w.map not) hbn j (by simpa using hj), hAt_not]
  have hP := peak_spec w
  -- (1) the carry is positive along the window
  have hposw : ∀ i, i ≤ w.length → 0 < hY y (s + (i : Fin n)) := by
    intro i hi
    rcases Nat.lt_or_ge (peak w) i with hlt | hge
    · have hg := hY_ge_walk y hy (s + (peak w : Fin n)) (i - peak w)
      rw [wsum_shift, show peak w + (i - peak w) = i by omega, hW i hi, hW _ hP.1, hP.2,
        add_assoc, ← Nat.cast_add, show peak w + (i - peak w) = i by omega] at hg
      have := hAt_le_maxH w hi
      omega
    · by_contra hz
      have h0 : hY y (s + (i : Fin n)) = 0 := by omega
      have := hY_zero_of_min y hy (s + (i : Fin n)) h0 (peak w - i) (fun i' hi' => by
        rw [wsum_shift, wsum_shift, hW _ (by omega), hW _ (by omega), hW _ (by omega),
          show i + (peak w - i) = peak w by omega, hP.2]
        have := hAt_le_maxH w (t := i + i') (by omega)
        omega)
      rw [add_assoc, ← Nat.cast_add, show i + (peak w - i) = peak w by omega] at this
      omega
  -- (2) the excursion around `s`
  have hs0 : 0 < hY y s := by have := hposw 0 (by omega); simpa using this
  obtain ⟨d0, m, hd0, hdm, h0, hm0, hpos⟩ := excursion y hy s hs0
  have ht0s : s - (d0 : Fin n) + (d0 : Fin n) = s := by ring
  generalize s - (d0 : Fin n) = t0 at h0 hm0 hpos ht0s
  have hshift : ∀ k : ℕ, t0 + ((d0 + k : ℕ) : Fin n) = s + (k : Fin n) := by
    intro k; rw [Nat.cast_add, ← add_assoc, ht0s]
  have hwm : d0 + w.length < m := by
    by_contra hc
    have := hposw (m - d0) (by omega)
    rw [← hshift, show d0 + (m - d0) = m by omega] at this
    omega
  have hmE : m - d0 ≤ E := by
    by_contra hc
    have := hpos (d0 + E) (by omega) (by omega)
    rw [hshift] at this
    omega
  obtain ⟨hYd, hYpr, hYh⟩ := excursion_word y hy t0 m h0 hm0 (by omega) hpos
  -- heights after `s` do not exceed the height at `s`
  have hdom : ∀ t, d0 ≤ t → t ≤ (bitsAt y t0 m).length →
      hAt (bitsAt y t0 m) t ≤ hAt (bitsAt y t0 m) d0 := by
    intro t ht1 ht2
    rw [bitsAt_length] at ht2
    rw [hYh t ht2, hYh d0 (by omega), ht0s,
      show t = d0 + (t - d0) by omega, hshift]
    have hex := hY_exact_pos y hy s (t - d0) (fun i hi => by
      have := hpos (d0 + i) (by omega) (by omega); rwa [hshift] at this)
    have := hU (t - d0) (by omega)
    omega
  have hseg : seg (bitsAt y t0 m) d0 (d0 + w.length) = w.map not := by
    rw [seg_bitsAt y t0 m d0 _ (by omega), ht0s]
    have := bitsAt_eq y s (w.map not) hbn
    rwa [List.length_map] at this
  obtain ⟨oE, hE', o', hw', ho'⟩ := dent_mem (bitsAt y t0 m) w hYd
    (by intro h; have := bitsAt_length y t0 m; rw [h] at this; simp at this; omega)
    hw hne hpr (peak_le_of_dom _ (by rw [bitsAt_length]; omega) hdom)
    (by rw [bitsAt_length]; omega) hseg (fun t h1 h2 => hdom t h1 h2)
  obtain ⟨g, hg, hA, hB⟩ := child_transfer y hy t0 m h0 hYd (by omega) hYpr hE' hw' q hq
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hA, ho', ht0s]
  · rw [hB, ho', ht0s]

end MMN.N8Copy
