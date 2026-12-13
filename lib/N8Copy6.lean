import N8Copy5

/-! N8 step, S4b part 6: the carry excursion around a point of positive carry, read as a
primitive Dyck word of `y`. -/

namespace MMN.N8Copy

open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- The leftmost peak is not after a point that dominates everything after it. -/
theorem peak_le_of_dom (l : List Bool) {d : ℕ} (hd : d ≤ l.length)
    (hdom : ∀ t, d ≤ t → t ≤ l.length → hAt l t ≤ hAt l d) : peak l ≤ d := by
  by_contra hc
  have hp := peak_spec l
  have h1 := hdom (peak l) (by omega) hp.1
  have h2 := hAt_le_maxH l hd
  exact peak_first l (by omega : d < peak l) (by omega)

/-- The bit word of `y` on a window. -/
def bitsAt (y : Finset (Fin n)) (t : Fin n) (m : ℕ) : List Bool :=
  (List.range m).map fun i : ℕ => decide (t + (i : Fin n) ∈ y)

theorem bitsAt_length (y : Finset (Fin n)) (t : Fin n) (m : ℕ) : (bitsAt y t m).length = m := by
  simp [bitsAt]

theorem bitsAt_getD (y : Finset (Fin n)) (t : Fin n) (m : ℕ) {i : ℕ} (hi : i < m) :
    (bitsAt y t m).getD i false = decide (t + (i : Fin n) ∈ y) := by
  simp [bitsAt, List.getD_eq_getElem?_getD, hi]

theorem bitsAt_bits (y : Finset (Fin n)) (t : Fin n) (m : ℕ) :
    ∀ i < (bitsAt y t m).length, (t + (i : Fin n) ∈ y ↔ (bitsAt y t m).getD i false = true) := by
  intro i hi
  rw [bitsAt_length] at hi
  rw [bitsAt_getD y t m hi]; simp

/-- The excursion of positive carry around `s`, as a primitive Dyck word starting at `s - d0`. -/
theorem excursion (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (hs : 0 < hY y s) :
    ∃ d0 m : ℕ, 1 ≤ d0 ∧ d0 < m ∧ hY y (s - (d0 : Fin n)) = 0 ∧
      hY y (s - (d0 : Fin n) + (m : Fin n)) = 0 ∧
      (∀ i, 0 < i → i < m → 0 < hY y (s - (d0 : Fin n) + (i : Fin n))) := by
  obtain ⟨c, hc⟩ := hY_zero_exists y hy
  have hex0 : ∃ d : ℕ, hY y (s - (d : Fin n)) = 0 :=
    ⟨(s - c).val, by rw [Fin.cast_val_eq_self]; simpa using hc⟩
  have hex1 : ∃ d : ℕ, hY y (s + (d : Fin n)) = 0 :=
    ⟨(c - s).val, by rw [Fin.cast_val_eq_self]; simpa using hc⟩
  set d0 := Nat.find hex0
  set d1 := Nat.find hex1
  have h0 : hY y (s - (d0 : Fin n)) = 0 := Nat.find_spec hex0
  have h1 : hY y (s + (d1 : Fin n)) = 0 := Nat.find_spec hex1
  have hd0 : 1 ≤ d0 := by
    by_contra hz
    have : d0 = 0 := by omega
    rw [this] at h0; simp at h0; omega
  have hd1 : 1 ≤ d1 := by
    by_contra hz
    have : d1 = 0 := by omega
    rw [this] at h1; simp at h1; omega
  refine ⟨d0, d0 + d1, hd0, by omega, h0, ?_, ?_⟩
  · rw [show s - (d0 : Fin n) + ((d0 + d1 : ℕ) : Fin n) = s + (d1 : Fin n) by push_cast; ring]
    exact h1
  · intro i hi1 hi2
    rcases Nat.lt_or_ge i d0 with hlt | hge
    · rw [fin_sub_add s d0 i hlt.le]
      have := Nat.find_min hex0 (show d0 - i < d0 by omega)
      omega
    · rw [show s - (d0 : Fin n) + (i : Fin n) = s + ((i - d0 : ℕ) : Fin n) by
        rw [Nat.cast_sub hge]; ring]
      rcases Nat.eq_zero_or_pos (i - d0) with he | hp
      · rw [he]; simpa using hs
      · have := Nat.find_min hex1 (show i - d0 < d1 by omega)
        omega

/-- The excursion word: a primitive Dyck word whose heights are the carry. -/
theorem excursion_word (y : Finset (Fin n)) (hy : 2 * y.card < n) (t : Fin n) (m : ℕ)
    (h0 : hY y t = 0) (hm : hY y (t + (m : Fin n)) = 0) (h2 : 2 ≤ m)
    (hpos : ∀ i, 0 < i → i < m → 0 < hY y (t + (i : Fin n))) :
    IsDyck (bitsAt y t m) ∧ (∀ i, 0 < i → i < m → 0 < hAt (bitsAt y t m) i) ∧
      ∀ j, j ≤ m → hAt (bitsAt y t m) j = hY y (t + (j : Fin n)) := by
  have hbits := bitsAt_bits y t m
  have hlen := bitsAt_length y t m
  -- the first step is up
  have ht0 : t ∈ y := by
    by_contra hn
    have := hY_succ y hy t
    rw [if_neg hn, h0] at this
    have h1 := hpos 1 (by omega) (by omega)
    simp only [Nat.cast_one] at h1
    omega
  have hex : ∀ j, j ≤ m → hAt (bitsAt y t m) j = hY y (t + (j : Fin n)) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · simp [h0]
    have hw := wsum_eq_hAt y t (bitsAt y t m) hbits j (by omega)
    have hsplit := wsum_add y t 1 (j - 1)
    rw [show 1 + (j - 1) = j by omega] at hsplit
    have hs1 : wsum y t 1 = 1 := by simp [wsum, sgn, ht0]
    have hc1 : hY y (t + 1) = 1 := by rw [hY_succ y hy, if_pos ht0, h0]
    have hexact := hY_exact_pos y hy (t + 1) (j - 1) (fun i hi => by
      have := hpos (1 + i) (by omega) (by omega)
      rwa [Nat.cast_add, Nat.cast_one, ← add_assoc] at this)
    rw [show t + 1 + ((j - 1 : ℕ) : Fin n) = t + (j : Fin n) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, hc1] at hexact
    rw [← hw, hsplit, hs1, hexact]
    simp only [Nat.cast_one]
  refine ⟨⟨?_, fun i => ?_⟩, fun i hi1 hi2 => ?_, hex⟩
  · have h := hAt_length (bitsAt y t m)
    rw [hlen, hex m le_rfl, hm] at h
    simpa using h.symm
  · change 0 ≤ hAt (bitsAt y t m) i
    rcases Nat.lt_or_ge m i with hlt | hge
    · have : hAt (bitsAt y t m) i = hAt (bitsAt y t m) m := by
        simp only [hAt, List.take_of_length_le (by omega : (bitsAt y t m).length ≤ i),
          List.take_of_length_le (by omega : (bitsAt y t m).length ≤ m)]
      rw [this, hex m le_rfl]; omega
    · rw [hex i hge]; omega
  · rw [hex i hi2.le]; exact_mod_cast hpos i hi1 hi2

end MMN.N8Copy
