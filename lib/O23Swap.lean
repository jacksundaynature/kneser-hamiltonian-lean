import N8Height

/-! # O2/O3, part W: adjacent transpositions and the factor map (glider-free, no N8 input)

`sw j w` exchanges the memberships of `j` and `j+1`. If two vertices differ by such an exchange,
their images under `fac` differ by an exchange at `j` or `j+1` (three cases W1–W3). This is the
whole content of the paper's Lemma 30 (push) for speed-1 gliders; the dynamics only decides which
case applies at each step (`O23Push.lean`). Model: `o23_check.py` (part W). -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- Exchange the memberships of `j` and `j + 1`. -/
def sw (j : Fin n) (w : Finset (Fin n)) : Finset (Fin n) :=
  w.map (Equiv.swap j (j + 1)).toEmbedding

/-- A periodic solution of the clipped recurrence is clipped somewhere: the full turn has sum
`2|y| - n < 0`. -/
theorem exists_clip (y : Finset (Fin n)) (hy : 2 * y.card < n) (K : Fin n → ℕ)
    (hK : ∀ p, K (p + 1) = if p ∈ y then K p + 1 else K p - 1) : ∃ p, p ∉ y ∧ K p = 0 := by
  by_contra hne
  push_neg at hne
  have step : ∀ p, (K (p + 1) : ℤ) = K p + sgn y p := by
    intro p
    rw [hK p]
    unfold sgn
    by_cases hp : p ∈ y
    · simp [hp]
    · have := hne p hp
      simp only [hp, if_false]
      omega
  have hd : ∀ d : ℕ, (K (0 + (d : Fin n)) : ℤ) = K 0 + wsum y 0 d := by
    intro d
    induction d with
    | zero => simp [wsum_zero]
    | succ d ih =>
      have he : (0 : Fin n) + ((d + 1 : ℕ) : Fin n) = (0 + (d : Fin n)) + 1 := by push_cast; ring
      rw [he, step, ih, wsum_succ]
      ring
  have h := hd n
  rw [wsum_full, Fin.natCast_self, add_zero] at h
  omega

/-- U. `hY` is the only periodic solution of the clipped height recurrence. -/
theorem hY_unique (y : Finset (Fin n)) (hy : 2 * y.card < n) (H : Fin n → ℕ)
    (hH : ∀ p, H (p + 1) = if p ∈ y then H p + 1 else H p - 1) : ∀ i, H i = hY y i := by
  have hG := hY_succ y hy
  obtain ⟨p0, -, hp0⟩ := exists_clip y hy (fun p => max (H p) (hY y p)) (by
    intro p
    simp only [hH p, hG p]
    split_ifs <;> omega)
  have hm : ∀ m : ℕ, H (p0 + (m : Fin n)) = hY y (p0 + (m : Fin n)) := by
    intro m
    induction m with
    | zero => simp only [Nat.cast_zero, add_zero]; omega
    | succ m ih =>
      have he : p0 + ((m + 1 : ℕ) : Fin n) = (p0 + (m : Fin n)) + 1 := by push_cast; ring
      rw [he, hH, hG, ih]
  intro i
  have h := hm (i - p0).val
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at h

/-- Matched zeros are the non-elements at positive height. -/
theorem mem_fac_iff (y : Finset (Fin n)) (hy : 2 * y.card < n) (p : Fin n) :
    p ∈ fac y ↔ p ∉ y ∧ 0 < hY y p := by
  constructor
  · intro h
    have hp : p ∉ y := fun hp => Finset.disjoint_left.mp (disjoint_fac y hy) hp h
    exact ⟨hp, (mem_fac_iff_hY_pos y hy p hp).mp h⟩
  · rintro ⟨hp, h⟩
    exact (mem_fac_iff_hY_pos y hy p hp).mpr h

theorem mem_sw (j i : Fin n) (w : Finset (Fin n)) : i ∈ sw j w ↔ Equiv.swap j (j + 1) i ∈ w := by
  simp [sw, Finset.mem_map_equiv, Equiv.symm_swap]

theorem card_sw (j : Fin n) (w : Finset (Fin n)) : (sw j w).card = w.card := by
  simp [sw]

/-- The matched zeros of `w'` from any solution of its height recurrence. -/
theorem fac_char (w' : Finset (Fin n)) (hw' : 2 * w'.card < n) (H : Fin n → ℕ)
    (hH : ∀ p, H (p + 1) = if p ∈ w' then H p + 1 else H p - 1) (i : Fin n) :
    i ∈ fac w' ↔ i ∉ w' ∧ 0 < H i := by
  rw [mem_fac_iff w' hw', hY_unique w' hw' H hH i]

/-- Small shifts are distinct. -/
theorem shift_ne (hn : 5 ≤ n) (j : Fin n) (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) (hab : a ≠ b) :
    j + (a : Fin n) ≠ j + (b : Fin n) := by
  intro h
  have h' := congrArg Fin.val (add_left_cancel h)
  simp only [Fin.val_natCast] at h'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  exact hab h'

theorem shifts (hn : 5 ≤ n) (j : Fin n) :
    j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 1 ≠ j + 2 ∧ j + 1 ≠ j + 3 ∧ j + 2 ≠ j + 3 ∧ j + 1 + 1 = j + 2 ∧
      j + 2 + 1 = j + 3 := by
  refine ⟨by simpa using shift_ne hn j 0 1 (by omega) (by omega) (by omega),
    by simpa using shift_ne hn j 0 2 (by omega) (by omega) (by omega),
    by simpa using shift_ne hn j 1 2 (by omega) (by omega) (by omega),
    by simpa using shift_ne hn j 1 3 (by omega) (by omega) (by omega),
    by simpa using shift_ne hn j 2 3 (by omega) (by omega) (by omega), by ring, by ring⟩

/-- W1. `1 0 -` at `j` (open): the image pair is exchanged at `j + 1`. -/
theorem fac_sw_open (w : Finset (Fin n)) (hw : 2 * w.card < n) (hn : 5 ≤ n) (j : Fin n)
    (h0 : j ∈ w) (h1 : j + 1 ∉ w) (h2 : j + 2 ∉ w) (h2f : j + 2 ∉ fac w) :
    fac (sw j w) = sw (j + 1) (fac w) := by
  obtain ⟨d01, d02, d12, d13, d23, e11, e21⟩ := shifts hn j
  have hG := hY_succ w hw
  have hw' : 2 * (sw j w).card < n := by rw [card_sw]; exact hw
  have y2 : hY w (j + 2) = 0 := by
    by_contra h
    exact h2f ((mem_fac_iff w hw _).mpr ⟨h2, by omega⟩)
  have y1 : hY w (j + 2) = hY w (j + 1) - 1 := by rw [← e11, hG]; simp [h1]
  have y0 : hY w (j + 1) = hY w j + 1 := by rw [hG]; simp [h0]
  have y3 : hY w (j + 3) = 0 := by rw [← e21, hG]; simp [h2, y2]
  let H : Fin n → ℕ := fun i => if i = j + 1 then 0 else if i = j + 2 then 1 else hY w i
  have n01 := d01.symm; have n02 := d02.symm; have n12 := d12.symm
  have n13 := d13.symm; have n23 := d23.symm
  have hrec : ∀ p, H (p + 1) = if p ∈ sw j w then H p + 1 else H p - 1 := by
    intro p
    simp only [H, mem_sw]
    by_cases hp0 : p = j
    · subst hp0
      simp only [Equiv.swap_apply_left, h1, if_false, if_true, d01, d02, y0]
      omega
    by_cases hp1 : p = j + 1
    · subst hp1
      simp only [Equiv.swap_apply_right, h0, e11, n12, if_true, if_false]
    by_cases hp2 : p = j + 2
    · subst hp2
      rw [Equiv.swap_apply_of_ne_of_ne d02.symm d12.symm, e21]
      simp only [h2, n13, n23, n12, y3, if_true, if_false]
    · have hq1 : p + 1 ≠ j + 1 := fun h => hp0 (add_right_cancel h)
      have hq2 : p + 1 ≠ j + 2 := fun h => hp1 (add_right_cancel (h.trans e11.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hp0 hp1]
      simp only [hq1, hq2, hp1, hp2, if_false]
      exact hG p
  ext i
  rw [fac_char _ hw' H hrec, mem_sw, mem_sw, mem_fac_iff w hw]
  simp only [H]
  by_cases hi1 : i = j + 1
  · subst hi1
    rw [← e11, Equiv.swap_apply_left, e11]
    simp only [Equiv.swap_apply_right, h0, if_true, n12, if_false, y2]
    simp
  by_cases hi2 : i = j + 2
  · subst hi2
    rw [← e11, Equiv.swap_apply_right, e11, Equiv.swap_apply_of_ne_of_ne d02.symm d12.symm]
    simp only [h1, h2, n12, if_true, if_false, y0, not_false_eq_true, true_and]
    omega
  by_cases hi0 : i = j
  · subst hi0
    rw [← e11, Equiv.swap_apply_of_ne_of_ne d01 (e11 ▸ d02), Equiv.swap_apply_left, e11]
    have y00 : hY w i = 0 := by omega
    simp only [h0, h1, d01, d02, if_false, y00, not_true_eq_false, false_and, lt_irrefl, and_false]
  · rw [← e11, Equiv.swap_apply_of_ne_of_ne hi1 (e11 ▸ hi2), Equiv.swap_apply_of_ne_of_ne hi0 hi1, e11]
    simp only [hi1, hi2, if_false]

/-- W2. `1 0` at `j` above height 0: the image pair is exchanged at `j`. -/
theorem fac_sw_high (w : Finset (Fin n)) (hw : 2 * w.card < n) (hn : 5 ≤ n) (j : Fin n)
    (h0 : j ∈ w) (h1 : j + 1 ∉ w) (hh : 0 < hY w j) :
    fac (sw j w) = sw j (fac w) := by
  obtain ⟨d01, d02, d12, -, -, e11, -⟩ := shifts hn j
  have n01 := d01.symm; have n12 := d12.symm
  have hG := hY_succ w hw
  have hw' : 2 * (sw j w).card < n := by rw [card_sw]; exact hw
  have y0 : hY w (j + 1) = hY w j + 1 := by rw [hG]; simp [h0]
  have y1 : hY w (j + 2) = hY w (j + 1) - 1 := by rw [← e11, hG]; simp [h1]
  let H : Fin n → ℕ := fun i => if i = j + 1 then hY w j - 1 else hY w i
  have hrec : ∀ p, H (p + 1) = if p ∈ sw j w then H p + 1 else H p - 1 := by
    intro p
    simp only [H, mem_sw]
    by_cases hp0 : p = j
    · subst hp0
      simp only [Equiv.swap_apply_left, h1, if_false, if_true, d01]
    by_cases hp1 : p = j + 1
    · subst hp1
      simp only [Equiv.swap_apply_right, h0, e11, n12, if_true, if_false]
      omega
    · have hq1 : p + 1 ≠ j + 1 := fun h => hp0 (add_right_cancel h)
      rw [Equiv.swap_apply_of_ne_of_ne hp0 hp1]
      simp only [hq1, hp1, if_false]
      exact hG p
  ext i
  rw [fac_char _ hw' H hrec, mem_sw, mem_sw, mem_fac_iff w hw]
  simp only [H]
  by_cases hi0 : i = j
  · subst hi0
    simp only [Equiv.swap_apply_left, h1, d01, if_false, y0, not_false_eq_true, true_and]
    omega
  by_cases hi1 : i = j + 1
  · subst hi1
    simp only [Equiv.swap_apply_right, h0, not_true_eq_false, false_and]
  · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
    simp only [hi1, if_false]

/-- W3. matched `0 1` at `j`: the image pair is exchanged at `j`. -/
theorem fac_sw_valley (w : Finset (Fin n)) (hw : 2 * w.card < n) (hn : 5 ≤ n) (j : Fin n)
    (h0 : j ∈ fac w) (h1 : j + 1 ∈ w) :
    fac (sw j w) = sw j (fac w) := by
  obtain ⟨d01, d02, d12, -, -, e11, -⟩ := shifts hn j
  have n01 := d01.symm; have n12 := d12.symm
  obtain ⟨hj, hh⟩ := (mem_fac_iff w hw j).mp h0
  have hG := hY_succ w hw
  have hw' : 2 * (sw j w).card < n := by rw [card_sw]; exact hw
  have y0 : hY w (j + 1) = hY w j - 1 := by rw [hG]; simp [hj]
  have y1 : hY w (j + 2) = hY w (j + 1) + 1 := by rw [← e11, hG]; simp [h1]
  let H : Fin n → ℕ := fun i => if i = j + 1 then hY w j + 1 else hY w i
  have hrec : ∀ p, H (p + 1) = if p ∈ sw j w then H p + 1 else H p - 1 := by
    intro p
    simp only [H, mem_sw]
    by_cases hp0 : p = j
    · subst hp0
      simp only [Equiv.swap_apply_left, h1, if_false, if_true, d01]
    by_cases hp1 : p = j + 1
    · subst hp1
      simp only [Equiv.swap_apply_right, hj, e11, n12, if_true, if_false]
      omega
    · have hq1 : p + 1 ≠ j + 1 := fun h => hp0 (add_right_cancel h)
      rw [Equiv.swap_apply_of_ne_of_ne hp0 hp1]
      simp only [hq1, hp1, if_false]
      exact hG p
  ext i
  rw [fac_char _ hw' H hrec, mem_sw, mem_sw, mem_fac_iff w hw]
  simp only [H]
  by_cases hi0 : i = j
  · subst hi0
    simp only [Equiv.swap_apply_left, h1, not_true_eq_false, false_and]
  by_cases hi1 : i = j + 1
  · subst hi1
    simp only [Equiv.swap_apply_right, hj, if_true, not_false_eq_true, true_and]
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
    simp only [hi1, if_false]

end MMN.O23
