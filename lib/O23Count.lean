import O23Cover
import N8BaseMountain

/-! # O2/O3, part H3: speed-1 blocks visible at the hit vertex

A ground-level hill `1 0` (height `0` at its `1`) is a speed-1 block (`baseMountain_slowBlock`).
The open block at the hit, and the isolated `1 0` of `X₉` / `W10`, are such hills. -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- Two distinct speed-1 blocks give two speed-1 gliders. -/
theorem cnt1_two_blocks (w : Finset (Fin n)) (hw : 2 * w.card < n) (a b : Fin n)
    (ha : SlowBlock w 1 a) (hb : SlowBlock w 1 b) (hab : a ≠ b) : 2 ≤ cnt1 w := by
  have h0 := MMN.Glider.gliders_VW w hw 0
  have h1 := MMN.Glider.gliders_VW w hw 1
  have split : ∀ l : List (MMN.Glider.GlV n), (l.filter fun g => decide (0 < g.speed)).length =
      (l.filter fun g => decide (1 < g.speed)).length +
        (l.filter fun g => decide (g.speed = 1)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih =>
      simp only [List.filter_cons]
      rcases Nat.lt_trichotomy g.speed 1 with h | h | h
      · have : ¬ 0 < g.speed := by omega
        simp [this, show ¬ 1 < g.speed by omega, show g.speed ≠ 1 by omega, ih]
      · simp [h, ih]; omega
      · simp [show 0 < g.speed by omega, h, show g.speed ≠ 1 by omega, ih]; omega
  have hsplit := split (MMN.Glider.gliders w)
  set G := MMN.Glider.gliders w
  have key : ∀ t, SlowBlock w 1 t → ∃ g ∈ G.filter (fun g => decide (g.speed = 1)), g.A = [t] := by
    rintro t ⟨g, hg, hs, hA, -⟩
    exact ⟨g, List.mem_filter.mpr ⟨hg, by simp [hs]⟩, by rw [hA]; simp⟩
  obtain ⟨ga, hga, hAa⟩ := key a ha
  obtain ⟨gb, hgb, hAb⟩ := key b hb
  have hne : ga ≠ gb := by
    intro he
    rw [he, hAb] at hAa
    exact hab (List.head_eq_of_cons_eq hAa).symm
  have hnd : [ga, gb].Nodup := by simp [hne]
  have hsub : [ga, gb] ⊆ G.filter (fun g => decide (g.speed = 1)) := by
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> assumption
  have hle := hnd.length_le_of_subset hsub
  simp only [List.length_cons, List.length_nil] at hle
  have e0 : (0 : ℕ) + 1 = 1 := rfl
  have e1 : (1 : ℕ) + 1 = 2 := rfl
  rw [e0] at h0
  rw [e1] at h1
  unfold cnt1
  rw [← h0, ← h1]
  omega

/-- A ground-level hill after a free symbol is a speed-1 block. -/
theorem slow_after_free (w : Finset (Fin n)) (hw : 2 * w.card < n) (b : Fin n)
    (hf : b - 1 ∉ w) (hff : b - 1 ∉ fac w) (h0 : b ∈ w) (h1 : b + 1 ∉ w) : SlowBlock w 1 b := by
  have hz : hY w (b - 1) = 0 := by
    by_contra h
    exact hff ((mem_fac_iff_hY_pos w hw _ hf).mpr (Nat.pos_of_ne_zero h))
  have hb : hY w b = 0 := by
    have := hY_succ w hw (b - 1)
    rw [sub_add_cancel, if_neg hf, hz] at this
    exact this
  apply baseMountain_slowBlock w hw 1 one_pos b hb
  · intro j hj; interval_cases j; simpa using h0
  · intro j hj; interval_cases j; simpa using h1

/-- An open `1 0 -` sits at height `0`, hence is a speed-1 block. -/
theorem slow_open (w : Finset (Fin n)) (hw : 2 * w.card < n) (b : Fin n) (h0 : b ∈ w)
    (h1 : b + 1 ∉ w) (h2 : b + 2 ∉ w) (h2f : b + 2 ∉ fac w) : hY w b = 0 ∧ SlowBlock w 1 b := by
  have hz : hY w (b + 2) = 0 := by
    by_contra h
    exact h2f ((mem_fac_iff_hY_pos w hw _ h2).mpr (Nat.pos_of_ne_zero h))
  have e : b + 1 + 1 = b + 2 := by ring
  have hb : hY w b = 0 := by
    have s1 := hY_succ w hw b
    have s2 := hY_succ w hw (b + 1)
    rw [if_pos h0] at s1
    rw [if_neg h1, s1, e] at s2
    omega
  refine ⟨hb, baseMountain_slowBlock w hw 1 one_pos b hb ?_ ?_⟩
  · intro j hj; interval_cases j; simpa using h0
  · intro j hj; interval_cases j; simpa using h1

/-- Reading a symbol at an offset from the hit position. -/
theorem sym_read (x : Finset (Fin n)) (r m : ℕ) (L : List Sym) (he : (sym x).rotate r = L)
    (h0 : ((r + m : ℕ) : Fin n) = 0) (k : ℕ) (hk : m + k < L.length) :
    symAt x (k : Fin n) = L[m + k] := by
  rw [← symbol_get x r L he (m + k) hk]
  congr 1
  rw [← add_assoc, Nat.cast_add (r + m), h0, zero_add]

theorem free_of_symAt {x : Finset (Fin n)} {j : Fin n} (h : symAt x j = .free) :
    j ∉ x ∧ j ∉ fac x := by
  unfold symAt at h
  split_ifs at h with h1 h2
  exact ⟨h1, h2⟩

theorem one_of_symAt {x : Finset (Fin n)} {j : Fin n} (h : symAt x j = .one) : j ∈ x := by
  unfold symAt at h
  split_ifs at h with h1 h2
  exact h1

theorem zero_of_symAt {x : Finset (Fin n)} {j : Fin n} (h : symAt x j = .zero) :
    j ∉ x ∧ j ∈ fac x := by
  unfold symAt at h
  split_ifs at h with h1 h2
  exact ⟨h1, h2⟩

theorem sym_read_app (x : Finset (Fin n)) (r m : ℕ) (A B : List Sym)
    (he : (sym x).rotate r = A ++ B) (h0 : ((r + m : ℕ) : Fin n) = 0) (k k' : ℕ)
    (hkk : m + k = A.length + k') (hk' : k' < B.length) : symAt x (k : Fin n) = B[k'] := by
  rw [sym_read x r m (A ++ B) he h0 k (by simp; omega)]
  simp only [hkk]
  rw [List.getElem_append_right (by omega)]
  simp

theorem sw_zero_facts (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n)
    (hS : S1 z (sw 0 z) 0) (h3 : (3 : Fin n) ∉ z) (h3f : (3 : Fin n) ∉ fac z) :
    (0 : Fin n) ∉ sw 0 z ∧ (0 : Fin n) ∉ fac (sw 0 z) ∧ (3 : Fin n) ∉ sw 0 z ∧
      (3 : Fin n) ∉ fac (sw 0 z) ∧ SlowBlock (sw 0 z) 1 1 := by
  obtain ⟨h0, h1, h2, h2f, -⟩ := hS
  have h1' : (1 : Fin n) ∉ z := by simpa using h1
  have hf : fac (sw 0 z) = sw 1 (fac z) := by
    simpa using fac_sw_open z hz hn 0 h0 h1 h2 h2f
  obtain ⟨d01, d02, d12, d13, d23, -, -⟩ := shifts hn 0
  simp only [zero_add] at d01 d02 d12 d13 d23
  have e11 : (1 : Fin n) + 1 = 2 := by ring
  have e12 : (1 : Fin n) + 2 = 3 := by ring
  have d03 : (0 : Fin n) ≠ 3 := by
    simpa using shift_ne hn 0 0 3 (by omega) (by omega) (by omega)
  have hdis := disjoint_fac z hz
  have a0 : (0 : Fin n) ∉ sw 0 z := by rw [mem_sw, zero_add, Equiv.swap_apply_left]; exact h1'
  have a0f : (0 : Fin n) ∉ fac (sw 0 z) := by
    rw [hf, mem_sw, e11, Equiv.swap_apply_of_ne_of_ne d01 d02]
    exact Finset.disjoint_left.mp hdis h0
  have a3 : (3 : Fin n) ∉ sw 0 z := by
    rw [mem_sw, zero_add, Equiv.swap_apply_of_ne_of_ne d03.symm d13.symm]; exact h3
  have a3f : (3 : Fin n) ∉ fac (sw 0 z) := by
    rw [hf, mem_sw, e11, Equiv.swap_apply_of_ne_of_ne d13.symm d23.symm]; exact h3f
  have a1 : (1 : Fin n) ∈ sw 0 z := by rw [mem_sw, zero_add, Equiv.swap_apply_right]; exact h0
  have a2 : (1 : Fin n) + 1 ∉ sw 0 z := by
    rw [e11, mem_sw, zero_add, Equiv.swap_apply_of_ne_of_ne d02.symm d12.symm]; simpa using h2
  have hz' : 2 * (sw 0 z).card < n := by rw [card_sw]; exact hz
  refine ⟨a0, a0f, a3, a3f, (slow_open _ hz' 1 a1 a2 ?_ ?_).2⟩
  · rw [e12]; exact a3
  · rw [e12]; exact a3f

end MMN.O23
