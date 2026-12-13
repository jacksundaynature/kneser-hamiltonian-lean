import O23Cover
import N8BaseMountain
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem cnt1_two_blocks (w : Finset (Fin n)) (hw : 2 * w.card < n) (a b : Fin n)
    (ha : SlowBlock w 1 a) (hb : SlowBlock w 1 b) (hab : a ≠ b) : 2 ≤ cnt1 w :=
  cnt1_ge w hw [a, b] (by simp [hab]) (by simp [ha, hb])
theorem slow_after_free (w : Finset (Fin n)) (hw : 2 * w.card < n) (b : Fin n)
    (hf : b - 1 ∉ w) (hff : b - 1 ∉ fac w) (h0 : b ∈ w) (h1 : b + 1 ∉ w) : SlowBlock w 1 b := by
  have hz : hY w (b - 1) = 0 :=
    Nat.eq_zero_of_not_pos fun h => hff ((mem_fac_iff_hY_pos w hw _ hf).mpr h)
  have := hY_succ w hw (b - 1)
  rw [sub_add_cancel, if_neg hf, hz] at this
  exact baseMountain_slowBlock w hw 1 one_pos b this (by simpa using h0) (by simpa using h1)
theorem slow_open (w : Finset (Fin n)) (hw : 2 * w.card < n) (b : Fin n) (h0 : b ∈ w)
    (h1 : b + 1 ∉ w) (h2 : b + 2 ∉ w) (h2f : b + 2 ∉ fac w) : hY w b = 0 ∧ SlowBlock w 1 b := by
  have hz : hY w (b + 2) = 0 :=
    Nat.eq_zero_of_not_pos fun h => h2f ((mem_fac_iff_hY_pos w hw _ h2).mpr h)
  have s1 := hY_succ w hw b
  have s2 := hY_succ w hw (b + 1)
  rw [if_pos h0] at s1
  rw [if_neg h1, s1, show b + 1 + 1 = b + 2 by ring] at s2
  have hb : hY w b = 0 := by omega
  exact ⟨hb, baseMountain_slowBlock w hw 1 one_pos b hb (by simpa using h0) (by simpa using h1)⟩
theorem sym_read_app (x : Finset (Fin n)) (r m : ℕ) (A B : List Sym)
    (he : (sym x).rotate r = A ++ B) (h0 : ((r + m : ℕ) : Fin n) = 0) (k k' : ℕ)
    (hkk : m + k = A.length + k') (hk' : k' < B.length) : symAt x (k : Fin n) = B[k'] := by
  rw [← zero_add (k : Fin n), ← h0, ← Nat.cast_add, add_assoc,
    symbol_get x r _ he _ (by simp; omega)]
  simp only [hkk]
  rw [List.getElem_append_right (by omega)]
  simp
theorem sw_zero_facts (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n)
    (hS : S1 z (sw 0 z) 0) (h3 : (3 : Fin n) ∉ z) (h3f : (3 : Fin n) ∉ fac z) :
    (0 : Fin n) ∉ sw 0 z ∧ (0 : Fin n) ∉ fac (sw 0 z) ∧ (3 : Fin n) ∉ sw 0 z ∧
      (3 : Fin n) ∉ fac (sw 0 z) ∧ SlowBlock (sw 0 z) 1 1 := by
  obtain ⟨h0, h1, h2, h2f, -⟩ := hS
  obtain ⟨s0, s1, s2⟩ := symAt_sw_near z hz hn 0 h0 h1 h2 h2f
  have s3 := symAt_sw_far z hz hn 0 h0 h1 h2 h2f 3
    (by simpa using shift_ne hn 0 3 0 (by omega) (by omega) (by omega))
    (by simpa using shift_ne hn 0 3 1 (by omega) (by omega) (by omega))
    (by simpa using shift_ne hn 0 3 2 (by omega) (by omega) (by omega))
  rw [show symAt z 3 = .free by simp [symAt, h3, h3f]] at s3
  have e : (1 : Fin n) + 2 = 3 := by ring
  refine ⟨(free_of_symAt s0).1, (free_of_symAt s0).2, (free_of_symAt s3).1, (free_of_symAt s3).2,
    (slow_open _ (by rwa [card_sw]) 1 (by simpa using one_of_symAt s1) ?_ (by rw [e]; exact
      (free_of_symAt s3).1) (by rw [e]; exact (free_of_symAt s3).2)).2⟩
  rw [one_add_one_eq_two]
  simpa using (zero_of_symAt s2).1
end MMN.O23
