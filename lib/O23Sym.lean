import O23Count

/-! # O2/O3, part R0: reading symbol strings, and the push `1 0 -  ↦  - 1 0` at any position

Tools for `rel9_data` / `rel24_data`: the symbol at an offset after a prefix of the rotated
string, the symbol string of `sw q z` for an open block at `q`, and the speed-1 counts
(`cnt1 ≤ 2` from `v₂ < v₃`, `v₁ = 1` from `cnt1 ≥ 1`). -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- The symbol `i` places after a prefix `A` of the rotated string. -/
theorem read_after (w : Finset (Fin n)) (r : ℕ) (A X : List Sym) (he : (sym w).rotate r = A ++ X)
    (i : ℕ) (hi : i < X.length) :
    symAt w (((r + A.length : ℕ) : Fin n) + (i : Fin n)) = X[i] := by
  have h := symbol_get w r (A ++ X) he (A.length + i) (by simp; omega)
  have e : ((r + (A.length + i) : ℕ) : Fin n) = ((r + A.length : ℕ) : Fin n) + (i : Fin n) := by
    push_cast; ring
  rw [e] at h
  rw [h, List.getElem_append_right (by omega)]
  simp

theorem cast_ne (r j k : ℕ) (hj : j < n) (hk : k < n) (hjk : j ≠ k) :
    ((r + j : ℕ) : Fin n) ≠ ((r + k : ℕ) : Fin n) := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_natCast] at h'
  have := Nat.ModEq.add_left_cancel' r h'
  rw [Nat.ModEq, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at this
  exact hjk this

/-- Symbols of `sw q z` away from `q, q+1, q+2` are unchanged (open block at `q`). -/
theorem symAt_sw_far (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n) (q : Fin n)
    (h0 : q ∈ z) (h1 : q + 1 ∉ z) (h2 : q + 2 ∉ z) (h2f : q + 2 ∉ fac z) (p : Fin n)
    (p0 : p ≠ q) (p1 : p ≠ q + 1) (p2 : p ≠ q + 2) : symAt (sw q z) p = symAt z p := by
  have hf := fac_sw_open z hz hn q h0 h1 h2 h2f
  have e : q + 1 + 1 = q + 2 := by ring
  simp only [symAt, hf, mem_sw, e]
  rw [Equiv.swap_apply_of_ne_of_ne p0 p1, Equiv.swap_apply_of_ne_of_ne p1 p2]

/-- The pushed window: `- 1 0` at `q`. -/
theorem symAt_sw_near (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n) (q : Fin n)
    (h0 : q ∈ z) (h1 : q + 1 ∉ z) (h2 : q + 2 ∉ z) (h2f : q + 2 ∉ fac z) :
    symAt (sw q z) q = .free ∧ symAt (sw q z) (q + 1) = .one ∧ symAt (sw q z) (q + 2) = .zero := by
  have hf := fac_sw_open z hz hn q h0 h1 h2 h2f
  obtain ⟨d01, d02, d12, -, -, e11, -⟩ := shifts hn q
  have hdis := disjoint_fac z hz
  have h1f : q + 1 ∈ fac z := adjacent_ten z q h0 h1
  have a0 : q ∉ sw q z := by rw [mem_sw, Equiv.swap_apply_left]; exact h1
  have a0f : q ∉ fac (sw q z) := by
    rw [hf, mem_sw, e11, Equiv.swap_apply_of_ne_of_ne d01 d02]
    exact Finset.disjoint_left.mp hdis h0
  have a1 : q + 1 ∈ sw q z := by rw [mem_sw, Equiv.swap_apply_right]; exact h0
  have a2 : q + 2 ∉ sw q z := by
    rw [mem_sw, Equiv.swap_apply_of_ne_of_ne d02.symm d12.symm]; exact h2
  have a2f : q + 2 ∈ fac (sw q z) := by
    rw [hf, mem_sw, e11, Equiv.swap_apply_right]; exact h1f
  refine ⟨?_, ?_, ?_⟩ <;> simp [symAt, a0, a0f, a1, a2, a2f]

/-- The open block at `q` read from the string. -/
theorem open_of_string (z : Finset (Fin n)) (r : ℕ) (A B : List Sym)
    (hs : (sym z).rotate r = A ++ ([.one, .zero, .free] ++ B)) :
    ((r + A.length : ℕ) : Fin n) ∈ z ∧ ((r + A.length : ℕ) : Fin n) + 1 ∉ z ∧
      ((r + A.length : ℕ) : Fin n) + 2 ∉ z ∧ ((r + A.length : ℕ) : Fin n) + 2 ∉ fac z := by
  have g0 := read_after z r A _ hs 0 (by simp)
  have g1 := read_after z r A _ hs 1 (by simp)
  have g2 := read_after z r A _ hs 2 (by simp)
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at g0 g1 g2
  simp only [List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2
  exact ⟨one_of_symAt g0, (zero_of_symAt g1).1, (free_of_symAt g2).1, (free_of_symAt g2).2⟩

/-- The push of an open block at any position, on symbol strings. -/
theorem sym_sw_at (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n) (r : ℕ) (A B : List Sym)
    (hs : (sym z).rotate r = A ++ ([.one, .zero, .free] ++ B)) :
    (sym (sw ((r + A.length : ℕ) : Fin n) z)).rotate r = A ++ ([.free, .one, .zero] ++ B) := by
  set q : Fin n := ((r + A.length : ℕ) : Fin n) with hq
  obtain ⟨h0, h1, h2, h2f⟩ := open_of_string z r A B hs
  have hlen : A.length + 3 + B.length = n := by
    have := congrArg List.length hs; simp at this; omega
  obtain ⟨s0, s1, s2⟩ := symAt_sw_near z hz hn q h0 h1 h2 h2f
  have eq_i : ∀ i : ℕ, ((r + (A.length + i) : ℕ) : Fin n) = q + (i : Fin n) := by
    intro i; rw [hq]; push_cast; ring
  apply List.ext_getElem (by simp; omega)
  intro j hj1 hj2
  rw [← symbol_get (sw q z) r _ rfl j hj1]
  have hjn : j < n := by simpa using hj1
  by_cases hA : j < A.length
  · have hjo := symbol_get z r _ hs j (by simp; omega)
    rw [List.getElem_append_left hA] at hjo ⊢
    rw [← hjo]
    have ne : ∀ i : ℕ, i < 3 → ((r + j : ℕ) : Fin n) ≠ q + (i : Fin n) := fun i hi => by
      rw [← eq_i]; exact cast_ne r j _ hjn (by omega) (by omega)
    apply symAt_sw_far z hz hn q h0 h1 h2 h2f
    · simpa using ne 0 (by omega)
    · simpa using ne 1 (by omega)
    · simpa using ne 2 (by omega)
  · by_cases hB : A.length + 3 ≤ j
    · have ne : ∀ i : ℕ, i < 3 → ((r + j : ℕ) : Fin n) ≠ q + (i : Fin n) := fun i hi => by
        rw [← eq_i]; exact cast_ne r j _ hjn (by omega) (by omega)
      rw [symAt_sw_far z hz hn q h0 h1 h2 h2f _ (by simpa using ne 0 (by omega))
        (by simpa using ne 1 (by omega)) (by simpa using ne 2 (by omega)),
        symbol_get z r _ hs j (by simp; omega)]
      obtain ⟨k, rfl⟩ : ∃ k, j = A.length + (k + 3) := ⟨j - A.length - 3, by omega⟩
      simp [List.getElem_append]
    · obtain ⟨i, rfl⟩ : ∃ i, j = A.length + i := ⟨j - A.length, by omega⟩
      rw [eq_i, List.getElem_append_right (by omega)]
      have hi : i < 3 := by omega
      interval_cases i
      · simpa using s0
      · simpa using s1
      · simpa using s2

end MMN.O23
