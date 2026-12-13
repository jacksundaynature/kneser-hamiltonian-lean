import O23Rel24
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem nat_cast_ne (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    (i : Fin n) ≠ (j : Fin n) := by
  simpa using cast_ne 0 i j hi hj hij
theorem partner_core (z : Finset (Fin n)) (hz2 : 2 * z.card < n) (r : ℕ) (P R : List Sym)
    (d : ℕ) (hs : (sym z).rotate r = P ++ ([.one, .zero] ++ F d ++ [.free, .one, .zero, .free] ++ R))
    (h0 : ((r + P.length : ℕ) : Fin n) = 0) (hS : S1 z (sw 0 z) 0) :
    2 ≤ cnt1 z ∧ ∀ s z'' L, s ≠ 0 → Rm z s → PState z z'' s → cnt1 z = 2 → cnt1 z'' = 2 →
      Train z'' L → P.length + R.length = 0 := by
  have hlen : P.length + d + 6 + R.length = n := by
    have := congrArg List.length hs; simp [F] at this; omega
  have hn5 : 5 ≤ n := by omega
  set k : Fin n := ((d + 3 : ℕ) : Fin n) with hk
  have kv : ∀ i : ℕ, k + (i : Fin n) = ((d + 3 + i : ℕ) : Fin n) := by
    intro i; rw [hk]; push_cast; ring
  have hs' : (sym z).rotate r =
      (P ++ ([.one, .zero] ++ F d)) ++ ([.free, .one, .zero, .free] ++ R) := by
    rw [hs]; simp [List.append_assoc]
  have base : ((r + (P ++ ([Sym.one, .zero] ++ F d)).length : ℕ) : Fin n) = k - 1 := by
    have e : (P ++ ([Sym.one, .zero] ++ F d)).length = P.length + (d + 2) := by
      simp [F] <;> omega
    rw [e, ← add_assoc, Nat.cast_add, h0, zero_add, hk]; push_cast; ring
  have rq := fun (i : ℕ) (hi : i < ([Sym.free, .one, .zero, .free] ++ R).length) =>
    read_after z r _ _ hs' i hi
  simp only [base] at rq
  have rd : ∀ i : ℕ, (hi : i < 3) → symAt z (k + (i : Fin n)) =
      ([Sym.free, .one, .zero, .free] ++ R)[i + 1]'(by simp; omega) := fun i hi => by
    rw [← rq (i + 1) (by simp; omega)]; congr 1; push_cast; ring
  have hk0 : k ∈ z := one_of_symAt (by simpa using rd 0 (by omega))
  have hk1 : k + 1 ∉ z := (zero_of_symAt (by simpa using rd 1 (by omega))).1
  have hk2 : k + 2 ∉ z ∧ k + 2 ∉ fac z := free_of_symAt (by simpa using rd 2 (by omega))
  have hkm : k - 1 ∉ z ∧ k - 1 ∉ fac z := free_of_symAt (by simpa using rq 0 (by simp))
  have Bk : SlowBlock z 1 k := slow_after_free z hz2 k hkm.1 hkm.2 hk0 hk1
  obtain ⟨h0z, h1z, h2z, h2fz, -⟩ := hS
  have B0 := (slow_open z hz2 0 h0z h1z h2z h2fz).2
  have nk : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → (i : Fin n) ≠ k + (j : Fin n) := by
    intro i hi j hj; rw [kv]; exact nat_cast_ne i (d + 3 + j) (by omega) (by omega) (by omega)
  have n0k : (0 : Fin n) ≠ k := by simpa using nk 0 (by omega) 0 (by omega)
  refine ⟨cnt1_two_blocks z hz2 0 k B0 Bk n0k, fun s z'' L hs0 hRs hP hcz hc hT => ?_⟩
  obtain rfl : s = k := by
    by_contra hne
    have := cnt1_three z hz2 0 k s B0 Bk hRs.1 n0k (Ne.symm hs0) (Ne.symm hne)
    omega
  obtain rfl : z'' = sw k z := by
    rcases hP with ⟨-, -, -, -, h⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩
    exacts [h, (h hk0).elim, (hk2.1 h).elim]
  have hs2 : 2 * (sw k z).card < n := by rwa [card_sw]
  have hf := fac_sw_open z hz2 hn5 k hk0 hk1 hk2.1 hk2.2
  have e11 : k + 1 + 1 = k + 2 := by ring
  have far : ∀ i : ℕ, i < 3 → ((i : Fin n) ∈ sw k z ↔ (i : Fin n) ∈ z) ∧
      ((i : Fin n) ∈ fac (sw k z) ↔ (i : Fin n) ∈ fac z) := by
    intro i hi
    have a := nk i hi 0 (by omega)
    have b := nk i hi 1 (by omega)
    have c := nk i hi 2 (by omega)
    simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at a b c
    rw [hf, mem_sw, mem_sw, e11, Equiv.swap_apply_of_ne_of_ne a b,
      Equiv.swap_apply_of_ne_of_ne b c]
    simp
  have f0 := far 0 (by omega)
  have f1 := far 1 (by omega)
  have f2 := far 2 (by omega)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at f0 f1 f2
  have B0'' := (slow_open (sw k z) hs2 0 (f0.1.mpr h0z) (by rw [zero_add, f1.1]; simpa using h1z)
    (by rw [zero_add, f2.1]; simpa using h2z) (by rw [zero_add, f2.2]; simpa using h2fz)).2
  obtain ⟨n0, n1, n2⟩ := symAt_sw_near z hz2 hn5 k hk0 hk1 hk2.1 hk2.2
  have B1'' := slow_after_free (sw k z) hs2 (k + 1)
    (by rw [add_sub_cancel_right]; exact (free_of_symAt n0).1)
    (by rw [add_sub_cancel_right]; exact (free_of_symAt n0).2) (one_of_symAt n1)
    (by rw [e11]; exact (zero_of_symAt n2).1)
  have n01 : (0 : Fin n) ≠ k + 1 := by simpa using nk 0 (by omega) 1 (by omega)
  have only : ∀ b, SlowBlock (sw k z) 1 b → b = 0 ∨ b = k + 1 := by
    intro b hb
    by_contra hne
    push Not at hne
    have := cnt1_three (sw k z) hs2 0 (k + 1) b B0'' B1'' hb n01 (Ne.symm hne.1) (Ne.symm hne.2)
    omega
  obtain ⟨hL, hL2, -⟩ := hT
  have dL : L ≠ L + 2 := by simpa using shift_ne hn5 L 0 2 (by omega) (by omega) (by omega)
  rcases only L hL with rfl | rfl <;> rcases only _ hL2 with h | h
  · exact (dL h.symm).elim
  · exact (nat_cast_ne (n := n) 2 (d + 3 + 1) (by omega) (by omega) (by omega) (by rw [← kv]; simpa using h)).elim
  · rw [show k + 1 + 2 = k + ((3 : ℕ) : Fin n) by push_cast; ring, kv] at h
    have hv := congrArg Fin.val h
    rw [Fin.val_natCast, Fin.val_zero] at hv
    rcases Nat.lt_or_ge (d + 3 + 3) n with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at hv; omega
    · omega
  · exact (dL h.symm).elim
end MMN.O23
