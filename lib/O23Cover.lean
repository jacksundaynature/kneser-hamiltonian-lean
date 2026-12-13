import O23Rules

/-! # O2/O3, part H1: coverage at the hit vertex

At the hit vertex `z` the tracked speed-1 block is open at `0` (`1 0 -` with the `-` free).
Coverage (T10.5) puts `z` in some `X_i`; for speed `1` the even rules `2, 3` are impossible, and
`X₄` happens exactly when all free symbols follow the block, in which case the pushed vertex
`sw 0 z` lies in `X₁`. -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem fin_ne_of_val (hn : 5 ≤ n) (k : Fin n) (hk : 3 ≤ k.val) : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 := by
  have v1 : ((1 : Fin n) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have v2 : ((2 : Fin n) : ℕ) = 2 := by
    rw [show (2 : Fin n) = ((2 : ℕ) : Fin n) by simp, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, Fin.val_zero] at hk; omega
  · rw [h, v1] at hk; omega
  · rw [h, v2] at hk; omega

/-- The symbol string of the pushed vertex: `1 0 -` becomes `- 1 0`. -/
theorem sym_sw_open (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n) (h0 : (0 : Fin n) ∈ z)
    (h1 : (1 : Fin n) ∉ z) (h2 : (2 : Fin n) ∉ z) (h2f : (2 : Fin n) ∉ fac z) (L : List Sym)
    (hs : sym z = [.one, .zero, .free] ++ L) : sym (sw 0 z) = [.free, .one, .zero] ++ L := by
  have hf : fac (sw 0 z) = sw 1 (fac z) := by
    simpa using fac_sw_open z hz hn 0 h0 (by simpa using h1) (by simpa using h2) (by simpa using h2f)
  have hdis := disjoint_fac z hz
  have h1f : (1 : Fin n) ∈ fac z := by simpa using adjacent_ten z 0 h0 (by simpa using h1)
  have hlen : L.length + 3 = n := by
    have := congrArg List.length hs; simp at this; omega
  obtain ⟨d01, d02, d12, -, -, -, e21⟩ := shifts hn 0
  simp only [zero_add] at d01 d02 d12 e21
  have e11 : (1 : Fin n) + 1 = 2 := by ring
  have v1 : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have v2 : ((2 : Fin n) : ℕ) = 2 := by
    rw [show (2 : Fin n) = ((2 : ℕ) : Fin n) by simp, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  apply List.ext_getElem?
  intro k
  have gs : ∀ x : Finset (Fin n),
      (sym x)[k]? = if h : k < n then some (symAt x ⟨k, h⟩) else none := by
    intro x; simp [sym, List.getElem?_ofFn]
  by_cases hkn : k < n
  · rw [gs, dif_pos hkn]
    by_cases hk3 : 3 ≤ k
    · obtain ⟨n0, n1, n2⟩ := fin_ne_of_val hn ⟨k, hkn⟩ hk3
      have hsame : symAt (sw 0 z) ⟨k, hkn⟩ = symAt z ⟨k, hkn⟩ := by
        simp only [symAt, hf, mem_sw, zero_add, e11]
        rw [Equiv.swap_apply_of_ne_of_ne n0 n1, Equiv.swap_apply_of_ne_of_ne n1 n2]
      have h' : some (symAt z ⟨k, hkn⟩) = (sym z)[k]? := by rw [gs, dif_pos hkn]
      rw [hsame, h', hs, List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      simp
    · interval_cases k
      · have e : (⟨0, hkn⟩ : Fin n) = 0 := rfl
        have a1 : (0 : Fin n) ∉ sw 0 z := by
          rw [mem_sw, zero_add, Equiv.swap_apply_left]; exact h1
        have a2 : (0 : Fin n) ∉ fac (sw 0 z) := by
          rw [hf, mem_sw, e11, Equiv.swap_apply_of_ne_of_ne d01 d02]
          exact Finset.disjoint_left.mp hdis h0
        rw [e]; simp [symAt, a1, a2]
      · have e : (⟨1, hkn⟩ : Fin n) = 1 := Fin.ext v1.symm
        have a1 : (1 : Fin n) ∈ sw 0 z := by
          rw [mem_sw, zero_add, Equiv.swap_apply_right]; exact h0
        rw [e]; simp [symAt, a1]
      · have e : (⟨2, hkn⟩ : Fin n) = 2 := Fin.ext v2.symm
        have a1 : (2 : Fin n) ∉ sw 0 z := by
          rw [mem_sw, zero_add, Equiv.swap_apply_of_ne_of_ne d02.symm d12.symm]; exact h2
        have a2 : (2 : Fin n) ∈ fac (sw 0 z) := by
          rw [hf, mem_sw, e11, Equiv.swap_apply_right]; exact h1f
        rw [e]; simp [symAt, a1, a2]
  · rw [gs, dif_neg hkn, eq_comm, List.getElem?_eq_none (by simp; omega)]

/-- H1. Coverage at the hit vertex, with the single-block case read off. -/
theorem hit_cover (z z' : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (h5 : 5 ≤ n) (hv : v1 z = 1)
    (hnu : 2 ≤ nuV z) (hS : S1 z z' 0) :
    (Pat 4 0 z ∧ Pat 1 0 z') ∨ Pat 5 0 z ∨ Pat 6 0 z ∨ Pat 7 0 z ∨ Pat 8 0 z ∨ Pat 9 0 z := by
  obtain ⟨h0, h1, h2, h2f, rfl⟩ := hS
  have hz : 2 * z.card < n := by omega
  have hvv : vv z 1 = 1 := by rw [vv_one_of_nonempty z hz ⟨0, h0⟩]; exact hv
  have h1' : (1 : Fin n) ∉ z := by simpa using h1
  have h2' : (2 : Fin n) ∉ z := by simpa using h2
  have h2f' : (2 : Fin n) ∉ fac z := by simpa using h2f
  have hA : ∀ j : ℕ, j < 1 → (0 : Fin n) + (j : Fin n) ∈ z := fun j hj => by
    interval_cases j; simpa using h0
  have hB : ∀ j : ℕ, j < 1 → (0 : Fin n) + ((1 + j : ℕ) : Fin n) ∉ z := fun j hj => by
    interval_cases j; simpa using h1'
  have hC : (0 : Fin n) + ((2 * 1 : ℕ) : Fin n) ∉ z := by simpa using h2'
  have hD : (0 : Fin n) + ((2 * 1 : ℕ) : Fin n) ∉ fac z := by simpa using h2f'
  obtain ⟨T, hs, hT⟩ := mountain_symbol_prefix z 0 1 hn hA hB hC hD
  have hcnt := mountain_free_count hz hs
  have hs0 : sym z = [.one, .zero, .free] ++ T := by
    simpa [show dk (bb 1) = [.one, .zero] from rfl] using hs
  rcases good_leading T hT with ⟨c, u, hu, ht⟩ | ⟨c, w, R, hw, hR, ht⟩
  · left
    subst ht
    have hc : c + 1 = ell z := by
      simpa [F, List.count_append, List.count_eq_zero.mpr (Rules.free_not_mem_dk u)] using hcnt
    have hell : 3 ≤ ell z := by unfold ell; omega
    have hlen : 3 + c + u.length = n := by
      have := congrArg List.length hs0; simp [F, dk] at this; omega
    have hune : u ≠ [] := by
      rintro rfl
      have hr : (sym z).rotate 2 = .free :: (F c ++ dk (bb 1)) := by
        rw [hs0]
        have := List.rotate_append_length_eq [Sym.one, .zero] (.free :: F c)
        simpa [show dk (bb 1) = [.one, .zero] from rfl] using this
      have := nu_single z hz 2 1 c le_rfl hr
      omega
    have hupos : 0 < u.length := List.length_pos_iff.mpr hune
    constructor
    · refine ⟨0, 1, ell z - 3, dk u, NeZero.pos n, le_rfl, ?_, ⟨0, le_rfl, by omega, by simp⟩,
        hnu, hvv.symm, rfl, Or.inr rfl⟩
      have hF : F 3 ++ F (ell z - 3) = .free :: F c := by
        simp only [F, ← List.replicate_add, ← List.replicate_succ]
        congr 1; omega
      rw [List.rotate_zero, hs0]
      simp only [O, Z, Nat.sub_self, List.replicate_zero, List.append_nil, List.append_assoc,
        ← List.append_assoc (F 3), hF]
      simp
    · have hs' := sym_sw_open z hz h5 h0 h1' h2' h2f' _ hs0
      refine ⟨3 + c, u, by omega, ⟨hu, hune⟩, ?_, ⟨u.length, le_rfl, by omega, ?_⟩⟩
      · have he : ell (sw 0 z) - 1 = c := by unfold ell; rw [card_sw]; unfold ell at hc; omega
        rw [hs', he]
        have := List.rotate_append_length_eq ([Sym.free, .one, .zero] ++ F c) (dk u)
        simp only [List.length_append, List.length_cons, List.length_nil, F,
          List.length_replicate] at this
        rw [show 3 + c = 0 + 1 + 1 + 1 + c by omega]
        simpa [F, List.append_assoc] using this
      · rw [show 3 + c + u.length = n by omega]; simp
  · right
    have hchi : chiPat 0 (vv z 1) z := by
      rw [hvv]
      exact ⟨0, hA, hB, hC, hD, 0, by omega, by simp⟩
    obtain ⟨i, hi2, hi9, hP⟩ := coverage 0 z hn hnu hchi
    interval_cases i
    · obtain ⟨r, a, t, -, -, -, -, -, hav, hodd⟩ := hP
      omega
    · obtain ⟨r, a, c', w', t, -, -, -, -, hav, hodd, -⟩ := hP
      omega
    · exfalso
      obtain ⟨r, a, c', t, hr, -, hs4, ⟨j, hj0, hj1, hjp⟩, -, hav, -, hside⟩ := hP
      have ha : a = 1 := by omega
      subst ha
      have hj : j = 0 := by omega
      subst hj
      have hr0 : r = 0 := by
        have := congrArg Fin.val hjp
        simp only [Nat.add_zero, Fin.val_natCast, Fin.val_zero] at this
        rwa [Nat.mod_eq_of_lt hr] at this
      subst hr0
      have hc' : c' = ell z - 3 := by omega
      rw [List.rotate_zero, hs0, ht] at hs4
      simp only [O, Z, Nat.sub_self, List.replicate_zero, List.append_nil, Tail] at hs4
      have heq : .free :: (F c ++ dk w ++ .free :: R) = F (3 + c') ++ t := by
        simp only [F, List.replicate_add] at hs4 ⊢
        simpa [List.append_assoc] using hs4
      have hct := congrArg (List.count Sym.free) heq
      rw [ht] at hcnt
      simp only [Tail, F, List.count_append, List.count_cons_self, List.count_replicate_self] at hct hcnt
      have hell : 3 ≤ ell z := by unfold ell; omega
      have ht0 : Sym.free ∉ t := List.count_eq_zero.mp (by omega)
      have hAf := all_free_of_eq (.free :: (F c ++ dk w)) R t (3 + c') ht0
        (by simpa [List.append_assoc] using heq)
      obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw.2
      have hm : (if b then Sym.one else Sym.zero) ∈ (.free :: (F c ++ dk (b :: w'))) := by
        simp [dk]
      rw [hAf] at hm
      have := List.eq_of_mem_replicate hm
      cases b <;> simp at this
    · exact Or.inl hP
    · exact Or.inr (Or.inl hP)
    · exact Or.inr (Or.inr (Or.inl hP))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hP)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hP)))

end MMN.O23
