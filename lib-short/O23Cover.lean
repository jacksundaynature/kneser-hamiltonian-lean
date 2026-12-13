import O23Rules
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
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
theorem read_after (w : Finset (Fin n)) (r : ℕ) (A X : List Sym) (he : (sym w).rotate r = A ++ X)
    (i : ℕ) (hi : i < X.length) :
    symAt w (((r + A.length : ℕ) : Fin n) + (i : Fin n)) = X[i] := by
  rw [← Nat.cast_add, add_assoc, symbol_get w r _ he _ (by simp; omega),
    List.getElem_append_right (by omega)]
  simp
theorem cast_ne (r j k : ℕ) (hj : j < n) (hk : k < n) (hjk : j ≠ k) :
    ((r + j : ℕ) : Fin n) ≠ ((r + k : ℕ) : Fin n) := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_natCast] at h'
  have := Nat.ModEq.add_left_cancel' r h'
  rw [Nat.ModEq, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at this
  exact hjk this
theorem symAt_sw_far (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n) (q : Fin n)
    (h0 : q ∈ z) (h1 : q + 1 ∉ z) (h2 : q + 2 ∉ z) (h2f : q + 2 ∉ fac z) (p : Fin n)
    (p0 : p ≠ q) (p1 : p ≠ q + 1) (p2 : p ≠ q + 2) : symAt (sw q z) p = symAt z p := by
  simp only [symAt, fac_sw_open z hz hn q h0 h1 h2 h2f, mem_sw, show q + 1 + 1 = q + 2 by ring]
  rw [Equiv.swap_apply_of_ne_of_ne p0 p1, Equiv.swap_apply_of_ne_of_ne p1 p2]
theorem symAt_sw_near (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n) (q : Fin n)
    (h0 : q ∈ z) (h1 : q + 1 ∉ z) (h2 : q + 2 ∉ z) (h2f : q + 2 ∉ fac z) :
    symAt (sw q z) q = .free ∧ symAt (sw q z) (q + 1) = .one ∧ symAt (sw q z) (q + 2) = .zero := by
  obtain ⟨d01, d02, d12, -, -, e11, -⟩ := shifts hn q
  simp only [symAt, fac_sw_open z hz hn q h0 h1 h2 h2f, mem_sw, e11, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01 d02,
    Equiv.swap_apply_of_ne_of_ne d02.symm d12.symm, h0, h1, h2, adjacent_ten z q h0 h1,
    Finset.disjoint_left.mp (disjoint_fac z hz) h0]
  simp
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
  by_cases hm : A.length ≤ j ∧ j < A.length + 3
  · obtain ⟨i, rfl⟩ : ∃ i, j = A.length + i := ⟨j - A.length, by omega⟩
    rw [eq_i, List.getElem_append_right (by omega)]
    have hi : i < 3 := by omega
    interval_cases i
    exacts [by simpa using s0, by simpa using s1, by simpa using s2]
  have ne : ∀ i : ℕ, i < 3 → ((r + j : ℕ) : Fin n) ≠ q + (i : Fin n) := fun i hi => by
    rw [← eq_i]; exact cast_ne r j _ hjn (by omega) (by omega)
  rw [symAt_sw_far z hz hn q h0 h1 h2 h2f _ (by simpa using ne 0 (by omega))
    (by simpa using ne 1 (by omega)) (by simpa using ne 2 (by omega)),
    symbol_get z r _ hs j (by simp; omega)]
  by_cases hA : j < A.length
  · simp [List.getElem_append_left hA]
  · obtain ⟨k, rfl⟩ : ∃ k, j = A.length + (k + 3) := ⟨j - A.length - 3, by omega⟩
    simp [List.getElem_append]
theorem hit_cover (z z' : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (h5 : 5 ≤ n) (hv : v1 z = 1)
    (hnu : 2 ≤ nuV z) (hS : S1 z z' 0) :
    (Pat 4 0 z ∧ Pat 1 0 z') ∨ Pat 5 0 z ∨ Pat 6 0 z ∨ Pat 7 0 z ∨ Pat 8 0 z ∨ Pat 9 0 z := by
  obtain ⟨h0, h1, h2, h2f, rfl⟩ := hS
  have hz : 2 * z.card < n := by omega
  have hell : 3 ≤ ell z := by unfold ell; omega
  have hvv : vv z 1 = 1 := by rw [vv_one_of_nonempty z hz ⟨0, h0⟩]; exact hv
  have hA : ∀ j : ℕ, j < 1 → (0 : Fin n) + (j : Fin n) ∈ z := by simpa using h0
  have hB : ∀ j : ℕ, j < 1 → (0 : Fin n) + ((1 + j : ℕ) : Fin n) ∉ z := by simpa using h1
  have hC : (0 : Fin n) + ((2 * 1 : ℕ) : Fin n) ∉ z := by simpa using h2
  have hD : (0 : Fin n) + ((2 * 1 : ℕ) : Fin n) ∉ fac z := by simpa using h2f
  obtain ⟨T, hs, hT⟩ := mountain_symbol_prefix z 0 1 hn hA hB hC hD
  have hcnt := mountain_free_count hz hs
  have hs0 : sym z = [.one, .zero, .free] ++ T := by
    simpa [show dk (bb 1) = [.one, .zero] from rfl] using hs
  rcases good_leading T hT with ⟨c, u, hu, rfl⟩ | ⟨c, w, R, hw, hR, ht⟩
  · left
    have hc : c + 1 = ell z := by
      simpa [F, List.count_append, List.count_eq_zero.mpr (Rules.free_not_mem_dk u)] using hcnt
    have hlen : 3 + c + u.length = n := by
      have := congrArg List.length hs0; simp [F, dk] at this; omega
    have hune : u ≠ [] := by
      rintro rfl
      have hr : (sym z).rotate 2 = .free :: (F c ++ dk (bb 1)) := by
        rw [hs0]
        simpa [show dk (bb 1) = [.one, .zero] from rfl] using
          List.rotate_append_length_eq [Sym.one, .zero] (.free :: F c)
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
    · have hs' : sym (sw 0 z) = [.free, .one, .zero] ++ (F c ++ dk u) := by
        simpa using sym_sw_at z hz h5 0 [] (F c ++ dk u) (by simpa using hs0)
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
    obtain ⟨i, hi2, hi9, hP⟩ := coverage 0 z hn hnu (by
      rw [hvv]; exact ⟨0, hA, hB, hC, hD, 0, by omega, by simp⟩)
    interval_cases i
    · obtain ⟨r, a, t, -, -, -, -, -, hav, hodd⟩ := hP
      omega
    · obtain ⟨r, a, c', w', t, -, -, -, -, hav, hodd, -⟩ := hP
      omega
    · exfalso
      obtain ⟨r, a, c', t, hr, -, hs4, ⟨j, hj0, hj1, hjp⟩, -, hav, -, hside⟩ := hP
      obtain rfl : a = 1 := by omega
      obtain rfl : j = 0 := by omega
      obtain rfl : r = 0 := by
        have := congrArg Fin.val hjp
        simp only [Nat.add_zero, Fin.val_natCast, Fin.val_zero] at this
        rwa [Nat.mod_eq_of_lt hr] at this
      rw [List.rotate_zero, hs0, ht] at hs4
      simp only [O, Z, Nat.sub_self, List.replicate_zero, List.append_nil, Tail] at hs4
      have heq : .free :: (F c ++ dk w ++ .free :: R) = F (3 + c') ++ t := by
        simp only [F, List.replicate_add] at hs4 ⊢
        simpa [List.append_assoc] using hs4
      have hct := congrArg (List.count Sym.free) heq
      rw [ht] at hcnt
      simp only [Tail, F, List.count_append, List.count_cons_self, List.count_replicate_self] at hct hcnt
      have ht0 : Sym.free ∉ t := List.count_eq_zero.mp (by omega)
      have hAf := all_free_of_eq (.free :: (F c ++ dk w)) R t (3 + c') ht0
        (by simpa [List.append_assoc] using heq)
      obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw.2
      have hm : (if b then Sym.one else Sym.zero) ∈ (.free :: (F c ++ dk (b :: w'))) := by
        simp [dk]
      rw [hAf] at hm
      have := List.eq_of_mem_replicate hm
      cases b <;> simp at this
    exacts [.inl hP, .inr (.inl hP), .inr (.inr (.inl hP)), .inr (.inr (.inr (.inl hP))),
      .inr (.inr (.inr (.inr hP)))]
end MMN.O23
