import MMNDisjLowDisp

/-! The images of rules 1--5 meet no domain (T10.2 for `i ≤ 5`). -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem pat_of_zero (j : ℕ) (p : Fin n) (y : Finset (Fin n)) (hj : Pat j p y)
    (hs : symAt y p = .zero) : Pat 2 p y ∨ Pat 3 p y := by
  have hsym := pat_symbol j p y hj
  obtain ⟨h1, h9⟩ := pat_index j p y hj
  rw [hs] at hsym
  by_cases j1 : j = 1
  · subst j1; simp at hsym
  by_cases j3 : j ≤ 3
  · rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl
    · exact Or.inl hj
    · exact Or.inr hj
  · simp [j1, j3] at hsym

theorem pat_of_free (j : ℕ) (p : Fin n) (y : Finset (Fin n)) (hj : Pat j p y)
    (hs : symAt y p = .free) : Pat 1 p y := by
  have hsym := pat_symbol j p y hj
  rw [hs] at hsym
  by_cases j1 : j = 1
  · subst j1; exact hj
  · by_cases j3 : j ≤ 3 <;> simp [j1, j3] at hsym

theorem Z_head (m : ℕ) (hm : 1 ≤ m) (L : List Sym) : ∃ T, Z m ++ L = .zero :: T := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨List.replicate k .zero ++ L, by simp [Z, List.replicate_succ]⟩

theorem O_head (m : ℕ) (hm : 1 ≤ m) (L : List Sym) : ∃ T, O m ++ L = .one :: T := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨List.replicate k .one ++ L, by simp [O, List.replicate_succ]⟩

theorem dk_cons_one (w : List Bool) (hw : Dp w) : ∃ T, dk w = .one :: T := by
  have hh := dk_head_one w hw
  cases hdk : dk w with
  | nil => simp [hdk] at hh
  | cons s T => simp [hdk] at hh; exact ⟨T, by rw [hh]⟩

/-- A zero run of odd length `a - 1` at the marked position is not the zero run of rules 2, 3. -/
theorem zero_hill_contra (y : Finset (Fin n)) (p : Fin n) (hny : 2 * y.card + 3 ≤ n)
    (m j a : ℕ) (R : List Sym) (ha : 2 ≤ a) (heven : a % 2 = 0)
    (hd : (sym y).rotate p.val = Z m ++ .free :: (R ++ .free :: (O (a - 1) ++ Z j)))
    (hmj : m + j = a - 1) (hpat : Pat 2 p y ∨ Pat 3 p y) : False := by
  obtain ⟨a', jj, P, ha', hjj, heven', -, hd'⟩ := pat23_disp hny hpat
  obtain ⟨hm, et⟩ := zero_run_unique m (a' - jj) _ _ (hd.symm.trans hd')
  have e2 : (R ++ .free :: O (a - 1 - 1)) ++ .one :: Z j = (P ++ O (a' - 1)) ++ .one :: Z jj := by
    rw [O_snoc (a - 1) (by omega), O_snoc a' ha'] at et
    simpa [List.append_assoc] using et
  have := zero_tail_unique j jj _ _ e2
  omega

/-- Rules 4, 5 with the marked free: `- 1 1` or `- -`, never the `- 1 0` of rule 1. -/
theorem odd_free_contra (y : Finset (Fin n)) (p : Fin n) (a : ℕ) (ha : 1 ≤ a) (hodd : a % 2 = 1)
    (R : List Sym) (hd : (sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free :: R))
    (h1 : Pat 1 p y) : False := by
  by_cases ha1 : a = 1
  · subst ha1
    exact no_pat_free_free 1 p y R (by simpa [O, Z] using hd) h1
  · obtain ⟨u, -, hd'⟩ := pat1_disp h1
    obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 2 := ⟨a - 3, by omega⟩
    rw [hk] at hd
    have e := hd.symm.trans hd'
    simp [O, List.replicate_succ] at e

/-- Rules 4, 5 with a marked one: the mountain has even size, domain mountains have odd size. -/
theorem odd_one_contra (y : Finset (Fin n)) (p : Fin n) (r a j : ℕ) (U R : List Sym)
    (hodd : a % 2 = 1) (hj : j < a - 1)
    (hs : (sym y).rotate r = U ++ dk (bb (a - 1)) ++ .free :: R)
    (hp : ((r + U.length + j : ℕ) : Fin n) = p) (i : ℕ) (hi : Pat i p y) : False := by
  have hh := rotate_marked_hill y p r (a - 1) j U R hj hs hp
  obtain ⟨T, hT⟩ := O_head (a - 1 - j) (by omega) (Z (a - 1) ++ .free :: (R ++ U ++ O j))
  have hone := symbol_at_rotation_head y p .one T (by rw [hh, List.append_assoc, hT])
  obtain ⟨u', a', B', hodd', r', j', hj', hs', hp'⟩ := domain_one_hill i p y hi hone
  obtain ⟨he, -, -⟩ := marked_hill_unique y p r r' (a - 1) a' j j' U (dk u') R B' hj hj' hs hs' hp
    (by simpa [dk_length] using hp')
  omega

theorem low_not_dom (i j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi : i ≤ 5) (h : MMN.Rules.Rel i v p x y) : ¬ Pat j p y := by
  intro hj
  have hny : 2 * y.card + 3 ≤ n := by rw [rule_card i v p x y hn h]; exact hn
  have hy : 2 * y.card < n := by omega
  have hx : 2 * x.card < n := by omega
  obtain ⟨hi1, -⟩ := pat_index i p x (rel_pat i v p x y h)
  interval_cases i
  · -- rule 1: a marked zero followed by `ℓ` frees
    obtain ⟨u, hu, hd⟩ := disp1 hn h
    have hz := pat_of_zero j p y hj (symbol_at_rotation_head y p _ _ hd)
    obtain ⟨a, jj, P, ha, hjj, -, hnu, hd'⟩ := pat23_disp hny hz
    have hl : 3 ≤ ell x := by unfold ell; omega
    have e : Z 1 ++ .free :: (F (ell x - 1) ++ .one :: dk u) =
        Z (a - jj) ++ .free :: (P ++ O a ++ Z jj) := by
      rw [← hd', hd, F_pred (ell x) (by omega)]; rfl
    obtain ⟨h1, et⟩ := zero_run_unique 1 (a - jj) _ _ e
    obtain ⟨c, d, hcd, hdd⟩ := free_dk_split P (O a ++ Z jj) (ell x - 1) (true :: u)
      (by obtain ⟨T, hT⟩ := O_head a ha (Z jj); rw [hT]; rfl)
      (by rw [← List.append_assoc, ← et]; rfl)
    have hd2 : d = List.replicate a true ++ List.replicate (a - 1) false := by
      apply dk_inj
      rw [hdd, dk_append, dk_replicate_true, dk_replicate_false, show jj = a - 1 by omega]
    rw [hd2] at hcd
    have hub := dyck_hill_tail u c hu.1 a ha hcd
    have hrot := rotate_after_prefix y p.val [.zero] (F (ell x) ++ .one :: dk u)
      (by rw [hd]; rfl)
    have h1 := nu_single y hy _ a (ell x - 1) ha
      (by rw [hrot, hub, F_pred (ell x) (by omega), dk_bb_pos a ha, dk_bb]
          simp [List.append_assoc])
    omega
  · -- rule 2
    obtain ⟨r, a, t, hx2, hC | hD⟩ := disp2 h
    · obtain ⟨hr, ha, hs, hp, hnu, hav, heven⟩ := hx2
      obtain ⟨m, jj, hm, hmj, hd⟩ := hC
      obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
      have hz := pat_of_zero j p y hj (symbol_at_rotation_head y p .zero T (by rw [hd, hT]))
      exact zero_hill_contra y p hny m jj a _ (by omega) heven hd hmj hz
    · obtain ⟨hr, ha, hs, hp, hnu, hav, heven⟩ := hx2
      have h1 := pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hD)
      cases v
      · obtain ⟨u', hu', hd'⟩ := pat1_disp h1
        have e : Sym.free :: t ++ Sym.free :: (O (a - 1) ++ Z (a - 1)) =
            F (ell y - 1) ++ dk u' := by
          have := hD.symm.trans hd'
          simpa [var3, List.append_assoc] using this
        have ht := all_free_of_eq (Sym.free :: t) _ (dk u') (ell y - 1) (free_not_mem_dk u') e
        obtain ⟨k, hk⟩ : ∃ k, t = F k := ⟨t.length, by
          simp only [F, List.length_cons, List.replicate_succ, List.cons.injEq, true_and] at ht
          exact ht⟩
        subst hk
        have hsx : (sym x).rotate r = dk (bb a) ++ (F 3 ++ F k) := by
          rw [hs, dk_bb_pos a ha]; simp [List.append_assoc]
        have hrot := rotate_after_prefix x r _ _ hsx
        have h1' := nu_single x hx _ a (2 + k) ha
          (by rw [hrot]; simp only [F, ← List.replicate_add]
              rw [show 3 + k = (2 + k) + 1 by omega, List.replicate_succ]; rfl)
        omega
      · exact no_pat_free_free 1 p y (.one :: .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1))))
          (by rw [hD]; simp [var3]) h1
  · -- rule 3
    obtain ⟨r, a, c, w, t, hx3, hC | hD⟩ := disp3 h
    · obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx3
      obtain ⟨m, jj, hm, hmj, hd⟩ := hC
      obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
        .free :: (O (a - 1) ++ Z jj)))
      have hz := pat_of_zero j p y hj (symbol_at_rotation_head y p .zero T (by rw [hd, hT]))
      exact zero_hill_contra y p hny m jj a _ (by omega) heven hd hmj hz
    · obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx3
      have h1 := pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hD)
      by_cases hc0 : c = 0
      · subst hc0
        obtain ⟨u', -, hd'⟩ := pat1_disp h1
        obtain ⟨T, hT⟩ := dk_cons_one w hw
        have e := hD.symm.trans hd'
        rw [hT] at e
        simp [F] at e
      · exact no_pat_free_free 1 p y _ (by rw [hD, F_pred c (by omega)]; rfl) h1
  · -- rule 4
    obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp4 h
    · obtain ⟨hr, ha, -, -, -, -, hodd, -⟩ := hx4
      exact odd_free_contra y p a ha hodd _ hA
        (pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hA))
    · obtain ⟨hr, ha, -, -, -, -, hodd, -⟩ := hx4
      exact odd_one_contra y p r a jj _ _ hodd hjj hs hp j hj
  · -- rule 5
    obtain ⟨r, u, a, c, w, t, hx5, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp5 h
    · obtain ⟨hr, hu, ha, -, -, -, -, -, hodd, -⟩ := hx5
      exact odd_free_contra y p a ha hodd _ hA
        (pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hA))
    · obtain ⟨hr, hu, ha, -, -, -, -, -, hodd, -⟩ := hx5
      exact odd_one_contra y p r a jj _ _ hodd hjj hs hp j hj

end MMN.Disj
