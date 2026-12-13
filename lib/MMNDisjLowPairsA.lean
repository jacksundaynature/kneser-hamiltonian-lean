import MMNDisjLowNotDom

/-! Images of rules 1--3 against later images. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem head_ne {y : Finset (Fin n)} {p : Fin n} {s s' : Sym} {T T' : List Sym}
    (h1 : (sym y).rotate p.val = s :: T) (h2 : (sym y).rotate p.val = s' :: T')
    (hne : s ≠ s') : False :=
  hne (List.cons.inj (h1.symm.trans h2)).1

theorem F3_split (m : ℕ) (hm : 3 ≤ m) : F m = .free :: .free :: .free :: F (m - 3) := by
  conv_lhs => rw [show m = (m - 3) + 1 + 1 + 1 by omega]
  simp [F, List.replicate_succ]

/-- `- 1 0` anywhere in a rotation forces `v₁ ≤ 1`. -/
theorem x_free10 (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (A T : List Sym)
    (hs : (sym x).rotate r = A ++ .free :: .one :: .zero :: T) : vv x 1 ≤ 1 := by
  have hh := rotate_after_prefix x r A _ hs
  exact v1_free10 x hx _ (T ++ A) (by rw [hh]; simp)

/-- The source of rule 2 is not a single mountain. -/
theorem pat2_flat {p : Fin n} {x : Finset (Fin n)} {r a : ℕ} (hx : 2 * x.card < n)
    (h : pat2 p x r a (F k)) : False := by
  obtain ⟨hr, ha, hs, hp, hnu, hav, heven⟩ := h
  have hsx : (sym x).rotate r = dk (bb a) ++ (F 3 ++ F k) := by
    rw [hs, dk_bb_pos a ha]; simp [List.append_assoc]
  have hrot := rotate_after_prefix x r _ _ hsx
  have h1 := nu_single x hx _ a (2 + k) ha
    (by rw [hrot]; simp only [F, ← List.replicate_add]
        rw [show 3 + k = (2 + k) + 1 by omega, List.replicate_succ]; rfl)
  omega

theorem disp7 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 7 v p x y) :
    ∃ r c b e w t, pat7 p x r c b e w t ∧ (sym y).rotate p.val =
      .free :: .free :: (F c ++ .free :: (O b ++ Z b ++ F e ++ .one :: (dk w ++ .zero :: t))) := by
  obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
  have hh := rotate_at_hit y p r [] (img7 c b e w t) (by simpa using hy) hx.2.2.1
  exact ⟨r, c, b, e, w, t, hx, by rw [hh]; simp [img7, List.append_assoc]⟩

theorem disp8 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 8 v p x y) :
    ∃ u T, Dp u ∧ (sym y).rotate p.val = .one :: .zero :: .zero :: .free :: (T ++ dk u) := by
  obtain ⟨r, u, c, b, e, hx, hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.one :: .zero :: .zero :: .free :: (F c ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ F e ++ [.one]))
    (by simpa [img8, List.append_assoc, F_cons_append] using hy)
    (by simpa [dk_length] using hx.2.2.2.2.1)
  exact ⟨u, F c ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ F e ++ [.one], hx.2.1, by rw [hh]; rfl⟩

theorem disp9 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 9 v p x y) :
    ∃ u c e, Dp u ∧ (sym y).rotate p.val = .free :: .free ::
      (F c ++ .one :: .zero :: .free :: .one :: .zero :: (F e ++ .free :: dk u)) := by
  obtain ⟨r, u, c, e, hx, hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.free :: .free :: (F c ++ [.one, .zero, .free] ++ [.one, .zero] ++ F e ++ [.free]))
    (by simpa [img9, List.append_assoc] using hy)
    (by simpa [dk_length] using hx.2.2.2.1)
  exact ⟨u, c, e, hx.2.1, by rw [hh]; simp [List.append_assoc]⟩

/-- The symbol at the marked position limits the rule of an image. -/
theorem img_sym (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel i v p x y) :
    (symAt y p = .zero → i ≤ 3) ∧ (symAt y p = .one → 4 ≤ i ∧ i ≠ 7 ∧ i ≠ 9) ∧
      (symAt y p = .free → 2 ≤ i ∧ i ≠ 6 ∧ i ≠ 8) := by
  obtain ⟨hi1, hi9⟩ := pat_index i p x (rel_pat i v p x y h)
  interval_cases i
  · obtain ⟨u, hu, hd⟩ := disp1 hn h
    rw [symbol_at_rotation_head y p _ _ hd]; simp
  · obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hd⟩ | hd⟩ := disp2 h
    · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
      rw [symbol_at_rotation_head y p .zero T (by rw [hd, hT])]; simp
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
  · obtain ⟨r, a, c, w, t, hx3, ⟨m, jj, hm, hmj, hd⟩ | hd⟩ := disp3 h
    · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
        .free :: (O (a - 1) ++ Z jj)))
      rw [symbol_at_rotation_head y p .zero T (by rw [hd, hT])]; simp
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
  · obtain ⟨r, a, c, t, hx4, hd | ⟨jj, hjj, hs, hp⟩⟩ := disp4 h
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
    · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs hp
      obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
        (Z (a - 1) ++ .free :: ((var3 v ++ F c ++ t) ++ [.free] ++ O jj))
      rw [symbol_at_rotation_head y p .one T (by rw [hh, List.append_assoc, hT])]; simp
  · obtain ⟨r, u, a, c, w, t, hx5, hd | ⟨jj, hjj, hs, hp⟩⟩ := disp5 h
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
    · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs hp
      obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
        (Z (a - 1) ++ .free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ (dk u ++ [.free]) ++ O jj))
      rw [symbol_at_rotation_head y p .one T (by rw [hh, List.append_assoc, hT])]; simp
  · obtain ⟨T, hT⟩ := image6_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp
  · obtain ⟨T, hT⟩ := image7_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp
  · obtain ⟨T, hT⟩ := image8_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp
  · obtain ⟨T, hT⟩ := image9_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp

theorem img_compat (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel i v p x y) (h' : MMN.Rules.Rel j v' p x' y) :
    (i ≤ 3 ∧ j ≤ 3) ∨ (4 ≤ i ∧ i ≠ 7 ∧ i ≠ 9 ∧ 4 ≤ j ∧ j ≠ 7 ∧ j ≠ 9) ∨
      (2 ≤ i ∧ i ≠ 6 ∧ i ≠ 8 ∧ 2 ≤ j ∧ j ≠ 6 ∧ j ≠ 8) := by
  have A := img_sym i v p x y hn h
  have B := img_sym j v' p x' y hn' h'
  cases hs : symAt y p
  · have a := A.2.1 hs; have b := B.2.1 hs; omega
  · have a := A.1 hs; have b := B.1 hs; omega
  · have a := A.2.2 hs; have b := B.2.2 hs; omega

/-! ### Pairs with rule 1 -/

theorem dis12 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel 1 v p x y) (h' : MMN.Rules.Rel 2 v' p x' y) : False := by
  obtain ⟨u, hu, hd⟩ := disp1 hn h
  have hl : 3 ≤ ell x := by unfold ell; omega
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h'
  · have e : Z 1 ++ .free :: ((.free :: .free :: F (ell x - 3)) ++ .one :: dk u) =
        Z m ++ .free :: ((var3 v' ++ t) ++ .free :: (O (a - 1) ++ Z jj)) := by
      rw [← hC, hd, F3_split (ell x) hl]; rfl
    obtain ⟨-, et⟩ := zero_run_unique 1 m _ _ e
    cases v' <;> simp [var3] at et
  · exact head_ne hd hD (by decide)

theorem dis13 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel 1 v p x y) (h' : MMN.Rules.Rel 3 v' p x' y) : False := by
  obtain ⟨u, hu, hd⟩ := disp1 hn h
  have hl : 3 ≤ ell x := by unfold ell; omega
  obtain ⟨r, a, c, w, t, hx3, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h'
  · have e : Z 1 ++ .free :: (F (ell x - 1) ++ .one :: dk u) =
        Z m ++ .free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z jj)) := by
      rw [← hC, hd, F_pred (ell x) (by omega)]; rfl
    obtain ⟨-, et⟩ := zero_run_unique 1 m _ _ e
    have e2 : F (ell x - 1) ++ .one :: dk u =
        F c ++ .one :: (dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z jj))) := by
      simpa [List.append_assoc] using et
    have hc := (free_run_unique _ _ _ _ rfl rfl e2).1
    have := hx3.2.2.2.2.2.2.1
    omega
  · exact head_ne hd hD (by decide)

/-! ### Pairs with rule 2 -/

/-- After the anchor, rule 2 shows `1 0 -` or `- 1 0`, rule 3 shows `-^c 1 w 0` with `c ≤ 1`. -/
theorem var3_vs_three (v : Bool) (c : ℕ) (hc : c ≤ 1) (w : List Bool) (hw : Dp w) (X Y : List Sym)
    (h : var3 v ++ X = F c ++ .one :: (dk w ++ Y)) : False := by
  obtain ⟨T, hT⟩ := dk_cons_one w hw
  rw [hT] at h
  interval_cases c <;> cases v <;> simp [var3, F] at h

theorem dis23 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 2 v p x y) (h' : MMN.Rules.Rel 3 v' p x' y) : False := by
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
  · obtain ⟨r', a', c, w, t', hx3, ⟨m', jj', hm', hmj', hC'⟩ | hD'⟩ := disp3 h'
    · obtain ⟨-, et⟩ := zero_run_unique m m' _ _ (hC.symm.trans hC')
      exact var3_vs_three v c hx3.2.2.2.2.2.2.1 w hx3.2.2.2.2.2.2.2 _ _
        (by simpa [List.append_assoc] using et)
    · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
      exact head_ne (hC.trans hT) hD' (by decide)
  · obtain ⟨r', a', c, w, t', hx3, ⟨m', jj', hm', hmj', hC'⟩ | hD'⟩ := disp3 h'
    · obtain ⟨T, hT⟩ := Z_head m' hm' (.free :: ((F c ++ .one :: (dk w ++ .zero :: t')) ++
        .free :: (O (a' - 1) ++ Z jj')))
      exact head_ne hD (hC'.trans hT) (by decide)
    · have et := (List.cons.inj (hD.symm.trans hD')).2
      exact var3_vs_three v c hx3.2.2.2.2.2.2.1 w hx3.2.2.2.2.2.2.2 _ _
        (by simpa [List.append_assoc] using et)

/-- The marked free of rule 2 against the left free of rule 4 or 5: after `-̲`, rule 2 shows
`1 0 -` or `- 1 0`, rules 4, 5 with `a ≥ 3` show `1 1`. -/
theorem even_free_vs_odd (v : Bool) (a' : ℕ) (ha' : 1 ≤ a') (hodd : a' % 2 = 1) (ha1 : a' ≠ 1)
    (X R : List Sym) (h : var3 v ++ X = O (a' - 1) ++ Z (a' - 1) ++ .free :: R) : False := by
  obtain ⟨k, hk⟩ : ∃ k, a' - 1 = k + 2 := ⟨a' - 3, by omega⟩
  rw [hk] at h
  cases v <;> simp [var3, O, List.replicate_succ] at h

theorem dis24 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 2 v p x y) (h' : MMN.Rules.Rel 4 v' p x' y) : False := by
  have hx : 2 * x.card < n := by omega
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
    have hz := symbol_at_rotation_head y p .zero T (hC.trans hT)
    have := (img_sym 4 v' p x' y hn' h').1 hz
    omega
  · obtain ⟨r', a', c', t', hx4, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp4 h'
    · obtain ⟨hr', ha', hs', hp', hnu', hav', hodd', h3'⟩ := hx4
      have et := (List.cons.inj (hD.symm.trans hA)).2
      by_cases ha1 : a' = 1
      · subst ha1
        cases v
        · simp [var3, O, Z] at et
        · cases v'
          · -- the exceptional case: `x` would be a single mountain
            have et' : t ++ .free :: (O (a - 1) ++ Z (a - 1)) = F (c' + 1) ++ t' := by
              simpa [var3, O, Z, F, List.replicate_succ, List.append_assoc] using et
            have hc' : c' = ell x' - 3 := by omega
            have hcount := mountain_free_count (x := x') (r := r') (a := 1)
              (T := F 2 ++ F c' ++ t') (by omega)
              (by rw [hs']; simp [O, Z, bb, dk, F, List.replicate_succ, List.append_assoc])
            have hl : 3 ≤ ell x' := by unfold ell; omega
            simp [F, List.count_append, List.count_replicate] at hcount
            have hfree : Sym.free ∉ t' := by
              intro hm; have := List.count_pos_iff.mpr hm; omega
            have ht := all_free_of_eq t _ t' (c' + 1) hfree et'
            rw [ht] at hx2
            exact pat2_flat hx hx2
          · simp [var3, O, Z] at et
      · cases v <;> exact even_free_vs_odd _ a' ha' hodd' ha1 _ _
          (by simpa [List.append_assoc] using et)
    · have hh := rotate_marked_hill y p r' (a' - 1) jj _ _ hjj hs hp
      obtain ⟨T, hT⟩ := O_head (a' - 1 - jj) (by omega)
        (Z (a' - 1) ++ .free :: ((var3 v' ++ F c' ++ t') ++ [.free] ++ O jj))
      exact head_ne hD (hh.trans (by rw [List.append_assoc, hT])) (by decide)

theorem dis25 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 2 v p x y) (h' : MMN.Rules.Rel 5 v' p x' y) : False := by
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
    have hz := symbol_at_rotation_head y p .zero T (hC.trans hT)
    have := (img_sym 5 v' p x' y hn' h').1 hz
    omega
  · obtain ⟨r', u', a', c', w', t', hx5, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp5 h'
    · obtain ⟨hr', hu', ha', hs', hp', hw', htf', hav', hodd', -⟩ := hx5
      have et := (List.cons.inj (hD.symm.trans hA)).2
      by_cases ha1 : a' = 1
      · subst ha1
        obtain ⟨T, hT⟩ := dk_cons_one w' hw'
        rw [hT] at et
        cases v <;> rcases c' with _ | _ | c' <;> simp [var3, O, Z, F, List.replicate_succ] at et
      · cases v <;> exact even_free_vs_odd _ a' ha' hodd' ha1 _ _
          (by simpa [List.append_assoc] using et)
    · have hh := rotate_marked_hill y p r' (a' - 1) jj _ _ hjj hs hp
      obtain ⟨T, hT⟩ := O_head (a' - 1 - jj) (by omega)
        (Z (a' - 1) ++ .free :: ((F c' ++ .one :: (dk w' ++ .zero :: t')) ++ (dk u' ++ [.free]) ++
          O jj))
      exact head_ne hD (hh.trans (by rw [List.append_assoc, hT])) (by decide)

theorem free_cons_head (c : ℕ) (X : List Sym) : ∃ T, F c ++ .free :: X = .free :: T := by
  cases c with
  | zero => exact ⟨X, rfl⟩
  | succ c => exact ⟨F c ++ .free :: X, by simp [F, List.replicate_succ]⟩

theorem dis27 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 2 v p x y) (h' : MMN.Rules.Rel 7 v' p x' y) : False := by
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
    have hz := symbol_at_rotation_head y p .zero T (hC.trans hT)
    have := (img_sym 7 v' p x' y hn' h').1 hz
    omega
  · obtain ⟨r', c, b, e, w, t', hx7, hd7⟩ := disp7 h'
    obtain ⟨T, hT⟩ := free_cons_head c (O b ++ Z b ++ F e ++ .one :: (dk w ++ .zero :: t'))
    rw [hT] at hd7
    have et := hD.symm.trans hd7
    cases v <;> simp [var3] at et

theorem dis29 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 2 v p x y) (h' : MMN.Rules.Rel 9 v' p x' y) : False := by
  have hx : 2 * x.card < n := by omega
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
    have hz := symbol_at_rotation_head y p .zero T (hC.trans hT)
    have := (img_sym 9 v' p x' y hn' h').1 hz
    omega
  · obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
    have et := hD.symm.trans hd9
    cases v
    · simp [var3] at et
    · rcases c9 with _ | c9
      · obtain ⟨hr, ha, hs, hp, hnu, hav, heven⟩ := hx2
        have et' : t ++ .free :: (O (a - 1) ++ Z (a - 1)) =
            .free :: .one :: .zero :: (F e9 ++ .free :: dk u9) := by
          simpa [var3, F, List.append_assoc] using et
        rcases t with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, t3⟩⟩⟩
        · simp only [List.nil_append, List.cons.injEq, true_and] at et'
          have hm : Sym.free ∈ O (a - 1) ++ Z (a - 1) := by rw [et']; simp
          simp [O, Z, List.mem_replicate] at hm
        · simp at et'
        · simp at et'
        · simp only [List.cons_append, List.cons.injEq] at et'
          obtain ⟨rfl, rfl, rfl, -⟩ := et'
          have hv := x_free10 x hx r ([.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 3) t3
            (by rw [hs]; try simp [List.append_assoc])
          omega
      · simp [var3, F, List.replicate_succ] at et

end MMN.Disj
