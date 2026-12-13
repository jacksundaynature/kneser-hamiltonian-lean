import MMNDisjLowPairsA

/-! Images of rule 3 against later images. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem disp3' {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 3 v p x y) :
    ∃ r a c w t, pat3 p x r a c w t ∧ (sym y).rotate r = img3 a c w t ∧
      ((∃ m j, 1 ≤ m ∧ m + j = a - 1 ∧
        (sym y).rotate p.val = Z m ++ .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z j))) ∨
       (sym y).rotate p.val = .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z (a - 1)))) := by
  obtain ⟨r, a, c, w, t, hx, hy⟩ := h
  exact ⟨r, a, c, w, t, hx, hy, disp_even y p r a _ hx.2.1
    (by rw [hy]; simp [img3, List.append_assoc]) hx.2.2.2.1⟩

theorem disp5' {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 5 v p x y) :
    ∃ r u a c w t, pat5 p x r u a c w t ∧ (sym y).rotate r = img5 u a c w t ∧
      ((sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ dk u)) ∨
      ∃ j, j < a - 1 ∧ (sym y).rotate r = (dk u ++ [.free]) ++ dk (bb (a - 1)) ++ .free ::
          (F c ++ .one :: (dk w ++ .zero :: t)) ∧
        ((r + (dk u ++ [Sym.free]).length + j : ℕ) : Fin n) = p) := by
  obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
  exact ⟨r, u, a, c, w, t, hx, hy, disp_odd y p r a (dk u) _ hx.2.2.1
    (by rw [hy]; simp [img5, List.append_assoc]) (by simpa [dk_length] using hx.2.2.2.2.1)⟩

theorem hill_cons (m : ℕ) (hm : 1 ≤ m) (R : List Sym) :
    O m ++ Z m ++ R = .one :: (dk (bb (m - 1)) ++ .zero :: R) := by
  rw [← dk_bb, bb_hill m hm]; simp [dk, List.append_assoc]

/-- The end of the image of rule 3 forces the left word of rule 5 to be `1^m 0^m`. -/
theorem tail_hill_eq (t t' : List Sym) (u' : List Bool) (hu' : IsDyck u') (m : ℕ) (hm : 1 ≤ m)
    (htf : EndsF t') (h : t ++ .free :: (O m ++ Z m) = t' ++ dk u') : u' = bb m := by
  have h' : (t ++ [.free]) ++ dk (bb m) = t' ++ dk u' := by
    rw [dk_bb]; simpa [List.append_assoc] using h
  rcases List.append_eq_append_iff.mp h' with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · obtain ⟨l1, l2, hb, hl1, hl2⟩ := List.map_eq_append_iff.mp h2
    have hl2' : l2 = u' := dk_inj hl2
    subst hl2'
    rcases bb_dyck_suffix l1 l2 m hu' hb.symm with h0 | h0
    · subst h0
      exfalso
      have hl1' : l1 = bb m := by simpa using hb.symm
      rcases htf with htf | htf
      · rw [h1] at htf; simp at htf
      · have hl : as = dk (bb m) := by rw [← hl1, hl1']; rfl
        rw [h1, hl, List.getLast?_append, dk_last_zero (bb m) (bb_dp m (by omega))] at htf
        simp at htf
    · exact h0
  · cases bs with
    | nil => exact (dk_inj (by simpa using h2)).trans rfl
    | cons s bs' =>
      exfalso
      have hlast : (s :: bs').getLast? = some .free := by
        have hh := congrArg List.getLast? h1
        simp [List.getLast?_append] at hh
        simpa [List.getLast?_cons] using hh.symm
      obtain ⟨A', hA'⟩ := List.getLast?_eq_some_iff.mp hlast
      have hm : Sym.free ∈ dk u' := by rw [h2, hA']; simp
      exact free_not_mem_dk u' hm

theorem dis34 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 3 v p x y) (h' : MMN.Rules.Rel 4 v' p x' y) : False := by
  have hx : 2 * x.card < n := by omega
  have hx' : 2 * x'.card < n := by omega
  obtain ⟨r, a, c, w, t, hx3, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
      .free :: (O (a - 1) ++ Z jj)))
    have := (img_sym 4 v' p x' y hn' h').1 (symbol_at_rotation_head y p .zero T (hC.trans hT))
    omega
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx3
  obtain ⟨r', a', c', t', hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h'
  swap
  · have hh := rotate_marked_hill y p r' (a' - 1) jj _ _ hjj hs4 hp4
    obtain ⟨T, hT⟩ := O_head (a' - 1 - jj) (by omega)
      (Z (a' - 1) ++ .free :: ((var3 v' ++ F c' ++ t') ++ [.free] ++ O jj))
    exact head_ne hD (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  obtain ⟨hr', ha', hs', hp', hnu', hav', hodd', h3'⟩ := hx4
  have et := (List.cons.inj (hD.symm.trans hA)).2
  obtain ⟨T, hT⟩ := dk_cons_one w hw
  have hv1 : ∀ A T, (sym x).rotate r = A ++ .free :: .one :: .zero :: T → False := by
    intro A T hA
    have := x_free10 x hx r A T hA
    omega
  interval_cases c
  · by_cases ha1 : a' = 1
    · subst ha1; rw [hT] at et; simp [F, O, Z] at et
    · have e1 : Sym.one :: (dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1)))) =
          Sym.one :: (dk (bb (a' - 1 - 1)) ++ .zero :: (.free :: (var3 v' ++ F c' ++ t'))) := by
        rw [← hill_cons (a' - 1) (by omega)]; simpa [F, List.append_assoc] using et
      obtain ⟨-, et2⟩ := dyck_zero_unique w _ hw.1 (dyck_bb _) _ _ (List.cons.inj e1).2
      rcases t with _ | ⟨s1, t2⟩
      · simp only [List.nil_append, List.cons.injEq, true_and] at et2
        cases v'
        · have hm : Sym.free ∈ O (a - 1) ++ Z (a - 1) := by rw [et2]; simp [var3]
          simp [O, Z, List.mem_replicate] at hm
        · obtain ⟨T2, hT2⟩ := O_head (a - 1) (by omega) (Z (a - 1))
          rw [hT2] at et2; simp [var3] at et2
      · simp only [List.cons_append, List.cons.injEq] at et2
        obtain ⟨rfl, et2⟩ := et2
        cases v'
        · rcases t2 with _ | ⟨s2, _ | ⟨s3, t4⟩⟩
          · simp [var3] at et2
          · simp [var3] at et2
          · simp only [var3, List.cons_append, List.cons.injEq, if_false, Bool.false_eq_true] at et2
            obtain ⟨rfl, rfl, -⟩ := et2
            exact hv1 ([.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 0 ++ [.free] ++ dk w ++
              [.free]) t4
              (by rw [hs]; try simp [List.append_assoc])
        · rcases t2 with _ | ⟨s2, t3⟩
          · simp only [var3, if_true, List.nil_append, List.cons_append, List.cons.injEq,
              true_and] at et2
            by_cases ha2 : a = 2
            · subst ha2
              simp [O, Z, F] at et2
              obtain ⟨hc0, ht0⟩ := et2
              subst hc0; subst ht0
              have hsx : (sym x').rotate r' = dk (bb a') ++ F 3 := by
                rw [hs', dk_bb_pos a' ha']; simp [F, List.append_assoc]
              have hrot := rotate_after_prefix x' r' _ _ hsx
              have h1 := nu_single x' hx' _ a' 2 ha'
                (by rw [hrot]; simp [F, List.replicate_succ])
              omega
            · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 2 := ⟨a - 3, by omega⟩
              rw [hk] at et2; simp [O, List.replicate_succ] at et2
          · simp only [var3, if_true, List.cons_append, List.cons.injEq] at et2
            obtain ⟨rfl, et3⟩ := et2
            rcases t3 with _ | ⟨s3, _ | ⟨s4, t5⟩⟩
            · simp at et3
            · simp at et3
            · simp only [List.cons_append, List.cons.injEq] at et3
              obtain ⟨rfl, rfl, -⟩ := et3
              exact hv1 ([.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 0 ++ [.free] ++ dk w ++
                [.free, .free]) t5 (by rw [hs]; simp [List.append_assoc])
  · rw [hT] at et
    by_cases ha1 : a' = 1
    · subst ha1; cases v' <;> simp [F, O, Z, var3] at et
    · obtain ⟨k, hk⟩ : ∃ k, a' - 1 = k + 2 := ⟨a' - 3, by omega⟩
      rw [hk] at et; simp [F, O, List.replicate_succ] at et

theorem dis35 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 3 v p x y) (h' : MMN.Rules.Rel 5 v' p x' y) : False := by
  have hx : 2 * x.card < n := by omega
  have hx' : 2 * x'.card < n := by omega
  obtain ⟨r, a, c, w, t, hx3, hy3, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3' h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
      .free :: (O (a - 1) ++ Z jj)))
    have := (img_sym 5 v' p x' y hn' h').1 (symbol_at_rotation_head y p .zero T (hC.trans hT))
    omega
  have hQ3 := Q_rule3 p x y hn r a c w t hx3 hy3
  have hnu := nu_pat3 p x hn r a c w t hx3
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx3
  obtain ⟨r', u', a', c', w', t', hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5' h'
  swap
  · have hh := rotate_marked_hill y p r' (a' - 1) jj _ _ hjj hs5 hp5
    obtain ⟨T, hT⟩ := O_head (a' - 1 - jj) (by omega)
      (Z (a' - 1) ++ .free :: ((F c' ++ .one :: (dk w' ++ .zero :: t')) ++ (dk u' ++ [.free]) ++
        O jj))
    exact head_ne hD (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  have hQ5 := Q_rule5 p x' y hn' r' u' a' c' w' t' hx5 hy5
  have hnu' := (nu_pat5_bounds p x' hn' r' u' a' c' w' t' hx5).1
  obtain ⟨hr', hu', ha', hs', hp', hw', htf', hav', hodd', hac', hex1, hex2⟩ := hx5
  have et := (List.cons.inj (hD.symm.trans hA)).2
  have hgx : ∀ s, s < a → gap (MMN.word x) s = nuV x := fun s hs =>
    gap_below_min x hx (by omega) s (by omega)
  obtain ⟨T, hT⟩ := dk_cons_one w hw
  interval_cases c
  · -- `y = - 1 w 0 …`: rule 5 has `a' ≥ 3` and `w = 1^(a'-2) 0^(a'-2)`
    by_cases ha1 : a' = 1
    · subst ha1; rw [hT] at et; simp [F, O, Z] at et
    have e1 : Sym.one :: (dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1)))) =
        Sym.one :: (dk (bb (a' - 1 - 1)) ++ .zero :: (.free ::
          ((F c' ++ .one :: (dk w' ++ .zero :: t')) ++ dk u'))) := by
      rw [← hill_cons (a' - 1) (by omega)]; simpa [F, List.append_assoc] using et
    obtain ⟨hwb, -⟩ := dyck_zero_unique w _ hw.1 (dyck_bb _) _ _ (List.cons.inj e1).2
    have hgw : hgt w = a' - 2 := by rw [hwb, height_bb]; omega
    -- the least speed of `x` is at most `hgt w`
    have hsx : (sym x).rotate r = dk (bb a) ++ .free :: (dk w ++ .free :: t) := by
      rw [hs, dk_bb_pos a ha]; simp [F, List.append_assoc]
    have hrot := rotate_after_prefix x r _ _ hsx
    have hv := v1_le_block x hx _ w hw (.free :: t ++ dk (bb a)) (by rw [hrot]; simp)
    have hpos := height_pos w' hw'
    have ga := gap_of_Q x y (a - 1) (hgt w) hQ3
    have gb := gap_of_Q x' y (a' - 1) (hgt w') hQ5
    have gx' : ∀ s, s < a' → gap (MMN.word x') s = nuV x' := fun s hs =>
      gap_below_min x' hx' (by omega) s (by omega)
    have a0 := ga 0
    have b0 := gb 0
    have a1 := ga (a - 1)
    have b1 := gb (a - 1)
    have x0 := hgx 0 (by omega)
    have x1 := hgx (a - 1) (by omega)
    have y0 := gx' 0 (by omega)
    have y1 := gx' (a - 1) (by omega)
    change gap (MMN.word x) 0 = _ at x0
    rw [hgw] at a0 a1
    split_ifs at a0 b0 a1 b1 <;> omega
  · -- `y = - - 1 w 0 …`: rule 5 has `a' = 1`, `c' = 0`, the same `w`, and `u' = 1^(a-1) 0^(a-1)`
    by_cases ha1 : a' = 1
    swap
    · obtain ⟨k, hk⟩ : ∃ k, a' - 1 = k + 2 := ⟨a' - 3, by omega⟩
      rw [hk] at et; simp [F, O, List.replicate_succ] at et
    subst ha1
    rcases c' with _ | c'
    swap
    · simp [F, O, Z, List.replicate_succ] at et
    have e1 : dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1))) =
        dk w' ++ .zero :: (t' ++ dk u') := by
      simpa [F, O, Z, List.append_assoc] using et
    obtain ⟨hww, et2⟩ := dyck_zero_unique w w' hw.1 hw'.1 _ _ e1
    subst hww
    have hu'eq := tail_hill_eq t t' u' hu' (a - 1) (by omega) htf' et2
    -- counts: `x'` is `x` with `a → a-1` and a new glider of speed one
    have hQ' : ∀ s, Q s (MMN.word x') + (if s ≤ a - 1 then 1 else 0) =
        Q s (MMN.word x) + (if s ≤ 0 then 1 else 0) := by
      intro s
      have h3 := hQ3 s
      have h5 := hQ5 s
      simp only [Nat.sub_self] at h5
      split_ifs at h3 h5 ⊢ <;> omega
    have hg := gap_of_Q x x' (a - 1) 0 hQ'
    have g0 := hg 0
    have g1 := hg (a - 1 - 1)
    have g2 := hg (a - 1)
    have x0 := hgx 0 (by omega)
    have x1 := hgx (a - 1 - 1) (by omega)
    have x2 := hgx (a - 1) (by omega)
    have hN' : nuV x' = nuV x + 1 := by
      change gap (MMN.word x') 0 = gap (MMN.word x) 0 + 1
      split_ifs at g0 <;> omega
    obtain ⟨hv23, hvv⟩ := v23_of_gaps x' hx' (a - 1) (by omega) (by omega)
      (by split_ifs at g1 <;> omega) (by split_ifs at g2 <;> omega)
    exact hex1 ⟨rfl, rfl, hv23, by rw [hvv, hu'eq]⟩

theorem dis37 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 3 v p x y) (h' : MMN.Rules.Rel 7 v' p x' y) : False := by
  obtain ⟨r, a, c, w, t, hx3, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
      .free :: (O (a - 1) ++ Z jj)))
    have := (img_sym 7 v' p x' y hn' h').1 (symbol_at_rotation_head y p .zero T (hC.trans hT))
    omega
  · obtain ⟨r', c7, b, e, w7, t7, hx7, hd7⟩ := disp7 h'
    obtain ⟨T, hT⟩ := free_cons_head c7 (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))
    rw [hT] at hd7
    have et := hD.symm.trans hd7
    obtain ⟨T2, hT2⟩ := dk_cons_one w hx3.2.2.2.2.2.2.2
    have hc := hx3.2.2.2.2.2.2.1
    rw [hT2] at et
    interval_cases c <;> simp [F] at et

theorem dis39 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 3 v p x y) (h' : MMN.Rules.Rel 9 v' p x' y) : False := by
  obtain ⟨r, a, c, w, t, hx3, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
      .free :: (O (a - 1) ++ Z jj)))
    have := (img_sym 9 v' p x' y hn' h').1 (symbol_at_rotation_head y p .zero T (hC.trans hT))
    omega
  · obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
    have et := hD.symm.trans hd9
    obtain ⟨T2, hT2⟩ := dk_cons_one w hx3.2.2.2.2.2.2.2
    have hc := hx3.2.2.2.2.2.2.1
    rw [hT2] at et
    interval_cases c <;> rcases c9 with _ | c9 <;> simp [F, List.replicate_succ] at et

end MMN.Disj
