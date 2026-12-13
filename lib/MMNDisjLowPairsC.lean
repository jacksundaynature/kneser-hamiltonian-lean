import MMNDisjLowPairsB

/-! Images of rules 4 and 5 against later images, and the assembled statement for `i ≤ 5`. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem var3_vs_any (v : Bool) (c : ℕ) (w : List Bool) (hw : Dp w) (X Y : List Sym)
    (h : var3 v ++ X = F c ++ .one :: (dk w ++ Y)) : False := by
  obtain ⟨T, hT⟩ := dk_cons_one w hw
  rw [hT] at h
  rcases c with _ | _ | c <;> cases v <;> simp [var3, F, List.replicate_succ] at h

theorem hill_free_unique (m m' : ℕ) (X Y : List Sym)
    (h : O m ++ Z m ++ .free :: X = O m' ++ Z m' ++ .free :: Y) : X = Y := by
  rcases m with _ | m <;> rcases m' with _ | m'
  · simpa [O, Z] using h
  · simp [O, Z, List.replicate_succ] at h
  · simp [O, Z, List.replicate_succ] at h
  · have h' : List.replicate (m + 1) Sym.one ++ Sym.zero :: (Z m ++ .free :: X) =
        List.replicate (m' + 1) Sym.one ++ Sym.zero :: (Z m' ++ .free :: Y) := by
      have e1 : O (m + 1) ++ Z (m + 1) ++ .free :: X =
          List.replicate (m + 1) Sym.one ++ Sym.zero :: (Z m ++ .free :: X) := by
        simp [O, Z, List.replicate_succ, List.append_assoc]
      have e2 : O (m' + 1) ++ Z (m' + 1) ++ .free :: Y =
          List.replicate (m' + 1) Sym.one ++ Sym.zero :: (Z m' ++ .free :: Y) := by
        simp [O, Z, List.replicate_succ, List.append_assoc]
      rw [← e1, ← e2]; exact h
    obtain ⟨hm, hXY⟩ := rep_run_unique .one .zero (by decide) _ _ _ _ h'
    have : m = m' := by omega
    subst this
    simpa using hXY

theorem hill_vs_101 (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) (X Y : List Sym)
    (h : O k ++ Z m ++ X = .one :: .zero :: .one :: Y) : False := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rcases k' with _ | k' <;> simp [O, Z, List.replicate_succ] at h

theorem last_vs_dk (k m j : ℕ) (B U : List Sym) (hU : U.getLast? = some .free) (u : List Bool)
    (hu : Dp u) (T : List Sym)
    (h : O k ++ Z m ++ .free :: (B ++ U ++ O j) = .one :: .zero :: .zero :: .free :: (T ++ dk u)) :
    False := by
  have h1 := congrArg List.getLast? h
  have r1 : (Sym.one :: .zero :: .zero :: .free :: (T ++ dk u)).getLast? = some .zero := by
    rw [show Sym.one :: Sym.zero :: Sym.zero :: Sym.free :: (T ++ dk u) =
      ([.one, .zero, .zero, .free] ++ T) ++ dk u by simp, List.getLast?_append, dk_last_zero u hu]
    simp
  have l1 : (O k ++ Z m ++ .free :: (B ++ U ++ O j)).getLast? ≠ some .zero := by
    rw [show O k ++ Z m ++ .free :: (B ++ U ++ O j) = (O k ++ Z m ++ .free :: B ++ U) ++ O j by
      simp [List.append_assoc]]
    rcases j with _ | j
    · rw [show O 0 = [] from rfl, List.append_nil, List.getLast?_append, hU]; simp
    · rw [List.getLast?_append]; simp [O, List.getLast?_replicate]
  exact l1 (h1.trans r1)

theorem pat4_one_nofree {p : Fin n} {x : Finset (Fin n)} {r c : ℕ} {t : List Sym}
    (hn : 2 * x.card + 3 ≤ n) (h : pat4 p x r 1 c t) : Sym.free ∉ t := by
  obtain ⟨hr', ha', hs', hp', hnu', hav', hodd', h3'⟩ := h
  have hc' : c = ell x - 3 := by omega
  have hcount := mountain_free_count (x := x) (r := r) (a := 1)
    (T := F 2 ++ F c ++ t) (by omega)
    (by rw [hs']; simp [O, Z, bb, dk, F, List.replicate_succ, List.append_assoc])
  have hl : 3 ≤ ell x := by unfold ell; omega
  simp [F, List.count_append, List.count_replicate] at hcount
  intro hm; have := List.count_pos_iff.mpr hm; omega

theorem F_free_append (c : ℕ) (X : List Sym) : F c ++ .free :: X = F (c + 1) ++ X := by
  simp [F, List.replicate_succ']

/-! ### Rule 4 -/

theorem dis45 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 4 v p x y) (h' : MMN.Rules.Rel 5 v' p x' y) : False := by
  obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h <;>
  obtain ⟨r', u', a', c', w', t', hx5, hy5, hA' | ⟨jj', hjj', hs5, hp5⟩⟩ := disp5' h'
  · have et := hill_free_unique _ _ _ _ (List.cons.inj (hA.symm.trans hA')).2
    exact var3_vs_any v c' w' hx5.2.2.2.2.2.1 (F c ++ t) (.zero :: (t' ++ dk u'))
      (by simpa [List.append_assoc] using et)
  · have hh := rotate_marked_hill y p r' (a' - 1) jj' _ _ hjj' hs5 hp5
    obtain ⟨T, hT⟩ := O_head (a' - 1 - jj') (by omega)
      (Z (a' - 1) ++ .free :: ((F c' ++ .one :: (dk w' ++ .zero :: t')) ++ (dk u' ++ [.free]) ++
        O jj'))
    exact head_ne hA (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
    obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
      (Z (a - 1) ++ .free :: ((var3 v ++ F c ++ t) ++ [.free] ++ O jj))
    exact head_ne hA' (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  · obtain ⟨-, -, e⟩ := marked_hill_unique y p r r' (a - 1) (a' - 1) jj jj' [.free]
      (dk u' ++ [.free]) _ _ hjj hjj' hs4 hs5 hp4 hp5
    exact var3_vs_any v c' w' hx5.2.2.2.2.2.1 (F c ++ (t ++ [.free]))
      (.zero :: (t' ++ (dk u' ++ [.free]))) (by simpa [List.append_assoc] using e)

theorem dis46 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 4 v p x y) (h' : MMN.Rules.Rel 6 v' p x' y) : False := by
  obtain ⟨T6, hT6⟩ := image6_display v' p x' y h'
  obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
  · exact head_ne hA hT6 (by decide)
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
    have hodd := hx4.2.2.2.2.2.2.1
    exact hill_vs_101 (a - 1 - jj) (a - 1) (by omega) (by omega) _ _ (hh.symm.trans hT6)

theorem dis47 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 4 v p x y) (h' : MMN.Rules.Rel 7 v' p x' y) : False := by
  obtain ⟨r7, c7, b, e, w7, t7, hx7, hd7⟩ := disp7 h'
  obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
  swap
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
    obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
      (Z (a - 1) ++ .free :: ((var3 v ++ F c ++ t) ++ [.free] ++ O jj))
    exact head_ne hd7 (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  have et := (List.cons.inj (hA.symm.trans hd7)).2
  by_cases ha1 : a = 1
  swap
  · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by have := hx4.2.1; omega⟩
    rw [hk] at et; simp [O, List.replicate_succ] at et
  subst ha1
  have et2 := (List.cons.inj (show Sym.free :: (var3 v ++ F c ++ t) = Sym.free ::
    (F c7 ++ .free :: (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))) from et)).2
  cases v
  · obtain ⟨T, hT⟩ := free_cons_head c7 (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))
    rw [hT] at et2; simp [var3] at et2
  · rcases c7 with _ | c7
    · have hb : 2 ≤ b := by have := hx7.2.2.2.2.2.2; omega
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
      simp [var3, F, O, List.replicate_succ] at et2
    · obtain ⟨T, hT⟩ := free_cons_head c7 (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))
      rw [show F (c7 + 1) = .free :: F c7 by simp [F, List.replicate_succ], List.cons_append, hT]
        at et2
      simp [var3] at et2

theorem dis48 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 4 v p x y) (h' : MMN.Rules.Rel 8 v' p x' y) : False := by
  obtain ⟨u8, T8, hu8, hd8⟩ := disp8 h'
  obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
  · exact head_ne hA hd8 (by decide)
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
    exact last_vs_dk _ _ jj _ [.free] rfl u8 hu8 T8 (hh.symm.trans hd8)

theorem dis49 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel 4 v p x y) (h' : MMN.Rules.Rel 9 v' p x' y) : False := by
  obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
  obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
  swap
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
    obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
      (Z (a - 1) ++ .free :: ((var3 v ++ F c ++ t) ++ [.free] ++ O jj))
    exact head_ne hd9 (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  have et := (List.cons.inj (hA.symm.trans hd9)).2
  by_cases ha1 : a = 1
  swap
  · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by have := hx4.2.1; omega⟩
    rw [hk] at et; simp [O, List.replicate_succ] at et
  subst ha1
  have hnf := pat4_one_nofree hn hx4
  have et2 := (List.cons.inj (show Sym.free :: (var3 v ++ F c ++ t) = Sym.free ::
    (F c9 ++ .one :: .zero :: .free :: .one :: .zero :: (F e9 ++ .free :: dk u9)) from et)).2
  cases v <;> rcases c9 with _ | _ | c9
  · have e3 : F c ++ t = Sym.one :: Sym.zero :: (F e9 ++ Sym.free :: dk u9) := by
      simpa [var3, F, List.append_assoc] using et2
    have h2 := all_free_of_eq (Sym.one :: Sym.zero :: F e9) (dk u9) t c hnf (by rw [e3]; rfl)
    simp [F, List.replicate_succ] at h2
  · simp [var3, F] at et2
  · simp [var3, F, List.replicate_succ] at et2
  · simp [var3, F] at et2
  · have e3 : F c ++ t = Sym.free :: Sym.one :: Sym.zero :: (F e9 ++ Sym.free :: dk u9) := by
      simpa [var3, F, List.append_assoc] using et2
    have h2 := all_free_of_eq (Sym.free :: Sym.one :: Sym.zero :: F e9) (dk u9) t c hnf
      (by rw [e3]; rfl)
    simp [F, List.replicate_succ] at h2
  · simp [var3, F, List.replicate_succ] at et2

/-! ### Rule 5 -/

theorem dis56 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 5 v p x y) (h' : MMN.Rules.Rel 6 v' p x' y) : False := by
  obtain ⟨T6, hT6⟩ := image6_display v' p x' y h'
  obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5' h
  · exact head_ne hA hT6 (by decide)
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs5 hp5
    have hodd := hx5.2.2.2.2.2.2.2.2.1
    exact hill_vs_101 (a - 1 - jj) (a - 1) (by omega) (by omega) _ _ (hh.symm.trans hT6)

theorem dis58 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 5 v p x y) (h' : MMN.Rules.Rel 8 v' p x' y) : False := by
  obtain ⟨u8, T8, hu8, hd8⟩ := disp8 h'
  obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5' h
  · exact head_ne hA hd8 (by decide)
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs5 hp5
    exact last_vs_dk _ _ jj _ (dk u ++ [.free]) (by simp) u8 hu8 T8 (hh.symm.trans hd8)

theorem dis59 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 5 v p x y) (h' : MMN.Rules.Rel 9 v' p x' y) : False := by
  obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
  obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5' h
  swap
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs5 hp5
    obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
      (Z (a - 1) ++ .free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ (dk u ++ [.free]) ++ O jj))
    exact head_ne hd9 (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  have et := (List.cons.inj (hA.symm.trans hd9)).2
  by_cases ha1 : a = 1
  swap
  · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by have := hx5.2.2.1; omega⟩
    rw [hk] at et; simp [O, List.replicate_succ] at et
  subst ha1
  have et2 := (List.cons.inj (show Sym.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ dk u) =
    Sym.free :: (F c9 ++ .one :: .zero :: .free :: .one :: .zero :: (F e9 ++ .free :: dk u9))
    from et)).2
  have e3 : F c ++ .one :: (dk w ++ .zero :: (t ++ dk u)) =
      F c9 ++ .one :: (.zero :: .free :: .one :: .zero :: (F e9 ++ .free :: dk u9)) := by
    simpa [List.append_assoc] using et2
  have e4 := (List.cons.inj (free_run_unique c c9 _ _ rfl rfl e3).2).2
  obtain ⟨T, hT⟩ := dk_cons_one w hx5.2.2.2.2.2.1
  rw [hT] at e4
  simp at e4

theorem dis57 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 5 v p x y) (h' : MMN.Rules.Rel 7 v' p x' y) : False := by
  have hx : 2 * x.card < n := by omega
  have hx' : 2 * x'.card < n := by omega
  obtain ⟨r7, c7, b, e, w7, t7, hx7, hy7⟩ := h'
  have hd7 : (sym y).rotate p.val = .free :: .free ::
      (F c7 ++ .free :: (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))) := by
    have hh := rotate_at_hit y p r7 [] (img7 c7 b e w7 t7) (by simpa using hy7) hx7.2.2.1
    rw [hh]; simp [img7, List.append_assoc]
  obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5' h
  swap
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs5 hp5
    obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
      (Z (a - 1) ++ .free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ (dk u ++ [.free]) ++ O jj))
    exact head_ne hd7 (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  have hQ5 := Q_rule5 p x y hn r u a c w t hx5 hy5
  have hQ7 := Q_rule7 p x' y hn' r7 c7 b e w7 t7 hx7 hy7
  have hsrc := source7 p x' hn' r7 c7 b e w7 t7 hx7
  obtain ⟨hr, hu, ha, hs, hp, hw, htf, hav, hodd, hac, hex1, hex2⟩ := hx5
  obtain ⟨hr7, hs7, hp7, hw7, hv7, hb7, hcb⟩ := hx7
  have et := (List.cons.inj (hA.symm.trans hd7)).2
  by_cases ha1 : a = 1
  swap
  · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by omega⟩
    rw [hk] at et; simp [O, List.replicate_succ] at et
  subst ha1
  have hbpos : 0 < b := by rw [hb7]; exact vv2_pos x' hx' hv7
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have et2 := (List.cons.inj (show Sym.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ dk u) =
    Sym.free :: (F c7 ++ .free :: (O (b' + 1) ++ Z (b' + 1) ++ F e ++ .one ::
      (dk w7 ++ .zero :: t7))) from et)).2
  rw [F_free_append, show O (b' + 1) ++ Z (b' + 1) ++ F e ++ Sym.one :: (dk w7 ++ Sym.zero :: t7) =
    Sym.one :: (dk (bb b') ++ Sym.zero :: (F e ++ Sym.one :: (dk w7 ++ Sym.zero :: t7))) by
      rw [List.append_assoc, hill_cons (b' + 1) (by omega), Nat.add_sub_cancel]] at et2
  have e3 : F c ++ .one :: (dk w ++ .zero :: (t ++ dk u)) =
      F (c7 + 1) ++ .one :: (dk (bb b') ++ .zero :: (F e ++ .one :: (dk w7 ++ .zero :: t7))) := by
    simpa [List.append_assoc] using et2
  obtain ⟨hcc, et3⟩ := free_run_unique c (c7 + 1) _ _ rfl rfl e3
  obtain ⟨hwb, -⟩ := dyck_zero_unique w (bb b') hw.1 (dyck_bb b') _ _ (List.cons.inj et3).2
  have hb'1 : 1 ≤ b' := by
    rcases b' with _ | b'
    · obtain ⟨T, hT⟩ := dk_cons_one w hw
      rw [hwb] at hT; simp [bb, dk] at hT
    · omega
  have hgw : hgt w = b' := by rw [hwb, height_bb]
  -- speeds of `x'`
  have hR : Good (dk w7 ++ (dk (bb (b' + 1)) ++ t7)) :=
    good_append _ _ (good_dk _ hw7.1) (good_append _ _ (good_dk _ (dyck_bb _)) hsrc.1)
  have hv1 : vv x' 1 ≤ 1 := by
    have := height_at_least_min x' hx' (bb 1) (bb_dp 1 (by omega)) _ hR (by
      intro s
      rw [SQ_append _ _ _ (good_dk _ hw7.1), SQ_append _ _ _ (good_dk _ (dyck_bb _)), SQ_dk,
        SQ_dk, hsrc.2 s]
      ring)
    simpa using this
  have h3 := height_at_least_third x' hx' hv7 (b' + 1) hb7 w7 hw7 t7 hsrc.1 hsrc.2
  have h23 := hv7.2
  have hN3 := hv7.1
  have hQ' : ∀ s, Q s (MMN.word x) + (if s ≤ b' then 1 else 0) =
      Q s (MMN.word x') + (if s ≤ hgt w7 then 1 else 0) := by
    intro s
    have h5 := hQ5 s
    have h7 := hQ7 s
    rw [hgw] at h5
    split_ifs at h5 h7 ⊢ <;> omega
  have hg := gap_of_Q x' x b' (hgt w7) hQ'
  have g0 := hg 0
  have g1 := hg (b' - 1)
  have g2 := hg b'
  have nb1 := gap_below_second x' hx' (by omega) (b' - 1) (by omega)
  have nb2 := gap_below_second x' hx' (by omega) b' (by omega)
  have nf := gap_from_first x' hx' (by omega) b' (by omega)
  have hN : nuV x = nuV x' := by
    change gap (MMN.word x) 0 = gap (MMN.word x') 0
    split_ifs at g0 <;> omega
  obtain ⟨hv23, hvv⟩ := v23_of_gaps x hx b' hb'1 (by omega)
    (by split_ifs at g1 <;> omega) (by split_ifs at g2 <;> omega)
  rcases hex2 with h2 | h2
  · exact h2 ⟨rfl, hv23, by rw [hvv, hwb]⟩
  · omega

/-! ### Assembly -/

theorem low_disjoint (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (hi : i ≤ 5) (hij : i < j) (h : MMN.Rules.Rel i v p x y)
    (h' : MMN.Rules.Rel j v' p x' y) : False := by
  have hc := img_compat i j v v' p x x' y hn hn' h h'
  obtain ⟨hi1, -⟩ := pat_index i p x (rel_pat i v p x y h)
  obtain ⟨-, hj9⟩ := pat_index j p x' (rel_pat j v' p x' y h')
  interval_cases i <;> interval_cases j <;> first
    | omega
    | exact dis12 hn h h'
    | exact dis13 hn h h'
    | exact dis23 h h'
    | exact dis24 hn hn' h h'
    | exact dis25 hn hn' h h'
    | exact dis27 hn hn' h h'
    | exact dis29 hn hn' h h'
    | exact dis34 hn hn' h h'
    | exact dis35 hn hn' h h'
    | exact dis37 hn hn' h h'
    | exact dis39 hn hn' h h'
    | exact dis45 h h'
    | exact dis46 h h'
    | exact dis47 h h'
    | exact dis48 h h'
    | exact dis49 hn h h'
    | exact dis56 h h'
    | exact dis57 hn hn' h h'
    | exact dis58 h h'
    | exact dis59 h h'

end MMN.Disj
