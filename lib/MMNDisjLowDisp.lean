import MMNDisjLowTools

/-! The images of rules 1--5 and the domains of rules 1--3, read from the marked position. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem rot_at (x : Finset (Fin n)) (p : Fin n) (r : ℕ) (A B : List Sym)
    (hs : (sym x).rotate r = A ++ B) (hp : ((r + A.length : ℕ) : Fin n) = p) :
    (sym x).rotate p.val = B ++ A := by
  have hh := rotate_after_prefix x r A B hs
  have hpv := congrArg Fin.val hp
  simp only [Fin.val_natCast] at hpv
  rwa [hpv] at hh

theorem Z_split (a j : ℕ) (hj : j ≤ a) : Z a = Z j ++ Z (a - j) := by
  simp only [Z, ← List.replicate_add]; congr 1; omega

theorem hill_syms (a : ℕ) (ha : 1 ≤ a) :
    [Sym.one] ++ O (a - 1) ++ Z (a - 1) ++ [Sym.zero] = O a ++ Z a := by
  rw [← dk_bb, dk_bb_pos a ha]

theorem F_pred (m : ℕ) (hm : 1 ≤ m) : F m = .free :: F (m - 1) := by
  conv_lhs => rw [show m = (m - 1) + 1 by omega]
  simp [F, List.replicate_succ]

/-! ### Images -/

theorem disp1 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel 1 v p x y) :
    ∃ u, Dp u ∧ (sym y).rotate p.val = .zero :: (F (ell x) ++ .one :: dk u) := by
  obtain ⟨r, u, ⟨hr, hu, hs, hp⟩, hy⟩ := h
  have hh := rotate_at_hit y p r (dk u) (.zero :: .free :: .free :: (F (ell x - 2) ++ [.one]))
    (by simpa [img1, List.append_assoc] using hy) (by simpa [dk_length] using hp)
  have hl : 3 ≤ ell x := by unfold ell; omega
  have hF : F (ell x) = .free :: .free :: F (ell x - 2) := by
    conv_lhs => rw [show ell x = (ell x - 2) + 1 + 1 by omega]
    simp [F, List.replicate_succ]
  refine ⟨u, hu, ?_⟩
  rw [hh, hF]; simp [List.append_assoc]

/-- Rules 2 and 3 share the shifted mountain `- 1^(a-1) 0^(a-1) -` and the marked range. -/
theorem disp_even (y : Finset (Fin n)) (p : Fin n) (r a : ℕ) (R : List Sym) (ha : 1 ≤ a)
    (hy : (sym y).rotate r = [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ R)
    (hp : hits p r a (2 * a)) :
    (∃ m j, 1 ≤ m ∧ m + j = a - 1 ∧
        (sym y).rotate p.val = Z m ++ .free :: (R ++ .free :: (O (a - 1) ++ Z j))) ∨
      (sym y).rotate p.val = .free :: (R ++ .free :: (O (a - 1) ++ Z (a - 1))) := by
  obtain ⟨j, hj0, hj1, hp⟩ := hp
  by_cases hj : j + 1 < 2 * a
  · left
    refine ⟨a - 1 - (j - a), j - a, by omega, by omega, ?_⟩
    have hh := rot_at y p r ([.free] ++ O (a - 1) ++ Z (j - a))
      (Z (a - 1 - (j - a)) ++ .free :: R)
      (by rw [hy, Z_split (a - 1) (j - a) (by omega)]; simp [List.append_assoc])
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [List.append_assoc]
  · right
    have hh := rot_at y p r ([.free] ++ O (a - 1) ++ Z (a - 1)) (.free :: R)
      (by rw [hy]; simp [List.append_assoc])
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [List.append_assoc]

theorem disp2 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 2 v p x y) :
    ∃ r a t, pat2 p x r a t ∧
      ((∃ m j, 1 ≤ m ∧ m + j = a - 1 ∧
        (sym y).rotate p.val = Z m ++ .free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z j))) ∨
       (sym y).rotate p.val = .free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z (a - 1)))) := by
  obtain ⟨r, a, t, hx, hy⟩ := h
  exact ⟨r, a, t, hx, disp_even y p r a (var3 v ++ t) hx.2.1
    (by rw [hy]; simp [img2, List.append_assoc]) hx.2.2.2.1⟩

theorem disp3 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 3 v p x y) :
    ∃ r a c w t, pat3 p x r a c w t ∧
      ((∃ m j, 1 ≤ m ∧ m + j = a - 1 ∧
        (sym y).rotate p.val = Z m ++ .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z j))) ∨
       (sym y).rotate p.val = .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z (a - 1)))) := by
  obtain ⟨r, a, c, w, t, hx, hy⟩ := h
  exact ⟨r, a, c, w, t, hx, disp_even y p r a _ hx.2.1
    (by rw [hy]; simp [img3, List.append_assoc]) hx.2.2.2.1⟩

/-- Rules 4 and 5 share the shifted mountain with the marked range on its left free or its ones. -/
theorem disp_odd (y : Finset (Fin n)) (p : Fin n) (r a : ℕ) (U R : List Sym) (ha : 1 ≤ a)
    (hy : (sym y).rotate r = U ++ [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ R)
    (hp : hits p r U.length (U.length + a)) :
    (sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free :: (R ++ U)) ∨
      ∃ j, j < a - 1 ∧ (sym y).rotate r = (U ++ [.free]) ++ dk (bb (a - 1)) ++ .free :: R ∧
        ((r + (U ++ [Sym.free]).length + j : ℕ) : Fin n) = p := by
  obtain ⟨j, hj0, hj1, hp⟩ := hp
  by_cases hj : j = U.length
  · left
    subst hj
    have hh := rot_at y p r U (.free :: (O (a - 1) ++ Z (a - 1) ++ .free :: R))
      (by rw [hy]; simp [List.append_assoc]) hp
    rw [hh]; simp [List.append_assoc]
  · right
    refine ⟨j - U.length - 1, by omega, by rw [hy, dk_bb]; simp [List.append_assoc], ?_⟩
    convert hp using 2; simp; omega

theorem disp4 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 4 v p x y) :
    ∃ r a c t, pat4 p x r a c t ∧
      ((sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free :: (var3 v ++ F c ++ t)) ∨
      ∃ j, j < a - 1 ∧ (sym y).rotate r = [.free] ++ dk (bb (a - 1)) ++ .free :: (var3 v ++ F c ++ t) ∧
        ((r + [Sym.free].length + j : ℕ) : Fin n) = p) := by
  obtain ⟨r, a, c, t, hx, hy⟩ := h
  refine ⟨r, a, c, t, hx, ?_⟩
  have hd := disp_odd y p r a [] (var3 v ++ F c ++ t) hx.2.1
    (by rw [hy]; simp [img4, List.append_assoc]) (by simpa using hx.2.2.2.1)
  simpa [List.append_assoc] using hd

theorem disp5 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 5 v p x y) :
    ∃ r u a c w t, pat5 p x r u a c w t ∧
      ((sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ dk u)) ∨
      ∃ j, j < a - 1 ∧ (sym y).rotate r = (dk u ++ [.free]) ++ dk (bb (a - 1)) ++ .free ::
          (F c ++ .one :: (dk w ++ .zero :: t)) ∧
        ((r + (dk u ++ [Sym.free]).length + j : ℕ) : Fin n) = p) := by
  obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
  refine ⟨r, u, a, c, w, t, hx, ?_⟩
  exact disp_odd y p r a (dk u) _ hx.2.2.1
    (by rw [hy]; simp [img5, List.append_assoc]) (by simpa [dk_length] using hx.2.2.2.2.1)

/-! ### Domains of rules 1--3 -/

theorem pat1_disp {p : Fin n} {y : Finset (Fin n)} (h : Pat 1 p y) :
    ∃ u, Dp u ∧ (sym y).rotate p.val = .free :: .one :: .zero :: (F (ell y - 1) ++ dk u) := by
  obtain ⟨r, u, hr, hu, hs, hp⟩ := h
  have hh := rotate_at_hit y p r (dk u) (.free :: .one :: .zero :: F (ell y - 1))
    (by simpa [List.append_assoc] using hs) (by simpa [dk_length] using hp)
  exact ⟨u, hu, by rw [hh]; simp⟩

theorem pat23_disp {p : Fin n} {y : Finset (Fin n)} (hn : 2 * y.card + 3 ≤ n)
    (h : Pat 2 p y ∨ Pat 3 p y) :
    ∃ a j P, 1 ≤ a ∧ j < a ∧ a % 2 = 0 ∧ 2 ≤ nuV y ∧
      (sym y).rotate p.val = Z (a - j) ++ .free :: (P ++ O a ++ Z j) := by
  rcases h with h | h
  · have hnu := domain_nu 2 p y hn h
    obtain ⟨r, a, t, hr, ha, hs, ⟨j, hj0, hj1, hp⟩, _, _, heven⟩ := h
    refine ⟨a, j - a, F 2 ++ t, ha, by omega, heven, hnu, ?_⟩
    have hh := rot_at y p r (O a ++ Z (j - a)) (Z (a - (j - a)) ++ F 3 ++ t)
      (by rw [← List.append_assoc, ← List.append_assoc, List.append_assoc (O a),
            ← Z_split a (j - a) (by omega), ← hill_syms a ha]
          simpa [List.append_assoc] using hs)
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [F, List.append_assoc, List.replicate_succ]
  · have hnu := domain_nu 3 p y hn h
    obtain ⟨r, a, c, w, t, hr, ha, hs, ⟨j, hj0, hj1, hp⟩, _, heven, _, _⟩ := h
    refine ⟨a, j - a, F c ++ dk w ++ .free :: t, ha, by omega, heven, hnu, ?_⟩
    have hh := rot_at y p r (O a ++ Z (j - a))
      (Z (a - (j - a)) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t)
      (by rw [show O a ++ Z (j - a) ++ (Z (a - (j - a)) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t)
            = O a ++ (Z (j - a) ++ Z (a - (j - a))) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t by
              simp [List.append_assoc],
            ← Z_split a (j - a) (by omega), ← hill_syms a ha]
          simpa [List.append_assoc] using hs)
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [List.append_assoc, F_cons_append]

end MMN.Disj
