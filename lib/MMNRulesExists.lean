import MMNRulesRealize
import MMNRulesPart24

/-! Existence of the images of all nine rules. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

attribute [local simp] good_append good_dk dyck_bb dyck_hill MMN.dyck_append

private theorem good_ten : Good [.one, .zero] := good_dk [true, false] (dyck_hill [] dyck_nil)

private theorem len_dk (u : List Bool) : (dk u).length = u.length := by simp [dk]

private theorem exists_image1 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (hx : pat1 p x r u) :
    ∃ y : Finset (Fin n), (sym y).rotate r = img1 x u := by
  have hu := hx.2.1.1
  have he : 3 ≤ ell x := by unfold ell; omega
  have hl : (img1 x u).length = n := by
    have hh := congrArg List.length hx.2.2.1
    simp only [List.length_rotate, sym_length, List.length_append, len_dk,
      List.length_cons, List.length_nil, F, List.length_replicate] at hh
    simp only [img1, List.length_append, len_dk, List.length_cons, List.length_nil,
      F, List.length_replicate]
    omega
  let A := dk u ++ [.zero]
  let B := [.free] ++ F (ell x - 2) ++ [.one]
  have hi : img1 x u = A ++ .free :: B := by simp [dk_append, dk_cons, img1, A, B, List.append_assoc]
  apply exists_sym_rotate_cut _ hl r A.length (B ++ A)
  · rw [hi, List.rotate_append_length_eq]; rfl
  · have hh : B ++ A = [.free] ++ F (ell x - 2) ++ dk (true :: (u ++ [false])) := by
      simp [dk_append, dk_cons, A, B, List.append_assoc]
    rw [hh]
    exact (good_append _ _ (good_append _ _ good_free (good_F _)) (good_dk _ (dyck_hill _ hu)))

private theorem exists_image24 (x : Finset (Fin n)) (hn : 2 * x.card < n) (r a : ℕ)
    (t : List Sym) (v : Bool) (ha : 1 ≤ a)
    (hs : (sym x).rotate r = dk (bb a) ++ [.free, .free, .free] ++ t) :
    ∃ y : Finset (Fin n), (sym y).rotate r = [.free] ++ dk (bb (a - 1)) ++ [.free] ++ var3 v ++ t := by
  have ht : Good t := by
    have hh := good_tail x hn r (dk (bb a)) (.free :: .free :: t) (by simp)
      (by simpa [List.append_assoc] using hs)
    simpa using hh
  apply exists_sym_rotate_good
  · have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, len_dk,
      bb, List.length_replicate, List.length_cons, List.length_nil] at hh
    have hv : (var3 v).length = 3 := by cases v <;> rfl
    simp only [List.length_append, len_dk, bb, List.length_replicate,
      List.length_cons, List.length_nil, hv]
    omega
  · simp [ht]
  · simp

private theorem exists_image35 (x : Finset (Fin n)) (hn : 2 * x.card < n) (r a c : ℕ)
    (u w : List Bool) (t : List Sym) (ha : 1 ≤ a) (hu : IsDyck u) (hw : IsDyck w)
    (hs : (sym x).rotate r = dk u ++ dk (bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t) :
    ∃ y : Finset (Fin n), (sym y).rotate r = dk u ++ [.free] ++ dk (bb (a - 1)) ++ [.free] ++ F c ++
      dk (true :: (w ++ [false])) ++ t := by
  have ht : Good t := by
    apply good_tail x hn r (dk u ++ dk (bb a) ++ F c ++ [.free] ++ dk w) t
    · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hu) (good_dk _ (dyck_bb _))) (good_F _)) good_free) (good_dk _ hw))
    · simpa only [List.append_assoc, List.singleton_append] using hs
  apply exists_sym_rotate_good
  · have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, len_dk,
      bb, F, List.length_replicate, List.length_cons, List.length_nil] at hh
    simp only [List.length_append, len_dk, bb, F, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hu) good_free) (good_dk _ (dyck_bb _))) good_free) (good_F _)) (good_dk _ (dyck_hill _ hw))) ht)
  · simp

private theorem exists_image6 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r b : ℕ) (w : List Bool) (t : List Sym) (hx : pat6 p x r b w t) :
    ∃ y : Finset (Fin n), (sym y).rotate r = img6 b w t := by
  obtain ⟨hr, hb, hs, hp, hw, htf, hv, hbv⟩ := hx
  have ht : Good t := by
    apply good_tail x (by omega) r (dk (bb b) ++ [.one, .zero] ++ [.free] ++ dk w) t
    · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ (dyck_bb _)) good_ten) good_free) (good_dk _ hw.1))
    · simpa [dk_bb_pos b hb, List.append_assoc] using hs
  have hi : img6 b w t = [.free] ++ dk (bb (b - 1)) ++ [.free] ++
      dk ([true, false] ++ (true :: (w ++ [false]))) ++ t := by
    simp [dk_append, dk_cons, img6, dk_bb, List.append_assoc]
  rw [hi]
  apply exists_sym_rotate_good
  · have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, List.length_cons,
      List.length_nil, O, Z, List.length_replicate, len_dk] at hh
    simp only [List.length_append, List.length_cons, List.length_nil, len_dk,
      bb, List.length_replicate]
    omega
  · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ good_free (good_dk _ (dyck_bb _))) good_free) (good_dk _ (MMN.dyck_append (dyck_hill [] dyck_nil) (dyck_hill _ hw.1)))) ht)
  · simp

private theorem exists_image7 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r c b e : ℕ) (w : List Bool) (t : List Sym) (hx : pat7 p x r c b e w t) :
    ∃ y : Finset (Fin n), (sym y).rotate r = img7 c b e w t := by
  obtain ⟨hr, hs, hp, hw, hv, hb, hbc⟩ := hx
  have ht : Good t := by
    apply good_tail x (by omega) r
      ([.one, .zero] ++ F c ++ [.free] ++ dk (bb b) ++ F e ++ [.free] ++ dk w) t
    · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ good_ten (good_F _)) good_free) (good_dk _ (dyck_bb _))) (good_F _)) good_free) (good_dk _ hw.1))
    · simpa [dk_bb, List.append_assoc] using hs
  have hi : img7 c b e w t = [.free, .free] ++ F c ++ [.free] ++ dk (bb b) ++ F e ++
      dk (true :: (w ++ [false])) ++ t := by
    simp [dk_append, dk_cons, img7, dk_bb, List.append_assoc]
  rw [hi]
  apply exists_sym_rotate_good
  · have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, List.length_cons,
      List.length_nil, O, Z, F, List.length_replicate, len_dk] at hh
    simp only [List.length_append, List.length_cons, List.length_nil, len_dk,
      bb, F, List.length_replicate]
    omega
  · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ good_free good_free) (good_F _)) good_free) (good_dk _ (dyck_bb _))) (good_F _)) (good_dk _ (dyck_hill _ hw.1))) ht)
  · simp

private theorem exists_image8 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (c b e : ℕ) (hx : pat8 p x r u c b e) :
    ∃ y : Finset (Fin n), (sym y).rotate r = img8 u c b e := by
  obtain ⟨hr, hu, hb, hs, hp, hv, hbv, hbc⟩ := hx
  have hl : (img8 u c b e).length = n := by
    have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, List.length_cons,
      List.length_nil, O, Z, F, List.length_replicate, len_dk] at hh
    simp only [img8, List.length_append, List.length_cons, List.length_nil, len_dk,
      O, Z, F, List.length_replicate]
    omega
  let A := dk u ++ [.one, .zero, .zero] ++ F c
  let B := dk (bb (b - 1)) ++ [.free] ++ F e ++ [.one]
  have hi : img8 u c b e = A ++ .free :: B := by
    simp [dk_append, dk_cons, img8, A, B, dk_bb, List.append_assoc]
  apply exists_sym_rotate_cut _ hl r A.length (B ++ A)
  · rw [hi, List.rotate_append_length_eq]; rfl
  · have hh : B ++ A = dk (bb (b - 1)) ++ [.free] ++ F e ++
        dk (true :: ((u ++ [true, false]) ++ [false])) ++ F c := by
      simp [dk_append, dk_cons, A, B, List.append_assoc]
    rw [hh]
    exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ (dyck_bb _)) good_free) (good_F _)) (good_dk _ (dyck_hill _ (MMN.dyck_append hu.1 (dyck_hill [] dyck_nil))))) (good_F _))

private theorem exists_image9 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (c e : ℕ) (hx : pat9 p x r u c e) :
    ∃ y : Finset (Fin n), (sym y).rotate r = img9 u c e := by
  obtain ⟨hr, hu, hs, hp, hv, h3⟩ := hx
  have hi : img9 u c e = dk u ++ [.free, .free] ++ F c ++ [.one, .zero] ++ [.free] ++
      [.one, .zero] ++ F e ++ [.free] := by simp [img9, List.append_assoc]
  rw [hi]
  apply exists_sym_rotate_good
  · have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, List.length_cons,
      List.length_nil, F, List.length_replicate, len_dk] at hh
    simp only [List.length_append, List.length_cons, List.length_nil, len_dk,
      F, List.length_replicate]
    omega
  · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hu.1) (good_append _ _ good_free good_free)) (good_F _)) good_ten) good_free) good_ten) (good_F _)) good_free)
  · simp

/-- **T9.1 (existence).** The image string is the symbol string of a vertex: some `y` has it, with
the matching displayed. -/
theorem rule_exists (i : ℕ) (v : Bool) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : Pat i p x) : ∃ y, Rel i v p x y := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp only [Pat, Rel] at hx ⊢
  · obtain ⟨r, u, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image1 p x hn r u hx
    exact ⟨y, r, u, hx, hy⟩
  · obtain ⟨r, a, t, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image24 x (by omega) r a t v hx.2.1
      (by simpa [dk_bb_pos a hx.2.1, F, List.append_assoc] using hx.2.2.1)
    refine ⟨y, r, a, t, hx, ?_⟩
    simpa [img2, dk_bb, List.append_assoc] using hy
  · obtain ⟨r, a, c, w, t, hx⟩ := hx
    have hpat := hx
    obtain ⟨_, ha, hs, _, _, _, _, hw⟩ := hx
    obtain ⟨y, hy⟩ := exists_image35 x (by omega) r a c [] w t ha dyck_nil hw.1
      (by simpa [dk_bb_pos a ha, List.append_assoc] using hs)
    refine ⟨y, r, a, c, w, t, hpat, ?_⟩
    simpa [dk_append, dk_cons, img3, dk_bb, List.append_assoc] using hy
  · obtain ⟨r, a, c, t, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image24 x (by omega) r a (F c ++ t) v hx.2.1
      (by simpa [dk_bb_pos a hx.2.1, F, List.append_assoc] using hx.2.2.1)
    refine ⟨y, r, a, c, t, hx, ?_⟩
    simpa [img4, dk_bb, List.append_assoc] using hy
  · obtain ⟨r, u, a, c, w, t, hx⟩ := hx
    have hpat := hx
    obtain ⟨_, hu, ha, hs, _, hw, _⟩ := hx
    obtain ⟨y, hy⟩ := exists_image35 x (by omega) r a c u w t ha hu hw.1
      (by simpa [dk_bb_pos a ha, List.append_assoc] using hs)
    refine ⟨y, r, u, a, c, w, t, hpat, ?_⟩
    simpa [dk_append, dk_cons, img5, dk_bb, List.append_assoc] using hy
  · obtain ⟨r, b, w, t, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image6 p x hn r b w t hx
    exact ⟨y, r, b, w, t, hx, hy⟩
  · obtain ⟨r, c, b, e, w, t, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image7 p x hn r c b e w t hx
    exact ⟨y, r, c, b, e, w, t, hx, hy⟩
  · obtain ⟨r, u, c, b, e, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image8 p x hn r u c b e hx
    exact ⟨y, r, u, c, b, e, hx, hy⟩
  · obtain ⟨r, u, c, e, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image9 p x hn r u c e hx
    exact ⟨y, r, u, c, e, hx, hy⟩

end MMN.Rules
