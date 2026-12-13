import MMNRulesSourceCounts

/-! The cyclic wraparound edit in rule 8. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem height_append (u w : List Bool) (hu : IsDyck u) (hw : IsDyck w) :
    hgt (u ++ w) = max (hgt u) (hgt w) := by
  have hh (s : ℕ) : MMN.hillOn (u ++ w) s ↔ MMN.hillOn u s ∨ MMN.hillOn w s := by
    simp only [MMN.hillOn, MMN.iterate_r10_append hu hw, ne_eq, List.append_eq_nil_iff,
      not_and_or]
    tauto
  have he (s : ℕ) : s ≤ hgt (u ++ w) ↔ s ≤ hgt u ∨ s ≤ hgt w := by
    simpa only [hillOn_iff (u ++ w) (MMN.dyck_append hu hw), hillOn_iff u hu, hillOn_iff w hw] using hh s
  have h0 := (he (hgt (u ++ w))).mp le_rfl
  have h1 := (he (hgt u)).mpr (Or.inl le_rfl)
  have h2 := (he (hgt w)).mpr (Or.inr le_rfl)
  omega

theorem source8 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (c b e : ℕ) (hx : pat8 p x r u c b e) :
    ∀ s, Q s (MMN.word x) = MMN.bq s u + MMN.bq s (bb b) + MMN.bq s (bb 1) + SQ s [] := by
  obtain ⟨hr, hu, hb, hs, hp, rest⟩ := hx
  let S := dk u ++ dk (bb 1) ++ [.free] ++ F c ++ dk (bb b) ++ F e ++ [.free]
  have hS : (sym x).rotate r = S := by
    simpa only [S, dk_bb_pos b hb, show dk (bb 1) = [.one, .zero] by simp [dk, bb],
      List.append_assoc, List.cons_append, List.nil_append] using hs
  have g1 := good_dk u hu.1
  have g2 := good_append _ _ g1 (good_dk _ (dyck_bb 1))
  have g3 := good_append _ _ g2 good_free
  have g4 := good_append _ _ g3 (good_F c)
  have g5 := good_append _ _ g4 (good_dk _ (dyck_bb b))
  have g6 := good_append _ _ g5 (good_F e)
  have g7 : Good S := good_append _ _ g6 good_free
  intro s
  rw [Q_of_symbols x r S hS g7 (by simp [S]) s]
  dsimp only [S]
  rw [SQ_append _ _ _ g6, SQ_append _ _ _ g5, SQ_append _ _ _ g4,
    SQ_append _ _ _ g3, SQ_append _ _ _ g2, SQ_append _ _ _ g1]
  simp only [SQ_dk, SQ_F, SQ_free_cons, SQ_nil]
  omega

theorem Q_rule8 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (c b e : ℕ) (hx : pat8 p x r u c b e)
    (hy : (sym y).rotate r = img8 u c b e) :
    ∀ s, Q s (MMN.word y) + (if s ≤ b - 1 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt u then 1 else 0) := by
  have hsrc := source8 p x hn r u c b e hx
  obtain ⟨hr, hu, hb, hs, hp, rest⟩ := hx
  let A := dk u ++ [.one, .zero, .zero] ++ F c ++ [.free] ++ dk (bb (b - 1)) ++ [.free] ++ F e
  let T := dk (true :: ((u ++ bb 1) ++ [false])) ++ F c ++ [.free] ++ dk (bb (b - 1)) ++ [.free] ++ F e
  have hi : img8 u c b e = A ++ [.one] := by simp [img8, A, dk_bb, List.append_assoc]
  have ht : [.one] ++ A = T := by simp [A, T, dk_append, dk_cons, dk, bb, List.append_assoc]
  have hty : (sym y).rotate (r + A.length) = T := by
    rw [← List.rotate_rotate, hy, hi, List.rotate_append_length_eq, ht]
  have hu1 := MMN.dyck_append hu.1 (dyck_bb 1)
  have g1 := good_dk _ (dyck_hill _ hu1)
  have g2 := good_append _ _ g1 (good_F c)
  have g3 := good_append _ _ g2 good_free
  have g4 := good_append _ _ g3 (good_dk _ (dyck_bb (b - 1)))
  have g5 := good_append _ _ g4 good_free
  have g6 : Good T := good_append _ _ g5 (good_F e)
  have hh : hgt (u ++ bb 1) = hgt u := by
    rw [height_append u (bb 1) hu.1 (dyck_bb 1), height_bb]
    have := height_pos u hu
    omega
  intro s
  rw [Q_of_symbols y _ T hty g6 (by simp [T]) s, hsrc s]
  dsimp only [T]
  rw [SQ_append _ _ _ g5, SQ_append _ _ _ g4, SQ_append _ _ _ g3,
    SQ_append _ _ _ g2, SQ_append _ _ _ g1]
  simp only [SQ_dk, SQ_F, SQ_free_cons, SQ_nil]
  rw [MMN.bq_hill hu1 s, MMN.bq_append hu.1 (dyck_bb 1) s]
  simp only [hillOn_iff _ hu1 s, hh, bq_bb]
  split_ifs <;> omega

end MMN.Rules
