import MMNRulesBlocks
import MMNRulesPartition

/-! Rule 1 increases the partition, and skips a partition under V23. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

@[simp] theorem bq_ten (s : ℕ) : MMN.bq s [true, false] = if s = 0 then 1 else 0 := by
  cases s with
  | zero => simp [MMN.bq]
  | succ s => simp [MMN.bq, Function.iterate_succ_apply, MMN.iterate_r10_nil]

theorem Q_pat1 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (hx : pat1 p x r u) (s : ℕ) :
    Q s (MMN.word x) = MMN.bq s u + if s = 0 then 1 else 0 := by
  have he : ell x - 1 = (ell x - 2) + 1 := by unfold ell; omega
  have hxb := congrArg readBits hx.2.2.1
  have hr : readBits ((sym x).rotate r) = (MMN.word x).rotate r := sym_word_rotate x r
  simp only [hr, readBits_append, readBits_dk, readBits_cons, readBits_nil,
    readBits_F, decide_true, decide_false] at hxb
  calc
    Q s (MMN.word x) = Q s ((MMN.word x).rotate r) :=
      (Q_isRotated s (List.IsRotated.forall _ r)).symm
    _ = Q s (u ++ [false] ++ [true, false] ++ List.replicate (ell x - 2) false ++ [false]) := by
      rw [hxb, he, List.replicate_succ']
      simp [List.append_assoc]
    _ = MMN.bq s u + if s = 0 then 1 else 0 := by
      rw [Q_two_blocks s u [true, false] hx.2.1.1 (dyck_hill [] dyck_nil), bq_ten]

theorem Q_img1 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (hx : pat1 p x r u)
    (hy : (sym y).rotate r = img1 x u) (s : ℕ) :
    Q s (MMN.word y) = MMN.bq s u + if s ≤ hgt u then 1 else 0 := by
  have he : ell x - 2 + 2 = ell x := by unfold ell; omega
  have he' : ell x - 1 + 1 = ell x := by unfold ell; omega
  have hyb := congrArg readBits hy
  have hr : readBits ((sym y).rotate r) = (MMN.word y).rotate r := sym_word_rotate y r
  simp only [hr, img1, readBits_append, readBits_dk, readBits_cons, readBits_nil,
    readBits_F, decide_true, decide_false] at hyb
  calc
    Q s (MMN.word y) = Q s ((MMN.word y).rotate r) :=
      (Q_isRotated s (List.IsRotated.forall _ r)).symm
    _ = Q s ((u ++ [false, false, false] ++ List.replicate (ell x - 2) false) ++ [true]) := by rw [hyb]; rfl
    _ = Q s ([true] ++ (u ++ [false, false, false] ++ List.replicate (ell x - 2) false)) :=
      Q_isRotated s List.isRotated_append
    _ = Q s ((true :: (u ++ [false])) ++ List.replicate (ell x - 1 + 1) false) := by
      have hf : [false, false] ++ List.replicate (ell x - 2) false =
          List.replicate (ell x - 1 + 1) false := by
        rw [he', ← he]
        simp only [List.replicate_succ, Nat.add_sub_cancel, List.cons_append, List.nil_append]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        congrArg (fun l => Q s (true :: (u ++ false :: l))) hf
    _ = MMN.bq s (true :: (u ++ [false])) :=
      Q_one_block s _ (dyck_hill u hx.2.1.1) (ell x - 1)
    _ = MMN.bq s u + if s ≤ hgt u then 1 else 0 := by
      rw [MMN.bq_hill hx.2.1.1 s]
      simp only [hillOn_iff u hx.2.1.1 s]

/-- **T9.6 (part1).** -/
theorem part1 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool)
    (hx : pat1 p x r u) (hy : (sym y).rotate r = img1 x u) :
    PLT (psiX x) (psiX y) ∧ (V23 x → Gap2 x.card (psiX x) (psiX y)) := by
  have hc := rule_card 1 false p x y hn ⟨r, u, hx, hy⟩
  have hb := height_pos u hx.2.1
  apply part_from_one x y (by omega) (by omega) hc (hgt u) hb
  · intro s
    rw [Q_pat1 p x hn r u hx s, Q_img1 p x y hn r u hx hy s]
    simp only [Nat.le_zero]
    omega
  · apply Vl_le_of_Q_zero
    intro s hs
    rw [Q_pat1 p x hn r u hx s, bq_zero_of_height_le u hx.2.1.1 s hs]
    simp [show s ≠ 0 by omega]

end MMN.Rules
