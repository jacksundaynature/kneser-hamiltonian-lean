import MMNRulesGood

/-! Converting semantic balance into an explicit Dyck-block decomposition. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

def symPair (a : Sym) : Bool × Bool := (decide (a = .one), decide (a = .zero))
def pairSym (q : Bool × Bool) : Sym := if q.1 then .one else if q.2 then .zero else .free

@[simp] theorem pairSym_symPair (a : Sym) : pairSym (symPair a) = a := by cases a <;> rfl
@[simp] theorem decode_encode (L : List Sym) : (L.map symPair).map pairSym = L := by simp [Function.comp_def]

theorem sh_decode (L : List (Bool × Bool)) : sh (L.map pairSym) = MMN.hsum L := by
  induction L with
  | nil => rfl
  | cons q L ih => cases q with | mk a b => cases a <;> cases b <;> simp [pairSym, ih]

theorem good_cutOK (L : List Sym) (h : Good L) : MMN.CutOK (L.map symPair) := by
  constructor
  · intro q hq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
    cases a <;> decide
  · intro P S he
    rw [← sh_decode]
    apply h.nonneg _ (S.map pairSym)
    simpa only [decode_encode, List.map_append] using congrArg (List.map pairSym) he
  · intro P S he
    rw [← sh_decode]
    apply h.sep _ (S.map pairSym)
    simpa only [decode_encode, List.map_append, List.map_cons, pairSym, Bool.false_eq_true, ↓reduceIte] using congrArg (List.map pairSym) he
  · rw [← sh_decode, decode_encode]
    exact h.tot

/-- The desired wildcard parsing statement: every balanced tail starts with a Dyck block. -/
theorem good_blocks (L : List Sym) (h : Good L) :
    ∃ D Ds, IsDyck D ∧ (∀ E ∈ Ds, IsDyck E) ∧ L = dk D ++ symU Ds := by
  have hc := good_cutOK (.free :: L) ((good_free_cons _).mpr h)
  obtain ⟨Ds, hne, hd, h1, h0⟩ := MMN.cut_form ((.free :: L).map symPair) rfl hc
  have he : .free :: L = symU Ds := by
    apply sym_eq_of_bits
    · rw [readBits_symU]
      simpa only [List.map_map, Function.comp_def, symPair, readBits, zeroBits] using h1
    · rw [zeroBits_symU]
      simpa only [List.map_map, Function.comp_def, symPair, readBits, zeroBits] using h0
  obtain ⟨D, Ds, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨D, Ds, hd D (by simp), fun E hE => hd E (by simp [hE]), ?_⟩
  simpa only [symU_cons, List.cons.injEq, true_and] using he

/-- A true cyclic string with a balanced prefix before a free symbol has a balanced tail. -/
theorem good_tail (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (r : ℕ) (A t : List Sym) (hA : Good A)
    (h : (sym x).rotate r = A ++ .free :: t) : Good t := by
  have hc : (sym x).rotate (r + A.length) = .free :: (t ++ A) := by
    rw [← List.rotate_rotate, h, List.rotate_append_length_eq]
    rfl
  obtain ⟨Ds, _, hD, he⟩ := sym_cut_exists_nat x hx _ _ hc
  have hg : Good (.free :: (t ++ A)) := he ▸ good_symU Ds hD
  exact good_prefix t A ((good_free_cons _).mp hg) hA.tot

/-- Insert an arbitrary number of free symbols into the balanced grammar. -/
@[simp] theorem good_F (m : ℕ) : Good (F m) := by
  induction m with
  | zero => exact good_nil
  | succ m ih => simpa only [F, List.replicate_succ, good_free_cons] using ih

theorem dk_append (D E : List Bool) : dk (D ++ E) = dk D ++ dk E := by simp [dk]
theorem dk_cons (b : Bool) (D : List Bool) :
    dk (b :: D) = (if b then Sym.one else .zero) :: dk D := rfl
@[simp] theorem dk_nil : dk [] = [] := rfl
theorem dk_bb (a : ℕ) : dk (bb a) = O a ++ Z a := by simp [bb, dk, O, Z]

theorem dyck_bb (a : ℕ) : IsDyck (bb a) := by
  induction a with
  | zero => exact dyck_nil
  | succ a ih =>
    have he : bb (a + 1) = true :: (bb a ++ [false]) := by
      rw [bb, List.replicate_succ, List.replicate_succ']
      simp [bb, List.append_assoc]
    rw [he]
    exact dyck_hill _ ih

theorem bb_hill (a : ℕ) (ha : 1 ≤ a) : bb a = true :: (bb (a - 1) ++ [false]) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [bb, List.replicate_succ, List.replicate_succ']
  simp [bb, List.append_assoc]

end MMN.Rules
