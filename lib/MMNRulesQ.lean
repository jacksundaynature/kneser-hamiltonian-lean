import MMNRulesSymbols

/-! Binary words and invariance under an edit with the same first deletion. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

def readBits (s : List Sym) : List Bool := s.map fun a => decide (a = .one)

@[simp] theorem readBits_dk (u : List Bool) : readBits (dk u) = u := by
  simp only [readBits, dk, List.map_map]
  have h : (fun b : Bool => decide ((if b then Sym.one else .zero) = .one)) = id := by
    funext b; cases b <;> rfl
  simpa [Function.comp_def, h]
@[simp] theorem readBits_F (m : ℕ) : readBits (F m) = List.replicate m false := by
  simp [readBits, F]
@[simp] theorem readBits_append (s t : List Sym) :
    readBits (s ++ t) = readBits s ++ readBits t := by simp [readBits]
@[simp] theorem readBits_cons (a : Sym) (s : List Sym) :
    readBits (a :: s) = decide (a = .one) :: readBits s := rfl
@[simp] theorem readBits_nil : readBits [] = [] := rfl

/-- Equal length and equal soliton counts determine the speed partition by definition. -/
theorem psi_eq_of_Q_eq (a b : List Bool) (hl : a.length = b.length)
    (hq : ∀ s, Q s a = Q s b) : psi (Vl a) = psi (Vl b) := by
  have hg : gap a = gap b := by funext s; simp only [gap, hq]
  simp only [Vl, hg, hl]

/-- At positive levels the counts only depend on the first cyclic deletion. -/
theorem Q_eq_of_rc_eq (a b : List Bool) (h0 : a.count true = b.count true)
    (h1 : rc a = rc b) (s : ℕ) : Q s a = Q s b := by
  cases s with
  | zero => exact h0
  | succ s => simp only [Q, Function.iterate_succ_apply, h1]

@[simp] theorem r10_falses (m : ℕ) : r10 (List.replicate m false) = List.replicate m false := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

/-- Deleting once commutes with a prefix consisting entirely of zeros. -/
theorem r10_falses_append (m : ℕ) (l : List Bool) :
    r10 (List.replicate m false ++ l) = List.replicate m false ++ r10 l := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

/-- The two binary strings for rule 9 have exactly the same first deletion. -/
theorem rc_rule9 (u : List Bool) (hu : IsDyck u) (c e : ℕ) :
    rc (u ++ [true, false] ++ List.replicate c false ++ [false, false, false] ++
      [true, false] ++ List.replicate e false ++ [false]) =
    rc (u ++ [false, false] ++ List.replicate c false ++ [true, false, false] ++
      [true, false] ++ List.replicate e false ++ [false]) := by
  rw [rc_of_not _ (by rw [List.getLast?_append]; simp),
    rc_of_not _ (by rw [List.getLast?_append]; simp)]
  simp only [List.append_assoc]
  rw [r10_append _ _ (MMN.dyck_sep hu _), r10_append _ _ (MMN.dyck_sep hu _)]
  simp only [r10_tf, r10_f, r10_falses_append, List.cons_append, List.nil_append]
  induction c with
  | zero => simp
  | succ c ih => simpa [List.replicate_succ] using congrArg (false :: ·) ih

/-- **T9.12 (part9).** -/
theorem part9 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : Rel 9 false p x y) : psiX y = psiX x := by
  obtain ⟨r, u, c, e, hx, hy⟩ := h
  have hxb := congrArg readBits hx.2.2.1
  have hyb := congrArg readBits hy
  have hr (z : Finset (Fin n)) : readBits ((sym z).rotate r) = (MMN.word z).rotate r :=
    sym_word_rotate z r
  simp only [hr, readBits_append, readBits_dk, readBits_cons, readBits_nil, readBits_F,
    List.replicate_succ, List.replicate_zero, decide_true, decide_false] at hxb
  simp only [hr, img9, readBits_append, readBits_dk, readBits_cons, readBits_nil, readBits_F,
    decide_true, decide_false] at hyb
  have h0 : ((MMN.word y).rotate r).count true = ((MMN.word x).rotate r).count true := by
    rw [hxb, hyb]
    simp [List.count_append, List.count_cons, List.count_replicate]
  have h1 : rc ((MMN.word y).rotate r) = rc ((MMN.word x).rotate r) := by
    rw [hxb, hyb]
    exact (rc_rule9 u hx.2.1.1 c e).symm
  apply psi_eq_of_Q_eq _ _ (by simp [MMN.word])
  intro s
  calc
    Q s (MMN.word y) = Q s ((MMN.word y).rotate r) :=
      (Q_isRotated s (List.IsRotated.forall _ r)).symm
    _ = Q s ((MMN.word x).rotate r) := Q_eq_of_rc_eq _ _ h0 h1 s
    _ = Q s (MMN.word x) := Q_isRotated s (List.IsRotated.forall _ r)

end MMN.Rules
