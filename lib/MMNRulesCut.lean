import MMNRulesBlocks

/-! Symbol cut forms and their parsing. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

def symU (Ds : List (List Bool)) : List Sym :=
  (Ds.map fun D => Sym.free :: dk D).flatten

def zeroBits (s : List Sym) : List Bool := s.map fun a => decide (a = .zero)

@[simp] theorem symU_nil : symU [] = [] := rfl
@[simp] theorem symU_cons (D : List Bool) (Ds : List (List Bool)) :
    symU (D :: Ds) = .free :: (dk D ++ symU Ds) := by simp [symU]
@[simp] theorem symU_append (A B : List (List Bool)) : symU (A ++ B) = symU A ++ symU B := by
  simp [symU]
@[simp] theorem readBits_symU (Ds : List (List Bool)) : readBits (symU Ds) = xU Ds := by
  induction Ds with
  | nil => rfl
  | cons D Ds ih => simp [MMN.xU_cons, ih]
@[simp] theorem zeroBits_dk (D : List Bool) : zeroBits (dk D) = D.map not := by
  simp only [zeroBits, dk, List.map_map]
  congr 1
  funext b; cases b <;> rfl
@[simp] theorem zeroBits_symU (Ds : List (List Bool)) : zeroBits (symU Ds) = fU Ds := by
  induction Ds with
  | nil => rfl
  | cons D Ds ih =>
    simp only [symU_cons, zeroBits, List.map_cons, List.map_append, decide_false]
    change false :: (zeroBits (dk D) ++ zeroBits (symU Ds)) = _
    rw [zeroBits_dk, ih]
    simp [fU]

theorem sym_eq_of_bits (a b : List Sym) (h1 : readBits a = readBits b)
    (h0 : zeroBits a = zeroBits b) : a = b := by
  induction a generalizing b with
  | nil => simpa [readBits] using h1.symm
  | cons a as ih =>
    cases b with
    | nil => simp [readBits] at h1
    | cons b bs =>
      simp only [readBits_cons, List.cons.injEq] at h1
      have h0 : (decide (a = .zero) = decide (b = .zero)) ∧ zeroBits as = zeroBits bs :=
        List.cons.inj h0
      have hab : a = b := by cases a <;> cases b <;> simp_all
      exact congrArg₂ List.cons hab (ih bs h1.2 h0.2)

theorem zeroBits_sym (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    zeroBits (sym x) = MMN.word (fac x) := by
  classical
  have hd := disjoint_fac x hx
  simp only [zeroBits, sym, MMN.word, List.map_ofFn, Function.comp_def]
  congr 1
  funext j
  by_cases hj : j ∈ x
  · have hjf : j ∉ fac x := fun h => Finset.disjoint_left.mp hd hj h
    simp [symAt, hj, hjf]
  · simp [symAt, hj]

theorem sym_rotate (x : Finset (Fin n)) (c : Fin n) :
    (sym x).rotate c.val = List.ofFn (fun j : Fin n => symAt x (c + j)) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < n := by simpa using h2
  simp only [List.getElem_rotate, sym, List.getElem_ofFn, List.length_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.val_add]
  exact Nat.add_comm _ _ |> congrArg (· % n)

/-- At every unmatched zero, the true symbol string has a Dyck block decomposition. -/
theorem sym_cut_exists (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n)
    (hc : symAt x c = .free) :
    ∃ Ds, Ds ≠ [] ∧ (∀ D ∈ Ds, IsDyck D) ∧ (sym x).rotate c.val = symU Ds := by
  obtain ⟨hcx, hcf⟩ := (symAt_free x c).mp hc
  obtain ⟨Ds, hne, hD, h1, h0⟩ := MMN.cut_exists x hx c hcx hcf
  refine ⟨Ds, hne, hD, sym_eq_of_bits _ _ ?_ ?_⟩
  · rw [readBits_symU]
    exact (sym_word_rotate x c.val).trans h1
  · rw [show zeroBits ((sym x).rotate c.val) = (zeroBits (sym x)).rotate c.val from
      List.map_rotate _ _ _, zeroBits_sym x hx, zeroBits_symU]
    exact h0

/-- The same cut statement, with a natural rotation parameter. -/
theorem sym_cut_exists_nat (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ)
    (L : List Sym) (h : (sym x).rotate r = .free :: L) :
    ∃ Ds, Ds ≠ [] ∧ (∀ D ∈ Ds, IsDyck D) ∧ .free :: L = symU Ds := by
  have hr : (sym x).rotate (r : Fin n).val = (sym x).rotate r := by
    simpa only [Fin.val_natCast, sym_length] using List.rotate_mod (sym x) r
  have hc : symAt x (r : Fin n) = .free := by
    have hh := congrArg (fun l => l[0]?) (hr.trans h)
    rw [sym_rotate] at hh
    simpa [List.getElem?_ofFn, Nat.pos_of_neZero n] using hh
  obtain ⟨Ds, hn, hd, he⟩ := sym_cut_exists x hx (r : Fin n) hc
  exact ⟨Ds, hn, hd, h.symm.trans (hr.symm.trans he)⟩

end MMN.Rules
