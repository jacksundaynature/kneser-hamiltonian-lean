import MMNRulesDefs

/-! Reading vertices and connector disjointness from their symbol strings. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

@[simp] theorem sym_length (x : Finset (Fin n)) : (sym x).length = n := by
  simp [sym]

@[simp] theorem symAt_one (x : Finset (Fin n)) (j : Fin n) :
    symAt x j = .one ↔ j ∈ x := by
  classical
  simp only [symAt]
  split_ifs <;> simp_all

@[simp] theorem symAt_zero (x : Finset (Fin n)) (j : Fin n) :
    symAt x j = .zero ↔ j ∉ x ∧ j ∈ fac x := by
  classical
  simp only [symAt]
  split_ifs <;> simp_all

@[simp] theorem symAt_free (x : Finset (Fin n)) (j : Fin n) :
    symAt x j = .free ↔ j ∉ x ∧ j ∉ fac x := by
  classical
  simp only [symAt]
  split_ifs <;> simp_all

/-- The binary word is obtained by retaining exactly the `one` symbols. -/
theorem sym_word (x : Finset (Fin n)) :
    (sym x).map (fun s => decide (s = .one)) = MMN.word x := by
  classical
  simp [sym, MMN.word, List.map_ofFn, Function.comp_def]

theorem sym_word_rotate (x : Finset (Fin n)) (r : ℕ) :
    ((sym x).rotate r).map (fun s => decide (s = .one)) = (MMN.word x).rotate r := by
  rw [List.map_rotate, sym_word]

theorem sym_injective : Function.Injective (sym : Finset (Fin n) → List Sym) := by
  intro x y h
  have hh := List.ofFn_injective h
  ext j
  have := congrFun hh j
  simpa only [symAt_one] using (congrArg (fun s => s = Sym.one) this).to_iff

/-- Number of `one` symbols, expressed as a sum. -/
def ones (s : List Sym) : ℕ := (s.map fun a => if a = .one then 1 else 0).sum

@[simp] theorem ones_nil : ones [] = 0 := rfl
@[simp] theorem ones_cons (a : Sym) (s : List Sym) :
    ones (a :: s) = (if a = .one then 1 else 0) + ones s := by simp [ones]
@[simp] theorem ones_append (s t : List Sym) : ones (s ++ t) = ones s + ones t := by
  simp [ones]
@[simp] theorem ones_replicate (a : Sym) (m : ℕ) :
    ones (List.replicate m a) = m * (if a = .one then 1 else 0) := by simp [ones]
@[simp] theorem ones_O (m : ℕ) : ones (O m) = m := by simp [O]
@[simp] theorem ones_Z (m : ℕ) : ones (Z m) = 0 := by simp [Z]
@[simp] theorem ones_F (m : ℕ) : ones (F m) = 0 := by simp [F]
@[simp] theorem ones_var3 (v : Bool) : ones (var3 v) = 1 := by cases v <;> simp [var3]

@[simp] theorem ones_rotate (s : List Sym) (r : ℕ) : ones (s.rotate r) = ones s := by
  exact ((List.rotate_perm s r).map _).sum_eq

@[simp] theorem ones_sym (x : Finset (Fin n)) : ones (sym x) = x.card := by
  classical
  simp [ones, sym, List.map_ofFn, Function.comp_def, List.sum_ofFn]

/-- Symbol compatibility is the pointwise content of the connector conclusion. -/
def Compatible (a b : Sym) : Prop :=
  ¬ (a = .one ∧ b = .zero) ∧ ¬ (a = .zero ∧ b = .one)

@[simp] theorem compatible_self (a : Sym) : Compatible a a := by cases a <;> simp [Compatible]
@[simp] theorem compatible_same (s : List Sym) : List.Forall₂ Compatible s s :=
  List.forall₂_same.mpr (fun _ _ => compatible_self _)

theorem forall₂_rotate {α β : Type*} {R : α → β → Prop} {s : List α} {t : List β}
    (h : List.Forall₂ R s t) (r : ℕ) : List.Forall₂ R (s.rotate r) (t.rotate r) := by
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod, ← h.length_eq]
  exact List.rel_append (List.forall₂_drop _ h) (List.forall₂_take _ h)

theorem forall₂_unrotate {α β : Type*} {R : α → β → Prop} {s : List α} {t : List β}
    (r : ℕ) (h : List.Forall₂ R (s.rotate r) (t.rotate r)) : List.Forall₂ R s t := by
  have hl : s.length = t.length := by simpa using h.length_eq
  by_cases hz : s.length = 0
  · have hs : s = [] := List.length_eq_zero_iff.mp hz
    have ht : t = [] := List.length_eq_zero_iff.mp (hl.symm.trans hz)
    simp [hs, ht]
  · have hm : r % s.length < s.length := Nat.mod_lt _ (Nat.pos_of_ne_zero hz)
    rw [← List.rotate_mod s r, ← List.rotate_mod t r, ← hl] at h
    have hh := forall₂_rotate h (s.length - r % s.length)
    rw [List.rotate_rotate, List.rotate_rotate,
      Nat.add_sub_of_le (Nat.le_of_lt hm), List.rotate_length, hl, List.rotate_length] at hh
    exact hh

theorem disjoint_of_compatible (x y : Finset (Fin n))
    (hx : 2 * x.card < n) (hy : 2 * y.card < n)
    (h : List.Forall₂ Compatible (sym x) (sym y)) :
    Disjoint x (fac y) ∧ Disjoint y (fac x) := by
  have hj (j : Fin n) : Compatible (symAt x j) (symAt y j) := by
    have := h.get (i := j.val) (by simpa using j.isLt) (by simpa using j.isLt)
    simpa [sym, List.get_eq_getElem] using this
  constructor
  · rw [Finset.disjoint_left]
    intro j h1 h2
    have hn : j ∉ y := fun h => Finset.disjoint_left.mp (disjoint_fac y hy) h h2
    exact (hj j).1 ⟨(symAt_one x j).mpr h1, (symAt_zero y j).mpr ⟨hn, h2⟩⟩
  · rw [Finset.disjoint_left]
    intro j h1 h2
    have hn : j ∉ x := fun h => Finset.disjoint_left.mp (disjoint_fac x hx) h h2
    exact (hj j).2 ⟨(symAt_zero x j).mpr ⟨hn, h2⟩, (symAt_one y j).mpr h1⟩

end MMN.Rules
