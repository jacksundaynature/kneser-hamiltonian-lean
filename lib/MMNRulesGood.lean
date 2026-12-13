import MMNRulesCut

/-! Balanced symbol strings with free symbols only at height zero. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

def sh (L : List Sym) : ℤ :=
  (L.map fun a => match a with | .one => 1 | .zero => -1 | .free => 0).sum

@[simp] theorem sh_nil : sh [] = 0 := rfl
@[simp] theorem sh_cons (a : Sym) (L : List Sym) :
    sh (a :: L) = (match a with | .one => 1 | .zero => -1 | .free => 0) + sh L := by simp [sh]
@[simp] theorem sh_append (L R : List Sym) : sh (L ++ R) = sh L + sh R := by simp [sh]
@[simp] theorem sh_dk (D : List Bool) : sh (dk D) = ht D := by
  induction D with
  | nil => rfl
  | cons b D ih => cases b <;> simp [dk, ht_cons, ← ih]

/-- Every free symbol lies at height zero; all matched-symbol prefixes have nonnegative height. -/
structure Good (L : List Sym) : Prop where
  tot : sh L = 0
  nonneg : ∀ A B, L = A ++ B → 0 ≤ sh A
  sep : ∀ A B, L = A ++ .free :: B → sh A = 0

@[simp] theorem good_nil : Good [] := by
  constructor
  · rfl
  · intro A B h; simp_all
  · intro A B h; simp_all

theorem free_not_mem_dk (D : List Bool) : Sym.free ∉ dk D := by
  simp only [dk, List.mem_map, not_exists, not_and]
  intro b hb; cases b <;> decide

theorem good_dk (D : List Bool) (hD : IsDyck D) : Good (dk D) := by
  refine ⟨by simpa using hD.1, ?_, ?_⟩
  · intro A B he
    have hh : A = dk (D.take A.length) := by
      have hh := congrArg (List.take A.length) he
      simpa [dk, ← List.map_take] using hh.symm
    rw [hh, sh_dk]
    exact hD.2 _
  · intro A B he
    exact False.elim (free_not_mem_dk D (by rw [he]; simp))

/-- Split a balanced symbol string at any prefix whose total height is zero. -/
theorem good_split (A B : List Sym) (h : Good (A ++ B)) (hA : sh A = 0) :
    Good A ∧ Good B := by
  constructor
  · refine ⟨hA, ?_, ?_⟩
    · intro P S he; exact h.nonneg P (S ++ B) (by rw [he, List.append_assoc])
    · intro P S he; exact h.sep P (S ++ B) (by rw [he]; simp [List.append_assoc])
  · refine ⟨by have := h.tot; simp only [sh_append, hA, zero_add] at this; exact this, ?_, ?_⟩
    · intro P S he
      have hh := h.nonneg (A ++ P) S (by rw [he, List.append_assoc])
      simpa [hA] using hh
    · intro P S he
      have hh := h.sep (A ++ P) S (by rw [he, List.append_assoc])
      simpa [hA] using hh

/-- A balanced suffix can be removed without changing the prefix height. -/
theorem good_prefix (A B : List Sym) (h : Good (A ++ B)) (hB : sh B = 0) : Good A := by
  exact (good_split A B h (by have := h.tot; simpa [hB] using this)).1

theorem good_append (A B : List Sym) (ha : Good A) (hb : Good B) : Good (A ++ B) := by
  refine ⟨by simp [ha.tot, hb.tot], ?_, ?_⟩
  · intro P S he
    rcases List.append_eq_append_iff.mp he with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · rw [h1, sh_append, ha.tot, zero_add]
      exact hb.nonneg C S h2
    · exact ha.nonneg P C h1
  · intro P S he
    rcases List.append_eq_append_iff.mp he with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · rw [h1, sh_append, ha.tot, zero_add]
      exact hb.sep C S h2
    · cases C with
      | nil => simpa using (congrArg sh h1.symm).trans ha.tot
      | cons c C =>
        have hc : c = .free := by simpa using (congrArg List.head? h2).symm
        subst c
        exact ha.sep P C h1

@[simp] theorem good_free : Good [.free] := by
  constructor
  · simp
  · intro A B he
    cases A with
    | nil => simp
    | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at he
      have ha := he.1.symm
      have hA : A = [] := List.append_eq_nil_iff.mp he.2.symm |>.1
      simp [ha, hA]
  · intro A B he
    have hl := congrArg List.length he
    have : A = [] := List.length_eq_zero_iff.mp (by simp at hl; omega)
    simp [this]

@[simp] theorem good_free_cons (L : List Sym) : Good (.free :: L) ↔ Good L := by
  constructor
  · intro h; exact (good_split [.free] L h (by simp)).2
  · intro h; exact good_append [.free] L good_free h

theorem good_symU (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) : Good (symU Ds) := by
  induction Ds with
  | nil => exact good_nil
  | cons D Ds ih =>
    simp only [symU_cons, good_free_cons]
    exact good_append _ _ (good_dk D (hD D (by simp)))
      (ih (fun E hE => hD E (by simp [hE])))

end MMN.Rules
