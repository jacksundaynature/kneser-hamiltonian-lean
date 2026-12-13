import MMNRulesGoodCut

/-! Additive soliton counts for balanced symbol strings. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

def SQ (s : ℕ) (L : List Sym) : ℕ := MMN.bq s (readBits L)

@[simp] theorem iterate_false_cons (s : ℕ) (L : List Bool) :
    r10^[s] (false :: L) = false :: r10^[s] L := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [Function.iterate_succ_apply', ih, r10_f]

theorem iterate_dyck_append_any (s : ℕ) (D E : List Bool) (hD : IsDyck D) :
    r10^[s] (D ++ E) = r10^[s] D ++ r10^[s] E := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact r10_append _ _ (MMN.dyck_sep (hD.iterate_r10 s) _)

theorem iterate_xU_append_any (s : ℕ) (Ds : List (List Bool))
    (hD : ∀ D ∈ Ds, IsDyck D) (E : List Bool) :
    r10^[s] (xU Ds ++ E) = r10^[s] (xU Ds) ++ r10^[s] E := by
  induction Ds with
  | nil => simp [xU, MMN.iterate_r10_nil]
  | cons D Ds ih =>
    simp only [MMN.xU_cons, List.cons_append, iterate_false_cons, List.append_assoc]
    rw [iterate_dyck_append_any s D _ (hD D (by simp)),
      iterate_dyck_append_any s D _ (hD D (by simp)), ih (fun F hF => hD F (by simp [hF]))]
    simp [List.append_assoc]

theorem bq_xU (s : ℕ) (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) :
    MMN.bq s (xU Ds) = (Ds.map (MMN.bq s)).sum := by
  induction Ds with
  | nil => simp [xU]
  | cons D Ds ih =>
    simp only [MMN.xU_cons, MMN.bq, iterate_false_cons,
      iterate_dyck_append_any s D _ (hD D (by simp)), List.count_cons, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero, List.count_append, List.map_cons, List.sum_cons]
    exact congrArg ((MMN.bq s D) + ·) (ih (fun F hF => hD F (by simp [hF])))

/-- A balanced prefix never creates a deletion across its right boundary. -/
theorem SQ_append (s : ℕ) (A B : List Sym) (hA : Good A) : SQ s (A ++ B) = SQ s A + SQ s B := by
  obtain ⟨D, Ds, hd, hds, rfl⟩ := good_blocks A hA
  simp only [SQ, readBits_append, readBits_dk, readBits_symU, MMN.bq, List.append_assoc]
  rw [iterate_dyck_append_any s D _ hd, iterate_dyck_append_any s D _ hd,
    iterate_xU_append_any s Ds hds]
  simp [List.count_append, Nat.add_assoc]

@[simp] theorem SQ_nil (s : ℕ) : SQ s [] = 0 := by simp [SQ]
@[simp] theorem SQ_dk (s : ℕ) (D : List Bool) : SQ s (dk D) = MMN.bq s D := by simp [SQ]
@[simp] theorem SQ_free_cons (s : ℕ) (L : List Sym) : SQ s (.free :: L) = SQ s L := by
  simp [SQ, MMN.bq, iterate_false_cons]
@[simp] theorem SQ_F (s m : ℕ) : SQ s (F m) = 0 := by
  induction m with
  | zero => exact SQ_nil s
  | succ m ih => simpa only [F, List.replicate_succ, SQ_free_cons] using ih

/-- The cyclic and linear deletion counts agree when a free separator is displayed. -/
theorem Q_good_free (s : ℕ) (A B : List Sym) (hA : Good A) (hB : Good B) :
    Q s (readBits (A ++ .free :: B)) = SQ s A + SQ s B := by
  have hr : Q s (readBits (A ++ .free :: B)) = Q s (false :: readBits (B ++ A)) := by
    simpa only [readBits_append, readBits_cons, show decide (Sym.free = Sym.one) = false from rfl, List.cons_append]
      using Q_isRotated s (List.isRotated_append (l := readBits A) (l' := false :: readBits B))
  rw [hr]
  obtain ⟨D, Ds, hd, hds, he⟩ := good_blocks (B ++ A) (good_append B A hB hA)
  have hb : false :: readBits (B ++ A) = xU (D :: Ds) := by
    rw [he]; simp [MMN.xU_cons]
  rw [hb, Q_xU s _ (by simp) (by simpa using And.intro hd hds)]
  have heq : SQ s (B ++ A) = MMN.bq s D + (Ds.map (MMN.bq s)).sum := by
    rw [he, SQ_append _ _ _ (good_dk D hd)]
    rw [SQ_dk]
    change MMN.bq s D + MMN.bq s (readBits (symU Ds)) = _
    rw [readBits_symU, bq_xU s Ds hds]
  rw [SQ_append s B A hB] at heq
  change MMN.bq s D + (Ds.map (MMN.bq s)).sum = _
  omega

theorem Q_good (s : ℕ) (L : List Sym) (h : Good L) (hf : Sym.free ∈ L) :
    Q s (readBits L) = SQ s L := by
  obtain ⟨A, B, he⟩ := List.mem_iff_append.mp hf
  subst L
  have ha : sh A = 0 := h.sep A B rfl
  obtain ⟨hA, hB⟩ := good_split A (.free :: B) h ha
  rw [Q_good_free s A B hA ((good_free_cons _).mp hB), SQ_append s A _ hA, SQ_free_cons]

/-- Use a displayed symbol pattern to calculate a vertex's cyclic counts. -/
theorem Q_of_symbols (x : Finset (Fin n)) (r : ℕ) (L : List Sym)
    (he : (sym x).rotate r = L) (hg : Good L) (hf : Sym.free ∈ L) (s : ℕ) :
    Q s (MMN.word x) = SQ s L := by
  rw [← Q_isRotated s (List.IsRotated.forall (MMN.word x) r)]
  rw [← sym_word_rotate x r]
  change Q s (readBits ((sym x).rotate r)) = _
  rw [he]
  exact Q_good s L hg hf

end MMN.Rules
