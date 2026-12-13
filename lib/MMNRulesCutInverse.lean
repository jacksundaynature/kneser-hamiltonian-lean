import MMNRulesCut

/-! Uniqueness of Dyck cut forms and recognition of the true matching. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- A balanced block followed by a zero cannot be a proper prefix of a Dyck block. -/
theorem dyck_boundary_length (D E A B : List Bool) (hD : ht D = 0) (hE : IsDyck E)
    (h : D ++ false :: A = E ++ B) : E.length ≤ D.length := by
  by_contra hle
  have hn : D.length + 1 ≤ E.length := by omega
  have hh := congrArg (List.take (D.length + 1)) h
  rw [List.take_append_of_le_length hn] at hh
  have hd : (D ++ false :: A).take (D.length + 1) = D ++ [false] := by
    simp [List.take_append]
  rw [hd] at hh
  have hp := hE.2 (D.length + 1)
  rw [← hh, ht_append, hD] at hp
  simp at hp

/-- Dyck blocks separated by zeros have a unique decomposition. -/
theorem xU_injective_dyck (Ds Es : List (List Bool))
    (hD : ∀ D ∈ Ds, IsDyck D) (hE : ∀ E ∈ Es, IsDyck E)
    (h : xU Ds = xU Es) : Ds = Es := by
  have hl : Ds.length = Es.length := by
    have hh := congrArg ht h
    rw [MMN.ht_xU Ds hD, MMN.ht_xU Es hE] at hh
    omega
  induction Ds generalizing Es with
  | nil => exact (List.length_eq_zero_iff.mp (by simpa using hl.symm)).symm
  | cons D Ds ih =>
    cases Es with
    | nil => simp at hl
    | cons E Es =>
      have hd := hD D (by simp)
      have he := hE E (by simp)
      have hds : ∀ F ∈ Ds, IsDyck F := fun F hF => hD F (by simp [hF])
      have hes : ∀ F ∈ Es, IsDyck F := fun F hF => hE F (by simp [hF])
      have heq : D ++ xU Ds = E ++ xU Es := by simpa only [MMN.xU_cons, List.cons.injEq, true_and] using h
      have hde : D = E := by
        cases Ds with
        | nil =>
          have : Es = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
          simpa [this, xU] using heq
        | cons D' Ds =>
          cases Es with
          | nil => simp at hl
          | cons E' Es =>
            have hl1 := dyck_boundary_length D E (D' ++ xU Ds) (xU (E' :: Es)) hd.1 he heq
            have hl2 := dyck_boundary_length E D (E' ++ xU Es) (xU (D' :: Ds)) he.1 hd heq.symm
            have hlen : D.length = E.length := by omega
            have hh := congrArg (List.take D.length) heq
            simpa [hlen] using hh
      subst E
      have hrest := List.append_cancel_left heq
      exact congrArg (D :: ·) (ih Es hds hes hrest (by simpa using hl))

/-- A specified Dyck cut determines both the matched and the unmatched zero symbols. -/
theorem sym_of_cut (y : Finset (Fin n)) (hy : 2 * y.card < n) (c : Fin n)
    (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D)
    (h : (MMN.word y).rotate c.val = xU Ds) : (sym y).rotate c.val = symU Ds := by
  obtain ⟨hc1, hc0⟩ := MMN.unmatched_of_cut y hy c Ds hne hD h
  obtain ⟨Es, _, hE, h1, h0⟩ := MMN.cut_exists y hy c hc1 hc0
  have he : Es = Ds := xU_injective_dyck Es Ds hE hD (h1.symm.trans h)
  subst Es
  apply sym_eq_of_bits
  · rw [readBits_symU]
    exact (sym_word_rotate y c.val).trans h
  · rw [show zeroBits ((sym y).rotate c.val) = (zeroBits (sym y)).rotate c.val from
      List.map_rotate _ _ _, zeroBits_sym y hy, zeroBits_symU]
    exact h0

end MMN.Rules
