import MMNOneRun
namespace MMN.Top
theorem finite_positive_lists (k : ℕ) :
    {p : List ℕ | (∀ j ∈ p, 0 < j) ∧ p.sum ≤ k}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton []).subset fun p hp => ?_
    have := List.length_le_sum_of_one_le p hp.1
    aesop
  | succ k ih =>
    refine ((Set.Finite.image2 List.cons (Set.finite_Iic (k + 1)) ih).insert []).subset ?_
    rintro (_ | ⟨j, p⟩) hp
    · simp
    · simp at hp
      grind
theorem reach_of_finite_range {α β : Type*} [LinearOrder β]
    (ψ : α → β) (top : β) (hfin : (Set.range ψ).Finite)
    (R : α → α → Prop)
    (hstep : ∀ a, ψ a ≠ top → ∃ b, Relation.EqvGen R a b ∧ ψ a < ψ b) :
    ∀ a, ∃ b, Relation.EqvGen R a b ∧ ψ b = top := by
  intro a
  obtain ⟨_, ⟨b, hab, rfl⟩, hmax⟩ := (hfin.subset (t := {p | ∃ b, Relation.EqvGen R a b ∧ ψ b = p})
    (by rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩)).exists_maximal ⟨ψ a, a, .refl a, rfl⟩
  refine ⟨b, hab, by_contra fun h => ?_⟩
  obtain ⟨c, hbc, hlt⟩ := hstep b h
  exact hlt.not_ge (hmax ⟨c, hab.trans _ _ _ hbc, rfl⟩ hlt.le)
theorem lex_reach_of_positive_sum {α : Type*} (k : ℕ) (ψ : α → List ℕ)
    (hpos : ∀ a j, j ∈ ψ a → 0 < j) (hsum : ∀ a, (ψ a).sum = k)
    (R : α → α → Prop)
    (hstep : ∀ a, ψ a ≠ [k] →
      ∃ b, Relation.EqvGen R a b ∧ List.Lex (· < ·) (ψ a) (ψ b)) :
    ∀ a, ∃ b, Relation.EqvGen R a b ∧ ψ b = [k] :=
  reach_of_finite_range ψ [k] ((finite_positive_lists k).subset (by rintro _ ⟨a, rfl⟩; exact ⟨hpos a, (hsum a).le⟩)) R hstep
theorem singleton_iff_length_one_of_sum (p : List ℕ) (k : ℕ) (hsum : p.sum = k) :
    p = [k] ↔ p.length = 1 :=
  ⟨by rintro rfl; rfl, fun h => by obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp h; simpa using hsum⟩
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem nu_one_iff (x : Finset (Fin n)) (hk : 1 ≤ x.card) (hx : 2 * x.card < n) :
    nuV x = 1 ↔ ∃ i < n, x = MMN.sBlock n x.card i :=
  ⟨sBlock_of_first_gap_one x hx, fun ⟨i, hi, he⟩ => by
    change Q 0 (MMN.word x) - Q 1 (MMN.word x) = 1
    rw [he]; exact first_gap_sBlock hk (by omega) ⟨i, hi⟩⟩
theorem psiX_top (x : Finset (Fin n)) (hk : 1 ≤ x.card) (hx : 2 * x.card < n) :
    psiX x = [x.card] ↔ nuV x = 1 := by
  rw [singleton_iff_length_one_of_sum _ _ (isPart_psiX x hx).2.2.2]
  simp [psiX, psi, Vl, nuV]
theorem lex_reach {α : Type*} (k : ℕ) (ψ : α → List ℕ) (hP : ∀ a, IsPart k (ψ a))
    (R : α → α → Prop) (hstep : ∀ a, ψ a ≠ [k] → ∃ b, Relation.EqvGen R a b ∧ PLT (ψ a) (ψ b)) :
    ∀ a, ∃ b, Relation.EqvGen R a b ∧ ψ b = [k] :=
  lex_reach_of_positive_sum k ψ (fun a => (hP a).2.1) (fun a => (hP a).2.2) R hstep
theorem reach_sv {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) (R : MMN.V n k → MMN.V n k → Prop)
    (hstep : ∀ v : MMN.V n k, psiX v.1 ≠ [k] → ∃ w, Relation.EqvGen R v w ∧ PLT (psiX v.1) (psiX w.1)) :
    ∀ v : MMN.V n k, ∃ i, Relation.EqvGen R v (MMN.sv n k (by omega) i) := by
  intro v
  obtain ⟨w, hvw, hw⟩ := lex_reach k (fun w : MMN.V n k => psiX w.1)
    (fun w => by simpa only [w.2] using (isPart_psiX w.1 (by simpa only [w.2] using hn)).2) R hstep v
  have hwk : 1 ≤ w.1.card := by simpa only [w.2] using hk
  have hwn : 2 * w.1.card < n := by simpa only [w.2] using hn
  obtain ⟨i, _, hi⟩ := (nu_one_iff w.1 hwk hwn).mp ((psiX_top w.1 hwk hwn).mp (by simpa only [w.2] using hw))
  have he : w = MMN.sv n k (by omega) i := Subtype.ext (by simpa only [MMN.sv, w.2] using hi)
  grind
end MMN.Top
