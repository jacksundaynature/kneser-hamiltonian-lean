import MMNOneRun

/-!
# The top vertices and the lexicographic reachability driver

All four fixed N11a targets are proved using the original definitions, imported
from the completed MMNPart library. The finite-range argument needs only
positivity and a fixed sum, rather than the full partition ordering condition.
-/

namespace MMN.Top

/-- Positive lists of bounded sum form a finite set, without any sorting assumption. -/
theorem finite_positive_lists (k : ℕ) :
    {p : List ℕ | (∀ j ∈ p, 0 < j) ∧ p.sum ≤ k}.Finite := by
  induction k with
  | zero =>
      apply (Set.finite_singleton ([] : List ℕ)).subset
      intro p hp
      have hlen := List.length_le_sum_of_one_le p (fun j hj => hp.1 j hj)
      have hsum := hp.2
      have : p.length = 0 := by omega
      simpa using List.length_eq_zero_iff.mp this
  | succ k ih =>
      apply ((Set.Finite.image2 List.cons (Set.finite_Iic (k + 1)) ih).insert []).subset
      intro p hp
      cases p with
      | nil => exact Set.mem_insert _ _
      | cons j p =>
          apply Set.mem_insert_of_mem
          refine ⟨j, ?_, p, ?_, rfl⟩
          · have := hp.2
            simp only [List.sum_cons] at this
            exact Nat.le_of_add_right_le this
          · refine ⟨fun a ha => hp.1 a (by simp [ha]), ?_⟩
            have hj := hp.1 j (by simp)
            have hs := hp.2
            simp only [List.sum_cons] at hs
            omega

/-- A finite set of values in a linear order is enough for the reachability driver.
The type of states itself need not be finite. -/
theorem reach_of_finite_range {α β : Type*} [LinearOrder β]
    (ψ : α → β) (top : β) (hfin : (Set.range ψ).Finite)
    (R : α → α → Prop)
    (hstep : ∀ a, ψ a ≠ top → ∃ b, Relation.EqvGen R a b ∧ ψ a < ψ b) :
    ∀ a, ∃ b, Relation.EqvGen R a b ∧ ψ b = top := by
  classical
  intro a
  let S : Set β := {p | ∃ b, Relation.EqvGen R a b ∧ ψ b = p}
  have hS : S.Finite := hfin.subset (by
    rintro p ⟨b, _, rfl⟩
    exact ⟨b, rfl⟩)
  have hne : S.Nonempty := ⟨ψ a, a, Relation.EqvGen.refl a, rfl⟩
  obtain ⟨p, hp, hmax⟩ := hS.exists_maximal hne
  obtain ⟨b, hab, rfl⟩ := hp
  refine ⟨b, hab, ?_⟩
  by_contra h
  obtain ⟨c, hbc, hlt⟩ := hstep b h
  have hc : ψ c ∈ S := ⟨c, hab.trans _ _ _ hbc, rfl⟩
  exact (not_le_of_gt hlt) (hmax hc (le_of_lt hlt))

/-- The mathematical content of T11a.3, with the partition interface expanded.
This also covers `k = 0`: if a state exists, the step hypothesis is contradictory. -/
theorem lex_reach_of_positive_sum {α : Type*} (k : ℕ) (ψ : α → List ℕ)
    (hpos : ∀ a j, j ∈ ψ a → 0 < j) (hsum : ∀ a, (ψ a).sum = k)
    (R : α → α → Prop)
    (hstep : ∀ a, ψ a ≠ [k] →
      ∃ b, Relation.EqvGen R a b ∧ List.Lex (· < ·) (ψ a) (ψ b)) :
    ∀ a, ∃ b, Relation.EqvGen R a b ∧ ψ b = [k] := by
  have hfin : (Set.range ψ).Finite := (finite_positive_lists k).subset (by
    rintro p ⟨a, rfl⟩
    exact ⟨hpos a, (hsum a).le⟩)
  exact reach_of_finite_range ψ [k] hfin R hstep

/-- The list-theoretic core of T11a.2. -/
theorem singleton_iff_length_one_of_sum (p : List ℕ) (k : ℕ) (hsum : p.sum = k) :
    p = [k] ↔ p.length = 1 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp h
    simpa using hsum

/-- Sorting may be replaced by any permutation of the speed list. -/
theorem perm_singleton_iff_length_one (p v : List ℕ) (k : ℕ)
    (hperm : p.Perm v) (hsum : p.sum = k) :
    p = [k] ↔ v.length = 1 := by
  rw [singleton_iff_length_one_of_sum p k hsum, hperm.length_eq]

/-- The vertex-level endpoint conversion, separated from the concrete partition interface. -/
theorem reach_sv_of_partition_data {n k : ℕ} [NeZero n] (hkn : k ≤ n)
    (ψ : MMN.V n k → List ℕ)
    (hpos : ∀ v j, j ∈ ψ v → 0 < j) (hsum : ∀ v, (ψ v).sum = k)
    (htop : ∀ v, ψ v = [k] → ∃ i < n, v.1 = MMN.sBlock n k i)
    (R : MMN.V n k → MMN.V n k → Prop)
    (hstep : ∀ v, ψ v ≠ [k] →
      ∃ w, Relation.EqvGen R v w ∧ List.Lex (· < ·) (ψ v) (ψ w)) :
    ∀ v, ∃ i, Relation.EqvGen R v (MMN.sv n k hkn i) := by
  intro v
  obtain ⟨w, hvw, hw⟩ := lex_reach_of_positive_sum k ψ hpos hsum R hstep v
  obtain ⟨i, _, hi⟩ := htop w hw
  have he : w = MMN.sv n k hkn i := Subtype.ext hi
  exact ⟨i, he ▸ hvw⟩

open KneserW KneserFactor MMN.Part Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- T11a.1: a single glider is exactly a nonempty cyclic interval. -/
theorem nu_one_iff (x : Finset (Fin n)) (hk : 1 ≤ x.card) (hx : 2 * x.card < n) :
    nuV x = 1 ↔ ∃ i < n, x = MMN.sBlock n x.card i := by
  constructor
  · exact sBlock_of_first_gap_one x hx
  · rintro ⟨i, hi, he⟩
    change Q 0 (MMN.word x) - Q 1 (MMN.word x) = 1
    calc
      _ = Q 0 (MMN.word (MMN.sBlock n x.card i)) -
          Q 1 (MMN.word (MMN.sBlock n x.card i)) := by rw [← he]
      _ = 1 := first_gap_sBlock hk (by omega) ⟨i, hi⟩

/-- T11a.2: the top partition is equivalent to having one glider. -/
theorem psiX_top (x : Finset (Fin n)) (hk : 1 ≤ x.card) (hx : 2 * x.card < n) :
    psiX x = [x.card] ↔ nuV x = 1 := by
  have hsum := (isPart_psiX x hx).2.2.2
  have hlen : (psiX x).length = nuV x := by simp [psiX, psi, Vl, nuV]
  rw [singleton_iff_length_one_of_sum (psiX x) x.card hsum, hlen]

/-- T11a.3: strict progress among partitions forces an accessible top endpoint. -/
theorem lex_reach {α : Type*} (k : ℕ) (ψ : α → List ℕ) (hP : ∀ a, IsPart k (ψ a))
    (R : α → α → Prop) (hstep : ∀ a, ψ a ≠ [k] → ∃ b, Relation.EqvGen R a b ∧ PLT (ψ a) (ψ b)) :
    ∀ a, ∃ b, Relation.EqvGen R a b ∧ ψ b = [k] := by
  exact lex_reach_of_positive_sum k ψ (fun a => (hP a).2.1)
    (fun a => (hP a).2.2) R hstep

/-- T11a.4: instantiate the driver and recognize its top endpoint as some s_i. -/
theorem reach_sv {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) (R : MMN.V n k → MMN.V n k → Prop)
    (hstep : ∀ v : MMN.V n k, psiX v.1 ≠ [k] → ∃ w, Relation.EqvGen R v w ∧ PLT (psiX v.1) (psiX w.1)) :
    ∀ v : MMN.V n k, ∃ i, Relation.EqvGen R v (MMN.sv n k (by omega) i) := by
  intro v
  have hP : ∀ w : MMN.V n k, IsPart k (psiX w.1) := by
    intro w
    simpa only [w.2] using (isPart_psiX w.1 (by simpa only [w.2] using hn)).2
  obtain ⟨w, hvw, hw⟩ := lex_reach k (fun w : MMN.V n k => psiX w.1) hP R hstep v
  have hwk : 1 ≤ w.1.card := by simpa only [w.2] using hk
  have hwn : 2 * w.1.card < n := by simpa only [w.2] using hn
  have hnu : nuV w.1 = 1 := (psiX_top w.1 hwk hwn).mp (by simpa only [w.2] using hw)
  obtain ⟨i, _, hi⟩ := (nu_one_iff w.1 hwk hwn).mp hnu
  have he : w = MMN.sv n k (by omega) i := Subtype.ext (by simpa only [MMN.sv, w.2] using hi)
  exact ⟨i, he ▸ hvw⟩

end MMN.Top
