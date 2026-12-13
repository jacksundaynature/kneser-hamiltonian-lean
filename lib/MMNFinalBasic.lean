import MMNFinalDefs

/-! Choice and connector facts. U_hU does not use any unfinished N10 theorem. -/
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem ruleOf_pat (p : Fin n) (x : Finset (Fin n)) (hx : ∃ i, Pat i p x) :
    Pat (ruleOf p x) p x := by
  classical
  simpa only [ruleOf, dif_pos hx] using Nat.find_spec hx

theorem img_rel (i : ℕ) (v : Bool) (p : Fin n) (x : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hx : Pat i p x) : MMN.Rules.Rel i v p x (img i v p x) := by
  classical
  have he := rule_exists i v p x hn hx
  simpa only [img, dif_pos he] using Classical.choose_spec he

/-- The chosen rule suffices for connector validity, without uniqueness across rule indices. -/
theorem alpha_selected_rel (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) : ∃ v, MMN.Rules.Rel (ruleOf p x) v p x (alpha p x) := by
  classical
  unfold alpha
  split
  · exact ⟨true, img_rel _ true p x hn (ruleOf_pat p x hx)⟩
  · exact ⟨false, img_rel _ false p x hn (ruleOf_pat p x hx)⟩

theorem alpha_card (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) : (alpha p x).card = x.card := by
  obtain ⟨v, hv⟩ := alpha_selected_rel p x hn hx
  exact rule_card _ v p x (alpha p x) hn hv

@[simp] theorem mem_U {k : ℕ} (p : Fin n) (q : MMN.V n k × MMN.V n k) :
    q ∈ U k p ↔ (∃ i, Pat i p q.1.1) ∧ q.2.1 = alpha p q.1.1 := by
  classical
  simp [U]

/-- T12.2, independent of N10. -/
theorem U_hU {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) (p : Fin n) :
    ∀ q ∈ U k p, Disjoint q.1.1 (fac q.2.1) ∧ Disjoint q.2.1 (fac q.1.1) := by
  intro q hq
  obtain ⟨hx, hy⟩ := (mem_U p q).mp hq
  have hn' : 2 * q.1.1.card + 3 ≤ n := by simpa only [q.1.2] using hn
  obtain ⟨v, hv⟩ := alpha_selected_rel p q.1.1 hn' hx
  rw [hy]
  exact rule_conn _ v p _ _ hn' hv

/-- The selected index is the index of any matching rule (uses T10.1). -/
theorem ruleOf_eq (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : Pat i p x) : ruleOf p x = i :=
  dom_disjoint _ i p x hn (ruleOf_pat p x ⟨i, hx⟩) hx

/-- T12.1. -/
theorem alpha_rel (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : Pat i p x) : ∃ v, MMN.Rules.Rel i v p x (alpha p x) := by
  simpa only [ruleOf_eq i p x hn hx] using alpha_selected_rel p x hn ⟨i, hx⟩

/-- For every single-image rule the variant flag is irrelevant. -/
theorem rel_variant (i : ℕ) (v v' : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hi2 : i ≠ 2) (hi4 : i ≠ 4) (h : MMN.Rules.Rel i v p x y) :
    MMN.Rules.Rel i v' p x y := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp_all only [MMN.Rules.Rel] <;> omega

theorem alpha_eq_single (i : ℕ) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi2 : i ≠ 2) (hi4 : i ≠ 4)
    (h : MMN.Rules.Rel i false p x y) : alpha p x = y := by
  obtain ⟨v, hv⟩ := alpha_rel i p x hn (rel_pat i false p x y h)
  exact rule_unique i false p x _ y hn (rel_variant i v false p x _ hi2 hi4 hv) h

end MMN.Final

#print axioms MMN.Final.alpha_rel
#print axioms MMN.Final.U_hU
