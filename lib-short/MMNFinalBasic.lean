import MMNFinalDefs
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem hcn {k : ℕ} (hn : 2 * k + 3 ≤ n) (v : MMN.V n k) : 2 * v.1.card + 3 ≤ n := by grind
theorem ruleOf_pat (p : Fin n) (x : Finset (Fin n)) (hx : ∃ i, Pat i p x) :
    Pat (ruleOf p x) p x := by grind [ruleOf]
theorem img_rel (i : ℕ) (v : Bool) (p : Fin n) (x : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hx : Pat i p x) : MMN.Rules.Rel i v p x (img i v p x) := by
  have he := rule_exists i v p x hn hx
  grind [img]
theorem alpha_selected_rel (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) : ∃ v, MMN.Rules.Rel (ruleOf p x) v p x (alpha p x) := by
  unfold alpha
  split <;> exact ⟨_, img_rel _ _ p x hn (ruleOf_pat p x hx)⟩
theorem alpha_card (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) : (alpha p x).card = x.card :=
  let ⟨v, hv⟩ := alpha_selected_rel p x hn hx
  rule_card _ v p x _ hn hv
@[simp] theorem mem_U {k : ℕ} (p : Fin n) (q : MMN.V n k × MMN.V n k) :
    q ∈ U k p ↔ (∃ i, Pat i p q.1.1) ∧ q.2.1 = alpha p q.1.1 := by simp [U]
theorem U_hU {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) (p : Fin n) :
    ∀ q ∈ U k p, Disjoint q.1.1 (fac q.2.1) ∧ Disjoint q.2.1 (fac q.1.1) := fun q hq =>
  let ⟨v, hv⟩ := alpha_selected_rel p q.1.1 (hcn hn _) ((mem_U p q).1 hq).1
  ((mem_U p q).1 hq).2 ▸ rule_conn _ v p _ _ (hcn hn _) hv
theorem ruleOf_eq (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : Pat i p x) : ruleOf p x = i :=
  dom_disjoint _ i p x hn (ruleOf_pat p x ⟨i, hx⟩) hx
theorem alpha_rel (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : Pat i p x) : ∃ v, MMN.Rules.Rel i v p x (alpha p x) :=
  ruleOf_eq i p x hn hx ▸ alpha_selected_rel p x hn ⟨i, hx⟩
theorem rel_variant (i : ℕ) (v v' : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hi2 : i ≠ 2) (hi4 : i ≠ 4) (h : MMN.Rules.Rel i v p x y) :
    MMN.Rules.Rel i v' p x y := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp_all only [MMN.Rules.Rel] <;> omega
theorem alpha_eq_single (i : ℕ) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi2 : i ≠ 2) (hi4 : i ≠ 4)
    (h : MMN.Rules.Rel i false p x y) : alpha p x = y :=
  let ⟨v, hv⟩ := alpha_rel i p x hn (rel_pat i false p x y h)
  rule_unique i false p x _ y hn (rel_variant i v false p x _ hi2 hi4 hv) h
end MMN.Final
