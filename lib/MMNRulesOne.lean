import MMNRulesCard

/-! Uniqueness and injectivity for rule 1, including its rotation parameter. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- For rule 1, the ambient length and the free-symbol count fix the Dyck prefix length;
the marked position then fixes the rotation. -/
theorem pat1_anchor (p : Fin n) (x x' : Finset (Fin n)) (r r' : ℕ) (u u' : List Bool)
    (he : ell x = ell x') (hx : pat1 p x r u) (hx' : pat1 p x' r' u') :
    u.length = u'.length ∧ r = r' := by
  have hlen := congrArg List.length hx.2.2.1
  have hlen' := congrArg List.length hx'.2.2.1
  simp only [List.length_rotate, sym_length, List.length_append, dk, List.length_map,
    List.length_cons, List.length_nil, F, List.length_replicate] at hlen hlen'
  have hu : u.length = u'.length := by omega
  refine ⟨hu, ?_⟩
  obtain ⟨j, hlo, hhi, hj⟩ := hx.2.2.2
  obtain ⟨j', hlo', hhi', hj'⟩ := hx'.2.2.2
  have hje : j = u.length := by omega
  have hje' : j' = u'.length := by omega
  have hr : (r : Fin n) = (r' : Fin n) := by
    apply add_right_cancel (b := (u.length : Fin n))
    simpa only [hje, hje', ← hu, Nat.cast_add] using hj.trans hj'.symm
  have hv := congrArg Fin.val hr
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hx'.1] using hv

/-- T9.2 restricted to rule 1. -/
theorem rule_unique_one (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : Rel 1 v p x y) (h' : Rel 1 v p x y') : y = y' := by
  obtain ⟨r, u, hx, hy⟩ := h
  obtain ⟨r', u', hx', hy'⟩ := h'
  obtain ⟨_, hr⟩ := pat1_anchor p x x r r' u u' rfl hx hx'
  subst r'
  have hu : dk u = dk u' :=
    List.append_cancel_right (List.append_cancel_right (hx.2.2.1.symm.trans hx'.2.2.1))
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hy, hy']
  simp only [img1, hu]

/-- T9.3 restricted to rule 1. -/
theorem rule_inj_one (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (h : Rel 1 v p x y) (h' : Rel 1 v' p x' y) : x = x' := by
  have hc : x.card = x'.card := (rule_card 1 v p x y hn h).symm.trans
    (rule_card 1 v' p x' y hn' h')
  have he : ell x = ell x' := by simp only [ell, hc]
  obtain ⟨r, u, hx, hy⟩ := h
  obtain ⟨r', u', hx', hy'⟩ := h'
  obtain ⟨_, hr⟩ := pat1_anchor p x x' r r' u u' he hx hx'
  subst r'
  have hh := hy.symm.trans hy'
  simp only [img1, he] at hh
  have hu : dk u = dk u' := List.append_cancel_right
    (List.append_cancel_right (List.append_cancel_right hh))
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hx.2.2.1, hx'.2.2.1, hu, he]

end MMN.Rules
