import MMNRulesCard

/-! The nine local edits give disjoint cross-edges. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

@[simp] theorem compatible_prefix (s t u : List Sym) :
    List.Forall₂ Compatible (s ++ t) (s ++ u) ↔ List.Forall₂ Compatible t u := by
  induction s with
  | nil => simp
  | cons a s ih => simp [List.forall₂_cons, ih]

/-- **T9.4 (Lemma connector).** -/
theorem rule_conn (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : Rel i v p x y) : Disjoint x (fac y) ∧ Disjoint y (fac x) := by
  have hc := rule_card i v p x y hn h
  apply disjoint_of_compatible x y (by omega) (by omega)
  unfold Rel at h
  split at h
  · obtain ⟨r, u, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    have he : ell x - 1 = (ell x - 2) + 1 := by unfold ell; omega
    rw [he]
    simp [img1, F, List.replicate_add, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, a, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    cases v <;> simp [img2, F, var3, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, a, c, w, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    simp [img3, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, a, c, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    cases v <;> simp [img4, F, var3, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.2.1, hy]
    simp [img5, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, b, w, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    simp [img6, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.1, hy]
    simp [img7, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, u, c, b, e, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.2.1, hy]
    simp [img8, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, u, c, e, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    simp [img9, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · contradiction

end MMN.Rules
