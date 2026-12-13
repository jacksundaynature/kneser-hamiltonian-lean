import MMNRulesSymbols

/-! Cardinality preservation for all nine rules and both variants. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- **T9.5.** -/
theorem rule_card (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : Rel i v p x y) : y.card = x.card := by
  unfold Rel at h
  split at h
  · obtain ⟨r, u, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img1] at hc hd
    omega
  · obtain ⟨r, a, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img2] at hc hd
    omega
  · obtain ⟨r, a, c, w, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img3] at hc hd
    omega
  · obtain ⟨r, a, c, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img4] at hc hd
    omega
  · obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.2.1
    have hd := congrArg ones hy
    simp [img5] at hc hd
    omega
  · obtain ⟨r, b, w, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img6] at hc hd
    omega
  · obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.1
    have hd := congrArg ones hy
    simp [img7] at hc hd
    omega
  · obtain ⟨r, u, c, b, e, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.2.1
    have hd := congrArg ones hy
    simp [img8] at hc hd
    omega
  · obtain ⟨r, u, c, e, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img9] at hc hd
    omega
  · contradiction

end MMN.Rules
