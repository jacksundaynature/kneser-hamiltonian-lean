import MMNRulesThird
import MMNRulesEight

/-! The three rules that skip a partition using two displayed slow blocks. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- **T9.11 (part678):** `ψ(V(α_i x)) ▷ ψ(V(x)) ⊞ 1` for `i = 6, 7, 8`. -/
theorem part678 (i : ℕ) (hi : i = 6 ∨ i = 7 ∨ i = 8) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : Rel i false p x y) :
    Gap2 x.card (psiX x) (psiX y) := by
  have hc := rule_card i false p x y hn h
  rcases hi with rfl | rfl | rfl
  · obtain ⟨r, b, w, t, hx, hy⟩ := h
    have hQ := Q_rule6 p x y hn r b w t hx hy
    obtain ⟨ht, hsrc⟩ := source6 p x hn r b w t hx
    obtain ⟨hr, hb, hs, hp, hw, htf, hv, hbv⟩ := hx
    have hh := height_at_least_third x (by omega) hv b hbv w hw t ht hsrc
    exact gap_of_counts x y (by omega) (by omega) hv (b - 1) (hgt w) (by omega) hh hQ
  · obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
    have hQ := Q_rule7 p x y hn r c b e w t hx hy
    obtain ⟨ht, hsrc⟩ := source7 p x hn r c b e w t hx
    obtain ⟨hr, hs, hp, hw, hv, hbv, hbc⟩ := hx
    have hh := height_at_least_third x (by omega) hv b hbv w hw t ht hsrc
    have hb := vv2_pos x (by omega) hv
    exact gap_of_counts x y (by omega) (by omega) hv 0 (hgt w) (by omega) hh hQ
  · obtain ⟨r, u, c, b, e, hx, hy⟩ := h
    have hQ := Q_rule8 p x y hn r u c b e hx hy
    have hsrc := source8 p x hn r u c b e hx
    obtain ⟨hr, hu, hb, hs, hp, hv, hbv, hbc⟩ := hx
    have hh := height_at_least_third x (by omega) hv b hbv u hu [] good_nil hsrc
    exact gap_of_counts x y (by omega) (by omega) hv (b - 1) (hgt u) (by omega) hh hQ

end MMN.Rules
