import MMNRulesSourceCounts
import MMNRulesOrderBounds

/-! Strict increase for rules 3 and 5. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- **T9.8 (part3).** -/
theorem part3 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r a c : ℕ)
    (w : List Bool) (t : List Sym) (hx : pat3 p x r a c w t) (hy : (sym y).rotate r = img3 a c w t) :
    PLT (psiX x) (psiX y) := by
  have hc := rule_card 3 false p x y hn ⟨r, a, c, w, t, hx, hy⟩
  have hQ := Q_rule3 p x y hn r a c w t hx hy
  obtain ⟨ht, hsrc⟩ := source3 p x hn r a c w t hx
  obtain ⟨hr, ha, hs, hp, hav, heven, hct, hw⟩ := hx
  have hheight := height_at_least_min x (by omega) w hw (dk (bb a) ++ t)
    (good_append _ _ (good_dk _ (dyck_bb a)) ht)
    (by intro s; rw [SQ_append _ _ _ (good_dk _ (dyck_bb a)), SQ_dk];
        simpa only [Nat.add_assoc] using hsrc s)
  apply increase_of_counts x y (by omega) (by omega) (a - 1) (hgt w) (by omega) hQ

/-- The strict-increase part of T9.10; the stronger two-step conclusion is handled separately. -/
theorem part5_increase (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym)
    (hx : pat5 p x r u a c w t) (hy : (sym y).rotate r = img5 u a c w t) :
    PLT (psiX x) (psiX y) := by
  have hc := rule_card 5 false p x y hn ⟨r, u, a, c, w, t, hx, hy⟩
  have hQ := Q_rule5 p x y hn r u a c w t hx hy
  obtain ⟨ht, hsrc⟩ := source5 p x hn r u a c w t hx
  obtain ⟨hr, hu, ha, hs, hp, hw, htf, hav, rest⟩ := hx
  have hR := good_append _ _ (good_dk _ hu) (good_dk _ (dyck_bb a))
  have hheight := height_at_least_min x (by omega) w hw (dk u ++ dk (bb a) ++ t)
    (good_append _ _ hR ht)
    (by intro s; rw [SQ_append _ _ _ hR, SQ_append _ _ _ (good_dk _ hu), SQ_dk, SQ_dk];
        simpa only [Nat.add_assoc] using hsrc s)
  exact increase_of_counts x y (by omega) (by omega) (a - 1) (hgt w) (by omega) hQ

end MMN.Rules
