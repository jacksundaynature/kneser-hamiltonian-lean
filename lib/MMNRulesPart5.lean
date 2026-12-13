import MMNRulesIncreasing
import MMNRulesFifthBounds

/-! The full partition comparison for rule 5, including the exceptional receivers. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- **T9.10 (part5).** -/
theorem part5 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool)
    (a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat5 p x r u a c w t)
    (hy : (sym y).rotate r = img5 u a c w t) :
    PLT (psiX x) (psiX y) ∧
      (a = 1 ∧ V23 x ∧ w ≠ [true, false] → Gap2 x.card (psiX x) (psiX y)) := by
  refine ⟨part5_increase p x y hn r u a c w t hx hy, ?_⟩
  rintro ⟨ha1, hv, hwten⟩
  have hc := rule_card 5 false p x y hn ⟨r, u, a, c, w, t, hx, hy⟩
  have hQ := Q_rule5 p x y hn r u a c w t hx hy
  obtain ⟨ht, hsrc⟩ := source5 p x hn r u a c w t hx
  obtain ⟨hr, hu, ha, hs, hp, hw, htf, hav, hodd, hac, hex1, hex2⟩ := hx
  have hQ0 : ∀ s, Q s (MMN.word y) + (if s ≤ 0 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
    simpa only [ha1, Nat.sub_self] using hQ
  have hnonzero := height_pos w hw
  have hmember : hgt w ∈ Vl (MMN.word x) := by
    obtain ⟨_, hb, _⟩ := Vl_move (MMN.word x) (MMN.word y) 0 (hgt w) (by omega)
      (by simp [MMN.word]) (gap_antitone x (by omega)) (gap_antitone y (by omega)) hQ0
    rcases hb with hb | hb
    · omega
    · exact List.mem_of_mem_erase hb
  have hnotbb : w ≠ bb (vv x 2) := by
    intro he
    rcases hex2 with hexc | hexc
    · exact hexc ⟨ha1, hv, he⟩
    · exact hwten hexc.2
  have hheight : vv x 3 ≤ hgt w := by
    by_contra hh
    have hpeak := low_receiver_one_peak x (by omega) hv w hw (dk u ++ t)
      (good_append _ _ (good_dk _ hu) ht)
      (by intro s; rw [SQ_append _ _ _ (good_dk _ hu), SQ_dk];
          have hh := hsrc s; rw [ha1] at hh; omega) (by omega)
    have hmount := one_peak_mountain w hw hpeak
    have hne1 : hgt w ≠ vv x 1 := by
      intro he
      have hv1 : vv x 1 = 1 := hav.symm.trans ha1
      apply hwten
      rw [hmount, he, hv1]
      simp [bb]
    have he := mem_below_third x (by omega) hv (hgt w) hmember hne1 (by omega)
    exact hnotbb (by rw [hmount, he])
  have hb := vv2_pos x (by omega) hv
  exact gap_of_counts x y (by omega) (by omega) hv 0 (hgt w) (by omega) hheight hQ0

end MMN.Rules
