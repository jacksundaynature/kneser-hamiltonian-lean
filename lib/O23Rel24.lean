import O23Rel9
import O23Mountain

/-! # O2/O3, part R24: what rules `α₂`, `α₄` produce -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

/-! ## Rules 2 and 4 -/

/-- The data of `α₂`, `α₄` used by O2. Case `a = 1` (rule 4): `ψ` unchanged. Case `a ≥ 2`:
`ψ(y) ⋖ ψ(x)`, `V23 y`, and either one speed-1 glider (`a ≥ 3`) or two (`a = 2`); in the latter
case the second one sits at `q - 3`, open, and pushing it gives a train at `q - 2`. -/
theorem rel24_data (hN : N8In) (i : ℕ) (hi : i = 2 ∨ i = 4) (x y y' : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : Rel i false 0 x y) (h' : Rel i true 0 x y') :
    y.card = x.card ∧ y'.card = x.card ∧ 0 < x.card ∧ v1 y = 1 ∧ v1 y' = 1 ∧ psiX y' = psiX y ∧
      2 ≤ nuV y ∧ ∃ q, Rm y q ∧ S1 y y' q ∧
        (psiX y = psiX x ∨
          (Succ x.card (psiX y) (psiX x) ∧ V23 y ∧ V23 y' ∧
            (cnt1 y = 1 ∨
              (cnt1 y = 2 ∧ Rm y (q - 3) ∧ S1 y (sw (q - 3) y) (q - 3) ∧
                Train (sw (q - 3) y) (q - 2) ∧ cnt1 (sw (q - 3) y) = 2 ∧
                (sw (q - 3) y).card = x.card ∧ v1 (sw (q - 3) y) = 1 ∧ sw (q - 3) y ≠ y')))) := by
  rcases hi with rfl | rfl
  · have hcy := rule_card 2 false 0 x y hn h
    have hcy' := rule_card 2 true 0 x y' hn h'
    obtain ⟨r, a, t, hx, hy⟩ := h
    obtain ⟨r', a', t', hx', hy'⟩ := h'
    have hψ := part2 false 0 x y hn r a t hx hy
    obtain ⟨hr, ha, hs, hp, hv, hav, hev⟩ := hx
    obtain ⟨hr', ha', hs', hp', -, hav', -⟩ := hx'
    have haa : a = a' := hav.trans hav'.symm
    clear hav'
    subst haa
    have hS : (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: t := by
      simpa [dk_bb_pos a ha, F, List.append_assoc] using hs
    have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: .free :: .free :: t' := by
      simpa [dk_bb_pos a ha, F, List.append_assoc] using hs'
    obtain ⟨j, -, hj, hpj⟩ := hp
    obtain ⟨j', -, hj', hpj'⟩ := hp'
    have hrr := mountain_anchor x 0 r r' a _ _ hr hr' hS hS' j j' hj hj' hpj hpj'
    subst r'
    have htt : t = t' := by simpa using List.append_cancel_left (hS.symm.trans hS')
    subst t'
    obtain ⟨hk, hv1, hv1', hψ', hnu, q, hR, hS1, hdat⟩ := mountain_data x y y' hn r a t ha hav hv
      hcy hcy'
      (by simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
        List.append_assoc] using hs)
      (by simpa only [img2, dk_bb, List.append_assoc] using hy)
      (by simpa only [img2, dk_bb, List.append_assoc] using hy')
    obtain ⟨V, V', hc⟩ := hdat (by omega)
    exact ⟨hcy, hcy', hk, hv1, hv1', hψ', hnu, q, hR, hS1, Or.inr ⟨hψ, V, V', hc⟩⟩
  · have hcy := rule_card 4 false 0 x y hn h
    have hcy' := rule_card 4 true 0 x y' hn h'
    obtain ⟨r, a, c, t, hx, hy⟩ := h
    obtain ⟨r', a', c', t', hx', hy'⟩ := h'
    have hψ := part4 false 0 x y hn r a c t hx hy
    obtain ⟨hr, ha, hs, hp, hv, hav, hodd, -⟩ := hx
    obtain ⟨hr', ha', hs', hp', -, hav', -⟩ := hx'
    have haa : a = a' := hav.trans hav'.symm
    clear hav'
    subst haa
    have hS : (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: (F c ++ t) := by
      simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
        List.append_assoc, List.cons_append, List.nil_append] using hs
    have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: .free :: .free :: (F c' ++ t') := by
      simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
        List.append_assoc, List.cons_append, List.nil_append] using hs'
    obtain ⟨j, -, hj, hpj⟩ := hp
    obtain ⟨j', -, hj', hpj'⟩ := hp'
    have hrr := mountain_anchor x 0 r r' a _ _ hr hr' hS hS' j j' (by omega) (by omega) hpj hpj'
    subst r'
    have htt : F c ++ t = F c' ++ t' := by simpa using List.append_cancel_left (hS.symm.trans hS')
    obtain ⟨hk, hv1, hv1', hψ', hnu, q, hR, hS1, hdat⟩ := mountain_data x y y' hn r a (F c ++ t)
      ha hav hv hcy hcy'
      (by simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
        List.append_assoc] using hs)
      (by simpa only [img4, dk_bb, List.append_assoc] using hy)
      (by rw [htt]; simpa only [img4, dk_bb, List.append_assoc] using hy')
    refine ⟨hcy, hcy', hk, hv1, hv1', hψ', hnu, q, hR, hS1, ?_⟩
    rcases Nat.lt_or_ge a 2 with ha1 | ha3
    · exact Or.inl (hψ.2 (by omega))
    · obtain ⟨V, V', hc⟩ := hdat ha3
      exact Or.inr ⟨hψ.1 (by omega), V, V', hc⟩

end MMN.O23
