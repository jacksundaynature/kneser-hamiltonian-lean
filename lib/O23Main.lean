import O23Hit

/-! # O2/O3 from the N8 input: assembly (paper, proof of Theorem 41, cases (a)–(c)) -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Final Finset Fin.CommRing

/-- **O3** from the N8 input. -/
theorem O3_of (hN : N8In) : O3 := by
  intro n _ x y hn h
  obtain ⟨hcy, hk, hv, hψ, hnu, -, q, hR, hS, hT, hcT, hcardT, hvT⟩ := rel9_data hN x y hn h
  have hy : 2 * y.card < n := by omega
  obtain ⟨t, -, hSt⟩ := push_hit hN y (sw q y) hy (by omega) (by omega) hv q hR hS 0
  obtain ⟨L, hL⟩ := train_all hN (sw q y) (by omega) (by omega) (by omega) hvT (by omega) (q + 1) hT t
  obtain ⟨hcz, hψz, -, hvz, hnuz, -, -⟩ := inv_iter y hy t
  obtain ⟨-, -, hcTt, -, -, -, -⟩ := inv_iter (sw q y) (by omega) t
  have hz' : fac^[t] (sw q y) = sw 0 (fac^[t] y) := hSt.2.2.2.2
  rw [hz'] at hL hcTt
  have hnz : 2 * (fac^[t] y).card + 3 ≤ n := by omega
  have hb : psiX (fac^[t] y) = psiX x := hψz.trans hψ
  have hG := fun hz => hit_good0 _ hnz (by omega) (hvz.trans hv) (psiX x) (Or.inl hb) (fun h => (h hb).elim) hz
  refine ⟨t, ?_⟩
  rcases hit_cover _ _ hnz (by omega) (hvz.trans hv) (hnuz ▸ hnu) hSt with ⟨h4, -⟩ | h5 | h6 | h7 | h8 | h9
  · exact (hit_self_false _ hnz (hvz.trans hv) (hz' ▸ hSt) (Or.inl h4) (hcTt.trans hcT) L hL).elim
  · exact hG (Or.inr (Or.inl h5))
  · exact hG (Or.inr (Or.inr (Or.inl h6)))
  · exact hG (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  · exact hG (Or.inr (Or.inr (Or.inr (Or.inr h8))))
  · exact (hit_self_false _ hnz (hvz.trans hv) (hz' ▸ hSt) (Or.inr h9) (hcTt.trans hcT) L hL).elim

/-- **O2** from the N8 input and O3. -/
theorem O2_of (hN : N8In) (hO3 : O3) : O2 := by
  intro n _ i x y y' hn hi h h'
  obtain ⟨hcy, hcy', hk, hv, hv', hψ', hnu, q, hR, hS, hcase⟩ := rel24_data hN i hi x y y' hn h h'
  have hy : 2 * y.card < n := by omega
  have hy' : 2 * y'.card < n := by omega
  obtain ⟨t, -, hSt⟩ := push_hit hN y y' hy (by omega) (by omega) hv q hR hS 0
  obtain ⟨hcz, hψz, hc1z, hvz, hnuz, hVz, -⟩ := inv_iter y hy t
  obtain ⟨hcz', hψz', -, hvz', -, hVz', -⟩ := inv_iter y' hy' t
  have hz' : fac^[t] y' = sw 0 (fac^[t] y) := hSt.2.2.2.2
  have hnz : 2 * (fac^[t] y).card + 3 ≤ n := by omega
  have hnz' : 2 * (fac^[t] y').card + 3 ≤ n := by omega
  -- in case (a), `z` is not in `X₉ ∪ W10`
  have hex : psiX y ≠ psiX x → ¬ (Pat 9 0 (fac^[t] y) ∨ W10 (fac^[t] y)) := by
    intro hne hz
    rcases hcase with he | ⟨-, hVy, -, h1 | ⟨h2, hRp, hSp, hTp, hcp, hcardp, hvp, hnep⟩⟩
    · exact hne he
    · have := cnt1_two _ hnz (hz' ▸ hSt) hz
      omega
    · obtain ⟨s, hRs, hPs⟩ := push_all hN y (sw (q - 3) y) hy (by omega) (by omega) hv (q - 3)
        hRp hSp t
      obtain ⟨L, hL⟩ := train_all hN (sw (q - 3) y) (by omega) (by omega) (by omega) hvp (by omega) (q - 2)
        hTp t
      obtain ⟨hcpt, -, hc1p, -, -, -, -⟩ := inv_iter (sw (q - 3) y) (by omega) t
      have hs0 : s ≠ 0 := by
        rintro rfl
        have h1 : fac^[t] (sw (q - 3) y) = sw 0 (fac^[t] y) := by
          rcases hPs with hP | hP | hP
          · exact hP.2.2.2.2
          · exact (hP.1 hSt.1).elim
          · exact (hSt.2.2.1 hP.2.2.1).elim
        exact hnep (iter_fac_inj (by omega) hy' t (h1.trans hz'.symm))
      exact hit_partner_false hN _ _ hnz hz (hVz.mpr hVy) (hz' ▸ hSt) s hs0 hRs hPs (hc1z.trans h2)
        (hc1p.trans hcp) (by omega) L hL
  have hP : psiX (fac^[t] y) = psiX x ∨
      (Succ (fac^[t] y).card (psiX (fac^[t] y)) (psiX x) ∧ V23 (fac^[t] y)) := by
    rcases hcase with he | ⟨hs, hV, -, -⟩
    · exact Or.inl (hψz.trans he)
    · rw [hψz, hcz, hcy]; exact Or.inr ⟨hs, hVz.mpr hV⟩
  have hW : psiX (fac^[t] y) ≠ psiX x → ¬ W10 (fac^[t] y) := fun hne hw =>
    hex (by rwa [← hψz]) (Or.inr hw)
  rcases hit_cover _ _ hnz (by omega) (hvz.trans hv) (hnuz ▸ hnu) hSt with ⟨h4, h1⟩ | h5 | h6 | h7 | h8 | h9
  · -- the single block: the second variant reaches `X₁`
    right
    refine ⟨t, Or.inl (hit_good0 _ hnz' (by omega) (hvz'.trans hv') (psiX x) ?_ ?_ (Or.inl h1))⟩
    · rcases hcase with he | ⟨hs, hV, hV', -⟩
      · exact Or.inl (hψz'.trans (hψ'.trans he))
      · rw [hψz', hψ', hcz', hcy']
        exact Or.inr ⟨hs, hVz'.mpr hV'⟩
    · exact fun _ => not_w10_of_pat1 _ hnz' h1
  all_goals left; refine ⟨t, ?_⟩
  · exact Or.inl (hit_good0 _ hnz (by omega) (hvz.trans hv) _ hP hW (Or.inr (Or.inl h5)))
  · exact Or.inl (hit_good0 _ hnz (by omega) (hvz.trans hv) _ hP hW (Or.inr (Or.inr (Or.inl h6))))
  · exact Or.inl (hit_good0 _ hnz (by omega) (hvz.trans hv) _ hP hW (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
  · exact Or.inl (hit_good0 _ hnz (by omega) (hvz.trans hv) _ hP hW (Or.inr (Or.inr (Or.inr (Or.inr h8)))))
  · -- `X₉`: only in case (b), where O3 at `z` gives the second clause of `Good`
    by_cases he : psiX y = psiX x
    · obtain ⟨w, hw⟩ := rule_exists 9 false 0 _ hnz h9
      obtain ⟨t', ht'⟩ := hO3 n _ w hnz hw
      exact Or.inr ⟨w, hw, t', by rwa [hψz, he] at ht'⟩
    · exact (hex he (Or.inl h9)).elim

theorem O23_of (hN : N8In) : O2 ∧ O3 := ⟨O2_of hN (O3_of hN), O3_of hN⟩

end MMN.O23
