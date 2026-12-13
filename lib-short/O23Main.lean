import O23Hit
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Final Finset Fin.CommRing
theorem O3_of (hN : N8In) : O3 := by
  intro n _ x y hn h
  have hcy := rule_card 9 false 0 x y hn h
  have hψ := part9 0 x y hn h
  obtain ⟨r, u, c, e, ⟨-, hu, hs, -, hnu3, hv3⟩, hy⟩ := h
  have hx2 : 2 * x.card < n := by omega
  have hy2 : 2 * y.card < n := by omega
  have hgu : Good (dk u) := good_dk u hu.1
  have hFe : F e ++ [Sym.free] = .free :: F e := by
    simp only [F, ← List.replicate_succ', List.replicate_succ]
  set A : List Sym := dk u ++ [.free, .free] ++ F c with hA
  have hyA : (sym y).rotate r = A ++ ([.one, .zero, .free] ++ ([.one, .zero, .free] ++ F e)) := by
    rw [hy, hA]; simp [img9, hFe]
  have hlen : A.length + 6 + e = n := by
    have := congrArg List.length hyA; simp [F] at this; omega
  have hAl : 2 ≤ A.length := by rw [hA]; simp [F]; omega
  have hn5 : 5 ≤ n := by omega
  have hgA : Good A := good_append _ _ (good_append _ _ hgu (by simp)) (good_F c)
  obtain ⟨y0, hR, hS, hT, cy2, cs2, hQs⟩ :=
    pair_data y hy2 hn5 r A (F e) hgA (good_F e) hyA _ rfl
  set q : Fin n := ((r + A.length : ℕ) : Fin n)
  have hs2 : 2 * (sw q y).card < n := by rw [card_sw]; exact hy2
  have hQx : ∀ s, Q s (MMN.word x) = MMN.bq s u + ((1 - s) + (1 - s)) := by
    intro s
    rw [Q_of_symbols x r _ hs (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _
      (good_append _ _ (good_append _ _ hgu good_ten) (good_F c)) (good_F 3)) good_ten) (good_F e))
      good_free) (by simp) s]
    simp [List.append_assoc, SQ_append _ _ _ hgu]
  have hQy : ∀ s, Q s (MMN.word y) = Q s (MMN.word x) := by
    intro s
    rw [Q_of_symbols y r _ hyA (good_append _ _ hgA (good_append _ _ good_tenf
      (good_append _ _ good_tenf (good_F e)))) (by simp) s, hQx, hA]
    simp [List.append_assoc, SQ_append _ _ _ hgu]
  have hc2 := cnt1_le_two x hx2 hnu3 hv3
  have cy : cnt1 y = cnt1 x := by simp only [cnt1, hQy]
  have cs : cnt1 (sw q y) = cnt1 x := by simp only [cnt1, hQs, hQy]
  have hv : v1 y = 1 := v1_eq_one y hy2 (by omega)
  have hnu : 2 ≤ nuV y := by rw [show nuV y = nuV x by simp only [nuV, gap, hQy]]; omega
  have hcT : (sw q y).card = x.card := by rw [card_sw, hcy]
  have hk : 0 < x.card := hcy ▸ Finset.card_pos.mpr ⟨q, y0⟩
  obtain ⟨t, -, hSt⟩ := push_hit hN y (sw q y) hy2 (by omega) (by omega) hv q hR hS 0
  obtain ⟨L, hL⟩ := train_all hN (sw q y) (by omega) (by omega) (by omega)
    (v1_eq_one (sw q y) hs2 (by omega)) (by omega) (q + 1) hT t
  obtain ⟨hcz, hψz, -, hvz, hnuz, -, -⟩ := inv_iter y hy2 t
  obtain ⟨-, -, hcTt, -, -, -, -⟩ := inv_iter (sw q y) (by omega) t
  have hz' : fac^[t] (sw q y) = sw 0 (fac^[t] y) := hSt.2.2.2.2
  rw [hz'] at hL hcTt
  have hnz : 2 * (fac^[t] y).card + 3 ≤ n := by omega
  have hb : psiX (fac^[t] y) = psiX x := hψz.trans hψ
  refine ⟨t, ?_⟩
  rcases hit_cover _ _ hnz (by omega) (hvz.trans hv) (hnuz ▸ hnu) hSt with ⟨h, -⟩ | h | h | h | h | h
  all_goals first
    | exact hit_good0 _ hnz (by omega) (hvz.trans hv) (psiX x) (Or.inl hb) (fun h => (h hb).elim) (by simp [h])
    | exact (hit_self_false _ hnz (hvz.trans hv) (hz' ▸ hSt) (by simp [h]) (by omega) L hL).elim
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
  have hex : psiX y ≠ psiX x → ¬ (Pat 9 0 (fac^[t] y) ∨ W10 (fac^[t] y)) := by
    intro hne hz
    rcases hcase with he | ⟨-, hVy, -, h1 | ⟨h2, hRp, hSp, hTp, hcp, hcardp, hvp, hnep⟩⟩
    · exact hne he
    · have := (hit_pair _ hnz hz (hVz.mpr hVy) (hz' ▸ hSt)).1; omega
    · obtain ⟨s, hRs, hPs⟩ := push_all hN y (sw (q - 3) y) hy (by omega) (by omega) hv (q - 3)
        hRp hSp t
      obtain ⟨L, hL⟩ := train_all hN (sw (q - 3) y) (by omega) (by omega) (by omega) hvp (by omega) (q - 2)
        hTp t
      obtain ⟨hcpt, -, hc1p, -, -, -, -⟩ := inv_iter (sw (q - 3) y) (by omega) t
      have hs0 : s ≠ 0 := by
        rintro rfl
        have h1 : fac^[t] (sw (q - 3) y) = sw 0 (fac^[t] y) := by
          rcases hPs with hP | hP | hP
          exacts [hP.2.2.2.2, (hP.1 hSt.1).elim, (hSt.2.2.1 hP.2.2.1).elim]
        exact hnep (iter_fac_inj (by omega) hy' t (h1.trans hz'.symm))
      exact (hit_pair _ hnz hz (hVz.mpr hVy) (hz' ▸ hSt)).2 s _ L hs0 hRs hPs (hc1z.trans h2)
        (hc1p.trans hcp) hL
  have hP : psiX (fac^[t] y) = psiX x ∨
      (Succ (fac^[t] y).card (psiX (fac^[t] y)) (psiX x) ∧ V23 (fac^[t] y)) := by
    rcases hcase with he | ⟨hs, hV, -, -⟩
    · exact Or.inl (hψz.trans he)
    · rw [hψz, hcz, hcy]; exact Or.inr ⟨hs, hVz.mpr hV⟩
  have hW : psiX (fac^[t] y) ≠ psiX x → ¬ W10 (fac^[t] y) := fun hne hw =>
    hex (by rwa [← hψz]) (Or.inr hw)
  rcases hit_cover _ _ hnz (by omega) (hvz.trans hv) (hnuz ▸ hnu) hSt with ⟨h4, h1⟩ | h | h | h | h | h
  · right
    refine ⟨t, Or.inl (hit_good0 _ hnz' (by omega) (hvz'.trans hv') (psiX x) ?_
      (fun _ ⟨r, u, c, t, h5⟩ => by
        have := MMN.Disj.dom_disjoint 1 5 0 _ hnz' h1 ⟨r, u, 1, c, [true, false], t, h5⟩; omega) (Or.inl h1))⟩
    rcases hcase with he | ⟨hs, hV, hV', -⟩
    · exact Or.inl (hψz'.trans (hψ'.trans he))
    · rw [hψz', hψ', hcz', hcy']
      exact Or.inr ⟨hs, hVz'.mpr hV'⟩
  all_goals left; refine ⟨t, ?_⟩
  all_goals try exact Or.inl (hit_good0 _ hnz (by omega) (hvz.trans hv) _ hP hW (by simp [h]))
  by_cases he : psiX y = psiX x
  · obtain ⟨w, hw⟩ := rule_exists 9 false 0 _ hnz h
    obtain ⟨t', ht'⟩ := hO3 n _ w hnz hw
    exact Or.inr ⟨w, hw, t', by rwa [hψz, he] at ht'⟩
  · exact (hex he (Or.inl h)).elim
theorem O23_of (hN : N8In) : O2 ∧ O3 := ⟨O2_of hN (O3_of hN), O3_of hN⟩
end MMN.O23
