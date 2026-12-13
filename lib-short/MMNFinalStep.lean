import MMNFinalBasic
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
variable {n : ℕ} [NeZero n]
abbrev Reach {k : ℕ} (σ : Equiv.Perm (MMN.V n k)) (p : Fin n) :=
  Relation.EqvGen (fun a b => σ.SameCycle a b ∨ (a, b) ∈ U k p)
section
variable {k : ℕ} {σ : Equiv.Perm (MMN.V n k)}
theorem pow_val (hσf : ∀ s, (σ s).1 = fac s.1) (t : ℕ) (v : MMN.V n k) :
    ((σ ^ t) v).1 = fac^[t] v.1 := by
  induction t <;> simp_all [pow_succ', Function.iterate_succ_apply']
theorem orbit_data (hn : 2 * k < n) (hσf : ∀ s, (σ s).1 = fac s.1) (t : ℕ) (v : MMN.V n k) :
    psiX ((σ ^ t) v).1 = psiX v.1 ∧ nuV ((σ ^ t) v).1 = nuV v.1 ∧
      vv ((σ ^ t) v).1 1 = vv v.1 1 := by
  have hq : ∀ s, Q s (MMN.word ((σ ^ t) v).1) = Q s (MMN.word v.1) := by
    induction t with
    | zero => simp
    | succ t ih => simp_all [pow_succ', MMN.Q_word_fac _ (by rw [((σ ^ t) v).2]; exact hn)]
  simp only [psiX, nuV, vv, Vl, gap, hq, show (MMN.word ((σ ^ t) v).1).length = (MMN.word v.1).length by simp [MMN.word], true_and]; exact ⟨rfl, rfl⟩
theorem reach_via {p z a} {P : MMN.V n k → Prop}
    (hra : Reach σ p z a) (t : ℕ) : (∃ w, Reach σ p ((σ ^ t) a) w ∧ P w) → ∃ w, Reach σ p z w ∧ P w
  | ⟨w, h1, h2⟩ => ⟨w, hra.trans _ _ _ ((Relation.EqvGen.rel _ _ (.inl ⟨t, by simp⟩)).trans _ _ _ h1), h2⟩
theorem reach_alpha (hn : 2 * k + 3 ≤ n) (p : Fin n) (v : MMN.V n k) (hv : ∃ i, Pat i p v.1) :
    ∃ w : MMN.V n k, w.1 = alpha p v.1 ∧ Reach σ p v w :=
  ⟨⟨_, (alpha_card p v.1 (hcn hn v) hv).trans v.2⟩, rfl, .rel _ _ (.inr (by simp [hv]))⟩
theorem good0_reach (hn : 2 * k + 3 ≤ n) (p : Fin n) (P0 : List ℕ) (z : MMN.V n k) (hz : Good0 p P0 z.1) :
    ∃ w : MMN.V n k, Reach σ p z w ∧ PLT P0 (psiX w.1) := by
  obtain ⟨i, hi, y, hy, hinc⟩ := hz
  obtain ⟨w, hw, hr⟩ := reach_alpha hn p z ⟨i, rel_pat i false p z.1 y hy⟩
  exact ⟨w, hr, hw ▸ alpha_eq_single i p z.1 y (hcn hn z) (by omega) (by omega) hy ▸ hinc⟩
theorem good_reach (hn : 2 * k + 3 ≤ n) (hσf : ∀ s, (σ s).1 = fac s.1) (p : Fin n) (P0 : List ℕ)
    (z : MMN.V n k) (hz : Good p P0 z.1) :
    ∃ w : MMN.V n k, Reach σ p z w ∧ PLT P0 (psiX w.1) := by
  rcases hz with hz | ⟨y, hy, t, ht⟩
  · exact good0_reach hn p P0 z hz
  obtain ⟨a, ha, hra⟩ := reach_alpha hn p z ⟨9, rel_pat 9 false p z.1 y hy⟩
  exact reach_via hra t (good0_reach hn p P0 _ (by
    rwa [pow_val hσf, ha, alpha_eq_single 9 p z.1 y (hcn hn z) (by decide) (by decide) hy]))
end
theorem step (hFV : FlipVertex) (hO2 : O2) (hO3 : O3) {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n)
    (σ : Equiv.Perm (MMN.V n k)) (hσf : ∀ s, (σ s).1 = fac s.1) :
    ∀ v : MMN.V n k, psiX v.1 ≠ [k] →
      ∃ w, Relation.EqvGen (fun a b => σ.SameCycle a b ∨ (a, b) ∈ U k 0) v w ∧
        PLT (psiX v.1) (psiX w.1) := by
  intro v htop
  have hnv : 2 * v.1.card < n := by rw [v.2]; omega
  have hs := (isPart_psiX v.1 hnv).2.2.2
  have h2 : 2 ≤ nuV v.1 := by
    have := (MMN.Top.psiX_top v.1 (by rw [v.2]; exact hk) hnv).mpr
    have hl : (psiX v.1).length = nuV v.1 := by simp [psiX, psi, Vl, nuV]
    rcases h : nuV v.1 with _ | _ | _
    · grind
    · exact htop (by simpa only [v.2] using this h) |>.elim
    · omega
  obtain ⟨t, ht⟩ := hFV n k hk hn v.1 v.2 0 h2
  obtain ⟨hpsi, hnu, hvv⟩ := orbit_data (by omega) hσf t v
  obtain ⟨i, hi2, hi9, hpat⟩ := coverage 0 _ (hcn hn ((σ ^ t) v)) (by omega) (by
      rw [hvv, pow_val hσf, vv_one_of_pos v.1 hnv (by omega)]; exact ht)
  obtain ⟨w, hr, hinc⟩ : ∃ w, Reach σ 0 ((σ ^ t) v) w ∧ PLT (psiX ((σ ^ t) v).1) (psiX w.1) := by
    generalize (σ ^ t) v = z at hpat ⊢
    have hn' : 2 * z.1.card + 3 ≤ n := hcn hn z
    obtain ⟨a, ha, hra⟩ := reach_alpha hn 0 z ⟨i,hpat⟩
    by_cases hi : i = 2 ∨ i = 4
    · obtain ⟨t, ht⟩ : ∃ t, Good 0 (psiX z.1) (fac^[t] (alpha 0 z.1)) := by
        classical
        have := ruleOf_eq i 0 z.1 hn' hpat
        have := hO2 n i z.1 _ _ hn' hi (img_rel i false 0 z.1 hn' hpat) (img_rel i true 0 z.1 hn' hpat)
        unfold alpha
        clear hra ha hσf
        grind
      exact reach_via hra t (good_reach hn hσf 0 _ _ (by rwa [pow_val hσf, ha]))
    by_cases hi' : i = 9
    · subst i
      have hrel := img_rel 9 false 0 z.1 hn' hpat
      exact good_reach hn hσf 0 _ z (.inr ⟨_, hrel, hO3 n z.1 _ hn' hrel⟩)
    obtain ⟨v, hv⟩ := alpha_rel i 0 z.1 hn' hpat
    have h := rel_variant i v false 0 z.1 _ (by omega) (by omega) hv
    refine ⟨a, hra, ha ▸ ?_⟩
    rcases (by omega : i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with rfl | rfl | h678
    · obtain ⟨r,a,c,w,t,hx,hy⟩ := h
      exact part3 0 _ _ hn' r a c w t hx hy
    · obtain ⟨r,u,a,c,w,t,hx,hy⟩ := h
      exact (part5 0 _ _ hn' r u a c w t hx hy).1
    · obtain ⟨P, _, h1, h2⟩ := part678 i h678 0 _ _ hn' h
      exact List.lex_trans Nat.lt_trans h1 h2
  exact reach_via (.refl _) t ⟨w, hr, hpsi ▸ hinc⟩
end MMN.Final
