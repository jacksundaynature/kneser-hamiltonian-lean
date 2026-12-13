import MMNFinalBasic

/-! The connectivity step, using the explicit dynamic hypotheses and N10 interfaces. -/
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
variable {n : ℕ} [NeZero n]

abbrev Reach {k : ℕ} (σ : Equiv.Perm (MMN.V n k)) (p : Fin n) :=
  Relation.EqvGen (fun a b => σ.SameCycle a b ∨ (a, b) ∈ U k p)

theorem pow_val {k : ℕ} (σ : Equiv.Perm (MMN.V n k))
    (hσf : ∀ s, (σ s).1 = fac s.1) (t : ℕ) (v : MMN.V n k) :
    ((σ ^ t) v).1 = fac^[t] v.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hσf, ih, Function.iterate_succ_apply']

theorem Q_pow {k : ℕ} (hn : 2 * k < n) (σ : Equiv.Perm (MMN.V n k))
    (hσf : ∀ s, (σ s).1 = fac s.1) (t : ℕ) (v : MMN.V n k) (s : ℕ) :
    Q s (MMN.word ((σ ^ t) v).1) = Q s (MMN.word v.1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hσf,
      MMN.Q_word_fac _ (by simpa only [((σ ^ t) v).2] using hn), ih]

theorem orbit_data {k : ℕ} (hn : 2 * k < n) (σ : Equiv.Perm (MMN.V n k))
    (hσf : ∀ s, (σ s).1 = fac s.1) (t : ℕ) (v : MMN.V n k) :
    psiX ((σ ^ t) v).1 = psiX v.1 ∧ nuV ((σ ^ t) v).1 = nuV v.1 ∧
      vv ((σ ^ t) v).1 1 = vv v.1 1 := by
  have hq := Q_pow hn σ hσf t v
  have hl : (MMN.word ((σ ^ t) v).1).length = (MMN.word v.1).length := by simp [MMN.word]
  have hv : Vl (MMN.word ((σ ^ t) v).1) = Vl (MMN.word v.1) := by
    simp only [Vl, gap, hl, hq]
    rfl
  have hnu : nuV ((σ ^ t) v).1 = nuV v.1 := by simp only [nuV, gap, hq]
  exact ⟨congrArg psi hv, hnu, by simp only [vv, hv, hnu]⟩

theorem reach_pow {k : ℕ} (σ : Equiv.Perm (MMN.V n k)) (p : Fin n)
    (v : MMN.V n k) (t : ℕ) : Reach σ p v ((σ ^ t) v) := by
  apply Relation.EqvGen.rel
  exact Or.inl ((Equiv.Perm.SameCycle.refl σ v).pow_right)

theorem reach_alpha {k : ℕ} (hn : 2 * k + 3 ≤ n) (σ : Equiv.Perm (MMN.V n k))
    (p : Fin n) (v : MMN.V n k) (hv : ∃ i, Pat i p v.1) :
    ∃ w : MMN.V n k, w.1 = alpha p v.1 ∧ Reach σ p v w := by
  have hn' : 2 * v.1.card + 3 ≤ n := by simpa only [v.2] using hn
  let w : MMN.V n k := ⟨alpha p v.1, (alpha_card p v.1 hn' hv).trans v.2⟩
  exact ⟨w, rfl, Relation.EqvGen.rel _ _ ((mem_U p (v,w)).mpr ⟨hv,rfl⟩ |> Or.inr)⟩

/-- A Good0 witness can be followed by its single-image connector. -/
theorem good0_reach {k : ℕ} (hn : 2 * k + 3 ≤ n) (σ : Equiv.Perm (MMN.V n k))
    (p : Fin n) (P0 : List ℕ) (z : MMN.V n k) (hz : Good0 p P0 z.1) :
    ∃ w : MMN.V n k, Reach σ p z w ∧ PLT P0 (psiX w.1) := by
  obtain ⟨i, hi, y, hy, hinc⟩ := hz
  have hn' : 2 * z.1.card + 3 ≤ n := by simpa only [z.2] using hn
  have hpat := rel_pat i false p z.1 y hy
  have h2 : i ≠ 2 := by rcases hi with h | h | h | h | h | h <;> omega
  have h4 : i ≠ 4 := by rcases hi with h | h | h | h | h | h <;> omega
  have he := alpha_eq_single i p z.1 y hn' h2 h4 hy
  obtain ⟨w, hw, hr⟩ := reach_alpha hn σ p z ⟨i,hpat⟩
  exact ⟨w, hr, by simpa only [hw, he] using hinc⟩

theorem good_reach {k : ℕ} (hn : 2 * k + 3 ≤ n) (σ : Equiv.Perm (MMN.V n k))
    (hσf : ∀ s, (σ s).1 = fac s.1) (p : Fin n) (P0 : List ℕ)
    (z : MMN.V n k) (hz : Good p P0 z.1) :
    ∃ w : MMN.V n k, Reach σ p z w ∧ PLT P0 (psiX w.1) := by
  rcases hz with hz | ⟨y, hy, t, ht⟩
  · exact good0_reach hn σ p P0 z hz
  have hn' : 2 * z.1.card + 3 ≤ n := by simpa only [z.2] using hn
  have he := alpha_eq_single 9 p z.1 y hn' (by decide) (by decide) hy
  obtain ⟨a, ha, hra⟩ := reach_alpha hn σ p z ⟨9, rel_pat 9 false p z.1 y hy⟩
  have hb : ((σ ^ t) a).1 = fac^[t] y := by rw [pow_val σ hσf, ha, he]
  obtain ⟨w, hrw, hinc⟩ := good0_reach hn σ p P0 ((σ ^ t) a) (hb.symm ▸ ht)
  exact ⟨w, hra.trans _ _ _ ((reach_pow σ p a t).trans _ _ _ hrw), hinc⟩

/-- The alpha choice follows the successful branch asserted by O2. -/
theorem alpha_orbit_good (hO2 : O2) (i : ℕ) (x : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi : i = 2 ∨ i = 4) (hx : Pat i 0 x) :
    ∃ t, Good 0 (psiX x) (fac^[t] (alpha 0 x)) := by
  classical
  have he := ruleOf_eq i 0 x hn hx
  have h0 := img_rel i false 0 x hn hx
  have h1 := img_rel i true 0 x hn hx
  have ho := hO2 n i x (img i false 0 x) (img i true 0 x) hn hi h0 h1
  unfold alpha
  rw [he]
  by_cases h : ∃ t, Good 0 (psiX x) (fac^[t] (img i false 0 x))
  · simpa only [h, not_true_eq_false, and_false, ite_false] using h
  · simpa only [h, not_false_eq_true, and_true, hi, ite_true] using ho.resolve_left h

/-- Each nonexceptional rule supplies a strict increase. -/
theorem direct_increase (i : ℕ) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi : i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8)
    (h : MMN.Rules.Rel i false p x y) : PLT (psiX x) (psiX y) := by
  rcases hi with rfl | rfl | h678
  · obtain ⟨r,a,c,w,t,hx,hy⟩ := h
    exact part3 p x y hn r a c w t hx hy
  · obtain ⟨r,u,a,c,w,t,hx,hy⟩ := h
    exact (part5 p x y hn r u a c w t hx hy).1
  · obtain ⟨P, _, h1, h2⟩ := part678 i h678 p x y hn h
    exact List.lex_trans Nat.lt_trans h1 h2

/-- Progress from a covered vertex. The original partition is the reference in O2 and O3. -/
theorem covered_reach (hO2 : O2) (hO3 : O3) {k : ℕ} (hn : 2 * k + 3 ≤ n)
    (σ : Equiv.Perm (MMN.V n k)) (hσf : ∀ s, (σ s).1 = fac s.1)
    (z : MMN.V n k) (hz : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i 0 z.1) :
    ∃ w : MMN.V n k, Reach σ 0 z w ∧ PLT (psiX z.1) (psiX w.1) := by
  obtain ⟨i, hi2, hi9, hpat⟩ := hz
  have hn' : 2 * z.1.card + 3 ≤ n := by simpa only [z.2] using hn
  obtain ⟨a, ha, hra⟩ := reach_alpha hn σ 0 z ⟨i,hpat⟩
  by_cases hi : i = 2 ∨ i = 4
  · obtain ⟨t, ht⟩ := alpha_orbit_good hO2 i z.1 hn' hi hpat
    have hb : ((σ ^ t) a).1 = fac^[t] (alpha 0 z.1) := by rw [pow_val σ hσf, ha]
    obtain ⟨w, hrw, hinc⟩ := good_reach hn σ hσf 0 (psiX z.1) ((σ ^ t) a) (hb.symm ▸ ht)
    exact ⟨w, hra.trans _ _ _ ((reach_pow σ 0 a t).trans _ _ _ hrw), hinc⟩
  by_cases hi' : i = 9
  · subst i
    have hrel := img_rel 9 false 0 z.1 hn' hpat
    have he := alpha_eq_single 9 0 z.1 _ hn' (by decide) (by decide) hrel
    obtain ⟨t, ht⟩ := hO3 n z.1 _ hn' hrel
    have hb : ((σ ^ t) a).1 = fac^[t] (img 9 false 0 z.1) := by rw [pow_val σ hσf, ha, he]
    obtain ⟨w, hrw, hinc⟩ := good0_reach hn σ 0 (psiX z.1) ((σ ^ t) a) (hb.symm ▸ ht)
    exact ⟨w, hra.trans _ _ _ ((reach_pow σ 0 a t).trans _ _ _ hrw), hinc⟩
  · have his : i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    obtain ⟨v, hv⟩ := alpha_rel i 0 z.1 hn' hpat
    have hfalse := rel_variant i v false 0 z.1 _ (by omega) (by omega) hv
    refine ⟨a, hra, ?_⟩
    rw [ha]
    exact direct_increase i 0 z.1 _ hn' his hfalse

/-- T12.4. The only unproved import used in coverage is the explicit N10 interface. -/
theorem step (hFV : FlipVertex) (hO2 : O2) (hO3 : O3) {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n)
    (σ : Equiv.Perm (MMN.V n k)) (hσf : ∀ s, (σ s).1 = fac s.1) :
    ∀ v : MMN.V n k, psiX v.1 ≠ [k] →
      ∃ w, Relation.EqvGen (fun a b => σ.SameCycle a b ∨ (a, b) ∈ U k 0) v w ∧
        PLT (psiX v.1) (psiX w.1) := by
  intro v htop
  have hnv : 2 * v.1.card < n := by rw [v.2]; omega
  have hpos : 0 < nuV v.1 := by
    have hs := (isPart_psiX v.1 hnv).2.2.2
    have hl : (psiX v.1).length = nuV v.1 := by simp [psiX, psi, Vl, nuV]
    by_contra h
    have hz : psiX v.1 = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hz, List.sum_nil, v.2] at hs
    omega
  have h2 : 2 ≤ nuV v.1 := by
    have hh : nuV v.1 ≠ 1 := by
      intro h
      have ht := (MMN.Top.psiX_top v.1 (by rw [v.2]; exact hk) hnv).mpr h
      exact htop (by simpa only [v.2] using ht)
    omega
  obtain ⟨t, ht⟩ := hFV n k hk hn v.1 v.2 0 h2
  have hv1 : v1F v.1 = vv v.1 1 := (vv_one_of_pos v.1 hnv hpos).symm
  obtain ⟨hpsi, hnu, hvv⟩ := orbit_data (by omega) σ hσf t v
  have hchi : chiPat 0 (vv ((σ ^ t) v).1 1) ((σ ^ t) v).1 := by
    rw [hvv, pow_val σ hσf]
    simpa only [hv1] using ht
  have hc := coverage 0 ((σ ^ t) v).1 (by rw [((σ ^ t) v).2]; exact hn)
    (by omega) hchi
  obtain ⟨w, hr, hinc⟩ := covered_reach hO2 hO3 hn σ hσf ((σ ^ t) v) hc
  exact ⟨w, (reach_pow σ 0 v t).trans _ _ _ hr, by simpa only [hpsi] using hinc⟩

end MMN.Final

#print axioms MMN.Final.step
