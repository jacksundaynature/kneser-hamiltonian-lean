import N8Copy12

/-! N8 step, S4b part 13: the vertex level. Every glider of `x` that is not moving is a glider of
`fac x` with the same position lists; in particular `minimum_stationary_copy` (S4b). -/

namespace MMN.N8Copy

open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- From a zero of the height of `x`, the walk of `fac x` never rises. -/
theorem wsum_fac_le (x : Finset (Fin n)) (hx : 2 * x.card < n) (p : Fin n) :
    ∀ j : ℕ, wsum (fac x) p j ≤ (hY x p : ℤ) - hY x (p + (j : Fin n))
  | 0 => by simp [wsum_zero]
  | j+1 => by
    have ih := wsum_fac_le x hx p j
    rw [wsum_succ, cast_succ_add, hY_succ x hx]
    by_cases h1 : p + (j : Fin n) ∈ x
    · have h2 : p + (j : Fin n) ∉ fac x := Finset.disjoint_left.mp (disjoint_fac x hx) h1
      simp only [if_pos h1, sgn, if_neg h2]; push_cast; omega
    · rw [if_neg h1]
      by_cases h2 : p + (j : Fin n) ∈ fac x
      · have := (mem_fac_iff_hY_pos x hx _ h1).mp h2
        simp only [sgn, if_pos h2]; omega
      · simp only [sgn, if_neg h2]; omega

theorem fU_cons (D : List Bool) (Ds : List (List Bool)) :
    fU (D :: Ds) = false :: (D.map not ++ fU Ds) := by simp [fU]

theorem getD_cons_app (D L : List Bool) {i : ℕ} (hi : i < D.length) :
    (false :: (D ++ L)).getD (1 + i) false = D.getD i false := by
  rw [show 1 + i = i + 1 by omega, List.getD_cons_succ, getD_app_lt D L hi]

theorem getD_cons_app' (D L : List Bool) (i : ℕ) :
    (false :: (D ++ L)).getD (D.length + 1 + i) false = L.getD i false := by
  rw [show D.length + 1 + i = (D.length + i) + 1 by omega, List.getD_cons_succ,
    getD_app_ge D L (by omega), show D.length + i - D.length = i by omega]

/-- The scan over the blocks of a cut word. -/
theorem scan_ind (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∀ (Ds : List (List Bool)), (∀ D ∈ Ds, IsDyck D) → ∀ c : Fin n,
    (∀ i < (xU Ds).length, (c + (i : Fin n) ∈ x ↔ (xU Ds).getD i false = true)) →
    (∀ i < (fU Ds).length, (c + (i : Fin n) ∈ fac x ↔ (fU Ds).getD i false = true)) →
    ∀ pr ∈ scanGliders Ds c, ¬ Mv x (fac x) pr.1 →
      ∃ g ∈ gliders (fac x), g.A = pr.1 ∧ g.B = pr.2
  | [], _, c, _, _, pr, hpr, _ => by simp [scanGliders] at hpr
  | D :: Ds, hD, c, hbx, hby, pr, hpr, hmv => by
    have hD0 := hD D (by simp)
    have hlx : (xU (D :: Ds)).length = D.length + 1 + (xU Ds).length := by
      rw [xU_cons]; simp; omega
    have hly : (fU (D :: Ds)).length = D.length + 1 + (fU Ds).length := by
      rw [fU_cons]; simp; omega
    simp only [scanGliders, List.mem_append, List.mem_map] at hpr
    rcases hpr with ⟨q, hq, rfl⟩ | hpr
    · -- a block glider
      have hc : c ∉ x ∧ c ∉ fac x := by
        have h1 := hbx 0 (by omega); have h2 := hby 0 (by omega)
        rw [xU_cons] at h1; rw [fU_cons] at h2
        simp only [Nat.cast_zero, add_zero, List.getD_cons_zero] at h1 h2
        exact ⟨fun h => by simpa using h1.mp h, fun h => by simpa using h2.mp h⟩
      have hx0 : hY x c = 0 := by
        by_contra hne
        exact hc.2 ((mem_fac_iff_hY_pos x hx c hc.1).mpr (by omega))
      have hx1 : hY x (c + 1) = 0 := by rw [hY_succ x hx, if_neg hc.1, hx0]
      have hy : 2 * (fac x).card < n := by rw [card_fac x hx]; exact hx
      obtain ⟨z, hz⟩ := hY_zero_exists (fac x) hy
      set E := D.length + (z - (c + 1 + (D.length : Fin n))).val with hEdef
      have hE0 : hY (fac x) (c + 1 + (E : Fin n)) = 0 := by
        rw [hEdef, Nat.cast_add, Fin.cast_val_eq_self, ← add_assoc]; simpa using hz
      have hres := ind x hx (D.length + 1) D (c + 1) hD0
        (fun i hi => by
          have := hby (1 + i) (by omega)
          rw [fU_cons, getD_cons_app _ _ (by simpa using hi)] at this
          rw [show c + 1 + (i : Fin n) = c + ((1 + i : ℕ) : Fin n) by push_cast; ring, this]
          simp [List.getD_eq_getElem?_getD, hi])
        (fun i hi => by
          have := hbx (1 + i) (by omega)
          rw [xU_cons, getD_cons_app _ _ hi] at this
          rw [show c + 1 + (i : Fin n) = c + ((1 + i : ℕ) : Fin n) by push_cast; ring, this])
        E (by omega) hE0
        (fun j _ => by have := wsum_fac_le x hx (c + 1) j; rw [hx1] at this; omega)
        q hq
      have heA : absA (c + 1) q = q.A.map (fun a : ℕ => c + ((1 + a : ℕ) : Fin n)) := by
        simp only [absA]; apply List.map_congr_left; intro a _; push_cast; ring
      have heB : absB (c + 1) q = q.B.map (fun b : ℕ => c + ((1 + b : ℕ) : Fin n)) := by
        simp only [absB]; apply List.map_congr_left; intro a _; push_cast; ring
      rw [heA, heB] at hres
      exact hres hmv
    · -- a later block
      refine scan_ind x hx Ds (fun E hE => hD E (by simp [hE])) _ (fun i hi => ?_) (fun i hi => ?_)
        pr hpr hmv
      · have := hbx (D.length + 1 + i) (by omega)
        rw [xU_cons, getD_cons_app'] at this
        rw [← this]; push_cast; ring_nf
      · have := hby ((D.map not).length + 1 + i) (by simp; omega)
        rw [fU_cons, getD_cons_app'] at this
        rw [← this, List.length_map]; push_cast; ring_nf

/-- **Stationary gliders.** A glider of `x` that is not moving (first position in `x` and carry
zero after its last `A` position) is a glider of `fac x` with the same position lists. -/
theorem stationary_glider (x : Finset (Fin n)) (hx : 2 * x.card < n) (g : GlV n)
    (hg : g ∈ gliders x) (hmv : ¬ Mv x (fac x) g.A) :
    ∃ g' ∈ gliders (fac x), g'.A = g.A ∧ g'.B = g.B := by
  set c := cut0 x
  obtain ⟨Ds, -, hD, hword, hfac⟩ := cut_exists x hx c (cut0_spec x hx).1 (cut0_spec x hx).2
  have hgl : (gliders x).map (fun g => (g.A, g.B)) = atCut ((word x).rotate c.val) c := by
    simp [gliders, atCut, List.map_flatMap, List.map_map, Function.comp_def, c]
  have hmem : (g.A, g.B) ∈ scanGliders Ds c := by
    rw [← atCut_xU Ds hD, ← hword, ← hgl]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  have hlx : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hly : (fU Ds).length = n := by rw [← hfac]; simp [word]
  exact scan_ind x hx Ds hD c
    (fun i hi => by rw [← hword, word_rotate_getD x c i (by omega)]; simp)
    (fun i hi => by rw [← hfac, word_rotate_getD (fac x) c i (by omega)]; simp)
    _ hmem hmv

/-- S4b (`minimum_stationary_copy` of `N8Step.lean`, same statement). -/
theorem minimum_stationary_copy (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st)
    (hm : ¬ (st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0))
    (hb : ¬ (st ∉ x ∧ hY (fac x) st = 0)) : SlowBlock (fac x) (v1 x) st := by
  obtain ⟨g, hg, hsp, hA, hB⟩ := hs
  have hmv : ¬ Mv x (fac x) g.A := by
    rintro ⟨hne, h0, h1⟩
    apply hm
    have ha : 0 < v1 x := by
      rcases Nat.eq_zero_or_pos (v1 x) with h | h
      · rw [hA, h] at hne; simp at hne
      · exact h
    rw [hA, getD_map_range _ ha, Nat.cast_zero, add_zero] at h0
    rw [hA, List.length_map, List.length_range, getD_map_range _ (by omega),
      show st + ((v1 x - 1 : ℕ) : Fin n) + 1 = st + (v1 x : Fin n) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring] at h1
    exact ⟨h0, h1⟩
  obtain ⟨g', hg', hA', hB'⟩ := stationary_glider x hx g hg hmv
  exact ⟨g', hg', by rw [GlV.speed, hA', ← GlV.speed, hsp], by rw [hA', hA], by rw [hB', hB]⟩

end MMN.N8Copy
