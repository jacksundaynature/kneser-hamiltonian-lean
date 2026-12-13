import N8Good3

/-! N8 step, S2b/c (RUN_a): around every peak `1 0` and every matched valley `0 1` of `x` the
runs have length at least `v1 x`. -/

namespace MMN.N8Step

open KneserW KneserFactor MMN.Glider Fin.CommRing

/-! ## The cut word level -/

theorem dyck_last {D : List Bool} (hD : IsDyck D) (hne : D ≠ []) :
    D.getD (D.length - 1) false = false := by
  obtain ⟨L, b, rfl⟩ := (List.eq_nil_or_concat D).resolve_left hne
  have h1 := hD.2 L.length
  have h2 := hD.1
  simp only [List.concat_eq_append] at hD hne h1 h2 ⊢
  rw [List.take_left] at h1
  rw [ht_append] at h2
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [getD_app_ge _ _ le_rfl, Nat.sub_self]
  cases b
  · rfl
  · simp at h2; omega

theorem xU_last_false (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D)
    (hne : (xU Ds).length ≠ 0) : (xU Ds).getD ((xU Ds).length - 1) false = false := by
  induction Ds with
  | nil => simp [xU] at hne
  | cons D Ds ih =>
    rw [xU_cons]
    by_cases hE : (xU Ds).length = 0
    · have hE' : xU Ds = [] := List.eq_nil_of_length_eq_zero hE
      rw [hE']
      by_cases hDe : D = []
      · subst hDe; simp
      · simp only [List.append_nil, List.length_cons]
        rw [Nat.add_sub_cancel, show D.length = (D.length - 1) + 1 by
          have := List.length_pos_iff.mpr hDe; omega, List.getD_cons_succ]
        exact dyck_last (hD D (by simp)) hDe
    · simp only [List.length_cons, List.length_append, Nat.add_sub_cancel]
      rw [show D.length + (xU Ds).length = (D.length + (xU Ds).length - 1) + 1 by omega,
        List.getD_cons_succ, getD_app_ge _ _ (by omega),
        show D.length + (xU Ds).length - 1 - D.length = (xU Ds).length - 1 by omega]
      exact ih (fun E hE => hD E (by simp [hE])) hE

/-- Peaks in a cut word. -/
theorem xU_peak (a : ℕ) : ∀ (Ds : List (List Bool)), (∀ D ∈ Ds, IsDyck D ∧ Good a D) →
    ∀ i, i + 1 < (xU Ds).length → (xU Ds).getD i false = true →
    (xU Ds).getD (i+1) false = false →
    (∀ j < a, j ≤ i ∧ (xU Ds).getD (i - j) false = true) ∧
    (∀ j < a, i + 1 + j < (xU Ds).length ∧ (fU Ds).getD (i + 1 + j) false = true)
  | [], _, i, hi, _, _ => by simp [xU] at hi
  | D :: Ds, hD, i, hi, h1, h0 => by
    obtain ⟨hDy, hDg⟩ := hD D (by simp)
    rw [xU_cons] at hi h1 h0 ⊢
    rw [fU_cons]
    simp only [List.length_cons, List.length_append] at hi ⊢
    rcases i with _ | i
    · simp at h1
    rw [List.getD_cons_succ] at h1
    rw [List.getD_cons_succ] at h0
    by_cases hA : i + 1 < D.length
    · rw [getD_app_lt _ _ (by omega)] at h1
      rw [getD_app_lt _ _ hA] at h0
      obtain ⟨hb, hf⟩ := hDg.1 i hA (by rw [h1, h0]; simp)
      constructor
      · intro j hj
        obtain ⟨h2, h3⟩ := hb j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 - j = (i - j) + 1 by omega, List.getD_cons_succ,
          getD_app_lt _ _ (by omega), h3, h1]
      · intro j hj
        obtain ⟨h2, h3⟩ := hf j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, List.getD_cons_succ,
          getD_app_lt _ _ (by simp; omega), getD_map_not _ h2, h3, h0]; rfl
    by_cases hB : D.length ≤ i
    · rw [getD_app_ge _ _ hB] at h1
      rw [getD_app_ge _ _ (by omega)] at h0
      rw [show i + 1 - D.length = (i - D.length) + 1 by omega] at h0
      obtain ⟨hb, hf⟩ := xU_peak a Ds (fun E hE => hD E (by simp [hE])) (i - D.length)
        (by omega) h1 h0
      constructor
      · intro j hj
        obtain ⟨h2, h3⟩ := hb j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 - j = (i - j) + 1 by omega, List.getD_cons_succ,
          getD_app_ge _ _ (by omega), show i - j - D.length = i - D.length - j by omega, h3]
      · intro j hj
        obtain ⟨h2, h3⟩ := hf j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, List.getD_cons_succ,
          getD_app_ge _ _ (by simp; omega), List.length_map,
          show i + 1 + j - D.length = i - D.length + 1 + j by omega, h3]
    · -- `i` is the last letter of `D`
      exfalso
      have hi' : i = D.length - 1 := by omega
      have hne : D ≠ [] := by intro h; simp [h] at hB
      rw [getD_app_lt _ _ (by omega), hi', dyck_last hDy hne] at h1
      exact absurd h1 (by simp)

/-- Matched valleys in a cut word. -/
theorem xU_valley (a : ℕ) : ∀ (Ds : List (List Bool)), (∀ D ∈ Ds, IsDyck D ∧ Good a D) →
    ∀ i, i + 1 < (xU Ds).length → (fU Ds).getD i false = true →
    (xU Ds).getD (i+1) false = true →
    (∀ j < a, j ≤ i ∧ (fU Ds).getD (i - j) false = true) ∧
    (∀ j < a, i + 1 + j < (xU Ds).length ∧ (xU Ds).getD (i + 1 + j) false = true)
  | [], _, i, hi, _, _ => by simp [xU] at hi
  | D :: Ds, hD, i, hi, h1, h0 => by
    obtain ⟨hDy, hDg⟩ := hD D (by simp)
    rw [xU_cons] at hi h0 ⊢
    rw [fU_cons] at h1 ⊢
    simp only [List.length_cons, List.length_append] at hi ⊢
    rcases i with _ | i
    · simp at h1
    rw [List.getD_cons_succ] at h1
    rw [List.getD_cons_succ] at h0
    by_cases hA : i + 1 < D.length
    · rw [getD_app_lt _ _ (by simp; omega), getD_map_not _ (by omega)] at h1
      rw [getD_app_lt _ _ hA] at h0
      have h1' : D.getD i false = false := by simpa using h1
      obtain ⟨hb, hf⟩ := hDg.1 i hA (by rw [h1', h0]; simp)
      constructor
      · intro j hj
        obtain ⟨h2, h3⟩ := hb j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 - j = (i - j) + 1 by omega, List.getD_cons_succ,
          getD_app_lt _ _ (by simp; omega), getD_map_not _ (by omega), h3, h1']; rfl
      · intro j hj
        obtain ⟨h2, h3⟩ := hf j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, List.getD_cons_succ,
          getD_app_lt _ _ h2, h3, h0]
    by_cases hB : D.length ≤ i
    · rw [getD_app_ge _ _ (by simp; omega), List.length_map] at h1
      rw [getD_app_ge _ _ (by omega)] at h0
      rw [show i + 1 - D.length = (i - D.length) + 1 by omega] at h0
      obtain ⟨hb, hf⟩ := xU_valley a Ds (fun E hE => hD E (by simp [hE])) (i - D.length)
        (by omega) h1 h0
      constructor
      · intro j hj
        obtain ⟨h2, h3⟩ := hb j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 - j = (i - j) + 1 by omega, List.getD_cons_succ,
          getD_app_ge _ _ (by simp; omega), List.length_map,
          show i - j - D.length = i - D.length - j by omega, h3]
      · intro j hj
        obtain ⟨h2, h3⟩ := hf j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, List.getD_cons_succ,
          getD_app_ge _ _ (by omega),
          show i + 1 + j - D.length = i - D.length + 1 + j by omega, h3]
    · -- `i` is the last letter of `D`, followed by a separator
      exfalso
      have hi' : i + 1 = D.length := by omega
      rw [getD_app_ge _ _ (by omega), show i + 1 - D.length = 0 by omega] at h0
      cases Ds with
      | nil => simp [xU] at hi; omega
      | cons E Es => rw [xU_cons] at h0; simp at h0

end MMN.N8Step
