import N8Good3
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
theorem dyck_last {D : List Bool} (hD : IsDyck D) (hne : D ≠ []) :
    D.getD (D.length - 1) false = false := by
  obtain ⟨L, b, rfl⟩ := (List.eq_nil_or_concat D).resolve_left hne
  have := hD.1
  have := hD.2 L.length
  simp [ht_append] at *
  cases b <;> simp_all <;> omega
theorem xU_last_false (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D)
    (hne : (xU Ds).length ≠ 0) : (xU Ds).getD ((xU Ds).length - 1) false = false := by
  induction Ds with
  | nil => simp [xU] at hne
  | cons D Ds ih =>
    rw [xU_cons]
    by_cases hE : (xU Ds).length = 0
    · rw [List.eq_nil_of_length_eq_zero hE]
      rcases eq_or_ne D [] with rfl | hDe
      · simp
      · have := dyck_last (hD D (by simp)) hDe
        have := List.length_pos_iff.mpr hDe
        grind
    · have := ih (fun E hE => hD E (by simp [hE])) hE
      grind [getD_app_ge]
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
    simp only [List.getD_cons_succ] at h1 h0
    by_cases hA : i + 1 < D.length
    · rw [getD_app_lt _ _ (by omega)] at h1
      rw [getD_app_lt _ _ hA] at h0
      obtain ⟨hb, hf⟩ := hDg.1 i hA (by rw [h1, h0]; simp)
      exact ⟨fun j hj => by grind [SameBack, getD_app_lt], fun j hj => by grind [SameFwd, getD_app_lt, getD_map_not]⟩
    by_cases hB : D.length ≤ i
    · rw [getD_app_ge _ _ (by omega), show i + 1 - D.length = (i - D.length) + 1 by omega] at h0
      rw [getD_app_ge _ _ hB] at h1
      obtain ⟨hb, hf⟩ := xU_peak a Ds (fun E hE => hD E (by simp [hE])) (i - D.length)
        (by omega) h1 h0
      exact ⟨fun j hj => by grind [getD_app_ge], fun j hj => by
        have : i + 1 + j - D.length = i - D.length + 1 + j := by omega
        grind [getD_app_ge]⟩
    have hne : D ≠ [] := by rintro rfl; simp at hB
    rw [getD_app_lt _ _ (by omega), show i = D.length - 1 by omega, dyck_last hDy hne] at h1
    simp at h1
end MMN.N8Step
