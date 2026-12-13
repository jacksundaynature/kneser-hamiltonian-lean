import MMNOpenHill
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem dyck_suffix_contains_mountain (L D : List Bool) (hD : IsDyck D) (hne : D ≠ [])
    (a : ℕ) (hDL : D <:+ L) (hML : mountain a <:+ L) : mountain a <:+ D := by
  rcases List.suffix_or_suffix_of_suffix hML hDL with h | ⟨P,hP⟩
  · exact h
  · obtain rfl : P = [] := by
      by_contra hp
      have hpht := congrArg ht hP
      have hl := congrArg List.length hP
      rw [ht_append, hD.1, (mountain_dyck a).1] at hpht
      have := List.length_pos_iff.mpr hne
      have := mountain_primitive a P.length (List.length_pos_iff.mpr hp) (by simp at hl; omega)
      simp [← hP, hAt] at this; omega
    simp [← hP]
theorem dyck_prefix_of_append (P H : List Bool) (h : IsDyck (P++H)) (hH : IsDyck H) :
    IsDyck P := by
  have hz : ht P = 0 := by simpa [ht_append, hH.1] using h.1
  refine ⟨hz, fun t => ?_⟩
  by_cases ht : t ≤ P.length
  · simpa [List.take_append, Nat.sub_eq_zero_of_le ht] using h.2 t
  · simp [List.take_of_length_le (by omega : P.length ≤ t), hz]
theorem split_last_block (Ds : List (List Bool)) (hne : Ds ≠ []) :
    ∃ P D, Ds = P ++ [D] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
theorem fU_append (P S : List (List Bool)) : fU (P++S) = fU P ++ fU S := by
  simp [fU]
theorem cut_mountain_suffix (Ds : List (List Bool)) (hne : Ds ≠ [])
    (hD : ∀ D ∈ Ds, IsDyck D) (a : ℕ)
    (hM : mountain a <:+ xU Ds)
    (hmatched : (fU Ds).getD ((xU Ds).length-1) false = true) :
    ∃ P E, Ds = P ++ [E ++ mountain a] ∧ IsDyck E := by
  obtain ⟨P,D,rfl⟩ := split_last_block Ds hne
  have hd := hD D (by simp)
  have hdne : D ≠ [] := by
    rintro rfl
    simp [fU_append, fU_cons, xU_append, fU_length, xU_cons, show xU [] = [] from rfl, show fU [] = [] from rfl, List.getD_append_right] at hmatched
  obtain ⟨E,rfl⟩ := dyck_suffix_contains_mountain _ D hd hdne a ⟨xU P ++ [false], by simp [xU_append, xU_cons, show xU [] = [] from rfl]⟩ hM
  exact ⟨P,E,rfl,dyck_prefix_of_append E (mountain a) hd (mountain_dyck a)⟩
variable {n : ℕ} [NeZero n]
theorem mountain_suffix_atCut (Ds : List (List Bool)) (hne : Ds ≠ [])
    (hD : ∀ D ∈ Ds, IsDyck D) (a : ℕ) (ha : 0 < a) (c : Fin n)
    (hM : mountain a <:+ xU Ds)
    (hmatched : (fU Ds).getD ((xU Ds).length-1) false = true) :
    (((List.range a).map fun j : ℕ => c + (((xU Ds).length-2*a+j : ℕ) : Fin n)),
     ((List.range a).map fun j : ℕ => c + (((xU Ds).length-2*a+a+j : ℕ) : Fin n))) ∈
      atCut (xU Ds) c := by
  obtain ⟨P,E,rfl,hE⟩ := cut_mountain_suffix Ds hne hD a hM hmatched
  rw [atCut_xU _ hD, scanGliders_append, scanGliders]
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨_, mountain_suffix_root E hE a ha, ?_⟩))
  have hl : (xU (P ++ [E ++ mountain a])).length - 2*a = (xU P).length+1+E.length := by
    simp [xU_append, xU_cons, show xU [] = [] from rfl]; omega
  simp only [Gl.shift, List.map_map, Function.comp_def, hl]
  grind
end MMN.Glider
