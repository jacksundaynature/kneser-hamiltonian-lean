import MMNOpenHill

/-! Recognition of a final mountain in the cut representation. -/
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing

/-- A nonempty balanced suffix cannot stop strictly inside a mountain. -/
theorem dyck_suffix_contains_mountain (L D : List Bool) (hD : IsDyck D) (hne : D ≠ [])
    (a : ℕ) (hDL : D <:+ L) (hML : mountain a <:+ L) : mountain a <:+ D := by
  rcases List.suffix_or_suffix_of_suffix hML hDL with h | h
  · exact h
  · obtain ⟨P,hP⟩ := h
    have hlen := congrArg List.length hP
    have hpht := congrArg ht hP
    rw [ht_append, hD.1, (mountain_dyck a).1, add_zero] at hpht
    have hz : P = [] := by
      by_contra hp
      have ht : hAt (mountain a) P.length = 0 := by
        rw [← hP]
        simpa [hAt] using hpht
      have hpos := List.length_pos_iff.mpr hp
      have hdpos := List.length_pos_iff.mpr hne
      have hpr := mountain_primitive a P.length hpos (by simp at hlen; omega)
      omega
    rw [hz, List.nil_append] at hP
    rw [hP]

theorem dyck_prefix_of_append (P H : List Bool) (h : IsDyck (P++H)) (hH : IsDyck H) :
    IsDyck P := by
  have hz : ht P = 0 := by have := h.1; rw [ht_append, hH.1, add_zero] at this; exact this
  refine ⟨hz,?_⟩
  intro t
  by_cases ht : t ≤ P.length
  · simpa [List.take_append, Nat.sub_eq_zero_of_le ht] using h.2 t
  · simpa only [List.take_of_length_le (by omega : P.length ≤ t), hz] using (le_refl (0 : ℤ))

theorem split_last_block (Ds : List (List Bool)) (hne : Ds ≠ []) :
    ∃ P D, Ds = P ++ [D] := by
  induction Ds with
  | nil => contradiction
  | cons D Ds ih =>
    by_cases he : Ds = []
    · subst Ds; exact ⟨[],D,rfl⟩
    · obtain ⟨P,E,hP⟩ := ih he
      exact ⟨D::P,E,by simp [hP]⟩

theorem fU_append (P S : List (List Bool)) : fU (P++S) = fU P ++ fU S := by
  simp [fU]

/-- A mountain at the end of a cut word lies in its last nonempty Dyck block. -/
theorem cut_mountain_suffix (Ds : List (List Bool)) (hne : Ds ≠ [])
    (hD : ∀ D ∈ Ds, IsDyck D) (a : ℕ)
    (hM : mountain a <:+ xU Ds)
    (hmatched : (fU Ds).getD ((xU Ds).length-1) false = true) :
    ∃ P E, Ds = P ++ [E ++ mountain a] ∧ IsDyck E := by
  obtain ⟨P,D,rfl⟩ := split_last_block Ds hne
  have hd := hD D (by simp)
  have hdne : D ≠ [] := by
    intro he
    subst D
    have hf : fU (P++[[]]) = fU P ++ [false] := by simp [fU_append, fU_cons, fU]
    have hl : (xU (P++[[]])).length = (fU P).length+1 := by
      rw [xU_append, fU_length]
      simp [xU_cons, show xU [] = [] from rfl]
    rw [hf, hl, Nat.add_sub_cancel] at hmatched
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self] at hmatched
    contradiction
  have hs : D <:+ xU (P++[D]) := by
    refine ⟨xU P ++ [false],?_⟩
    simp [xU_append, xU_cons, show xU [] = [] from rfl]
  obtain ⟨E,hE⟩ := dyck_suffix_contains_mountain _ D hd hdne a hs hM
  refine ⟨P,E,by rw [hE],?_⟩
  exact dyck_prefix_of_append E (mountain a) (hE ▸ hd) (mountain_dyck a)

variable {n : ℕ} [NeZero n]

/-- Explicit glider membership, using only the cut word and its matched final bit. -/
theorem mountain_suffix_atCut (Ds : List (List Bool)) (hne : Ds ≠ [])
    (hD : ∀ D ∈ Ds, IsDyck D) (a : ℕ) (ha : 0 < a) (c : Fin n)
    (hM : mountain a <:+ xU Ds)
    (hmatched : (fU Ds).getD ((xU Ds).length-1) false = true) :
    (((List.range a).map fun j : ℕ => c + (((xU Ds).length-2*a+j : ℕ) : Fin n)),
     ((List.range a).map fun j : ℕ => c + (((xU Ds).length-2*a+a+j : ℕ) : Fin n))) ∈
      atCut (xU Ds) c := by
  obtain ⟨P,E,hPE,hE⟩ := cut_mountain_suffix Ds hne hD a hM hmatched
  rw [atCut_xU Ds hD, hPE, scanGliders_append]
  apply List.mem_append_right
  rw [scanGliders]
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨(Gl.mk (List.range a) ((List.range a).map (a+·))).shift E.length,
    mountain_suffix_root E hE a ha,?_⟩
  have hl : (xU (P ++ [E ++ mountain a])).length = (xU P).length+1+E.length+2*a := by
    simp [xU_append, xU_cons, show xU [] = [] from rfl]; omega
  dsimp [Gl.shift]
  simp only [List.map_map, Function.comp_def, hl]
  have he : (xU P).length+1+E.length+2*a-2*a = (xU P).length+1+E.length := by omega
  rw [he]
  congr 1 <;> apply List.map_congr_left <;> intro j hj <;> push_cast <;> ring

#print axioms dyck_suffix_contains_mountain
#print axioms cut_mountain_suffix
#print axioms mountain_suffix_atCut
end MMN.Glider
