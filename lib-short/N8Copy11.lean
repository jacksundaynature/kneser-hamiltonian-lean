import N8Copy10
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem gammaF_mono : ∀ (f : ℕ) (D : List Bool) (q : Gl), q ∈ gammaF f D → q ∈ gammaF (f+1) D
  | 0, _, _, hq => by simp [gammaF] at hq
  | f+1, D, q, hq => by
    rw [gammaF_succ] at hq ⊢
    obtain ⟨oh, ho, hq⟩ := List.mem_flatMap.mp hq
    refine List.mem_flatMap.mpr ⟨oh, ho, ?_⟩
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    refine List.mem_map.mpr ⟨q', ?_, rfl⟩
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      obtain ⟨oE, hE, hq''⟩ := List.mem_flatMap.mp hq'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq''
      exact List.mem_flatMap.mpr ⟨oE, hE, List.mem_map.mpr ⟨r, gammaF_mono f oE.2 r hr, rfl⟩⟩
theorem mem_gamma_of_gammaF {D : List Bool} (hD : IsDyck D) {f : ℕ} {q : Gl}
    (hq : q ∈ gammaF f D) : q ∈ gamma D := by
  have h1 : ∀ k, q ∈ gammaF (f + k) D := fun k => by
    induction k with
    | zero => exact hq
    | succ k ih => exact gammaF_mono _ D q ih
  unfold gamma
  rw [← gammaF_fuel (f + (D.length + 1)) (D.length + 1) D hD (by omega) (by omega)]
  exact h1 _
theorem mem_gamma_hill {w : List Bool} (hw : IsDyck w ∧ w ≠ [])
    (hwpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t) {f : ℕ} {q' : Gl}
    (hq' : q' ∈ ⟨ups w, dns w⟩ :: (children w).flatMap fun oE => (gammaF f oE.2).map (Gl.shift oE.1)) :
    q' ∈ gamma w := by
  have : q'.shift 0 ∈ gammaF (f+1) w := by
    rw [gammaF_succ]
    exact List.mem_flatMap.mpr ⟨(0,w), hill_self hw.1 hw.2 hwpr, List.mem_map.mpr ⟨q', hq', rfl⟩⟩
  rw [shift_zero] at this
  exact mem_gamma_of_gammaF hw.1 this
theorem gammaF_hill_dec {D : List Bool} (hD : IsDyck D) :
    ∀ (f : ℕ) (q : Gl), q ∈ gammaF f D →
      ∃ o w, (o, w) ∈ hills D ∧ ∃ q3 ∈ gamma w, q = q3.shift o
  | 0, q, hq => by simp [gammaF] at hq
  | f+1, q, hq => by
    rw [gammaF_succ] at hq
    obtain ⟨⟨o,w⟩, ho, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact ⟨o, w, ho, q', mem_gamma_hill (hills_spec hD ho) (hills_primitive hD ho) hq', rfl⟩
def Mv (x y : Finset (Fin n)) (A : List (Fin n)) : Prop :=
  A ≠ [] ∧ A.getD 0 0 ∈ x ∧ hY y (A.getD (A.length - 1) 0 + 1) = 0
theorem getD_map_range {α : Type*} (f : ℕ → α) {N i : ℕ} (hi : i < N) (d : α) :
    ((List.range N).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]
theorem root_mv (x y : Finset (Fin n)) (p : Fin n) (o : ℕ) (h : List Bool) (hh : IsDyck h)
    (hne : h ≠ []) (hpr : ∀ t, 0 < t → t < h.length → 0 < hAt h t)
    (hx0 : p + (o : Fin n) ∈ x) (hmov : hY y (p + (o : Fin n) + (peak h : Fin n)) = 0) :
    Mv x y ((ups h).map (fun a : ℕ => p + ((o + a : ℕ) : Fin n))) := by
  have hH := maxH_pos hh hne
  have h1 := lastUp_one h hh hne hpr
  have htop := lastUp_top h hH
  refine ⟨by simp [ups]; omega, ?_, ?_⟩
  · simp only [ups, List.map_map, Function.comp_def]
    rw [getD_map_range _ (by omega), zero_add, h1, add_zero]; exact hx0
  · simp only [ups, List.map_map, Function.comp_def, List.length_map, List.length_range]
    rw [getD_map_range _ (by omega), show maxH h - 1 + 1 = maxH h by omega,
      show p + ((o + lastUp h (maxH h) : ℕ) : Fin n) + 1 = p + (o : Fin n) + (peak h : Fin n) by
        rw [← htop]; push_cast; ring]
    exact hmov
end MMN.N8Copy
