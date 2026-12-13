import N8Copy10

/-! N8 step, S4b part 11: fuel monotonicity, decomposition of `gammaF` into hills, and the root
glider of a hill. -/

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

theorem gammaF_mono' (D : List Bool) (q : Gl) (f : ℕ) (hq : q ∈ gammaF f D) :
    ∀ k, q ∈ gammaF (f + k) D
  | 0 => hq
  | k+1 => gammaF_mono _ D q (gammaF_mono' D q f hq k)

theorem mem_gamma_of_gammaF {D : List Bool} (hD : IsDyck D) {f : ℕ} {q : Gl}
    (hq : q ∈ gammaF f D) : q ∈ gamma D := by
  have h1 := gammaF_mono' D q f hq (D.length + 1)
  unfold gamma
  rwa [gammaF_fuel (f + (D.length + 1)) (D.length + 1) D hD (by omega) (by omega)] at h1

/-- Every glider of a Dyck word is a shifted glider of one of its hills. -/
theorem gammaF_hill_dec {D : List Bool} (hD : IsDyck D) :
    ∀ (f : ℕ) (q : Gl), q ∈ gammaF f D →
      ∃ o w, (o, w) ∈ hills D ∧ ∃ q3 ∈ gamma w, q = q3.shift o
  | 0, q, hq => by simp [gammaF] at hq
  | f+1, q, hq => by
    rw [gammaF_succ] at hq
    obtain ⟨⟨o,w⟩, ho, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    refine ⟨o, w, ho, q', ?_, rfl⟩
    have hw := hills_spec hD ho
    have hwpr := hills_primitive hD ho
    have h0 : (0, w) ∈ hills w := by
      have := hill_of_zeros w (o := 0) (e := w.length) (List.length_pos_iff.mpr hw.2) le_rfl
        (by simp) (by rw [hAt_length]; exact hw.1.1)
        (fun t h1 h2 => by have := hwpr t h1 h2; omega)
      simpa [seg] using this
    have : q'.shift 0 ∈ gammaF (f+1) w := by
      rw [gammaF_succ]
      exact List.mem_flatMap.mpr ⟨(0,w), h0, List.mem_map.mpr ⟨q', hq', rfl⟩⟩
    rw [shift_zero] at this
    exact mem_gamma_of_gammaF hw.1 this

/-- The last up-step of a hill ends at its leftmost peak. -/
theorem lastUp_top (l : List Bool) (hH : 1 ≤ maxH l) : lastUp l (maxH l) + 1 = peak l := by
  have hs := lastUp_spec l hH le_rfl
  have hp := peak_spec l
  have hle : peak l ≤ lastUp l (maxH l) + 1 := by
    by_contra hc
    exact peak_first l (by omega : lastUp l (maxH l) + 1 < peak l) hs.2.2.1
  omega

/-- A glider list is moving: first position in `x`, carry zero after the last position. -/
def Mv (x y : Finset (Fin n)) (A : List (Fin n)) : Prop :=
  A ≠ [] ∧ A.getD 0 0 ∈ x ∧ hY y (A.getD (A.length - 1) 0 + 1) = 0

theorem getD_map_range {α : Type*} (f : ℕ → α) {N i : ℕ} (hi : i < N) (d : α) :
    ((List.range N).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The root glider of a moving hill is moving. -/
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
