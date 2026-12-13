import MMNGliderParts
namespace MMN.Glider
open KneserW
private theorem fold_max_le (xs : List ℕ) (N : ℕ) (h : ∀ a ∈ xs, a ≤ N) :
    xs.foldr max 0 ≤ N := by
  induction xs <;> simp_all
theorem maxH_le_of_bound (D : List Bool) (N : ℕ)
    (h : ∀ t, t ≤ D.length → hAt D t ≤ (N : ℤ)) : maxH D ≤ N := by
  refine fold_max_le _ _ fun a ha => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  have := h t (by simp at ht; omega); omega
theorem maxH_seg_le (D : List Bool) (a b N : ℕ) (ha : a ≤ D.length)
    (h : (maxH D : ℤ) ≤ hAt D a + N) : maxH (seg D a b) ≤ N :=
  maxH_le_of_bound _ _ fun t ht => by
    simp [seg] at ht
    rw [hAt_seg]
    have := hAt_le_maxH D (t := a + min t (b-a)) (by omega)
    omega
theorem maxH_not_seg_le (D : List Bool) (a b N : ℕ) (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t ≤ b → hAt D a ≤ hAt D t + N) : maxH ((seg D a b).map not) ≤ N :=
  maxH_le_of_bound _ _ fun t ht => by
    rw [hAt_not, hAt_seg]
    have := h (a + min t (b-a)) (by omega) (by omega)
    omega
theorem hills_maxH_le (D : List Bool) {o : ℕ} {h : List Bool} (hh : (o,h) ∈ hills D) :
    maxH h ≤ maxH D := by
  obtain ⟨b, rfl, h1, h2, h3, -⟩ := mem_hills hh
  exact maxH_seg_le D o b _ (by omega) (by rw [h3]; omega)
theorem children_maxH_lt (D : List Bool) (hD : IsDyck D) (hne : D ≠ [])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) :
    ∀ oE ∈ children D, maxH oE.2 < maxH D := by
  intro oE ho
  have hH := maxH_pos hD hne
  have hp := peak_spec D
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at ho
  rcases ho with (⟨⟨a,b⟩,hab,rfl⟩ | ⟨⟨a,b⟩,hab,rfl⟩) | rfl <;> dsimp only
  · obtain ⟨k,hk,hkH,rfl,rfl⟩ := up_pair hab
    have := lastUp_spec D hk (by omega)
    have := maxH_seg_le D (lastUp D k + 1) (lastUp D (k+1)) (maxH D - 1) (by omega) (by omega)
    omega
  · obtain ⟨k,hk,hkH,rfl,rfl⟩ := down_pair hab
    have hs := lastDown_spec D hD.1 (by omega : 1 ≤ k+1) hkH
    have he := hAt_step D _ hs.2.1 true
    rw [hs.2.2.1] at he; simp at he
    have := maxH_not_seg_le D (lastDown D (k+1) + 1) (lastDown D k) (maxH D - 1)
      (lastDown_order D hD.1 hk hkH) fun t _ _ => by have : 0 ≤ hAt D t := hD.2 t; omega
    omega
  · have := lastDown_spec D hD.1 hH le_rfl
    have := peak_pos D hH
    have := maxH_not_seg_le D (peak D) (lastDown D (maxH D)) (maxH D - 1) (by omega)
      fun t _ _ => by have := hpr t (by omega) (by omega); omega
    rw [show (dns D).headD 0 = _ from down_head D hH]
    omega
theorem gammaF_speed_le (fuel : ℕ) (D : List Bool) (hD : IsDyck D) :
    ∀ g ∈ gammaF fuel D, g.speed ≤ maxH D := by
  induction fuel generalizing D with
  | zero => simp [gammaF]
  | succ fuel ih =>
    intro g hg
    rw [gammaF_succ] at hg
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons] at hg
    obtain ⟨⟨o,h⟩,ho,q,hq,rfl⟩ := hg
    have hh := hills_spec hD ho
    have hm := hills_maxH_le D ho
    rcases hq with rfl | ⟨oE,hE,r,hr,rfl⟩
    · simpa [Gl.speed, ups] using hm
    · have := ih _ (children_dyck h hh.1 hh.2 oE hE) r hr
      have := children_maxH_lt h hh.1 hh.2 (hills_primitive hD ho) oE hE
      simp; omega
end MMN.Glider
