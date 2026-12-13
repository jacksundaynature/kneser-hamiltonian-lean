import MMNGliderParts

namespace MMN.Glider
open KneserW

private theorem fold_max_le (xs : List ℕ) (N : ℕ) (h : ∀ a ∈ xs, a ≤ N) :
    xs.foldr max 0 ≤ N := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨h a (by simp), ih (fun b hb => h b (by simp [hb]))⟩

theorem maxH_le_of_bound (D : List Bool) (N : ℕ)
    (h : ∀ t, t ≤ D.length → hAt D t ≤ (N : ℤ)) : maxH D ≤ N := by
  apply fold_max_le
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  have hh := h t (by have := List.mem_range.mp ht; omega)
  omega

theorem hills_maxH_le (D : List Bool) {o : ℕ} {h : List Bool} (hh : (o,h) ∈ hills D) :
    maxH h ≤ maxH D := by
  obtain ⟨⟨a,b⟩,hab,he⟩ := List.mem_map.mp hh
  have hm := List.of_mem_zip hab
  have ha := List.mem_filter.mp hm.1
  have hb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hza : hAt D a = 0 := by simpa using ha.2
  have hbl : b ≤ D.length := by have := List.mem_range.mp hb.1; omega
  have halt : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have he' := (Prod.mk.inj he).2
  rw [← he']
  apply maxH_le_of_bound
  intro t _
  rw [hAt_seg, hza, sub_zero]
  exact hAt_le_maxH D (by omega)

theorem children_maxH_lt (D : List Bool) (hD : IsDyck D) (hne : D ≠ [])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) :
    ∀ oE ∈ children D, maxH oE.2 < maxH D := by
  intro oE ho
  have hH := maxH_pos hD hne
  suffices maxH oE.2 ≤ maxH D - 1 by omega
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at ho
  rcases ho with (ho | ho) | rfl
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := ho
    obtain ⟨k,hk,hkH,rfl,rfl⟩ := up_pair hab
    dsimp only
    apply maxH_le_of_bound
    intro t _
    rw [hAt_seg, (lastUp_spec D hk (by omega)).2.2.1]
    have ho := lastUp_order D hk hkH
    have hb := (lastUp_spec D (by omega : 1 ≤ k+1) hkH).1
    have hp := (peak_spec D).1
    have hh := hAt_le_maxH D (t := lastUp D k+1 + min t (lastUp D (k+1) - (lastUp D k+1)))
      (by omega)
    omega
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := ho
    obtain ⟨k,hk,hkH,rfl,rfl⟩ := down_pair hab
    dsimp only
    apply maxH_le_of_bound
    intro t _
    rw [hAt_not, hAt_seg]
    have hs := lastDown_spec D hD.1 (by omega : 1 ≤ k+1) hkH
    have he := hAt_step D (lastDown D (k+1)) hs.2.1 true
    rw [hs.2.2.1] at he
    simp only [Bool.false_eq_true, ite_false] at he
    have hstart := hs.2.2.2.1
    have hh := hD.2 (lastDown D (k+1)+1 + min t (lastDown D k - (lastDown D (k+1)+1)))
    change 0 ≤ hAt D _ at hh
    push_cast at hstart
    omega
  · dsimp
    rw [show (dns D).headD 0 = lastDown D (maxH D) from down_head D hH]
    apply maxH_le_of_bound
    intro t _
    rw [hAt_not, hAt_seg, (peak_spec D).2]
    have hs := lastDown_spec D hD.1 hH le_rfl
    have hp : 0 < peak D := by
      by_contra hn
      have hz : peak D = 0 := by omega
      have hh := (peak_spec D).2
      rw [hz,hAt_zero] at hh
      omega
    have hh := hpr (peak D + min t (lastDown D (maxH D) - peak D)) (by omega) (by omega)
    omega

/-- Every recursive glider is no faster than its input word's height. -/
theorem gammaF_speed_le (fuel : ℕ) (D : List Bool) (hD : IsDyck D) :
    ∀ g ∈ gammaF fuel D, g.speed ≤ maxH D := by
  induction fuel generalizing D with
  | zero => simp [gammaF]
  | succ fuel ih =>
    intro g hg
    rw [gammaF_succ] at hg
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons] at hg
    obtain ⟨⟨o,h⟩,ho,q,hq,rfl⟩ := hg
    rw [shift_speed]
    have hh := hills_spec hD ho
    have hm := hills_maxH_le D ho
    rcases hq with rfl | hq
    · simpa [Gl.speed, ups] using hm
    · obtain ⟨oE,hE,r,hr,rfl⟩ := hq
      rw [shift_speed]
      have hi := ih _ (children_dyck h hh.1 hh.2 oE hE) r hr
      have hc := children_maxH_lt h hh.1 hh.2 (hills_primitive hD ho) oE hE
      omega

#print axioms children_maxH_lt
#print axioms gammaF_speed_le

end MMN.Glider
