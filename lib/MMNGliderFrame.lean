import MMNGliderParts
import MMNGliderIntervals

namespace MMN.Glider
open KneserW

/-- Adjacent pairs of a concatenation, including the boundary pair. -/
theorem zip_tail_append (xs ys : List ℕ) (a b : ℕ)
    (ha : xs.getLast? = some a) (hb : ys.head? = some b) :
    (xs++ys).zip (xs++ys).tail = xs.zip xs.tail ++ [(a,b)] ++ ys.zip ys.tail := by
  obtain ⟨zs,rfl⟩ := List.head?_eq_some_iff.mp hb
  induction xs with
  | nil => simp at ha
  | cons c xs ih =>
    cases xs with
    | nil => simp at ha; subst a; simp
    | cons d xs =>
      have he : (d::xs).getLast? = some a := by simpa using ha
      simpa using congrArg ((c,d) :: ·) (ih he)

theorem children_ranges (D : List Bool) (hD : IsDyck D) (hne : D ≠ []) :
    (children D).flatMap (fun oE => List.range' oE.1 oE.2.length) =
      (((ups D).zip (ups D).tail).flatMap fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1))) ++
      (((dns D).zip (dns D).tail).flatMap fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1))) ++
      List.range' (peak D) ((dns D).headD 0 - peak D) := by
  simp only [children, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Function.comp_apply, List.length_map]
  congr 2
  · apply List.flatMap_congr
    intro ab hab
    obtain ⟨k,hk,hH,ha,hb⟩ := up_pair hab
    have hbl : ab.2 ≤ D.length := by
      rw [hb]
      exact (lastUp_spec D (by omega) hH).1.le.trans (peak_spec D).1
    rw [length_seg D _ hbl]
  · apply List.flatMap_congr
    intro ab hab
    obtain ⟨k,hk,hH,ha,hb⟩ := down_pair hab
    have hbl : ab.2 ≤ D.length := by
      rw [hb]
      exact (lastDown_spec D hD.1 hk (by omega)).2.1.le
    rw [length_seg D _ hbl]
  · have hbl : (dns D).headD 0 ≤ D.length := by
      rw [show (dns D).headD 0 = lastDown D (maxH D) from down_head D (maxH_pos hD hne)]
      exact (lastDown_spec D hD.1 (maxH_pos hD hne) le_rfl).2.1.le
    rw [length_seg D _ hbl]

/-- The root positions and child intervals partition one primitive hill. -/
theorem hill_frame_partition (D : List Bool) (hD : IsDyck D) (hne : D ≠ [])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) :
    ((ups D ++ dns D) ++
      ((children D).flatMap fun oE => List.range' oE.1 oE.2.length)).Perm (List.range D.length) := by
  have hH := maxH_pos hD hne
  have hA := ups_head D hH
  rw [lastUp_one D hD hne hpr] at hA
  have hB := dns_last D hH
  have hn : (dns D) ≠ [] := by
    intro he
    rw [he] at hB
    contradiction
  have hroothead : (ups D ++ dns D).head? = some 0 := by simp [List.head?_append, hA]
  have hrootlast : (ups D ++ dns D).getLast? = some (D.length-1) := by
    have hl : lastDown D 1 = D.length-1 := by have := lastDown_one D hD hne; omega
    simp [List.getLast?_append, hB, hl]
  obtain ⟨xs,hxs⟩ := List.head?_eq_some_iff.mp hroothead
  have hpart := markers_and_gaps xs 0 (D.length-1) (by rw [← hxs]; exact roots_pairwise D hD.1)
    (by rw [← hxs]; exact hrootlast)
  have hlen : D.length-1+1 = D.length := by have := List.length_pos_iff.mpr hne; omega
  rw [hlen, Nat.sub_zero, ← List.range_eq_range'] at hpart
  rw [← hxs] at hpart
  have hdb : (dns D).head? = some ((dns D).headD 0) := by
    rw [List.headD_eq_head?_getD]
    cases h : (dns D).head? with
    | none => have := List.head?_eq_none_iff.mp h; exact (hn this).elim
    | some v => rfl
  have hz := zip_tail_append (ups D) (dns D) (lastUp D (maxH D)) ((dns D).headD 0)
    (ups_last D hH) hdb
  rw [show xs = (ups D ++ dns D).tail by rw [hxs]; rfl] at hpart
  rw [hz, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, lastUp_top D hH] at hpart
  rw [children_ranges D hD hne]
  apply List.Perm.trans ?_ hpart
  apply List.Perm.append_left
  simpa only [List.append_assoc] using
    (List.perm_append_comm (l₁ := ((dns D).zip (dns D).tail).flatMap
      (fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1))))
      (l₂ := List.range' (peak D) ((dns D).headD 0 - peak D))).append_left
      (((ups D).zip (ups D).tail).flatMap fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1)))

/-- All base-hill intervals, with their offsets, exactly fill a Dyck word. -/
theorem hills_ranges (D : List Bool) (hD : IsDyck D) :
    ((hills D).flatMap fun oh => List.range' oh.1 oh.2.length) = List.range D.length := by
  let zs := (List.range (D.length+1)).filter fun t => decide (hAt D t = 0)
  have hzhead : zs.head? = some 0 := by
    dsimp [zs]
    rw [List.range_eq_range', List.range'_succ]
    simp
  have hzlast : zs.getLast? = some D.length := by
    dsimp [zs]
    rw [List.range_succ, List.filter_append]
    simp [hAt_length, hD.1]
  obtain ⟨xs,hxs⟩ := List.head?_eq_some_iff.mp hzhead
  have hr := adjacent_ranges xs 0 D.length (by rw [← hxs]; exact List.pairwise_le_range.filter _)
    (by rw [← hxs]; exact hzlast)
  rw [Nat.sub_zero, ← List.range_eq_range'] at hr
  rw [← hxs] at hr
  change ((zs.zip zs.tail).map (fun ab => (ab.1, seg D ab.1 ab.2))).flatMap _ = _
  rw [List.flatMap_map]
  trans (zs.zip zs.tail).flatMap fun ab => List.range' ab.1 (ab.2-ab.1)
  · apply List.flatMap_congr
    intro ab hab
    have hb := (List.of_mem_zip hab).2
    have hb' := List.mem_filter.mp (List.mem_of_mem_tail hb)
    have hbl : ab.2 ≤ D.length := by have := List.mem_range.mp hb'.1; omega
    simp only [Function.comp_apply]
    rw [length_seg D _ hbl]
  · simpa only [show zs.tail = xs by rw [hxs]; rfl] using hr

end MMN.Glider
