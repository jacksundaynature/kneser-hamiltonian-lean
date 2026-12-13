import MMNGliderGapSlope

namespace MMN.Glider
open KneserW

theorem zip_endpoints (xs : List ℕ) (b : ℕ) :
    (xs++[b]).zip (xs++[b]).tail = xs.zip (xs.tail++[b]) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons c xs => simpa using congrArg ((a,c) :: ·) ih

theorem seg_front (D : List Bool) {a b : ℕ} (hab : a < b) (ha : a < D.length)
    (v : Bool) (hv : D.getD a false = v) :
    seg D a b = v :: seg D (a+1) b := by
  have he : D[a] = v := by simpa [List.getD_eq_getElem?_getD,ha] using hv
  unfold seg
  rw [List.drop_eq_getElem_cons ha, show b-a = (b-(a+1))+1 by omega,
    List.take_succ_cons, he]

theorem seg_back (D : List Bool) {a b : ℕ} (hab : a ≤ b) (hb : b < D.length)
    (hv : D.getD b true = false) :
    seg D a (b+1) = seg D a b ++ [false] := by
  rw [← seg_append D hab (by omega)]
  have he : D[b] = false := by simpa [List.getD_eq_getElem?_getD,hb] using hv
  congr 1
  simp [seg,List.drop_eq_getElem_cons hb,he]

theorem rise_upWords (D : List Bool) (hD : IsDyck D) (hne : D≠[])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) :
    rise (upWords D) = seg D 0 (peak D) := by
  have hH := maxH_pos hD hne
  let zs := ups D ++ [peak D]
  have hs : zs.Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨ups_pairwise D,by simp,?_⟩
    intro a ha b hb
    have hb' : b=peak D := by simpa using hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have hi' := List.mem_range.mp hi
    rw [hb']
    exact (lastUp_spec D (by omega : 1 ≤ i+1) (by omega)).1
  have hh : zs.head? = some 0 := by
    have hu := ups_head D hH
    rw [lastUp_one D hD hne hpr] at hu
    simp [zs,List.head?_append,hu]
  have hl : zs.getLast? = some (peak D) := by simp [zs]
  obtain ⟨ts,hts⟩ := List.head?_eq_some_iff.mp hh
  have hi := adjacent_segs D ts 0 (peak D) (by rw [← hts]; exact hs.imp Nat.le_of_lt)
    (by rw [← hts]; exact hl)
  have hz : zs.zip zs.tail = (ups D).zip ((ups D).tail++[peak D]) := zip_endpoints _ _
  have he : rise (upWords D) = ((zs.zip zs.tail).map fun ab => seg D ab.1 ab.2).flatten := by
    unfold rise upWords
    rw [List.map_map,hz]
    congr 1
    apply List.map_congr_left
    intro ab hab
    have hab' : ab.1 < ab.2 := zip_tail_lt hs (by rw [hz]; exact hab)
    have hm := (List.of_mem_zip hab).1
    obtain ⟨i,hi,ha⟩ := List.mem_map.mp hm
    have hi' := List.mem_range.mp hi
    have hu := lastUp_spec D (k := i+1) (by omega) (by omega)
    have hp := (peak_spec D).1
    simp only [Function.comp_apply]
    apply Eq.symm (seg_front D hab' (by rw [← ha]; omega) true _)
    rw [← ha]
    exact hu.2.1
  rw [he,hts]
  exact hi

theorem fall_downWords (D : List Bool) (hD : IsDyck D) (hne : D≠[]) :
    fall (downWords D) = seg D (peak D) D.length := by
  have hH := maxH_pos hD hne
  let zs := peak D :: (dns D).map (·+1)
  have hs : zs.Pairwise (· < ·) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
      have hh := lastDown_spec D hD.1 (k := i+1) (by omega) (by omega)
      omega
    · apply List.pairwise_map.mpr
      exact (dns_pairwise D hD.1).imp (fun hab => by omega)
  have hl : zs.getLast? = some D.length := by
    have hb := dns_last D hH
    have he := lastDown_one D hD hne
    have hn : dns D ≠ [] := by simp [dns]; omega
    simp only [zs,List.getLast?_cons,List.getLast?_map]
    rw [hb]
    simp only [Option.map_some]
    simpa only [Option.getD_some] using congrArg some he
  have hz : zs.zip zs.tail = ((zs.zip (dns D)).map fun ab => (ab.1,ab.2+1)) := by
    change zs.zip ((dns D).map (·+1)) = _
    rw [List.zip_map_right]
    rfl
  have hi := adjacent_segs D ((dns D).map (·+1)) (peak D) D.length
    (hs.imp Nat.le_of_lt) hl
  have he : fall (downWords D) = ((zs.zip zs.tail).map fun ab => seg D ab.1 ab.2).flatten := by
    unfold fall downWords
    rw [List.map_map,hz,List.map_map]
    congr 1
    apply List.map_congr_left
    intro ab hab
    have hm := (List.of_mem_zip hab).2
    obtain ⟨i,hi,hb⟩ := List.mem_map.mp hm
    have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
    have hb' := lastDown_spec D hD.1 (k := i+1) (by omega) (by omega)
    have hab' : ab.1 < ab.2+1 := zip_tail_lt hs (by rw [hz]; exact List.mem_map.mpr ⟨ab,hab,rfl⟩)
    simp only [Function.comp_apply]
    have hn : ∀ L : List Bool, (L.map not).map not = L := by
      intro L
      induction L with
      | nil => rfl
      | cons b L ih => cases b <;> simp [ih]
    rw [hn]
    exact (seg_back D (a := ab.1) (b := ab.2) (by omega) (by rw [← hb]; exact hb'.2.1)
      (by rw [← hb]; exact hb'.2.2.1)).symm
  rw [he]
  exact hi

theorem gapWords_reassemble (D : List Bool) (hD : IsDyck D) (hne : D≠[])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) :
    rise (upWords D) ++ fall (downWords D) = D := by
  rw [rise_upWords D hD hne hpr,fall_downWords D hD hne,
    seg_append D (Nat.zero_le _) (peak_spec D).1]
  simp [seg]

#print axioms gapWords_reassemble
end MMN.Glider
