import MMNGliderGapWords

namespace MMN.Glider
open KneserW

theorem ups_get (D : List Bool) (i : ℕ) (hi : i < (ups D).length) :
    (ups D)[i] = lastUp D (i+1) := by simp [ups]

theorem dns_get (D : List Bool) (i : ℕ) (hi : i < (dns D).length) :
    (dns D)[i] = lastDown D (maxH D-i) := by
  have hi' : i < maxH D := by simpa [dns] using hi
  simp only [dns,List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range]
  congr 1
  omega

theorem upWords_slope (D : List Bool) : Slope (upWords D) := by
  intro i hi
  have hiH : i < maxH D := by simpa only [upWords_length] using hi
  have hiA : i < (ups D).length := by simpa [ups] using hiH
  let bs := (ups D).tail ++ [peak D]
  have hiB : i < bs.length := by simp [bs,ups]; omega
  have he : (upWords D)[i] = seg D (lastUp D (i+1)+1) bs[i] := by
    simp [upWords,bs,ups]
  rw [upWords_length, he]
  have hu := lastUp_spec D (k := i+1) (by omega) (by omega)
  have hp := (peak_spec D).1
  have hb : bs[i] ≤ D.length := by
    have hm := List.getElem_mem hiB
    rcases List.mem_append.mp hm with hm | hm
    · have hm' := List.mem_of_mem_tail hm
      obtain ⟨j,hj,heq⟩ := List.mem_map.mp hm'
      have hjH := List.mem_range.mp hj
      rw [← heq]
      exact ((lastUp_spec D (by omega : 1 ≤ j+1) (by omega)).1.le.trans hp)
    · have hb : bs[i] = peak D := by simpa using hm
      rw [hb]; exact hp
  have hh : maxH (seg D (lastUp D (i+1)+1) bs[i]) ≤ maxH D-1-i := by
    apply maxH_le_of_bound
    intro t ht
    rw [hAt_seg,hu.2.2.1]
    have hz := hAt_le_maxH D (t := lastUp D (i+1)+1 + min t (bs[i]-(lastUp D (i+1)+1)))
      (by omega)
    omega
  omega

theorem peak_pos (D : List Bool) (hH : 0 < maxH D) : 0 < peak D := by
  have hh := (peak_spec D).2
  by_contra hn
  have hz : peak D=0 := by omega
  rw [hz,hAt_zero] at hh
  omega

theorem downWords_slope (D : List Bool) (hD : IsDyck D) (hne : D≠[])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) : Slope (downWords D) := by
  intro i hi
  have hiH : i < maxH D := by simpa only [downWords_length] using hi
  have hiB : i < (dns D).length := by simpa [dns] using hiH
  have hH := maxH_pos hD hne
  let a := (peak D :: (dns D).map (·+1))[i]'(by simp [dns]; omega)
  have he : (downWords D)[i] = (seg D a (lastDown D (maxH D-i))).map not := by
    simp only [downWords,List.getElem_map,List.getElem_zip]
    rw [dns_get]
  have hs := lastDown_spec D hD.1 (k := maxH D-i) (by omega) (by omega)
  have ha : 0 < a ∧ a ≤ lastDown D (maxH D-i) ∧ hAt D a = ((maxH D-i : ℕ) : ℤ) := by
    cases i with
    | zero =>
      simp only [a,List.getElem_cons_zero,Nat.sub_zero]
      exact ⟨peak_pos D hH,hs.1,(peak_spec D).2⟩
    | succ i =>
      have hi' : i < (dns D).length := by simp [dns]; omega
      have hae : a = lastDown D (maxH D-i)+1 := by
        simp only [a,List.getElem_cons_succ,List.getElem_map,dns_get]
      rw [hae]
      have hl : maxH D-i = (maxH D-(i+1))+1 := by omega
      have hp := lastDown_spec D hD.1 (k := maxH D-i) (by omega) (by omega)
      have ho := lastDown_order D hD.1 (k := maxH D-(i+1)) (by omega) (by omega)
      rw [← hl] at ho
      have hh := hAt_step D (lastDown D (maxH D-i)) hp.2.1 true
      rw [hp.2.2.1,hp.2.2.2.1] at hh
      simp only [Bool.false_eq_true,if_false] at hh
      exact ⟨by omega,by omega,by push_cast at hh ⊢; omega⟩
  rw [downWords_length, he]
  have hh : maxH ((seg D a (lastDown D (maxH D-i))).map not) ≤ maxH D-1-i := by
    apply maxH_le_of_bound
    intro t ht
    rw [hAt_not,hAt_seg,ha.2.2]
    have hp := hpr (a+min t (lastDown D (maxH D-i)-a)) (by omega) (by omega)
    omega
  omega

#print axioms upWords_slope
#print axioms downWords_slope
end MMN.Glider
