import MMNGliderGapWords
namespace MMN.Glider
open KneserW
theorem dns_get (D : List Bool) (i : ℕ) (hi : i < (dns D).length) :
    (dns D)[i] = lastDown D (maxH D-i) := by
  have hi' : i < maxH D := by simpa [dns] using hi
  simp only [dns,List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range]
  congr 1
  omega
theorem upWords_slope (D : List Bool) : Slope (upWords D) := by
  intro i hi
  have hiH : i < maxH D := by simpa only [upWords_length] using hi
  let bs := (ups D).tail ++ [peak D]
  have hiB : i < bs.length := by simp [bs,ups]; omega
  have he : (upWords D)[i] = seg D (lastUp D (i+1)+1) bs[i] := by simp [upWords,bs,ups]
  rw [upWords_length, he]
  have hu := lastUp_spec D (k := i+1) (by omega) (by omega)
  have hp := (peak_spec D).1
  have := maxH_seg_le D (lastUp D (i+1)+1) bs[i] (maxH D-1-i) (by omega) (by omega)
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
  have := maxH_not_seg_le D a _ (maxH D-1-i) ha.2.1 fun t h1 h2 => by
    have := hpr t (by omega) (by omega); omega
  omega
end MMN.Glider
