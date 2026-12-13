import MMNGliderParts
import MMNGliderIntervals
namespace MMN.Glider
open KneserW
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
  have hH := maxH_pos hD hne
  congr 2
  · refine List.flatMap_congr fun ab hab => ?_
    obtain ⟨k,hk,hH,-,hb⟩ := up_pair hab
    rw [length_seg D _ (by rw [hb]; exact (lastUp_spec D (by omega) hH).1.le.trans (peak_spec D).1)]
  · refine List.flatMap_congr fun ab hab => ?_
    obtain ⟨k,hk,hH,-,hb⟩ := down_pair hab
    rw [length_seg D _ (by rw [hb]; exact (lastDown_spec D hD.1 hk (by omega)).2.1.le)]
  · rw [show (dns D).headD 0 = _ from down_head D hH, length_seg D _ (lastDown_spec D hD.1 hH le_rfl).2.1.le]
theorem hill_frame_partition (D : List Bool) (hD : IsDyck D) (hne : D ≠ [])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) :
    ((ups D ++ dns D) ++
      ((children D).flatMap fun oE => List.range' oE.1 oE.2.length)).Perm (List.range D.length) := by
  have hH := maxH_pos hD hne
  have hA := ups_head D hH
  rw [lastUp_one D hD hne hpr] at hA
  have hB := dns_last D hH
  have hl : lastDown D 1 = D.length-1 := by have := lastDown_one D hD hne; omega
  obtain ⟨xs,hxs⟩ := List.head?_eq_some_iff.1 (by simp [List.head?_append, hA] :
    (ups D ++ dns D).head? = some 0)
  have hpart := markers_and_gaps xs 0 (D.length-1) (by rw [← hxs]; exact roots_pairwise D hD.1)
    (by rw [← hxs]; simp [List.getLast?_append, hB, hl])
  rw [show D.length-1+1-0 = D.length by have := List.length_pos_iff.2 hne; omega,
    ← List.range_eq_range', ← hxs, show xs = (ups D ++ dns D).tail by rw [hxs]; rfl,
    zip_tail_append (ups D) (dns D) _ ((dns D).headD 0) (ups_last D hH)
      (by cases h : dns D with | nil => simp [h] at hB | cons => rfl),
    List.flatMap_append, List.flatMap_append, List.flatMap_singleton, lastUp_top D hH] at hpart
  rw [children_ranges D hD hne]
  refine List.Perm.trans ?_ hpart
  simp only [List.append_assoc]
  exact .append_left _ (.append_left _ (.append_left _ List.perm_append_comm))
theorem hills_ranges (D : List Bool) (hD : IsDyck D) :
    ((hills D).flatMap fun oh => List.range' oh.1 oh.2.length) = List.range D.length := by
  simpa [List.range_eq_range'] using hills_telescope D hD.1 (fun a b => List.range' a (b-a))
    (fun a c b h1 h2 => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h2
      simp [Nat.add_assoc] <;> omega) (by simp) _ fun a b h => by simp [length_seg D a h]
end MMN.Glider
