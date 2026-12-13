import MMNGliderFrameMass
namespace MMN.Glider
open KneserW
def upWords (D : List Bool) : List (List Bool) :=
  ((ups D).zip ((ups D).tail ++ [peak D])).map fun ab => seg D (ab.1+1) ab.2
def downWords (D : List Bool) : List (List Bool) :=
  ((peak D :: (dns D).map (·+1)).zip (dns D)).map fun ab => (seg D ab.1 ab.2).map not
theorem zip_with_last (xs : List ℕ) (b a : ℕ) (ha : xs.getLast? = some a) :
    xs.zip (xs.tail++[b]) = xs.zip xs.tail ++ [(a,b)] := by
  induction xs with
  | nil => simp at ha
  | cons c xs ih =>
    cases xs with
    | nil => simp at ha; simp [ha]
    | cons d xs => simpa using congrArg ((c,d) :: ·) (ih (by simpa using ha))
theorem upWords_eq (D : List Bool) (hH : 0 < maxH D) :
    upWords D = (((ups D).zip (ups D).tail).map fun ab => seg D (ab.1+1) ab.2) ++ [[]] := by
  unfold upWords
  rw [zip_with_last _ _ _ (ups_last D hH), List.map_append, List.map_singleton,
    lastUp_top D hH]
  simp [seg]
theorem downWords_eq (D : List Bool) (hH : 0 < maxH D) :
    downWords D = ((seg D (peak D) ((dns D).headD 0)).map not) ::
      (((dns D).zip (dns D).tail).map fun ab => (seg D (ab.1+1) ab.2).map not) := by
  have hh : (dns D).head? = some ((dns D).headD 0) := by
    cases h : dns D with
    | nil => simp [dns] at h; omega
    | cons => rfl
  obtain ⟨bs,he⟩ := List.head?_eq_some_iff.mp hh
  unfold downWords
  rw [he]
  simp only [List.zip_cons_cons, List.map_cons, List.tail_cons]
  congr 1
  change (((((dns D).headD 0)::bs).map (fun x : ℕ => x+1)).zip bs).map _ = _
  rw [List.zip_map_left, List.map_map]
  rfl
theorem upWords_length (D : List Bool) : (upWords D).length = maxH D := by
  simp only [upWords, List.length_map, List.length_zip, List.length_append, List.length_tail,
    List.length_singleton, ups, List.length_map, List.length_range]
  omega
theorem downWords_length (D : List Bool) : (downWords D).length = maxH D := by
  simp [downWords,dns]
theorem gapWords_dyck (D : List Bool) (hD : IsDyck D) (hne : D≠[]) :
    (∀ U ∈ upWords D, IsDyck U) ∧ (∀ V ∈ downWords D, IsDyck V) := by
  have hH := maxH_pos hD hne
  have hc := children_dyck D hD hne
  refine ⟨fun U hU => ?_, fun V hV => ?_⟩
  · rw [upWords_eq D hH] at hU
    rcases List.mem_append.1 hU with hU | hU
    · obtain ⟨ab,hab,rfl⟩ := List.mem_map.1 hU
      exact hc (ab.1+1,seg D (ab.1+1) ab.2) <|
        by simp only [children, List.mem_append]; exact .inl (.inl (List.mem_map.2 ⟨ab,hab,rfl⟩))
    · simp at hU; simp [hU, IsDyck]
  · rw [downWords_eq D hH] at hV
    rcases List.mem_cons.1 hV with rfl | hV
    · exact hc (peak D,_) (by simp [children])
    · obtain ⟨ab,hab,rfl⟩ := List.mem_map.1 hV
      exact hc (ab.1+1,(seg D (ab.1+1) ab.2).map not) <|
        by simp only [children, List.mem_append]; exact .inl (.inr (List.mem_map.2 ⟨ab,hab,rfl⟩))
theorem gapWords_sum (D : List Bool) (hH : 0 < maxH D) (s : ℕ) :
    ((upWords D).map (bq s)).sum + ((downWords D).map (bq s)).sum =
      ((children D).map fun oE => bq s oE.2).sum := by
  rw [upWords_eq D hH, downWords_eq D hH]
  simp only [children, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, List.map_map, Function.comp_def, bq_nil, add_zero]
  omega
end MMN.Glider
