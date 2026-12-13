import MMNGliderDeletion
import MMNGliderVWReduction

namespace MMN.Glider
open KneserW

def rise (Us : List (List Bool)) : List Bool := (Us.map (true :: ·)).flatten
def fall (Vs : List (List Bool)) : List Bool :=
  (Vs.map fun V => V.map not ++ [false]).flatten

theorem rise_append (Us Us' : List (List Bool)) : rise (Us++Us') = rise Us ++ rise Us' := by
  simp [rise]
theorem fall_append (Vs Vs' : List (List Bool)) : fall (Vs++Vs') = fall Vs ++ fall Vs' := by
  simp [fall]

theorem rise_head (Us : List (List Bool)) (L : List Bool) :
    (rise Us ++ true::L).head? = some true := by
  cases Us <;> simp [rise]

theorem dyck_prefix_head (D L : List Bool) (hD : IsDyck D) (hL : L.head? = some true) :
    (D++L).head? = some true := by
  by_cases hd : D=[]
  · simp [hd,hL]
  · obtain ⟨m,rfl⟩ := hD.shape hd
    simp

theorem r10_true_of_head (L : List Bool) (hL : L.head? = some true) :
    r10 (true::L) = true::r10 L := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hL
  exact r10_tt t

theorem r10_rise_prefix (Us : List (List Bool)) (hU : ∀ U ∈ Us, IsDyck U) (L : List Bool) :
    r10 (rise Us ++ true::L) = rise (Us.map r10) ++ r10 (true::L) := by
  induction Us with
  | nil => simp [rise]
  | cons U Us ih =>
    have hu := hU U (by simp)
    have ht : ∀ V ∈ Us, IsDyck V := fun V hV => hU V (by simp [hV])
    change r10 (true :: (U ++ rise Us ++ true::L)) =
      true :: (r10 U ++ rise (Us.map r10) ++ r10 (true::L))
    rw [List.append_assoc, r10_true_of_head _ (dyck_prefix_head U _ hu (rise_head Us L)),
      r10_append U _ (dyck_sep hu _), ih ht, List.append_assoc]

theorem r10_fall (Vs : List (List Bool)) (hV : ∀ V ∈ Vs, IsDyck V) :
    r10 (fall Vs) = fU (Vs.map r10) := by
  unfold fall
  rw [r10_flatten _ (by
    intro U hU
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hU
    simp)]
  simp only [List.map_map, fU]
  congr 1
  apply List.map_congr_left
  intro V hv
  exact unit_r10 (hV V hv)

theorem fall_head (Vs : List (List Bool)) (hV : ∀ V ∈ Vs, IsDyck V) (hne : Vs ≠ []) :
    (fall Vs).head? = some false := by
  obtain ⟨V,Vs,rfl⟩ := List.exists_cons_of_ne_nil hne
  have hv := hV V (by simp)
  by_cases he : V=[]
  · simp [fall,he]
  · obtain ⟨m,rfl⟩ := hv.shape he
    simp [fall]

theorem r10_true_false_head (L : List Bool) (hL : L.head? = some false) :
    r10 (true::L) = (r10 L).tail := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hL
  simp

theorem fU_tail_end_empty (Vs : List (List Bool)) :
    (fU (Vs++[[]])).tail = fall Vs := by
  induction Vs with
  | nil => simp [fU,fall]
  | cons V Vs ih =>
    have he : fU (Vs++[[]]) = false :: fall Vs := by
      have hh : (fU (Vs++[[]])).head? = some false := by cases Vs <;> simp [fU]
      obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp hh
      rw [ht] at ih
      simpa using ht.trans (congrArg (false :: ·) ih)
    change (V.map not ++ fU (Vs++[[]])) = (V.map not ++ [false]) ++ fall Vs
    rw [he]
    simp

/-- One round deletes one root pair and acts independently on every subsidiary word. -/
theorem r10_frame (Us Vs : List (List Bool))
    (hU : ∀ U ∈ Us, IsDyck U) (hV : ∀ V ∈ Vs, IsDyck V) :
    r10 (rise (Us++[[]]) ++ fall (Vs++[[]])) =
      rise (Us.map r10) ++ fall (Vs.map r10) := by
  rw [rise_append]
  change r10 (rise Us ++ (true :: []) ++ fall (Vs++[[]])) = _
  rw [List.append_assoc]
  change r10 (rise Us ++ true :: fall (Vs++[[]])) = _
  rw [r10_rise_prefix Us hU, r10_true_false_head _ (fall_head _ (by
    intro V hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hV V hv
    · have he : V=[] := by simpa using hv
      simp [he,IsDyck]) (by simp)), r10_fall _ (by
    intro V hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hV V hv
    · have he : V=[] := by simpa using hv
      simp [he,IsDyck])]
  simp only [List.map_append, List.map_cons, List.map_nil, KneserW.r10_nil]
  rw [fU_tail_end_empty]

#print axioms r10_frame
end MMN.Glider
