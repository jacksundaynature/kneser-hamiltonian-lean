import N8Height

/-! N8 step, part S2a (list level): a mountain `1^a 0^a` sitting at a hill boundary of a cut
word is the root of a hill, hence a glider of the cut word. -/

namespace MMN.N8Step

open KneserW KneserFactor MMN.Glider

def mountain (a : ℕ) : List Bool := List.replicate a true ++ List.replicate a false

@[simp] theorem mountain_length (a : ℕ) : (mountain a).length = 2*a := by
  simp [mountain]; omega

theorem ht_replicate_bool (a : ℕ) (b : Bool) :
    ht (List.replicate a b) = if b then (a : ℤ) else -(a : ℤ) := by
  induction a with
  | zero => simp
  | succ a ih => cases b <;> simp [List.replicate_succ, ih] <;> omega

theorem mountain_height (a t : ℕ) :
    hAt (mountain a) t = ((min t a : ℕ) : ℤ) - ((min (t-a) a : ℕ) : ℤ) := by
  simp [mountain, hAt, List.take_append, ht_append, ht_replicate_bool, sub_eq_add_neg]

theorem mountain_dyck (a : ℕ) : IsDyck (mountain a) := by
  constructor
  · have hh := mountain_height a (2*a)
    rw [← mountain_length a, hAt_length] at hh
    rw [mountain_length] at hh
    simpa [show 2*a-a=a by omega, Nat.min_eq_right (by omega : a ≤ 2*a)] using hh
  · intro t
    change 0 ≤ hAt (mountain a) t
    rw [mountain_height]
    omega

theorem mountain_primitive (a t : ℕ) (ht : 0 < t) (hlt : t < 2*a) :
    0 < hAt (mountain a) t := by
  rw [mountain_height]; omega

theorem mountain_maxH (a : ℕ) : maxH (mountain a) = a := by
  have hlo := hAt_le_maxH (mountain a) (t := a) (by simp; omega)
  rw [mountain_height] at hlo
  have hhi := (peak_spec (mountain a)).2
  rw [mountain_height] at hhi
  omega

theorem mountain_bit (a j : ℕ) (hj : j < 2*a) :
    (mountain a).getD j false = decide (j < a) := by
  by_cases h : j < a
  · rw [mountain, List.getD_append _ _ _ _ (by simpa using h)]
    simp [h]
  · rw [mountain, List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp [h]

theorem mountain_roots (a : ℕ) :
    ups (mountain a) = List.range a ∧
    dns (mountain a) = (List.range a).map (a+·) := by
  have hu : ∀ j < a, lastUp (mountain a) (j+1) = j := by
    intro j hj
    have hs := lastUp_spec (mountain a) (by omega : 1 ≤ j+1)
      (by rw [mountain_maxH]; omega)
    have hb : lastUp (mountain a) (j+1) < 2*a := by
      have := (peak_spec (mountain a)).1
      rw [mountain_length] at this
      omega
    rw [mountain_bit a _ hb] at hs
    have hh := hs.2.2.1
    rw [mountain_height] at hh
    have := of_decide_eq_true hs.2.1
    omega
  have hd : ∀ j < a, lastDown (mountain a) (j+1) = 2*a-(j+1) := by
    intro j hj
    have hs := lastDown_spec (mountain a) (mountain_dyck a).1
      (by omega : 1 ≤ j+1) (by rw [mountain_maxH]; omega)
    have hb : lastDown (mountain a) (j+1) < 2*a := by simpa using hs.2.1
    have hbit : (mountain a).getD (lastDown (mountain a) (j+1)) false = false := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2.1,
        Option.getD_some] using hs.2.2.1
    rw [mountain_bit a _ hb] at hbit
    have hh := hs.2.2.2.1
    rw [mountain_height] at hh
    have := of_decide_eq_false hbit
    omega
  constructor
  · simp only [ups, mountain_maxH]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simpa using hu i (by simpa using hj)
  · simp only [dns, mountain_maxH]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_map, List.length_reverse, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
      rw [hd _ (by omega)]
      omega

/-- Two entries with no entry strictly between them are adjacent in a sorted list. -/
theorem adjacent_of_no_between (xs : List ℕ) (hs : xs.Pairwise (· < ·))
    {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) (hab : a < b)
    (hgap : ∀ c ∈ xs, a < c → c < b → False) : (a,b) ∈ xs.zip xs.tail := by
  induction xs with
  | nil => simp at ha
  | cons c xs ih =>
    have hp := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha
    · cases xs with
      | nil => simp at hb; omega
      | cons d ds =>
        have hcd := hp.1 d (by simp)
        have hdb : d = b := by
          rcases List.mem_cons.mp hb with he | hb
          · omega
          rcases List.mem_cons.mp hb with he | hb
          · exact he.symm
          · have hlt := (List.pairwise_cons.mp hp.2).1 b hb
            exact (hgap d (by simp) hcd hlt).elim
        subst b
        simp
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (by
        intro he; have := hp.1 a ha; omega)
      have hh := ih hp.2 ha hb' (fun c hc => hgap c (by simp [hc]))
      cases xs with
      | nil => simp at ha
      | cons d ds => exact List.mem_cons_of_mem _ hh

/-- A primitive Dyck infix between Dyck words is one of the base hills. -/
theorem infix_hill (P H S : List Bool) (hP : IsDyck P) (hH : IsDyck H)
    (hne : H ≠ []) (hpr : ∀ t, 0 < t → t < H.length → 0 < hAt H t) :
    (P.length,H) ∈ hills (P++H++S) := by
  let zs := (List.range ((P++H++S).length+1)).filter fun t => decide (hAt (P++H++S) t = 0)
  have height : ∀ t, t ≤ H.length → hAt (P++H++S) (P.length+t) = hAt H t := by
    intro t ht
    simp only [hAt, List.append_assoc, List.take_append,
      List.take_of_length_le (by omega : P.length ≤ P.length+t),
      Nat.add_sub_cancel_left, ht_append, hP.1, zero_add,
      Nat.sub_eq_zero_of_le ht, List.take_zero, ht_nil, add_zero]
  have ha : P.length ∈ zs := by
    simp only [zs, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    simpa [hAt] using height 0 (Nat.zero_le _)
  have hb : P.length + H.length ∈ zs := by
    simp only [zs, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    rw [height _ le_rfl, hAt_length, hH.1]
  have hadj := adjacent_of_no_between zs (List.pairwise_lt_range.filter _) ha hb
    (by have := List.length_pos_iff.mpr hne; omega) ?_
  · apply List.mem_map.mpr
    refine ⟨(P.length,P.length + H.length),hadj,?_⟩
    simp [seg, List.drop_append, List.take_append]
  · intro c hc hca hcb
    have hz : hAt (P++H++S) c = 0 := by simpa [zs] using (List.mem_filter.mp hc).2
    have hc' : c = P.length + (c-P.length) := by omega
    rw [hc', height _ (by omega)] at hz
    have := hpr (c-P.length) (by omega) (by omega)
    omega

/-- A mountain at a hill boundary contributes its ordinary root glider. -/
theorem mountain_infix_root (P S : List Bool) (hP : IsDyck P) (a : ℕ) (ha : 0 < a) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length ∈
      gamma (P ++ mountain a ++ S) := by
  unfold gamma
  rw [gammaF_succ]
  apply List.mem_flatMap.mpr
  refine ⟨(P.length,mountain a),infix_hill P (mountain a) S hP (mountain_dyck a)
    (by intro he; have := congrArg List.length he; simp at this; omega)
    (by intro t ht hlt; exact mountain_primitive a t ht (by simpa using hlt)),?_⟩
  apply List.mem_map.mpr
  refine ⟨⟨ups (mountain a),dns (mountain a)⟩,List.mem_cons_self,?_⟩
  rw [(mountain_roots a).1,(mountain_roots a).2]

end MMN.N8Step

