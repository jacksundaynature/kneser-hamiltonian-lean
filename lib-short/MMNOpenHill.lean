import MMNUniformGliderWords
namespace MMN.Glider
open KneserW
def mountain (a : ℕ) : List Bool := List.replicate a true ++ List.replicate a false
@[simp] theorem mountain_length (a : ℕ) : (mountain a).length = 2*a := by grind [mountain]
theorem ht_replicate_bool (a : ℕ) (b : Bool) :
    ht (List.replicate a b) = if b then (a : ℤ) else -(a : ℤ) := by
  induction a with
  | zero => simp
  | succ a ih => cases b <;> simp [List.replicate_succ, ih] <;> omega
theorem mountain_height (a t : ℕ) :
    hAt (mountain a) t = ((min t a : ℕ) : ℤ) - ((min (t-a) a : ℕ) : ℤ) := by
  simp [mountain, hAt, List.take_append, ht_append, ht_replicate_bool, sub_eq_add_neg]
theorem mountain_dyck (a : ℕ) : IsDyck (mountain a) :=
  ⟨by simp [mountain, ht_append, ht_replicate_bool], fun t => by have := mountain_height a t; unfold hAt at this; omega⟩
theorem mountain_primitive (a t : ℕ) (ht : 0 < t) (hlt : t < 2*a) :
    0 < hAt (mountain a) t := by grind [mountain_height]
theorem mountain_maxH (a : ℕ) : maxH (mountain a) = a := by
  have := hAt_le_maxH (mountain a) (t := a) (by simp; omega)
  have := (peak_spec (mountain a)).2
  grind [mountain_height]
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
    have hs := lastUp_spec (mountain a) (by omega : 1 ≤ j+1) (by rw [mountain_maxH]; omega)
    have := (peak_spec (mountain a)).1
    rw [mountain_bit a _ (by simp at this; omega), mountain_height] at hs
    have := of_decide_eq_true hs.2.1
    omega
  have hd : ∀ j < a, lastDown (mountain a) (j+1) = 2*a-(j+1) := by
    intro j hj
    have hs := lastDown_spec (mountain a) (mountain_dyck a).1 (by omega : 1 ≤ j+1) (by rw [mountain_maxH]; omega)
    have hbit : (mountain a).getD (lastDown (mountain a) (j+1)) false = false := by grind
    rw [mountain_bit a _ (by simpa using hs.2.1), mountain_height] at *
    have := of_decide_eq_false hbit
    omega
  simp only [ups, dns, mountain_maxH]
  constructor <;> refine List.ext_getElem (by simp) fun i hi hj => ?_
  · simpa using hu i (by simpa using hj)
  · simp at hi hj ⊢
    rw [hd _ (by omega)]
    omega
theorem adjacent_of_no_between (xs : List ℕ) (hs : xs.Pairwise (· < ·))
    {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) (hab : a < b)
    (hgap : ∀ c ∈ xs, a < c → c < b → False) : (a,b) ∈ xs.zip xs.tail := by
  induction xs with
  | nil => simp at ha
  | cons c xs ih =>
    simp at hs ha hb
    rcases ha with rfl | ha
    · rcases xs with _ | ⟨d, ds⟩
      · simp at hb; omega
      grind [List.pairwise_cons, List.mem_cons]
    · have := ih hs.2 ha (hb.resolve_left fun he => by have := hs.1 a ha; omega) fun c hc => hgap c (by simp [hc])
      rcases xs with _ | ⟨d, ds⟩
      · simp at ha
      grind
theorem suffix_hill (P H : List Bool) (hP : IsDyck P) (hH : IsDyck H)
    (hne : H ≠ []) (hpr : ∀ t, 0 < t → t < H.length → 0 < hAt H t) :
    (P.length,H) ∈ hills (P++H) := by
  let zs := (List.range ((P++H).length+1)).filter fun t => decide (hAt (P++H) t = 0)
  have height : ∀ t, hAt (P++H) (P.length+t) = hAt H t := fun t => by
    simp [hAt, List.take_append, ht_append, List.take_of_length_le (by omega : P.length ≤ P.length+t), hP.1]
  refine List.mem_map.2 ⟨(P.length,(P++H).length), adjacent_of_no_between zs (List.pairwise_lt_range.filter _)
    (by simp [zs, hAt, List.take_append, hP.1]) (by simp [zs, height, hAt_length, hH.1])
    (by simpa using List.length_pos_iff.mpr hne) fun c hc hca hcb => ?_, by simp [seg]⟩
  have hz : hAt (P++H) c = 0 := by simpa [zs] using (List.mem_filter.mp hc).2
  rw [show c = P.length + (c-P.length) by omega, height] at hz
  grind
theorem mountain_suffix_root (P : List Bool) (hP : IsDyck P) (a : ℕ) (ha : 0 < a) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length ∈
      gamma (P ++ mountain a) := by
  unfold gamma
  rw [gammaF_succ]
  exact List.mem_flatMap.2 ⟨_, suffix_hill P _ hP (mountain_dyck a) (List.ne_nil_of_length_pos (by simp; omega))
    (fun t ht hlt => mountain_primitive a t ht (by simpa using hlt)),
    List.mem_map.2 ⟨⟨_, _⟩, List.mem_cons_self, by rw [(mountain_roots a).1, (mountain_roots a).2]⟩⟩
end MMN.Glider
