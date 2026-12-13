import N8Height
import MMNOpenHill
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider
theorem hill_of_zeros (E : List Bool) {o e : ℕ} (hoe : o < e) (he : e ≤ E.length)
    (h0 : hAt E o = 0) (h1 : hAt E e = 0) (hpos : ∀ t, o < t → t < e → hAt E t ≠ 0) :
    (o, seg E o e) ∈ hills E :=
  List.mem_map.mpr ⟨(o,e), adjacent_of_no_between _ (List.pairwise_lt_range.filter _)
    (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simpa⟩)
    (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simpa⟩) hoe
    fun c hc hca hcb => hpos c hca hcb (by simpa using (List.mem_filter.mp hc).2), rfl⟩
theorem hill_self {w : List Bool} (hw : IsDyck w) (hne : w ≠ [])
    (hpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t) : (0, w) ∈ hills w := by
  simpa [seg] using hill_of_zeros w (o := 0) (e := w.length) (List.length_pos_iff.mpr hne) le_rfl
    (by simp) (by rw [hAt_length]; exact hw.1) fun t h1 h2 => by have := hpr t h1 h2; omega
theorem infix_hill (P H S : List Bool) (hP : IsDyck P) (hH : IsDyck H)
    (hne : H ≠ []) (hpr : ∀ t, 0 < t → t < H.length → 0 < hAt H t) :
    (P.length,H) ∈ hills (P++H++S) := by
  have height : ∀ t, t ≤ H.length → hAt (P++H++S) (P.length+t) = hAt H t := by
    intro t ht
    simp only [hAt, List.append_assoc, List.take_append,
      List.take_of_length_le (by omega : P.length ≤ P.length+t),
      Nat.add_sub_cancel_left, ht_append, hP.1, zero_add,
      Nat.sub_eq_zero_of_le ht, List.take_zero, ht_nil, add_zero]
  have := List.length_pos_iff.mpr hne
  have := hill_of_zeros (P++H++S) (o := P.length) (e := P.length + H.length) (by omega)
    (by simp) (by simpa [hAt] using height 0 (by omega))
    (by rw [height _ le_rfl, hAt_length, hH.1]) fun c hca hcb hz => by
      rw [show c = P.length + (c-P.length) by omega, height _ (by omega)] at hz
      have := hpr (c-P.length) (by omega) (by omega)
      omega
  simpa [seg, List.drop_append, List.take_append] using this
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
