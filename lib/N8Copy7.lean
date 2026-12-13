import N8Copy6

/-! N8 step, S4b part 7: transfer of a child hill of an excursion to `gliders y`, and the first
copy lemma: a mountain window with positive carry at its peak and a walk that does not rise above
its base before the carry returns to zero is copied verbatim into a dent of `y`. -/

namespace MMN.N8Copy

open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem seg_bitsAt (y : Finset (Fin n)) (t : Fin n) (m d k : ℕ) (hk : d + k ≤ m) :
    seg (bitsAt y t m) d (d + k) = bitsAt y (t + (d : Fin n)) k := by
  apply List.ext_getElem
  · rw [length_seg' (bitsAt y t m) (by rw [bitsAt_length]; exact hk), bitsAt_length]; omega
  · intro i h1 h2
    rw [bitsAt_length] at h2
    simp only [seg, List.getElem_take, List.getElem_drop, bitsAt, List.getElem_map,
      List.getElem_range]
    push_cast; ring_nf

theorem bitsAt_eq (y : Finset (Fin n)) (t : Fin n) (v : List Bool)
    (hb : ∀ i < v.length, (t + (i : Fin n) ∈ y ↔ v.getD i false = true)) :
    bitsAt y t v.length = v := by
  apply List.ext_getElem (by simp [bitsAt_length])
  intro i h1 h2
  have hbi := hb i h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hbi
  have := bitsAt_getD y t v.length h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  rw [this]
  by_cases hm : t + (i : Fin n) ∈ y
  · rw [decide_eq_true hm, hbi.mp hm]
  · rw [decide_eq_false hm]
    exact (Bool.eq_false_iff.mpr (fun h => hm (hbi.mpr h))).symm

/-- A hill of a child of an excursion word contributes its gliders to `y`. -/
theorem child_transfer (y : Finset (Fin n)) (hy : 2 * y.card < n) (t0 : Fin n) (m : ℕ)
    (h0 : hY y t0 = 0) (hYd : IsDyck (bitsAt y t0 m)) (hm : 0 < m)
    (hYpr : ∀ i, 0 < i → i < m → 0 < hAt (bitsAt y t0 m) i)
    {oE : ℕ × List Bool} (hE : oE ∈ children (bitsAt y t0 m)) {o' : ℕ} {w : List Bool}
    (hw : (o', w) ∈ hills oE.2) (q : Gl) (hq : q ∈ gamma w) :
    ∃ g ∈ gliders y, g.A = q.A.map (fun a : ℕ => t0 + ((oE.1 + o' : ℕ) : Fin n) + (a : Fin n)) ∧
      g.B = q.B.map (fun b : ℕ => t0 + ((oE.1 + o' : ℕ) : Fin n) + (b : Fin n)) := by
  set Y := bitsAt y t0 m with hYdef
  have hYl : Y.length = m := bitsAt_length y t0 m
  have hYne : Y ≠ [] := by intro h; rw [h] at hYl; simp at hYl; omega
  have hEd := children_dyck Y hYd hYne oE hE
  have hEs := children_short Y hYd hYne oE hE
  have hwd := hills_spec hEd hw
  have hwpr := hills_primitive hEd hw
  have hwl := hills_length_le hw
  have hY0 : (0, Y) ∈ hills Y := by
    have := hill_of_zeros Y (o := 0) (e := Y.length) (by omega) le_rfl (by simp)
      (by rw [hAt_length]; exact hYd.1)
      (fun t h1 h2 => by have := hYpr t h1 (by omega); omega)
    simpa [seg] using this
  have hq1 : q ∈ gammaF m w := by
    unfold gamma at hq
    rwa [gammaF_fuel _ m w hwd.1 (by omega) (by omega)] at hq
  have hq2 := gammaF_hill_sub hw hwd.1 hwpr m q hq1
  have hq3 := mem_gammaF_child hY0 hE hq2
  have hq4 : ((q.shift o').shift oE.1).shift 0 ∈ gamma Y := by
    unfold gamma; rwa [hYl]
  obtain ⟨g, hg, hA, hB⟩ := baseHill y hy t0 h0 Y hYd hYne (by rwa [hYl]) (bitsAt_bits y t0 m) _ hq4
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hA]; simp only [Gl.shift, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro a _; push_cast; ring
  · rw [hB]; simp only [Gl.shift, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro a _; push_cast; ring

end MMN.N8Copy
