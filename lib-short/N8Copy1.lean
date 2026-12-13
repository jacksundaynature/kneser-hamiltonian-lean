import N8Mountain
namespace MMN.N8Copy
open KneserW MMN.Glider MMN.N8Step
theorem hills_self {w : List Bool} (hw : IsDyck w)
    (hpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t) {o : ℕ} {h : List Bool}
    (hh : (o,h) ∈ hills w) : o = 0 ∧ h = w := by
  obtain ⟨b, rfl, h1, h2, h3, h4, -⟩ := mem_hills hh
  obtain rfl : o = 0 := by by_contra; have := hpr o (by omega) (by omega); omega
  obtain rfl : b = w.length := by by_contra; have := hpr b (by omega) (by omega); omega
  simp [seg]
theorem shift_zero (q : Gl) : q.shift 0 = q := by
  simp [Gl.shift]
theorem gammaF_hill_sub {E w : List Bool} {o : ℕ} (hwE : (o,w) ∈ hills E) (hw : IsDyck w)
    (hpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t) :
    ∀ (f : ℕ) (q : Gl), q ∈ gammaF f w → q.shift o ∈ gammaF f E
  | 0, q, hq => by simp [gammaF] at hq
  | f+1, q, hq => by
    rw [gammaF_succ] at hq ⊢
    obtain ⟨⟨o',h'⟩, hh, hq1⟩ := List.mem_flatMap.mp hq
    obtain ⟨ho', hh'⟩ := hills_self hw hpr hh
    simp only at ho' hh' hq1
    rw [hh'] at hq1
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq1
    exact List.mem_flatMap.mpr ⟨(o,w), hwE, List.mem_map.mpr ⟨q', hq', by rw [ho', shift_zero]⟩⟩
theorem up_pair_mem (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    (lastUp l k, lastUp l (k+1)) ∈ (ups l).zip (ups l).tail := by
  apply List.mem_iff_getElem.mpr
  refine ⟨k-1, by simp [ups]; omega, ?_⟩
  simp only [List.getElem_zip, List.getElem_tail, ups, List.getElem_map, List.getElem_range]
  congr 2 <;> omega
theorem down_pair_mem (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    (lastDown l (k+1), lastDown l k) ∈ (dns l).zip (dns l).tail := by
  apply List.mem_iff_getElem.mpr
  refine ⟨maxH l - (k+1), by simp [dns]; omega, ?_⟩
  simp only [List.getElem_zip, List.getElem_tail, dns, List.getElem_map, List.getElem_reverse,
    List.getElem_range, List.length_range]
  congr 2 <;> omega
theorem seg_seg (l : List Bool) (a b o e : ℕ) (hoe : o ≤ e) (he : a + e ≤ b) :
    seg (seg l a b) o e = seg l (a+o) (a+e) := by
  simp only [seg, List.drop_take, List.take_take, List.drop_drop]
  congr 1; omega
theorem seg_map_not (l : List Bool) (a b : ℕ) : seg (l.map not) a b = (seg l a b).map not := by
  simp [seg, List.map_drop, List.map_take]
theorem length_seg' (l : List Bool) {a b : ℕ} (hb : b ≤ l.length) : (seg l a b).length = b - a := by
  simp only [seg, List.length_take, List.length_drop]; omega
theorem hAt_seg_le (l : List Bool) {a b t : ℕ} (ht : a + t ≤ b) :
    hAt (seg l a b) t = hAt l (a + t) - hAt l a := by
  rw [hAt_seg]; congr 3; omega
end MMN.N8Copy
