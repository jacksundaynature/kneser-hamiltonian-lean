import N8Mountain

/-! N8 step, S4b part 1 (lists only): a primitive window between two zeros is a hill; the
recursive gliders of a hill sit inside those of any word having it as a hill; adjacent levels give
adjacent entries of `ups` / `dns`. -/

namespace MMN.N8Copy

open KneserW MMN.Glider MMN.N8Step

/-- A window between two zeros of the height with no zero inside is a hill. -/
theorem hill_of_zeros (E : List Bool) {o e : ℕ} (hoe : o < e) (he : e ≤ E.length)
    (h0 : hAt E o = 0) (h1 : hAt E e = 0) (hpos : ∀ t, o < t → t < e → hAt E t ≠ 0) :
    (o, seg E o e) ∈ hills E := by
  let zs := (List.range (E.length+1)).filter fun t => decide (hAt E t = 0)
  have ha : o ∈ zs := by
    simp only [zs, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, h0⟩
  have hb : e ∈ zs := by
    simp only [zs, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, h1⟩
  have hadj := adjacent_of_no_between zs (List.pairwise_lt_range.filter _) ha hb hoe
    (fun c hc hca hcb => hpos c hca hcb (by simpa [zs] using (List.mem_filter.mp hc).2))
  exact List.mem_map.mpr ⟨(o,e), hadj, rfl⟩

/-- The only hill of a primitive Dyck word is the word itself. -/
theorem hills_self {w : List Bool} (hw : IsDyck w)
    (hpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t) {o : ℕ} {h : List Bool}
    (hh : (o,h) ∈ hills w) : o = 0 ∧ h = w := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  have hm := List.of_mem_zip hab
  have hma := List.mem_filter.mp hm.1
  have hmb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hza : hAt w a = 0 := by simpa using hma.2
  have hzb : hAt w b = 0 := by simpa using hmb.2
  have hbl : b ≤ w.length := by have := List.mem_range.mp hmb.1; omega
  have hlt : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have ha0 : a = 0 := by
    by_contra hne
    have := hpr a (by omega) (by omega); omega
  have hbw : b = w.length := by
    by_contra hne
    have := hpr b (by omega) (by omega); omega
  subst ha0 hbw
  refine ⟨he.1.symm, ?_⟩
  rw [← he.2]; simp [seg]

theorem shift_zero (q : Gl) : q.shift 0 = q := by
  cases q; simp [Gl.shift]

theorem shift_shift (q : Gl) (a b : ℕ) : (q.shift a).shift b = q.shift (b + a) := by
  cases q; simp [Gl.shift, List.map_map, Function.comp_def, Nat.add_assoc]

/-- The gliders of a primitive hill `w` of `E` are gliders of `E` (shifted), at equal fuel. -/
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

/-- Adjacent levels give adjacent entries of `ups`. -/
theorem up_pair_mem (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    (lastUp l k, lastUp l (k+1)) ∈ (ups l).zip (ups l).tail := by
  apply List.mem_iff_getElem.mpr
  refine ⟨k-1, by simp [ups]; omega, ?_⟩
  simp only [List.getElem_zip, List.getElem_tail, ups, List.getElem_map, List.getElem_range]
  congr 2 <;> omega

/-- Adjacent levels give adjacent entries of `dns` (decreasing levels). -/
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

/-- Heights of `seg` inside its range. -/
theorem hAt_seg_le (l : List Bool) {a b t : ℕ} (ht : a + t ≤ b) :
    hAt (seg l a b) t = hAt l (a + t) - hAt l a := by
  rw [hAt_seg]; congr 3; omega

end MMN.N8Copy
