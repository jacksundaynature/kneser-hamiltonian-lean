import N8Copy8

/-! N8 step, S4b part 9: the inverted base cases. The hills of the top dent of a moving mountain
are base hills of `y`; the hills of its dents are hills of bulges of the excursion that starts at
its last descent from the top. -/

namespace MMN.N8Copy

open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem hills_mem_spec {E w : List Bool} {o : ℕ} (hw : (o, w) ∈ hills E) :
    hAt E o = 0 ∧ o + w.length ≤ E.length ∧ seg E o (o + w.length) = w := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hw
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm := List.of_mem_zip hab
  have hma := List.mem_filter.mp hm.1
  have hmb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hlt : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have hbl : b ≤ E.length := by have := List.mem_range.mp hmb.1; omega
  have hl : (seg E a b).length = b - a := length_seg' E hbl
  refine ⟨by simpa using hma.2, by omega, by rw [hl, show a + (b - a) = b by omega]⟩

/-- The leftmost peak at a strict-then-weak maximum. -/
theorem peak_eq (l : List Bool) {d : ℕ} (hd : d ≤ l.length)
    (hdom : ∀ t, t ≤ l.length → hAt l t ≤ hAt l d) (hlt : ∀ t, t < d → hAt l t < hAt l d) :
    peak l = d := by
  have h1 := peak_le_of_dom l hd (fun t _ h2 => hdom t h2)
  have hp := peak_spec l
  have h2 := hAt_le_maxH l hd
  by_contra hne
  have := hlt (peak l) (by omega)
  omega

section Moving

variable (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (h : List Bool)
  (hh : IsDyck h) (hne : h ≠ []) (hpr : ∀ i, 0 < i → i < h.length → 0 < hAt h i)
  (hbits : ∀ i < h.length, (s + (i : Fin n) ∈ y ↔ h.getD i false = false))
  (hmov : hY y (s + (peak h : Fin n)) = 0)

include hbits in
theorem wsum_mtn : ∀ j, j ≤ h.length → wsum y s j = - hAt h j := by
  have hbn : ∀ i < (h.map not).length, (s + (i : Fin n) ∈ y ↔ (h.map not).getD i false = true) := by
    intro i hi
    rw [List.length_map] at hi
    rw [hbits i hi]
    simp [List.getD_eq_getElem?_getD, hi]
  intro j hj
  rw [wsum_eq_hAt y s (h.map not) hbn j (by simpa using hj), hAt_not]

include hy hbits hmov in
/-- After the peak of a moving mountain, the carry is the depth below the top. -/
theorem carry_post (i : ℕ) (hpi : peak h ≤ i) (hil : i ≤ h.length) :
    (hY y (s + (i : Fin n)) : ℤ) = maxH h - hAt h i := by
  have hW := wsum_mtn y s h hbits
  have hP := peak_spec h
  have hex := hY_exact y hy (s + (peak h : Fin n)) (i - peak h) (fun i' hi' => by
    rw [hmov, wsum_shift, hW _ (by omega), hW _ hP.1, hP.2]
    have := hAt_le_maxH h (t := peak h + i') (by omega)
    push_cast; omega)
  rw [add_assoc, ← Nat.cast_add, show peak h + (i - peak h) = i by omega, hmov, wsum_shift,
    show peak h + (i - peak h) = i by omega, hW _ hil, hW _ hP.1, hP.2] at hex
  rw [hex]; push_cast; ring

include hy hh hne hbits hmov in
/-- The hills of the top dent of a moving mountain are base hills of `y`. -/
theorem copy_top {o' : ℕ} {w : List Bool}
    (hw : (o', w) ∈ hills ((seg h (peak h) (lastDown h (maxH h))).map not))
    (q : Gl) (hq : q ∈ gamma w) :
    ∃ g ∈ gliders y, g.A = q.A.map (fun a : ℕ => s + ((peak h + o' : ℕ) : Fin n) + (a : Fin n)) ∧
      g.B = q.B.map (fun b : ℕ => s + ((peak h + o' : ℕ) : Fin n) + (b : Fin n)) := by
  have hH := maxH_pos hh hne
  have hP := peak_spec h
  have hB := lastDown_spec h hh.1 hH le_rfl
  set T := (seg h (peak h) (lastDown h (maxH h))).map not with hT
  have hTd : IsDyck T := top_dyck h hh.1 hH
  have hTl : T.length = lastDown h (maxH h) - peak h := by
    rw [hT, List.length_map, length_seg' h (by omega)]
  have hTh : ∀ t, t ≤ T.length → hAt T t = maxH h - hAt h (peak h + t) := by
    intro t ht
    rw [hT, hAt_not, hAt_seg_le h (by omega), hP.2]; ring
  obtain ⟨hz, hol, hsg⟩ := hills_mem_spec hw
  have hwd := hills_spec hTd hw
  have hwpr := hills_primitive hTd hw
  have hc := carry_post y hy s h hbits hmov (peak h + o') (by omega) (by omega)
  rw [← hTh o' (by omega), hz] at hc
  have hbw : ∀ i < w.length,
      (s + ((peak h + o' : ℕ) : Fin n) + (i : Fin n) ∈ y ↔ w.getD i false = true) := by
    intro i hi
    rw [add_assoc, ← Nat.cast_add, hbits _ (by omega), ← hsg]
    simp only [seg, hT, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      List.getElem?_map]
    rw [if_pos (by omega), if_pos (by omega), show peak h + o' + i = peak h + (o' + i) by omega]
    rcases hx : h[peak h + (o' + i)]? with _ | b
    · simp at hx; omega
    · cases b <;> simp
  exact baseHill y hy _ (by exact_mod_cast hc) w hwd.1 hwd.2 hwpr hbw q hq

end Moving

end MMN.N8Copy
