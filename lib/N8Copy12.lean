import N8Copy11

/-! N8 step, S4b part 12: the induction along the gliders of `x`. Every glider of a mountain word
of `x` whose context keeps the walk of `y` from rising before a zero of the carry is, unless it is
moving, a glider of `y` with the same positions. -/

namespace MMN.N8Copy

open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing

variable {n : ℕ} [NeZero n]

def absA (p : Fin n) (q : Gl) : List (Fin n) := q.A.map (fun a : ℕ => p + (a : Fin n))
def absB (p : Fin n) (q : Gl) : List (Fin n) := q.B.map (fun b : ℕ => p + (b : Fin n))

theorem absA_shift (p : Fin n) (o : ℕ) (q : Gl) :
    absA p (q.shift o) = absA (p + (o : Fin n)) q := by
  simp only [absA, Gl.shift, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro a _; push_cast; ring

theorem absB_shift (p : Fin n) (o : ℕ) (q : Gl) :
    absB p (q.shift o) = absB (p + (o : Fin n)) q := by
  simp only [absB, Gl.shift, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro a _; push_cast; ring

/-- Bits on a sub-window. -/
theorem bits_seg (P : Fin n → Prop) (p : Fin n) (N : List Bool) (b : Bool)
    (hb : ∀ i < N.length, (P (p + (i : Fin n)) ↔ N.getD i false = b)) (a e : ℕ) :
    ∀ i < (seg N a e).length, (P (p + (a : Fin n) + (i : Fin n)) ↔ (seg N a e).getD i false = b) := by
  intro i hi
  obtain ⟨h1, h2⟩ := seg_getD N a e i hi
  rw [h2, add_assoc, ← Nat.cast_add]
  exact hb _ h1

theorem bits_hill (P : Fin n → Prop) (p : Fin n) (N : List Bool) (b : Bool)
    (hb : ∀ i < N.length, (P (p + (i : Fin n)) ↔ N.getD i false = b))
    {o : ℕ} {h : List Bool} (ho : (o, h) ∈ hills N) :
    ∀ i < h.length, (P (p + (o : Fin n) + (i : Fin n)) ↔ h.getD i false = b) := by
  obtain ⟨-, -, hsg⟩ := hills_mem_spec ho
  have := bits_seg P p N b hb o (o + h.length)
  rwa [hsg] at this

theorem ind (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∀ (f : ℕ) (N : List Bool) (p : Fin n), IsDyck N →
    (∀ i < N.length, (p + (i : Fin n) ∈ fac x ↔ N.getD i false = false)) →
    (∀ i < N.length, (p + (i : Fin n) ∈ x ↔ N.getD i false = true)) →
    ∀ E : ℕ, N.length ≤ E → hY (fac x) (p + (E : Fin n)) = 0 →
    (∀ j, j ≤ E → wsum (fac x) p j ≤ 0) →
    ∀ q ∈ gammaF f N, ¬ Mv x (fac x) (absA p q) →
      ∃ g ∈ gliders (fac x), g.A = absA p q ∧ g.B = absB p q
  | 0, _, _, _, _, _, _, _, _, _, q, hq, _ => by simp [gammaF] at hq
  | f+1, N, p, hN, hby, hbx, E, hE, hE0, hU, q, hq, hmv => by
    have hy : 2 * (fac x).card < n := by rw [card_fac x hx]; exact hx
    rw [gammaF_succ] at hq
    obtain ⟨⟨o,h⟩, ho, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have hhs := hills_spec hN ho
    have hpr := hills_primitive hN ho
    obtain ⟨hz, hol, -⟩ := hills_mem_spec ho
    have hbyh := bits_hill (· ∈ fac x) p N false hby ho
    have hbxh := bits_hill (· ∈ x) p N true hbx ho
    have hWN := wsum_mtn (fac x) p N hby
    have hU' : ∀ j, j ≤ E - o → wsum (fac x) (p + (o : Fin n)) j ≤ 0 := by
      intro j hj
      rw [wsum_shift, hWN o (by omega), hz]
      have := hU (o + j) (by omega)
      simpa using this
    have hE0' : hY (fac x) (p + (o : Fin n) + ((E - o : ℕ) : Fin n)) = 0 := by
      rw [add_assoc, ← Nat.cast_add, show o + (E - o) = E by omega]; exact hE0
    have hEo : h.length ≤ E - o := by omega
    by_cases hmov : hY (fac x) (p + (o : Fin n) + (peak h : Fin n)) = 0
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · -- the root of a moving hill is moving
        exfalso
        apply hmv
        have hx0 : p + (o : Fin n) ∈ x := by
          have := (hbxh 0 (List.length_pos_iff.mpr hhs.2)).mpr (dyck_head hhs.1 hhs.2)
          simpa using this
        have := root_mv x (fac x) p o h hhs.1 hhs.2 hpr hx0 hmov
        convert this using 2
        simp only [absA, Gl.shift, List.map_map, Function.comp_def]
      · obtain ⟨oE, hE', hq''⟩ := List.mem_flatMap.mp hq'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq''
        rw [absA_shift, absA_shift] at hmv ⊢
        rw [absB_shift, absB_shift]
        simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at hE'
        rcases hE' with (⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩) | rfl
        · -- a bulge: recurse
          obtain ⟨k, hk, hkH, ha, hb⟩ := up_pair (l := h) hab
          have hA0 := lastUp_spec h hk (by omega : k ≤ maxH h)
          have hA1 := lastUp_spec h (by omega : 1 ≤ k+1) hkH
          have hW := wsum_mtn (fac x) (p + (o : Fin n)) h hbyh
          have hP := peak_spec h
          simp only [ha, hb] at hr hmv ⊢
          have hlen : (seg h (lastUp h k + 1) (lastUp h (k+1))).length =
              lastUp h (k+1) - (lastUp h k + 1) := length_seg' h (by omega)
          exact ind x hx f _ _ (bulge_dyck h hk hkH)
            (bits_seg (· ∈ fac x) _ h false hbyh _ _) (bits_seg (· ∈ x) _ h true hbxh _ _)
            (peak h - (lastUp h k + 1)) (by rw [hlen]; omega)
            (by rw [add_assoc, ← Nat.cast_add, show lastUp h k + 1 + (peak h - (lastUp h k + 1)) =
                peak h by omega]; exact hmov)
            (by
              intro j hj
              rw [wsum_shift, hW _ (by omega), hW _ (by omega), hA0.2.2.1]
              have := lastUp_floor h hk (by omega : k ≤ maxH h) (t := lastUp h k + 1 + j)
                (by omega) (by omega)
              omega)
            r hr hmv
        · -- a dent: copied into a bulge of `y`
          obtain ⟨k, hk, hkH, ha, hb⟩ := down_pair (l := h) hab
          simp only [ha, hb] at hr hmv ⊢
          obtain ⟨o', w, hw, q3, hq3, rfl⟩ :=
            gammaF_hill_dec (dent_dyck h hhs.1.1 hk hkH) f r hr
          obtain ⟨g, hg, hgA, hgB⟩ := copy_dent (y := fac x) (hy := hy) (s := p + (o : Fin n))
            (h := h) (hh := hhs.1) (hne := hhs.2) (hpr := hpr) (hbits := hbyh) (hmov := hmov)
            (E := E - o) (hE := hEo) (hE0 := hE0') (hU := hU') hk hkH hw q3 hq3
          refine ⟨g, hg, ?_, ?_⟩
          · rw [hgA, absA_shift, absA]; congr 1; funext a; push_cast; ring
          · rw [hgB, absB_shift, absB]; congr 1; funext a; push_cast; ring
        · -- the top dent: base hills of `y`
          simp only at hr ⊢
          have hH := maxH_pos hhs.1 hhs.2
          have hd : (dns h).headD 0 = lastDown h (maxH h) := by unfold dns; exact down_head h hH
          rw [hd] at hr
          obtain ⟨o', w, hw, q3, hq3, rfl⟩ :=
            gammaF_hill_dec (top_dyck h hhs.1.1 hH) f r hr
          obtain ⟨g, hg, hgA, hgB⟩ := copy_top (y := fac x) (hy := hy) (s := p + (o : Fin n))
            (h := h) (hh := hhs.1) (hne := hhs.2) (hbits := hbyh) (hmov := hmov) hw q3 hq3
          refine ⟨g, hg, ?_, ?_⟩
          · rw [hgA, absA_shift, absA]; congr 1; funext a; push_cast; ring
          · rw [hgB, absB_shift, absB]; congr 1; funext a; push_cast; ring
    · -- a stationary hill: its whole subtree is copied
      have h0 : (0, h) ∈ hills h := by
        have := hill_of_zeros h (o := 0) (e := h.length) (List.length_pos_iff.mpr hhs.2) le_rfl
          (by simp) (by rw [hAt_length]; exact hhs.1.1)
          (fun t h1 h2 => by have := hpr t h1 h2; omega)
        simpa [seg] using this
      have hq3 : q' ∈ gamma h := by
        have : q'.shift 0 ∈ gammaF (f+1) h := by
          rw [gammaF_succ]
          exact List.mem_flatMap.mpr ⟨(0,h), h0, List.mem_map.mpr ⟨q', hq', rfl⟩⟩
        rw [shift_zero] at this
        exact mem_gamma_of_gammaF hhs.1 this
      obtain ⟨g, hg, hgA, hgB⟩ := copy_mtn (fac x) hy (p + (o : Fin n)) h hhs.1 hhs.2 hpr hbyh
        (Nat.pos_of_ne_zero hmov) (E - o) hEo hE0' hU' q' hq3
      exact ⟨g, hg, by rw [hgA, absA_shift, absA], by rw [hgB, absB_shift, absB]⟩

end MMN.N8Copy
