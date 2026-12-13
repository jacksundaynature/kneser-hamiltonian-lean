import O23Sym

/-! # O2/O3, part R1: speed-1 counts, and a pair of open blocks `1 0 - 1 0 -`

`cnt1 ≤ 2` from `v₂ < v₃`, `v₁ = 1` from `cnt1 ≥ 1`, soliton counts of short symbol strings, and
`pair_data`: two consecutive open blocks give two speed-1 blocks, and pushing the first one gives a
train (rule 9, and the partner of rule 2 with `a = 2`). -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

/-! ## Speed-1 counts -/

theorem cnt1_eq_gap (w : Finset (Fin n)) :
    cnt1 w = gap (MMN.word w) 0 - gap (MMN.word w) 1 := rfl

/-- `v₂ < v₃` with `v₂ = 1`: at most two speed-1 gliders. -/
theorem cnt1_le_two (w : Finset (Fin n)) (hw : 2 * w.card < n) (hnu : 3 ≤ nuV w)
    (hv3 : 1 < vv w 3) : cnt1 w ≤ 2 := by
  rw [cnt1_eq_gap]
  have hant : Antitone (gap (MMN.word w)) := antitone_nat_of_succ_le (gap_antitone w hw)
  have hG : nuV w = gap (MMN.word w) 0 := rfl
  unfold vv Vl at hv3
  rw [hG, List.getD_eq_getElem _ _ (by simp; omega)] at hv3
  rw [hG] at hnu
  simp only [List.getElem_map, List.getElem_range] at hv3
  by_contra hc
  have hsub : ((List.range (MMN.word w).length).filter
      (fun s => decide (gap (MMN.word w) 0 - 3 < gap (MMN.word w) s))) ⊆ [0] := by
    intro s hs
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
    have : s = 0 := by
      by_contra h
      have := hant (show 1 ≤ s by omega)
      omega
    simp [this]
  have := (List.nodup_range.filter _).length_le_of_subset hsub
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- At least one speed-1 glider: the minimum speed is `1`. -/
theorem v1_eq_one (w : Finset (Fin n)) (hw : 2 * w.card < n) (h : 1 ≤ cnt1 w) : v1 w = 1 := by
  rw [cnt1_eq_gap] at h
  have hant : Antitone (gap (MMN.word w)) := antitone_nat_of_succ_le (gap_antitone w hw)
  unfold v1 nu
  have hr : List.range n = 0 :: (List.range (n - 1)).map Nat.succ := by
    have := List.range_succ_eq_map (n := n - 1)
    rwa [Nat.sub_add_cancel (NeZero.one_le)] at this
  rw [hr, List.filter_cons, if_pos (by simp), List.length_cons, List.filter_eq_nil_iff.mpr]
  · rfl
  intro s hs
  simp only [List.mem_map, List.mem_range] at hs
  obtain ⟨a, -, rfl⟩ := hs
  have := hant (show 1 ≤ a + 1 by omega)
  unfold gap at this h
  simp only [decide_eq_true_eq, Nat.succ_eq_add_one, Nat.zero_add] at this h ⊢
  omega

/-! ## Symbol-string counts -/

theorem good_ten : Good [Sym.one, .zero] := good_dk (bb 1) (dyck_bb 1)

theorem SQ_ten (s : ℕ) : SQ s [Sym.one, .zero] = 1 - s := by
  show SQ s (dk (bb 1)) = 1 - s
  rw [SQ_dk, bq_bb]

@[simp] theorem SQ_ten_cons (s : ℕ) (L : List Sym) : SQ s (.one :: .zero :: L) = (1 - s) + SQ s L := by
  rw [show (Sym.one :: .zero :: L) = [.one, .zero] ++ L from rfl, SQ_append _ _ _ good_ten, SQ_ten]

@[simp] theorem SQ_F_append (s m : ℕ) (L : List Sym) : SQ s (F m ++ L) = SQ s L := by
  rw [SQ_append _ _ _ (good_F m), SQ_F, zero_add]

theorem good_tenf : Good [Sym.one, .zero, .free] := good_append _ _ good_ten good_free
theorem good_ften : Good [Sym.free, .one, .zero] := (good_free_cons _).mpr good_ten

theorem SQ_tenf (s : ℕ) : SQ s [Sym.one, .zero, .free] = 1 - s := by
  show SQ s ([.one, .zero] ++ [.free]) = _
  rw [SQ_append _ _ _ good_ten, SQ_ten]; simp

theorem SQ_ften (s : ℕ) : SQ s [Sym.free, .one, .zero] = 1 - s := by
  rw [SQ_free_cons, SQ_ten]

/-- One speed-1 block gives a speed-1 glider. -/
theorem cnt1_one_block (w : Finset (Fin n)) (hw : 2 * w.card < n) (a : Fin n)
    (ha : SlowBlock w 1 a) : 1 ≤ cnt1 w := by
  have h0 := MMN.Glider.gliders_VW w hw 0
  have h1 := MMN.Glider.gliders_VW w hw 1
  have split : ∀ l : List (MMN.Glider.GlV n), (l.filter fun g => decide (0 < g.speed)).length =
      (l.filter fun g => decide (1 < g.speed)).length +
        (l.filter fun g => decide (g.speed = 1)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih =>
      simp only [List.filter_cons]
      rcases Nat.lt_trichotomy g.speed 1 with h | h | h
      · have : ¬ 0 < g.speed := by omega
        simp [this, show ¬ 1 < g.speed by omega, show g.speed ≠ 1 by omega, ih]
      · simp [h, ih]; omega
      · simp [show 0 < g.speed by omega, h, show g.speed ≠ 1 by omega, ih]; omega
  have hsplit := split (MMN.Glider.gliders w)
  obtain ⟨g, hg, hs, -, -⟩ := ha
  have hmem : g ∈ (MMN.Glider.gliders w).filter (fun g => decide (g.speed = 1)) :=
    List.mem_filter.mpr ⟨hg, by simp [hs]⟩
  have hle := List.length_pos_of_mem hmem
  have e0 : (0 : ℕ) + 1 = 1 := rfl
  have e1 : (1 : ℕ) + 1 = 2 := rfl
  rw [e0] at h0
  rw [e1] at h1
  unfold cnt1
  rw [← h0, ← h1]
  omega

/-- Two consecutive open blocks `1 0 - 1 0 -` at `q`: both are speed-1 blocks, the first is
tracked, and pushing it gives a train `1 0 1 0` at `q + 1` with the same counts. -/
theorem pair_data (y : Finset (Fin n)) (hy2 : 2 * y.card < n) (hn5 : 5 ≤ n) (r : ℕ)
    (A T : List Sym) (hgA : Good A) (hgT : Good T)
    (hyA : (sym y).rotate r = A ++ ([.one, .zero, .free] ++ ([.one, .zero, .free] ++ T)))
    (q : Fin n) (hq : q = ((r + A.length : ℕ) : Fin n)) :
    q ∈ y ∧ Rm y q ∧ S1 y (sw q y) q ∧ Train (sw q y) (q + 1) ∧ 2 ≤ cnt1 y ∧
      2 ≤ cnt1 (sw q y) ∧ ∀ s, Q s (MMN.word (sw q y)) = Q s (MMN.word y) := by
  have hsA := sym_sw_at y hy2 hn5 r A _ hyA
  rw [← hq] at hsA
  have hs2 : 2 * (sw q y).card < n := by rw [card_sw]; exact hy2
  have ry : ∀ (i : ℕ) (hi : i < 5), symAt y (q + (i : Fin n)) =
      ([Sym.one, .zero, .free] ++ ([.one, .zero, .free] ++ T))[i]'(by simp; omega) :=
    fun i hi => by subst hq; exact read_after y r A _ hyA i _
  have rs : ∀ (i : ℕ) (hi : i < 5), symAt (sw q y) (q + (i : Fin n)) =
      ([Sym.free, .one, .zero] ++ ([.one, .zero, .free] ++ T))[i]'(by simp; omega) :=
    fun i hi => by rw [hq] at hsA ⊢; exact read_after (sw _ y) r A _ hsA i _
  have y0 : q ∈ y := one_of_symAt (by simpa using ry 0 (by omega))
  have y1 : q + 1 ∉ y := (zero_of_symAt (by simpa using ry 1 (by omega))).1
  have y2 : q + 2 ∉ y ∧ q + 2 ∉ fac y := by simpa using ry 2 (by omega)
  have y3 : q + 3 ∈ y := one_of_symAt (by simpa using ry 3 (by omega))
  have y4 : q + 4 ∉ y := (zero_of_symAt (by simpa using ry 4 (by omega))).1
  have s0 : q ∉ sw q y ∧ q ∉ fac (sw q y) := by simpa using rs 0 (by omega)
  have s1 : q + 1 ∈ sw q y := one_of_symAt (by simpa using rs 1 (by omega))
  have s2 : q + 2 ∉ sw q y ∧ q + 2 ∈ fac (sw q y) := by simpa using rs 2 (by omega)
  have s3 : q + 3 ∈ sw q y := one_of_symAt (by simpa using rs 3 (by omega))
  have s4 : q + 4 ∉ sw q y ∧ q + 4 ∈ fac (sw q y) := by simpa using rs 4 (by omega)
  have e10 : q + 1 - 1 = q := by ring
  have e12 : q + 1 + 1 = q + 2 := by ring
  have e13 : q + 1 + 2 = q + 3 := by ring
  have e14 : q + 1 + 3 = q + 4 := by ring
  have e32 : q + 3 - 1 = q + 2 := by ring
  have e23 : q + 2 + 1 = q + 3 := by ring
  have e34 : q + 3 + 1 = q + 4 := by ring
  have B0y := (slow_open y hy2 q y0 y1 y2.1 y2.2).2
  have B3y := slow_after_free y hy2 (q + 3) (by rw [e32]; exact y2.1) (by rw [e32]; exact y2.2) y3
    (by rw [e34]; exact y4)
  have B1s := slow_after_free (sw q y) hs2 (q + 1) (by rw [e10]; exact s0.1)
    (by rw [e10]; exact s0.2) s1 (by rw [e12]; exact s2.1)
  have B3s : SlowBlock (sw q y) 1 (q + 3) := by
    have hz : hY (sw q y) q = 0 := by
      by_contra h
      exact s0.2 ((mem_fac_iff_hY_pos _ hs2 _ s0.1).mpr (Nat.pos_of_ne_zero h))
    have g1 := hY_succ (sw q y) hs2 q
    have g2 := hY_succ (sw q y) hs2 (q + 1)
    have g3 := hY_succ (sw q y) hs2 (q + 2)
    rw [if_neg s0.1, hz] at g1
    rw [if_pos s1, g1, e12] at g2
    rw [if_neg s2.1, g2, e23] at g3
    apply baseMountain_slowBlock (sw q y) hs2 1 one_pos (q + 3) (by rw [g3])
    · intro j hj; interval_cases j; simpa using s3
    · intro j hj; interval_cases j; simpa [e34] using s4.1
  have d03 : q ≠ q + 3 := by simpa using shift_ne hn5 q 0 3 (by omega) (by omega) (by omega)
  have d13 : q + 1 ≠ q + 3 := by simpa using shift_ne hn5 q 1 3 (by omega) (by omega) (by omega)
  refine ⟨y0, ⟨B0y, fun hb => ?_⟩, ⟨y0, y1, y2.1, y2.2, rfl⟩,
    ⟨B1s, (by rw [e13]; exact B3s), Or.inl ⟨s1, (by rw [e12]; exact s2.2), (by rw [e13]; exact s3),
      (by rw [e14]; exact s4.2)⟩⟩, cnt1_two_blocks y hy2 q (q + 3) B0y B3y d03,
    cnt1_two_blocks (sw q y) hs2 (q + 1) (q + 3) B1s B3s d13, fun s => ?_⟩
  · rcases slowBlock_matched hb hy2 0 (by norm_num) with h | h
    · exact y2.1 (by simpa using h)
    · exact y2.2 (by simpa using h)
  · rw [Q_of_symbols (sw q y) r _ hsA (good_append _ _ hgA (good_append _ _ good_ften
      (good_append _ _ good_tenf hgT))) (by simp) s, Q_of_symbols y r _ hyA (good_append _ _ hgA
      (good_append _ _ good_tenf (good_append _ _ good_tenf hgT))) (by simp) s]
    rw [SQ_append _ _ _ hgA, SQ_append _ _ _ hgA, SQ_append _ _ _ good_ften,
      SQ_append _ _ _ good_tenf, SQ_tenf, SQ_ften]
    simp only [SQ_append _ _ _ good_tenf, SQ_tenf]

end MMN.O23
