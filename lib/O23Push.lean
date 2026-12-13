import O23Defs

/-! # O2/O3, part P (push) and part TR (trains of two speed-1 blocks)

From the N8 input (`N8In`), along the orbit of a vertex with minimum speed 1:
* P: if `(y, y')` starts in state S1 at a tracked block, then at every time the pair
  `(f^t y, f^t y')` is in a state S1/S2/S3 at the tracked block, and the tracked block reaches
  every position `p` in state S1 (this is Lemma 30 (push) of the paper for speed 1, plus the
  tracking of Lemma 37);
* TR: a train of two speed-1 blocks of the same orientation stays a train (Lemma 29 for the
  case needed). Model: `o23_check.py` (parts P, TR). -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

/-! ## Static facts (N7, no N8 input) -/

/-- Positions of a slow block are matched. -/
theorem slowBlock_matched {w : Finset (Fin n)} {a : ℕ} {s : Fin n} (hs : SlowBlock w a s)
    (hw : 2 * w.card < n) (j : ℕ) (hj : j < 2 * a) : s + (j : Fin n) ∈ w ∨ s + (j : Fin n) ∈ fac w := by
  obtain ⟨g, hg, -, hA, hB⟩ := hs
  apply ((MMN.Glider.gliders_partition w hw).2 _).mp
  apply List.mem_flatMap.mpr
  refine ⟨g, hg, ?_⟩
  by_cases hja : j < a
  · apply List.mem_append_left
    rw [hA]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hja, rfl⟩
  · apply List.mem_append_right
    rw [hB]
    refine List.mem_map.mpr ⟨j - a, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_cancel' (by omega : a ≤ j)]

/-- Two speed-1 blocks do not overlap. -/
theorem slowBlock_one_overlap {w : Finset (Fin n)} {s : Fin n} (hw : 2 * w.card < n) (hn : 5 ≤ n)
    (h : SlowBlock w 1 s) (h' : SlowBlock w 1 (s + 1)) : False := by
  obtain ⟨g, hg, -, hA, hB⟩ := h
  obtain ⟨g', hg', -, hA', hB'⟩ := h'
  have hB1 : g.B = [s + 1] := by rw [hB]; simp
  have hA1 : g'.A = [s + 1] := by rw [hA']; simp
  have hA0 : g.A = [s] := by rw [hA]; simp
  have hne : g ≠ g' := by
    intro he
    rw [he, hA1] at hA0
    have := List.head_eq_of_cons_eq hA0
    exact (shifts (by omega) s).1 this.symm
  have hnd := (MMN.Glider.gliders_partition w hw).1
  rw [List.nodup_flatMap] at hnd
  haveI : Std.Symm (Function.onFun List.Disjoint fun g : MMN.Glider.GlV n => g.A ++ g.B) :=
    ⟨fun a b h => List.Disjoint.symm h⟩
  have hdis := hnd.2.forall hg hg' hne
  have hdis' : List.Disjoint (g.A ++ g.B) (g'.A ++ g'.B) := hdis
  exact (List.disjoint_left.mp hdis') (show s + 1 ∈ g.A ++ g.B by rw [hB1]; simp)
    (show s + 1 ∈ g'.A ++ g'.B by rw [hA1]; simp)

/-- `v₁` is a cycle invariant. -/
theorem v1_fac (w : Finset (Fin n)) (hw : 2 * w.card < n) : v1 (fac w) = v1 w := by
  unfold v1 nu
  simp only [MMN.Q_word_fac w hw]

/-- Static count (N7): three distinct speed-1 blocks give three speed-1 gliders. -/
theorem cnt1_three (w : Finset (Fin n)) (hw : 2 * w.card < n) (a b c : Fin n)
    (ha : SlowBlock w 1 a) (hb : SlowBlock w 1 b) (hc : SlowBlock w 1 c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ cnt1 w := by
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
  set G := MMN.Glider.gliders w
  have key : ∀ t, SlowBlock w 1 t → ∃ g ∈ G.filter (fun g => decide (g.speed = 1)), g.A = [t] := by
    rintro t ⟨g, hg, hs, hA, -⟩
    exact ⟨g, List.mem_filter.mpr ⟨hg, by simp [hs]⟩, by rw [hA]; simp⟩
  obtain ⟨ga, hga, hAa⟩ := key a ha
  obtain ⟨gb, hgb, hAb⟩ := key b hb
  obtain ⟨gc, hgc, hAc⟩ := key c hc
  have ne : ∀ {g g' : MMN.Glider.GlV n} {t t' : Fin n}, g.A = [t] → g'.A = [t'] → t ≠ t' →
      g ≠ g' := by
    intro g g' t t' h h' hne he
    rw [he, h'] at h
    exact hne (List.head_eq_of_cons_eq h).symm
  have hnd : [ga, gb, gc].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true]
    exact ⟨⟨ne hAa hAb hab, ne hAa hAc hac⟩, ne hAb hAc hbc, not_false⟩
  have hsub : [ga, gb, gc] ⊆ G.filter (fun g => decide (g.speed = 1)) := by
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> assumption
  have hle := hnd.length_le_of_subset hsub
  simp only [List.length_cons, List.length_nil] at hle
  have e0 : (0 : ℕ) + 1 = 1 := rfl
  have e1 : (1 : ℕ) + 1 = 2 := rfl
  rw [e0] at h0
  rw [e1] at h1
  unfold cnt1
  rw [← h0, ← h1]
  omega

/-! ## P: one step of the pushed pair -/

theorem push_step (hN : N8In) (w w' : Finset (Fin n)) (hw : 2 * w.card < n) (hpos : 0 < w.card)
    (hn : 5 ≤ n) (hv : v1 w = 1) (s : Fin n) (hR : Rm w s) (hP : PState w w' s) :
    (Rm (fac w) s ∧ PState (fac w) (fac w') s) ∨
      (Rm (fac w) (s + 1) ∧ S1 (fac w) (fac w') (s + 1)) := by
  obtain ⟨-, hMove, hStay, hPred⟩ := hN
  obtain ⟨d01, d02, d12, d13, d23, e11, e21⟩ := shifts hn s
  have hc1 : ((v1 w : ℕ) : Fin n) = 1 := by rw [hv]; simp
  have hc2 : ((2 * v1 w : ℕ) : Fin n) = 2 := by rw [hv]; simp
  have hfw : 2 * (fac w).card < n := by rw [card_fac w hw]; exact hw
  have hdis := disjoint_fac w hw
  obtain ⟨hB, hR2⟩ := hR
  have hBv : SlowBlock w (v1 w) s := by rw [hv]; exact hB
  -- the moving case: the image is open, hence rightmost
  have move : s ∈ w → hY (fac w) (s + 1) = 0 → Rm (fac w) (s + 1) ∧ s + 1 ∈ fac w ∧
      s + 1 + 1 ∉ fac w ∧ s + 1 + 2 ∉ fac w ∧ s + 1 + 2 ∉ fac (fac w) := by
    intro h0 hh
    obtain ⟨hb, ho⟩ := hMove _ w hw hpos s hBv h0 (by rw [hc1]; exact hh)
    rw [hc1, hv] at hb
    have hop := ho (by rw [hc2, hv]; exact hR2)
    rw [hc1, hv] at hop
    obtain ⟨o1, o2, o3, o4⟩ := hop
    have o1' : s + 1 ∈ fac w := by simpa using o1 0 (by omega)
    have o2' : s + 1 + 1 ∉ fac w := by simpa using o2 0 (by omega)
    have o3' : s + 1 + 2 ∉ fac w := by simpa using o3
    have o4' : s + 1 + 2 ∉ fac (fac w) := by simpa using o4
    refine ⟨⟨hb, fun h3 => ?_⟩, o1', o2', o3', o4'⟩
    rcases slowBlock_matched h3 hfw 0 (by omega) with h | h
    · exact o3' (by simpa using h)
    · exact o4' (by simpa using h)
  -- the staying case: rightmost is kept (predecessor)
  have stay : SlowBlock (fac w) 1 s → Rm (fac w) s := by
    intro hb
    refine ⟨hb, fun h3 => ?_⟩
    have h3' : SlowBlock (fac w) (v1 w) (s + 2) := by rw [hv]; exact h3
    obtain ⟨u, hu, he | he⟩ := hPred _ w hw hpos (s + 2) h3'
    · rw [hv] at hu; exact hR2 (he ▸ hu)
    · rw [hv] at hu
      rw [hc1] at he
      have hu1 : u = s + 1 := by
        apply add_right_cancel (b := (1 : Fin n)); rw [← he, e11]
      rw [hu1] at hu
      exact slowBlock_one_overlap hw hn hB hu
  have stayB : ¬ (s ∈ w ∧ hY (fac w) (s + 1) = 0) → SlowBlock (fac w) 1 s := by
    intro hnc
    have := hStay _ w hw hpos s hBv (by rw [hc1]; exact hnc)
    rwa [hv] at this
  rcases hP with ⟨h0, h1, h2, h2f, hw'⟩ | ⟨h0, h1, h2, hh, hw'⟩ | ⟨h0, h1, h2, hw'⟩
  · -- S1
    have hf' : fac w' = sw (s + 1) (fac w) := hw' ▸ fac_sw_open w hw hn s h0 h1 h2 h2f
    have h1f : s + 1 ∈ fac w := adjacent_ten w s h0 h1
    by_cases hc : s ∈ w ∧ hY (fac w) (s + 1) = 0
    · obtain ⟨hRm, o1, o2, o3, o4⟩ := move hc.1 hc.2
      exact Or.inr ⟨hRm, o1, o2, o3, o4, hf'⟩
    · refine Or.inl ⟨stay (stayB hc), Or.inr (Or.inl ⟨Finset.disjoint_left.mp hdis h0, h1f,
        h2f, ?_, hf'⟩)⟩
      by_contra hz
      exact hc ⟨h0, by omega⟩
  · -- S2
    have h1' : s + 1 + 1 ∉ w := by rwa [e11]
    have hf' : fac w' = sw (s + 1) (fac w) := hw' ▸ fac_sw_high w hw hn (s + 1) h1 h1' hh
    have hb := stayB (fun h => h0 h.1)
    have h0f : s ∈ fac w := by
      rcases slowBlock_matched hB hw 0 (by omega) with h | h
      · exact (h0 (by simpa using h)).elim
      · simpa using h
    have h2f : s + 2 ∈ fac w := by
      rw [mem_fac_iff w hw]
      refine ⟨h2, ?_⟩
      rw [← e11, hY_succ w hw]
      simp [h1]
    refine Or.inl ⟨stay hb, Or.inr (Or.inr ⟨h0f, fun h => Finset.disjoint_left.mp hdis h1 h, h2f,
      hf'⟩)⟩
  · -- S3
    have h1f : s + 1 ∈ fac w := adjacent_ten w s h0 h1
    have h2' : s + 1 + 1 ∈ w := by rwa [e11]
    have hf' : fac w' = sw (s + 1) (fac w) := hw' ▸ fac_sw_valley w hw hn (s + 1) h1f h2'
    by_cases hc : s ∈ w ∧ hY (fac w) (s + 1) = 0
    · obtain ⟨hRm, o1, o2, o3, o4⟩ := move hc.1 hc.2
      exact Or.inr ⟨hRm, o1, o2, o3, o4, hf'⟩
    · refine Or.inl ⟨stay (stayB hc), Or.inr (Or.inl ⟨Finset.disjoint_left.mp hdis h0, h1f,
        fun h => Finset.disjoint_left.mp hdis h2 h, ?_, hf'⟩)⟩
      by_contra hz
      exact hc ⟨h0, by omega⟩

theorem v1_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) : v1 (fac^[t] w) = v1 w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', v1_fac _ (by rw [card_iter w hw]; exact hw), ih]

/-- One step along the orbit. -/
theorem push_iter (hN : N8In) (y y' : Finset (Fin n)) (hy : 2 * y.card < n) (hpos : 0 < y.card)
    (hn : 5 ≤ n) (hv : v1 y = 1) (t : ℕ) (s : Fin n) (hR : Rm (fac^[t] y) s)
    (hP : PState (fac^[t] y) (fac^[t] y') s) :
    (Rm (fac^[t + 1] y) s ∧ PState (fac^[t + 1] y) (fac^[t + 1] y') s) ∨
      (Rm (fac^[t + 1] y) (s + 1) ∧ S1 (fac^[t + 1] y) (fac^[t + 1] y') (s + 1)) := by
  have h := push_step hN (fac^[t] y) (fac^[t] y') (by rw [card_iter y hy]; exact hy)
    (by rw [card_iter y hy]; exact hpos) hn (by rw [v1_iter y hy]; exact hv) s hR hP
  simpa only [Function.iterate_succ_apply'] using h

theorem push_all (hN : N8In) (y y' : Finset (Fin n)) (hy : 2 * y.card < n) (hpos : 0 < y.card)
    (hn : 5 ≤ n) (hv : v1 y = 1) (q : Fin n) (hR : Rm y q) (hS : S1 y y' q) :
    ∀ t, ∃ s, Rm (fac^[t] y) s ∧ PState (fac^[t] y) (fac^[t] y') s := by
  intro t
  induction t with
  | zero => exact ⟨q, hR, Or.inl hS⟩
  | succ t ih =>
    obtain ⟨s, hRs, hPs⟩ := ih
    rcases push_iter hN y y' hy hpos hn hv t s hRs hPs with h | h
    · exact ⟨s, h⟩
    · exact ⟨s + 1, h.1, Or.inl h.2⟩

/-- The tracked block arrives at every position `p` in state S1. -/
theorem push_hit (hN : N8In) (y y' : Finset (Fin n)) (hy : 2 * y.card < n) (hpos : 0 < y.card)
    (hn : 5 ≤ n) (hv : v1 y = 1) (q : Fin n) (hR : Rm y q) (hS : S1 y y' q) (p : Fin n) :
    ∃ t, Rm (fac^[t] y) p ∧ S1 (fac^[t] y) (fac^[t] y') p := by
  have key : ∀ m : ℕ, ∃ t, Rm (fac^[t] y) (q + (m : Fin n)) ∧
      S1 (fac^[t] y) (fac^[t] y') (q + (m : Fin n)) := by
    intro m
    induction m with
    | zero => exact ⟨0, by simpa using hR, by simpa using hS⟩
    | succ m ih =>
      obtain ⟨t0, hR0, hS0⟩ := ih
      have he : q + ((m + 1 : ℕ) : Fin n) = q + (m : Fin n) + 1 := by push_cast; ring
      rw [he]
      by_contra H
      have hall : ∀ k, Rm (fac^[t0 + k] y) (q + (m : Fin n)) ∧
          PState (fac^[t0 + k] y) (fac^[t0 + k] y') (q + (m : Fin n)) := by
        intro k
        induction k with
        | zero => exact ⟨hR0, Or.inl hS0⟩
        | succ k ihk =>
          rcases push_iter hN y y' hy hpos hn hv (t0 + k) _ ihk.1 ihk.2 with h | h
          · exact h
          · exact (H ⟨t0 + k + 1, h⟩).elim
      obtain ⟨t, ht, h1, h2⟩ := exists_free_after y hy (q + (m : Fin n)) t0
      have hk := (hall (t - t0)).1.1
      rw [Nat.add_sub_cancel' ht] at hk
      rcases slowBlock_matched hk (by rw [card_iter y hy]; exact hy) 0 (by omega) with h | h
      · exact h1 (by simpa using h)
      · exact h2 (by simpa using h)
  obtain ⟨t, h⟩ := key (p - q).val
  rw [Fin.cast_val_eq_self, add_sub_cancel] at h
  exact ⟨t, h⟩

/-! ## TR: trains of two -/

theorem cnt1_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    cnt1 (fac^[t] w) = cnt1 w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have key : ∀ z : Finset (Fin n), 2 * z.card < n → cnt1 (fac z) = cnt1 z := by
      intro z hz
      unfold cnt1
      simp only [MMN.Q_word_fac z hz]
    rw [Function.iterate_succ_apply', key _ (by rw [card_iter w hw]; exact hw), ih]

theorem train_step (hN : N8In) (w : Finset (Fin n)) (hw : 2 * w.card < n) (hpos : 0 < w.card)
    (hn : 5 ≤ n) (hv : v1 w = 1) (hc : cnt1 w ≤ 2) (L : Fin n) (hT : Train w L) :
    Train (fac w) L ∨ Train (fac w) (L + 1) := by
  obtain ⟨-, hMove, hStay, -⟩ := hN
  have hc1 : ((v1 w : ℕ) : Fin n) = 1 := by rw [hv]; simp
  have hc2 : ((2 * v1 w : ℕ) : Fin n) = 2 := by rw [hv]; simp
  have hfw : 2 * (fac w).card < n := by rw [card_fac w hw]; exact hw
  have hdis := disjoint_fac w hw
  have nd : ∀ {a : Fin n}, a ∈ w → a ∉ fac w := fun h => Finset.disjoint_left.mp hdis h
  have e1 : ∀ a : Fin n, a + 1 + 1 = a + 2 := fun a => by ring
  have e2 : ∀ a : Fin n, a + 2 + 1 = a + 3 := fun a => by ring
  have e3 : ∀ a : Fin n, a + 2 + 2 = a + 4 := fun a => by ring
  have e4 : L + 1 + 2 = L + 3 := by ring
  have e5 : L + 1 + 3 = L + 4 := by ring
  obtain ⟨hBL, hBR, hor⟩ := hT
  have hBLv : SlowBlock w (v1 w) L := by rw [hv]; exact hBL
  have hBRv : SlowBlock w (v1 w) (L + 2) := by rw [hv]; exact hBR
  have stay1 : ∀ a, SlowBlock w (v1 w) a → ¬ (a ∈ w ∧ hY (fac w) (a + 1) = 0) →
      SlowBlock (fac w) 1 a := by
    intro a ha hnc
    have := hStay _ w hw hpos a ha (by rw [hc1]; exact hnc)
    rwa [hv] at this
  have matched1 : ∀ a b, SlowBlock (fac w) 1 a → b = a ∨ b = a + 1 → b ∉ fac w →
      b ∈ fac (fac w) := by
    intro a b ha hb hn'
    rcases hb with rfl | rfl
    · rcases slowBlock_matched ha hfw 0 (by omega) with h | h
      · exact (hn' (by simpa using h)).elim
      · simpa using h
    · rcases slowBlock_matched ha hfw 1 (by omega) with h | h
      · exact (hn' (by simpa using h)).elim
      · simpa using h
  rcases hor with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · -- both normal: same carry at `L+1` and `L+3`
    have hh : hY (fac w) (L + 3) = hY (fac w) (L + 1) := by
      have h2' : L + 1 + 1 ∉ fac w := by rw [e1]; exact nd h2
      rw [← e2, hY_succ _ hfw, ← e1, hY_succ _ hfw]
      simp [h1, h2']
    by_cases hz : hY (fac w) (L + 1) = 0
    · right
      obtain ⟨hb1, -⟩ := hMove _ w hw hpos L hBLv h0 (by rw [hc1]; exact hz)
      obtain ⟨hb3, ho⟩ := hMove _ w hw hpos (L + 2) hBRv h2 (by rw [hc1, e2, hh]; exact hz)
      rw [hc1, hv] at hb1 hb3
      rw [e2] at hb3
      have hn4 : ¬ SlowBlock w 1 (L + 4) := by
        intro h4
        have := cnt1_three w hw L (L + 2) (L + 4) hBL hBR h4
          (by simpa using shift_ne hn L 0 2 (by omega) (by omega) (by omega))
          (by simpa using shift_ne hn L 0 4 (by omega) (by omega) (by omega))
          (shift_ne hn L 2 4 (by omega) (by omega) (by omega))
        omega
      have hop := ho (by rw [hc2, hv, e3]; exact hn4)
      rw [hc1, hv, e2] at hop
      obtain ⟨-, o2, -, -⟩ := hop
      have e6 : L + 3 + 1 = L + 4 := by ring
      have o2' : L + 4 ∉ fac w := by simpa [e6] using o2 0 (by omega)
      refine ⟨hb1, by rw [e4]; exact hb3, Or.inl ⟨h1, ?_, by rw [e4]; exact h3, ?_⟩⟩
      · rw [e1]; exact matched1 (L + 1) (L + 2) hb1 (Or.inr (e1 L).symm) (fun h => nd h2 h)
      · rw [e5]; exact matched1 (L + 3) (L + 4) hb3 (Or.inr e6.symm) o2'
    · left
      have hb0 := stay1 L hBLv (fun h => hz h.2)
      have hb2 := stay1 (L + 2) hBRv (fun h => hz (by rw [← hh, ← e2]; exact h.2))
      refine ⟨hb0, hb2, Or.inr ⟨matched1 L L hb0 (Or.inl rfl) (fun h => nd h0 h), h1,
        matched1 (L + 2) (L + 2) hb2 (Or.inl rfl) (fun h => nd h2 h), h3⟩⟩
  · -- both inverted: both stay
    left
    have hb0 := stay1 L hBLv (fun h => nd h.1 h0 |>.elim)
    have hb2 := stay1 (L + 2) hBRv (fun h => nd h.1 h2 |>.elim)
    refine ⟨hb0, hb2, Or.inl ⟨h0, ?_, h2, ?_⟩⟩
    · exact matched1 L (L + 1) hb0 (Or.inr rfl) (fun h => nd h1 h)
    · rw [← e2]; exact matched1 (L + 2) (L + 2 + 1) hb2 (Or.inr rfl) (fun h => nd h3 (e2 L ▸ h))

theorem train_all (hN : N8In) (w : Finset (Fin n)) (hw : 2 * w.card < n) (hpos : 0 < w.card)
    (hn : 5 ≤ n) (hv : v1 w = 1) (hc : cnt1 w ≤ 2) (L : Fin n) (hT : Train w L) :
    ∀ t, ∃ L', Train (fac^[t] w) L' := by
  intro t
  induction t with
  | zero => exact ⟨L, hT⟩
  | succ t ih =>
    obtain ⟨L', hL'⟩ := ih
    have hct : 2 * (fac^[t] w).card < n := by rw [card_iter w hw]; exact hw
    have hc' : cnt1 (fac^[t] w) ≤ 2 := by rw [cnt1_iter w hw]; exact hc
    rcases train_step hN (fac^[t] w) hct (by rw [card_iter w hw]; exact hpos) hn
      (by rw [v1_iter w hw]; exact hv) hc' L' hL' with h | h
    · exact ⟨L', by rw [Function.iterate_succ_apply']; exact h⟩
    · exact ⟨L' + 1, by rw [Function.iterate_succ_apply']; exact h⟩

end MMN.O23
