import O23Defs
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem slowBlock_matched {w : Finset (Fin n)} {a : ℕ} {s : Fin n} (hs : SlowBlock w a s)
    (hw : 2 * w.card < n) (j : ℕ) (hj : j < 2 * a) : s + (j : Fin n) ∈ w ∨ s + (j : Fin n) ∈ fac w := by
  obtain ⟨g, hg, -, hA, hB⟩ := hs
  refine ((MMN.Glider.gliders_partition w hw).2 _).mp (List.mem_flatMap.mpr ⟨g, hg, ?_⟩)
  rw [List.mem_append, hA, hB, List.mem_map, List.mem_map]
  by_cases hja : j < a
  · exact Or.inl ⟨j, List.mem_range.mpr hja, rfl⟩
  · exact Or.inr ⟨j - a, List.mem_range.mpr (by omega), by rw [Nat.add_sub_cancel' (by omega)]⟩
theorem sbm {w : Finset (Fin n)} {s : Fin n} (hb : SlowBlock w 1 s) (hw : 2 * w.card < n) :
    (s ∉ w → s ∈ fac w) ∧ (s + 1 ∉ w → s + 1 ∈ fac w) :=
  ⟨fun h => by simpa using (slowBlock_matched hb hw 0 (by omega)).resolve_left (by simpa using h),
    fun h => by simpa using (slowBlock_matched hb hw 1 (by omega)).resolve_left (by simpa using h)⟩
theorem slowBlock_one_overlap {w : Finset (Fin n)} {s : Fin n} (hw : 2 * w.card < n) (hn : 5 ≤ n)
    (h : SlowBlock w 1 s) (h' : SlowBlock w 1 (s + 1)) : False := by
  obtain ⟨g, hg, -, hA, hB⟩ := h
  obtain ⟨g', hg', -, hA', -⟩ := h'
  simp at hA hB hA'
  have hd := (List.nodup_flatMap.mp (MMN.Glider.gliders_partition w hw).1).2
  haveI : Std.Symm (Function.onFun List.Disjoint fun g : MMN.Glider.GlV n => g.A ++ g.B) :=
    ⟨fun _ _ h => h.symm⟩
  refine List.disjoint_left.mp (hd.forall hg hg' fun he => ?_ :
    List.Disjoint (g.A ++ g.B) (g'.A ++ g'.B)) (show s + 1 ∈ g.A ++ g.B by simp [hB])
    (show s + 1 ∈ g'.A ++ g'.B by simp [hA'])
  rw [he, hA'] at hA
  exact (shifts hn s).1 (List.head_eq_of_cons_eq hA).symm
theorem Q_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t s : ℕ) :
    Q s (MMN.word (fac^[t] w)) = Q s (MMN.word w) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', MMN.Q_word_fac _ (iter_lt hw t), ih]
theorem cnt1_ge (w : Finset (Fin n)) (hw : 2 * w.card < n) (l : List (Fin n)) (hl : l.Nodup)
    (h : ∀ t ∈ l, SlowBlock w 1 t) : l.length ≤ cnt1 w := by
  have h0 := MMN.Glider.gliders_VW w hw 0
  have h1 := MMN.Glider.gliders_VW w hw 1
  have split : ∀ L : List (MMN.Glider.GlV n), (L.filter fun g => decide (0 < g.speed)).length =
      (L.filter fun g => decide (1 < g.speed)).length +
        (L.filter fun g => decide (g.speed = 1)).length := by
    intro L
    induction L with
    | nil => rfl
    | cons g L ih => simp only [List.filter_cons]; split_ifs <;> simp_all <;> omega
  have := (hl.map (Option.some_injective _)).length_le_of_subset
    (l₂ := ((MMN.Glider.gliders w).filter fun g => decide (g.speed = 1)).map fun g => g.A.head?)
    fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨g, hg, hs, hA, -⟩ := h t ht
      exact List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simp [hs]⟩, by simp [hA]⟩
  have := split (MMN.Glider.gliders w)
  simp only [List.length_map] at *
  simp only [cnt1, Nat.reduceAdd] at h0 h1 ⊢
  omega
theorem cnt1_three (w : Finset (Fin n)) (hw : 2 * w.card < n) (a b c : Fin n)
    (ha : SlowBlock w 1 a) (hb : SlowBlock w 1 b) (hc : SlowBlock w 1 c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ cnt1 w :=
  cnt1_ge w hw [a, b, c] (by simp [*]) (by simp [*])
theorem push_step (hN : N8In) (w w' : Finset (Fin n)) (hw : 2 * w.card < n) (hpos : 0 < w.card)
    (hn : 5 ≤ n) (hv : v1 w = 1) (s : Fin n) (hR : Rm w s) (hP : PState w w' s) :
    (Rm (fac w) s ∧ PState (fac w) (fac w') s) ∨
      (Rm (fac w) (s + 1) ∧ S1 (fac w) (fac w') (s + 1)) := by
  obtain ⟨-, hM, hS, hP'⟩ := hN
  have e11 : s + 1 + 1 = s + 2 := by ring
  have hfw : 2 * (fac w).card < n := by rwa [card_fac w hw]
  have nd := Finset.disjoint_left.mp (disjoint_fac w hw)
  obtain ⟨hB, hR2⟩ := hR
  have hM := hM _ w hw hpos s
  have hS := hS _ w hw hpos s
  have hP' := hP' _ w hw hpos (s + 2)
  simp only [hv, Nat.cast_one, mul_one, Nat.cast_ofNat] at hM hS hP'
  have stay : SlowBlock (fac w) 1 s → Rm (fac w) s := fun hb => ⟨hb, fun h3 => by
    obtain ⟨u, hu, rfl | he⟩ := hP' h3
    · exact hR2 hu
    · rw [← e11, add_left_inj] at he
      subst he
      exact slowBlock_one_overlap hw hn hB hu⟩
  obtain ⟨h0, h1, h2f, hf⟩ | ⟨h0, h1, h2, hh, rfl⟩ : (s ∈ w ∧ s + 1 ∉ w ∧ s + 2 ∉ fac w ∧
      fac w' = sw (s + 1) (fac w)) ∨ S2 w w' s := by
    rcases hP with ⟨h0, h1, h2, h2f, rfl⟩ | h | ⟨h0, h1, h2, rfl⟩
    · exact Or.inl ⟨h0, h1, h2f, fac_sw_open w hw hn s h0 h1 h2 h2f⟩
    · exact Or.inr h
    · exact Or.inl ⟨h0, h1, nd h2, fac_sw_valley w hw hn _ (adjacent_ten w s h0 h1) (by rwa [e11])⟩
  · by_cases hc : hY (fac w) (s + 1) = 0
    · obtain ⟨hb, ho⟩ := hM hB h0 hc
      obtain ⟨o1, o2, o3, o4⟩ := ho hR2
      simp at o1 o2 o3 o4
      rw [hf]
      exact Or.inr ⟨⟨hb, fun h3 => o4 ((sbm h3 hfw).1 o3)⟩, o1, o2, o3, o4, rfl⟩
    · exact Or.inl ⟨stay (hS hB fun h => hc h.2), Or.inr (Or.inl ⟨nd h0, adjacent_ten w s h0 h1,
        h2f, Nat.pos_of_ne_zero hc, hf⟩)⟩
  · refine Or.inl ⟨stay (hS hB fun h => h0 h.1), Or.inr (Or.inr ⟨(sbm hB hw).1 h0, nd h1, ?_,
      fac_sw_high w hw hn _ h1 (by rwa [e11]) hh⟩)⟩
    rw [mem_fac_iff w hw, ← e11, hY_succ w hw]
    simp [h1, e11, h2]
theorem v1_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) : v1 (fac^[t] w) = v1 w := by
  unfold v1 nu
  simp only [Q_iter w hw]
theorem push_iter (hN : N8In) (y y' : Finset (Fin n)) (hy : 2 * y.card < n) (hpos : 0 < y.card)
    (hn : 5 ≤ n) (hv : v1 y = 1) (t : ℕ) (s : Fin n) (hR : Rm (fac^[t] y) s)
    (hP : PState (fac^[t] y) (fac^[t] y') s) :
    (Rm (fac^[t + 1] y) s ∧ PState (fac^[t + 1] y) (fac^[t + 1] y') s) ∨
      (Rm (fac^[t + 1] y) (s + 1) ∧ S1 (fac^[t + 1] y) (fac^[t + 1] y') (s + 1)) := by
  simpa only [Function.iterate_succ_apply'] using push_step hN _ _ (iter_lt hy t)
    (by rwa [card_iter y hy]) hn (by rwa [v1_iter y hy]) s hR hP
theorem push_all (hN : N8In) (y y' : Finset (Fin n)) (hy : 2 * y.card < n) (hpos : 0 < y.card)
    (hn : 5 ≤ n) (hv : v1 y = 1) (q : Fin n) (hR : Rm y q) (hS : S1 y y' q) :
    ∀ t, ∃ s, Rm (fac^[t] y) s ∧ PState (fac^[t] y) (fac^[t] y') s := by
  intro t
  induction t with
  | zero => exact ⟨q, hR, Or.inl hS⟩
  | succ t ih =>
    obtain ⟨s, hRs, hPs⟩ := ih
    exact (push_iter hN y y' hy hpos hn hv t s hRs hPs).elim (⟨s, ·⟩) fun h => ⟨s + 1, h.1, Or.inl h.2⟩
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
      rw [Nat.cast_succ, ← add_assoc]
      by_contra H
      have hall : ∀ k, Rm (fac^[t0 + k] y) (q + (m : Fin n)) ∧
          PState (fac^[t0 + k] y) (fac^[t0 + k] y') (q + (m : Fin n)) := by
        intro k
        induction k with
        | zero => exact ⟨hR0, Or.inl hS0⟩
        | succ k ihk =>
          exact (push_iter hN y y' hy hpos hn hv _ _ ihk.1 ihk.2).resolve_right fun h => H ⟨_, h⟩
      obtain ⟨t, ht, h1, h2⟩ := exists_free_after y hy (q + (m : Fin n)) t0
      have hk := (hall (t - t0)).1.1
      rw [Nat.add_sub_cancel' ht] at hk
      exact h2 ((sbm hk (iter_lt hy t)).1 h1)
  simpa using key (p - q).val
theorem cnt1_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    cnt1 (fac^[t] w) = cnt1 w := by
  simp only [cnt1, Q_iter w hw]
theorem train_step (hN : N8In) (w : Finset (Fin n)) (hw : 2 * w.card < n) (hpos : 0 < w.card)
    (hn : 5 ≤ n) (hv : v1 w = 1) (hc : cnt1 w ≤ 2) (L : Fin n) (hT : Train w L) :
    Train (fac w) L ∨ Train (fac w) (L + 1) := by
  obtain ⟨-, hM, hS, -⟩ := hN
  have hfw : 2 * (fac w).card < n := by rwa [card_fac w hw]
  have nd := Finset.disjoint_left.mp (disjoint_fac w hw)
  have e1 : ∀ a : Fin n, a + 1 + 1 = a + 2 := fun a => by ring
  have e2 : ∀ a : Fin n, a + 2 + 1 = a + 3 := fun a => by ring
  have e4 : L + 1 + 2 = L + 3 := by ring
  have hM := fun a => hM _ w hw hpos a
  have hS := fun a => hS _ w hw hpos a
  simp only [hv, Nat.cast_one, mul_one, Nat.cast_ofNat] at hM hS
  obtain ⟨hBL, hBR, ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩⟩ := hT
  · have hh : hY (fac w) (L + 3) = hY (fac w) (L + 1) := by
      rw [← e2, hY_succ _ hfw, ← e1, hY_succ _ hfw]
      simp [h1, e1, nd h2]
    by_cases hz : hY (fac w) (L + 1) = 0
    · obtain ⟨hb1, -⟩ := hM L hBL h0 hz
      obtain ⟨hb3, ho⟩ := hM (L + 2) hBR h2 (by rwa [e2, hh])
      obtain ⟨-, o2, -, -⟩ := ho fun h4 => by
        have := cnt1_three w hw L (L + 2) (L + 4) hBL hBR
          (by rwa [show L + 2 + 2 = L + 4 by ring] at h4)
          (by simpa using shift_ne hn L 0 2 (by omega) (by omega) (by omega))
          (by simpa using shift_ne hn L 0 4 (by omega) (by omega) (by omega))
          (shift_ne hn L 2 4 (by omega) (by omega) (by omega))
        omega
      rw [e2] at hb3 o2
      refine Or.inr ⟨hb1, by rwa [e4], Or.inl ⟨h1, (sbm hb1 hfw).2 (by rw [e1]; exact nd h2),
        by rwa [e4], ?_⟩⟩
      rw [show L + 1 + 3 = L + 3 + 1 by ring]
      exact (sbm hb3 hfw).2 (by simpa using o2 0 one_pos)
    · have hb0 := hS L hBL fun h => hz h.2
      have hb2 := hS (L + 2) hBR fun h => hz (by rw [← hh, ← e2]; exact h.2)
      exact Or.inl ⟨hb0, hb2, Or.inr ⟨(sbm hb0 hfw).1 (nd h0), h1, (sbm hb2 hfw).1 (nd h2), h3⟩⟩
  · have hb0 := hS L hBL fun h => nd h.1 h0
    have hb2 := hS (L + 2) hBR fun h => nd h.1 h2
    refine Or.inl ⟨hb0, hb2, Or.inl ⟨h0, (sbm hb0 hfw).2 (nd h1), h2, ?_⟩⟩
    rw [← e2]
    exact (sbm hb2 hfw).2 (by rw [e2]; exact nd h3)
theorem train_all (hN : N8In) (w : Finset (Fin n)) (hw : 2 * w.card < n) (hpos : 0 < w.card)
    (hn : 5 ≤ n) (hv : v1 w = 1) (hc : cnt1 w ≤ 2) (L : Fin n) (hT : Train w L) :
    ∀ t, ∃ L', Train (fac^[t] w) L' := by
  intro t
  induction t with
  | zero => exact ⟨L, hT⟩
  | succ t ih =>
    obtain ⟨L', hL'⟩ := ih
    rw [Function.iterate_succ_apply']
    exact (train_step hN _ (iter_lt hw t) (by rwa [card_iter w hw]) hn (by rwa [v1_iter w hw])
      (by rwa [cnt1_iter w hw]) L' hL').elim (⟨_, ·⟩) (⟨_, ·⟩)
end MMN.O23
