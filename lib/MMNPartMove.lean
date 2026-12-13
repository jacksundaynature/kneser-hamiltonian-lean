import MMNPartConjugate

namespace MMN.Part

open KneserW

private theorem gap_move (x y : List Bool) (a b : ℕ)
    (hQ : ∀ s, Q s y + (if s ≤ a then 1 else 0) = Q s x + (if s ≤ b then 1 else 0))
    (s : ℕ) :
    gap y s + (if s = a then 1 else 0) = gap x s + (if s = b then 1 else 0) := by
  have cutoff (t : ℕ) :
      (if s ≤ t then 1 else 0) =
        (if s + 1 ≤ t then 1 else 0) + (if s = t then 1 else 0) := by
    split_ifs <;> omega
  have h := hQ s
  rw [cutoff a, cutoff b] at h
  have hs := hQ (s + 1)
  have hx := Q_step_le x s
  have hy := Q_step_le y s
  unfold gap
  omega

private theorem Vl_count_succ_add_gap (w : List Bool)
    (hw : ∀ s, gap w (s + 1) ≤ gap w s) (s : ℕ) :
    (Vl w).count (s + 1) + gap w (s + 1) = gap w s := by
  simpa only [Vl_count_gt w hw] using count_succ_add_count_gt (Vl w) s

private theorem mv_count_gt (V : List ℕ) (hV : ∀ v ∈ V, 0 < v)
    (a b s : ℕ) (ha : a + 1 ∈ V) (hb : b = 0 ∨ b ∈ V.erase (a + 1)) :
    (mv V a b).countP (fun v => decide (s < v)) + (if s = a then 1 else 0) =
      V.countP (fun v => decide (s < v)) + (if s = b then 1 else 0) := by
  let p : ℕ → Bool := fun v => decide (s < v)
  change (mv V a b).countP p + (if s = a then 1 else 0) =
    V.countP p + (if s = b then 1 else 0)
  have h₁ : V.countP p = (V.erase (a + 1)).countP p + (if s < a + 1 then 1 else 0) := by
    simpa only [List.countP_cons, p, decide_eq_true_eq] using (List.perm_cons_erase ha).countP_eq p
  have h₂ :
      (V.erase (a + 1)).countP p =
        ((V.erase (a + 1)).erase b).countP p + (if s < b then 1 else 0) := by
    rcases hb with rfl | hb
    · have hz : 0 ∉ V.erase (a + 1) := by
        intro hm
        exact (Nat.lt_irrefl 0) (hV 0 (List.mem_of_mem_erase hm))
      rw [List.erase_of_not_mem hz]
      simp
    · simpa only [List.countP_cons, p, decide_eq_true_eq] using (List.perm_cons_erase hb).countP_eq p
  have hmv :
      (mv V a b).countP p = ((V.erase (a + 1)).erase b).countP p +
        ((if s < b + 1 then 1 else 0) + (if s < a then 1 else 0)) := by
    rw [mv, List.countP_filter]
    have hp : (fun v => p v && decide (0 < v)) = p := by
      funext v
      apply Bool.eq_iff_iff.mpr
      simp only [p, Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [hp, List.countP_append]
    simp [List.countP_cons, p]
  have step (t : ℕ) :
      (if s < t + 1 then 1 else 0) = (if s < t then 1 else 0) + (if s = t then 1 else 0) := by
    split_ifs <;> omega
  rw [step a] at h₁
  rw [hmv, step b]
  omega

/-- A change at two gap levels moves one unit between the corresponding speeds. -/
theorem Vl_move (x y : List Bool) (a b : ℕ) (hab : a ≠ b) (hlen : x.length = y.length)
    (hx : ∀ s, gap x (s + 1) ≤ gap x s) (hy : ∀ s, gap y (s + 1) ≤ gap y s)
    (hQ : ∀ s, Q s y + (if s ≤ a then 1 else 0) = Q s x + (if s ≤ b then 1 else 0)) :
    a + 1 ∈ Vl x ∧ (b = 0 ∨ b ∈ (Vl x).erase (a + 1)) ∧ (Vl y).Perm (mv (Vl x) a b) := by
  have hgap := gap_move x y a b hQ
  have ha : a + 1 ∈ Vl x := by
    have h₁ := hgap a
    have h₂ := hgap (a + 1)
    have h₃ := hy a
    have h₄ := Vl_count_succ_add_gap x hx a
    simp [hab] at h₁
    rw [if_neg (by omega : a + 1 ≠ a), Nat.add_zero] at h₂
    apply List.count_pos_iff.mp
    split at h₂ <;> omega
  have hb : b = 0 ∨ b ∈ (Vl x).erase (a + 1) := by
    cases b with
    | zero => exact Or.inl rfl
    | succ c =>
        right
        have h₁ := hgap c
        have h₂ := hgap (c + 1)
        have h₃ := hy c
        have h₄ := Vl_count_succ_add_gap x hx c
        rw [if_neg (by omega : c ≠ c + 1), Nat.add_zero] at h₁
        simp [hab.symm] at h₂
        apply List.count_pos_iff.mp
        simp only [List.count_erase, beq_iff_eq]
        split_ifs at h₁ ⊢ <;> omega
  have hposx : 0 < x.length := by
    by_contra! h
    have hzero := gap_eq_zero_of_length_le x 0 h
    simp [Vl, hzero] at ha
  have hposy : 0 < y.length := hlen ▸ hposx
  refine ⟨ha, hb, perm_of_count_gt (Vl_pos y hposy) ?_ ?_⟩
  · intro v hv
    exact decide_eq_true_eq.mp (List.mem_filter.mp hv).2
  · intro s
    rw [Vl_count_gt y hy s]
    have hm := mv_count_gt (Vl x) (Vl_pos x hposx) a b s ha hb
    rw [Vl_count_gt x hx s] at hm
    have h := hgap s
    omega

#print axioms Vl_move

end MMN.Part
