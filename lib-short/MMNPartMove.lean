import MMNPartConjugate
namespace MMN.Part
open KneserW
private theorem gap_move (x y : List Bool) (a b : ℕ)
    (hQ : ∀ s, Q s y + (if s ≤ a then 1 else 0) = Q s x + (if s ≤ b then 1 else 0))
    (s : ℕ) :
    gap y s + (if s = a then 1 else 0) = gap x s + (if s = b then 1 else 0) := by
  have := hQ s; have := hQ (s + 1); have := Q_step_le x s; have := Q_step_le y s
  grind [gap]
private theorem Vl_count_succ_add_gap (w : List Bool)
    (hw : ∀ s, gap w (s + 1) ≤ gap w s) (s : ℕ) :
    (Vl w).count (s + 1) + gap w (s + 1) = gap w s := by
  simpa only [Vl_count_gt w hw] using count_succ_add_count_gt (Vl w) s
private theorem mv_count_gt (V : List ℕ) (hV : ∀ v ∈ V, 0 < v)
    (a b s : ℕ) (ha : a + 1 ∈ V) (hb : b = 0 ∨ b ∈ V.erase (a + 1)) :
    (mv V a b).countP (fun v => decide (s < v)) + (if s = a then 1 else 0) =
      V.countP (fun v => decide (s < v)) + (if s = b then 1 else 0) := by
  have h₁ := (List.perm_cons_erase ha).countP_eq (fun v => decide (s < v))
  have h₂ : (V.erase (a + 1)).countP (fun v => decide (s < v)) = ((V.erase (a + 1)).erase b).countP (fun v => decide (s < v)) + (if s < b then 1 else 0) := by
    rcases hb with rfl | hb
    · rw [List.erase_of_not_mem fun hm => (hV 0 (List.mem_of_mem_erase hm)).false]; simp
    · simpa [List.countP_cons] using (List.perm_cons_erase hb).countP_eq (fun v => decide (s < v))
  grind [mv, List.countP_filter, List.countP_cons]
theorem Vl_move (x y : List Bool) (a b : ℕ) (hab : a ≠ b) (hlen : x.length = y.length)
    (hx : ∀ s, gap x (s + 1) ≤ gap x s) (hy : ∀ s, gap y (s + 1) ≤ gap y s)
    (hQ : ∀ s, Q s y + (if s ≤ a then 1 else 0) = Q s x + (if s ≤ b then 1 else 0)) :
    a + 1 ∈ Vl x ∧ (b = 0 ∨ b ∈ (Vl x).erase (a + 1)) ∧ (Vl y).Perm (mv (Vl x) a b) := by
  have hgap := gap_move x y a b hQ
  have ha : a + 1 ∈ Vl x := by
    have := hgap a; have := hgap (a + 1); have := hy a; have := Vl_count_succ_add_gap x hx a
    grind
  have hb : b = 0 ∨ b ∈ (Vl x).erase (a + 1) := by
    rcases b with _ | c
    · exact .inl rfl
    refine .inr (List.count_pos_iff.mp ?_)
    have := hgap c; have := hgap (c + 1); have := hy c; have := Vl_count_succ_add_gap x hx c
    grind
  have hposx : 0 < x.length := by grind [Vl]
  refine ⟨ha, hb, perm_of_count_gt (Vl_pos y (hlen ▸ hposx)) (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2) fun s => ?_⟩
  have hm := mv_count_gt (Vl x) (Vl_pos x hposx) a b s ha hb
  have h := hgap s
  rw [Vl_count_gt y hy s]
  rw [Vl_count_gt x hx s] at hm
  omega
end MMN.Part
