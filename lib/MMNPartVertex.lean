import MMNPartVertexDefs
import MMNPartBlocks
import MMNPartConjugate

namespace MMN.Part
open KneserW KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem gap_antitone (x : Finset (Fin n)) (hx : 2 * x.card < n) (s : ℕ) :
    gap (MMN.word x) (s + 1) ≤ gap (MMN.word x) s := by
  unfold gap
  rw [← MMN.Glider.gliders_VW x hx (s+1), ← MMN.Glider.gliders_VW x hx s]
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  intro g _ hg
  omega

theorem count_word (x : Finset (Fin n)) : (MMN.word x).count true = x.card := by
  rw [MMN.word, List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  have he : ((List.finRange n).toFinset.filter (fun j => j ∈ x)).card =
      (List.finRange n).countP (fun j => decide (j ∈ x)) :=
    (List.nodup_finRange n).card_eq_countP
  simpa [Function.comp_def] using he.symm

theorem block_length_le (Ds : List (List Bool)) (D : List Bool) (hD : D ∈ Ds) :
    D.length ≤ (xU Ds).length := by
  induction Ds with
  | nil => simp at hD
  | cons E Ds ih =>
    rw [MMN.xU_cons]
    simp only [List.length_cons, List.length_append]
    rcases List.mem_cons.mp hD with rfl | hD
    · omega
    · have := ih hD; omega

theorem Q_word_length (x : Finset (Fin n)) (hx : 2*x.card < n) : Q n (MMN.word x) = 0 := by
  obtain ⟨c, hcx, hcf⟩ := MMN.exists_unmatched x hx
  obtain ⟨Ds, hne, hD, hcut, _⟩ := MMN.cut_exists x hx c hcx hcf
  have hl : (xU Ds).length = n := by rw [← hcut]; simp [MMN.word]
  have hrot : Q n (MMN.word x) = Q n (xU Ds) := by
    rw [← hcut]
    exact Q_isRotated n ⟨c.val, rfl⟩
  rw [hrot, Q_xU n Ds hne hD]
  apply List.sum_eq_zero_iff.mpr
  intro a ha
  obtain ⟨D, hmem, rfl⟩ := List.mem_map.mp ha
  have hb := block_length_le Ds D hmem
  have hz := MMN.Glider.iterate_r10_empty D (hD D hmem) n
    (le_trans (maxH_le_length D) (by omega))
  rw [hz]
  rfl

theorem sum_gap_add (w : List Bool) (N : ℕ) :
    ((List.range N).map (gap w)).sum + Q N w = Q 0 w := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hm := Q_step_le w N
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil]
    unfold gap
    unfold gap at ih
    omega

/-- Count the same finite set of pairs by rows and by columns. -/
theorem sum_filter_swap {α β : Type*} (A : List α) (B : List β) (p : α → β → Bool) :
    (A.map fun a => (B.filter (p a)).length).sum =
      (B.map fun b => (A.filter fun a => p a b).length).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    clear ih
    induction B with
    | nil => simp
    | cons b B ihB =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons] at *
      cases hp : p a b <;> simp [hp] at * <;> omega

theorem sum_Vl_eq_sum_gap (w : List Bool) (hw : ∀ s, gap w (s+1) ≤ gap w s) :
    (Vl w).sum = ((List.range w.length).map (gap w)).sum := by
  rw [Vl, sum_filter_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [filter_range_lt, List.length_range,
    Nat.min_eq_right ((antitone_nat_of_succ_le hw) (Nat.zero_le s))]

theorem isPart_psiX (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    psiX x = Vl (MMN.word x) ∧ IsPart x.card (psiX x) := by
  have hs := Vl_pairwise (MMN.word x)
  have he : psiX x = Vl (MMN.word x) := List.mergeSort_eq_self (r := (· ≥ ·)) hs
  refine ⟨he, ?_⟩
  rw [he]
  refine ⟨hs, Vl_pos (MMN.word x) (by simpa [MMN.word] using Nat.pos_of_ne_zero (NeZero.ne n)), ?_⟩
  rw [sum_Vl_eq_sum_gap _ (gap_antitone x hx)]
  have hh := sum_gap_add (MMN.word x) n
  rw [Q_word_length x hx, Nat.add_zero] at hh
  simpa [MMN.word, Q] using hh.trans (count_word x)

#print axioms gap_antitone
#print axioms isPart_psiX
end MMN.Part
