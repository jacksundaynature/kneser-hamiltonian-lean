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
  exact (List.monotone_filter_right _ fun g h => by simp at h ⊢; omega).length_le
theorem count_word (x : Finset (Fin n)) : (MMN.word x).count true = x.card := by
  rw [MMN.word, List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  have he : ((List.finRange n).toFinset.filter (fun j => j ∈ x)).card =
      (List.finRange n).countP (fun j => decide (j ∈ x)) :=
    (List.nodup_finRange n).card_eq_countP
  aesop
theorem block_length_le (Ds : List (List Bool)) (D : List Bool) (hD : D ∈ Ds) :
    D.length ≤ (xU Ds).length := by
  induction Ds <;> grind [MMN.xU_cons]
theorem sum_gap_add (w : List Bool) (N : ℕ) :
    ((List.range N).map (gap w)).sum + Q N w = Q 0 w := by
  induction N with
  | zero => simp
  | succ N ih => have := Q_step_le w N; simp [List.range_succ, gap] at *; omega
theorem sum_filter_swap {α β : Type*} (A : List α) (B : List β) (p : α → β → Bool) :
    (A.map fun a => (B.filter (p a)).length).sum =
      (B.map fun b => (A.filter fun a => p a b).length).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp_all
    clear ih
    induction B with
    | nil => simp
    | cons b B ihB => cases hp : p a b <;> simp_all [List.filter_cons] <;> omega
theorem isPart_psiX (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    psiX x = Vl (MMN.word x) ∧ IsPart x.card (psiX x) := by
  have hs := Vl_pairwise (MMN.word x)
  have he : psiX x = Vl (MMN.word x) := List.mergeSort_eq_self (r := (· ≥ ·)) hs
  have hh := sum_gap_add (MMN.word x) n
  have hz : Q n (MMN.word x) = 0 := by
    obtain ⟨c, hcx, hcf⟩ := MMN.exists_unmatched x hx
    obtain ⟨Ds, hne, hD, hcut, _⟩ := MMN.cut_exists x hx c hcx hcf
    have hl : (xU Ds).length = n := by rw [← hcut]; simp [MMN.word]
    rw [show Q n (MMN.word x) = Q n (xU Ds) by rw [← hcut]; exact Q_isRotated n ⟨c.val, rfl⟩, Q_xU n Ds hne hD]
    refine List.sum_eq_zero_iff.mpr fun a ha => ?_
    obtain ⟨D, hmem, rfl⟩ := List.mem_map.mp ha
    rw [MMN.Glider.iterate_r10_empty D (hD D hmem) n ((maxH_le_length D).trans (by have := block_length_le Ds D hmem; omega))]
    rfl
  rw [hz, Nat.add_zero] at hh
  refine ⟨he, he ▸ ⟨hs, Vl_pos _ (by simpa [MMN.word] using NeZero.pos n), ?_⟩⟩
  rw [Vl, sum_filter_swap, List.map_congr_left (g := gap (MMN.word x)) fun s _ => by
    have := antitone_nat_of_succ_le (gap_antitone x hx) (Nat.zero_le s); simp [filter_range_lt]; omega]
  simpa [MMN.word, Q] using hh.trans (count_word x)
end MMN.Part
