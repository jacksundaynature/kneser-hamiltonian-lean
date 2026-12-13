import MMNRulesSpeeds
import MMNRulesMountain

/-! The least and third least speed bound the heights of displayed blocks. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem asc_mem (V : List ℕ) (v : ℕ) : v ∈ asc V ↔ v ∈ V := by simp [asc]

theorem vv_min_le_mem (x : Finset (Fin n)) (hx : 2 * x.card < n) (hnu : 0 < nuV x)
    (v : ℕ) (hv : v ∈ Vl (MMN.word x)) : vv x 1 ≤ v := by
  have he := asc_vv x hx 0 hnu
  have hm := (asc_mem _ _).mpr hv
  have hp : (asc (Vl (MMN.word x))).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  cases hh : asc (Vl (MMN.word x)) with
  | nil => simp [hh] at hm
  | cons a as =>
    rw [hh] at he hp hm
    simp only [List.getD_cons_zero, Nat.zero_add] at he
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have hh := (List.pairwise_cons.mp hp).1 v hm
      omega

theorem gap_below_min (x : Finset (Fin n)) (hx : 2 * x.card < n) (hnu : 0 < nuV x)
    (s : ℕ) (hs : s < vv x 1) : gap (MMN.word x) s = nuV x := by
  rw [← Vl_count_gt _ (gap_antitone x hx)]
  have hh : (Vl (MMN.word x)).countP (fun v => decide (s < v)) = (Vl (MMN.word x)).length := by
    apply List.countP_eq_length.mpr
    intro v hv
    simp only [decide_eq_true_eq]
    have := vv_min_le_mem x hx hnu v hv
    omega
  simpa only [Vl_length, nuV] using hh

/-- Strict separation between the second and third speeds leaves exactly two small entries. -/
theorem gap_before_third (x : Finset (Fin n)) (hx : 2 * x.card < n) (hv : V23 x) :
    gap (MMN.word x) (vv x 3 - 1) + 2 = nuV x := by
  have hn := hv.1
  have hlen : (asc (Vl (MMN.word x))).length = nuV x := by simp [asc, nuV]
  have h2 := asc_vv x hx 1 (by omega)
  have h3 := asc_vv x hx 2 (by omega)
  have hp : (asc (Vl (MMN.word x))).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have hc := List.Perm.countP_eq (fun v => decide (vv x 3 - 1 < v))
    (List.mergeSort_perm (Vl (MMN.word x)) (fun a b => decide (a ≤ b)))
  change (asc (Vl (MMN.word x))).countP _ = _ at hc
  cases he : asc (Vl (MMN.word x)) with
  | nil => simp [he] at hlen; omega
  | cons a as =>
    cases as with
    | nil => simp [he] at hlen; omega
    | cons b bs =>
      cases bs with
      | nil => simp [he] at hlen; omega
      | cons c cs =>
        simp only [he, List.getD_cons_succ, List.getD_cons_zero] at h2 h3
        change b = vv x 2 at h2
        change c = vv x 3 at h3
        rw [he] at hp hlen hc
        have hab : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
        have hct : ∀ d ∈ cs, c ≤ d := (List.pairwise_cons.mp
          (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1
        have hbc : b < c := by simpa [← h2, ← h3] using hv.2
        have hfilter : cs.countP (fun v => decide (vv x 3 - 1 < v)) = cs.length := by
          apply List.countP_eq_length.mpr
          intro v hm
          have := hct v hm
          simp only [decide_eq_true_eq]
          omega
        have ha0 : ¬ (vv x 3 - 1 < a) := by omega
        have hb0 : ¬ (vv x 3 - 1 < b) := by omega
        have hc1 : vv x 3 - 1 < c := by omega
        simp only [List.countP_cons, ha0, hb0, hc1, decide_false, decide_true,
          Bool.false_eq_true, Bool.true_eq, ↓reduceIte, hfilter] at hc
        rw [Vl_count_gt _ (gap_antitone x hx)] at hc
        simp only [List.length_cons] at hlen
        omega

/-- Isolate a displayed block from the rest of the count formula. -/
theorem gap_add_formula (x : Finset (Fin n)) (A B : List Sym)
    (hQ : ∀ s, Q s (MMN.word x) = SQ s A + SQ s B) (s : ℕ) :
    gap (MMN.word x) s = SG s A + SG s B := by
  have ha := SQ_step_le s A
  have hb := SQ_step_le s B
  simp only [gap, hQ, SG]
  omega

theorem height_at_least_min (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (w : List Bool) (hw : Dp w) (R : List Sym) (hR : Good R)
    (hQ : ∀ s, Q s (MMN.word x) = MMN.bq s w + SQ s R) : vv x 1 ≤ hgt w := by
  have hg (s : ℕ) : gap (MMN.word x) s = SG s (dk w) + SG s R :=
    gap_add_formula x (dk w) R (by simpa only [SQ_dk] using hQ) s
  have hp : 0 < SG 0 (dk w) := by simpa only [SG, SQ_dk] using bq_first_drop w hw
  have hnu : 0 < nuV x := by have := hg 0; change 0 < gap (MMN.word x) 0; omega
  by_contra hh
  have hsmall := gap_below_min x hx hnu (hgt w) (by omega)
  have hz : SG (hgt w) (dk w) = 0 := by
    simp only [SG, SQ_dk, bq_zero_of_height_le w hw.1 (hgt w) le_rfl, Nat.zero_sub]
  have hm := SG_antitone R hR (show 0 ≤ hgt w by omega)
  change SG (hgt w) R ≤ SG 0 R at hm
  have h0 := hg 0
  have h1 := hg (hgt w)
  change gap (MMN.word x) (hgt w) = gap (MMN.word x) 0 at hsmall
  omega

end MMN.Rules
