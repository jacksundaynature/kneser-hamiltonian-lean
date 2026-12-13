import MMNRulesThird
import MMNRulesSinglePeak

/-! The exceptional one-glider receiver in rule 5. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem mem_below_third (x : Finset (Fin n)) (hx : 2 * x.card < n) (hv : V23 x)
    (v : ℕ) (hm : v ∈ Vl (MMN.word x)) (hlo : v ≠ vv x 1) (hhi : v < vv x 3) :
    v = vv x 2 := by
  have hn := hv.1
  have hlen : (asc (Vl (MMN.word x))).length = nuV x := by simp [asc, nuV]
  have h1 := asc_vv x hx 0 (by omega)
  have h2 := asc_vv x hx 1 (by omega)
  have h3 := asc_vv x hx 2 (by omega)
  have hp : (asc (Vl (MMN.word x))).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have hm' := (asc_mem _ _).mpr hm
  cases he : asc (Vl (MMN.word x)) with
  | nil => simp [he] at hlen; omega
  | cons a as =>
    cases as with
    | nil => simp [he] at hlen; omega
    | cons b bs =>
      cases bs with
      | nil => simp [he] at hlen; omega
      | cons c cs =>
        simp only [he, List.getD_cons_succ, List.getD_cons_zero] at h1 h2 h3
        change a = vv x 1 at h1
        change b = vv x 2 at h2
        change c = vv x 3 at h3
        rw [he] at hp hm'
        have hct : ∀ d ∈ cs, c ≤ d := (List.pairwise_cons.mp
          (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1
        simp only [List.mem_cons] at hm'
        rcases hm' with h | h | h | h
        · omega
        · omega
        · omega
        · have := hct v h; omega

/-- Below the third speed, the receiver can contribute only one first-round deletion. -/
theorem low_receiver_one_peak (x : Finset (Fin n)) (hx : 2 * x.card < n) (hv : V23 x)
    (w : List Bool) (hw : Dp w) (R : List Sym) (hR : Good R)
    (hQ : ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb 1) + SQ s R)
    (hlt : hgt w < vv x 3) : MMN.bq 0 w - MMN.bq 1 w = 1 := by
  have hg (s : ℕ) : gap (MMN.word x) s = SG s (dk w) + SG s (dk (bb 1)) + SG s R := by
    have hh := gap_add_formula x (dk w) (dk (bb 1) ++ R)
      (by intro s; rw [SQ_append _ _ _ (good_dk _ (dyck_bb 1)), SQ_dk];
          simpa only [SQ_dk, Nat.add_assoc] using hQ s) s
    rw [SG_append _ _ _ (good_dk _ (dyck_bb 1))] at hh
    simpa only [Nat.add_assoc] using hh
  let s := vv x 3 - 1
  have hs : hgt w ≤ s := by dsimp [s]; omega
  have hs1 : 1 ≤ s := by have := vv2_pos x hx hv; have := hv.2; dsimp [s]; omega
  have hwz : SG s (dk w) = 0 := by
    simp only [SG, SQ_dk, bq_zero_of_height_le w hw.1 s hs, Nat.zero_sub]
  have hwpos : 0 < SG 0 (dk w) := by simpa only [SG, SQ_dk] using bq_first_drop w hw
  have hm := SG_antitone R hR (Nat.zero_le s)
  change SG s R ≤ SG 0 R at hm
  have hg0 := hg 0
  have hgs := hg s
  simp only [SG_bb, Nat.zero_lt_one, ↓reduceIte] at hg0
  simp only [hwz, SG_bb, show ¬ s < 1 by omega, ↓reduceIte] at hgs
  have ht := gap_before_third x hx hv
  change gap (MMN.word x) s + 2 = gap (MMN.word x) 0 at ht
  have hp : SG 0 (dk w) = 1 := by omega
  simpa only [SG, SQ_dk, Nat.zero_add] using hp

end MMN.Rules
