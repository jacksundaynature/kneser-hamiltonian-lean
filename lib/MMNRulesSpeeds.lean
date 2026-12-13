import MMNRulesGoodQ
import MMNRulesPartition
import MMNGliderAll

/-! Speed bounds from the count contribution of a nonempty Dyck block. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- A round of linear deletion cannot create a one. -/
theorem count_r10_le : ∀ L : List Bool, (r10 L).count true ≤ L.count true
  | [] => by simp
  | [true] => by simp
  | false :: L => by simpa using count_r10_le L
  | true :: false :: L => by have := count_r10_le L; simp only [r10_tf, List.count_cons] at *; omega
  | true :: true :: L => by
    have hh := count_r10_le (true :: L)
    simpa only [r10_tt, List.count_cons, beq_self_eq_true, ↓reduceIte] using Nat.add_le_add_right hh 1

theorem bq_step_le (s : ℕ) (L : List Bool) : MMN.bq (s + 1) L ≤ MMN.bq s L := by
  simpa only [MMN.bq, Function.iterate_succ_apply'] using count_r10_le (r10^[s] L)

theorem SQ_step_le (s : ℕ) (L : List Sym) : SQ (s + 1) L ≤ SQ s L := bq_step_le s _

def SG (s : ℕ) (L : List Sym) : ℕ := SQ s L - SQ (s + 1) L

@[simp] theorem SG_nil (s : ℕ) : SG s [] = 0 := by simp [SG]
@[simp] theorem SG_free_cons (s : ℕ) (L : List Sym) : SG s (.free :: L) = SG s L := by simp [SG]

theorem SG_append (s : ℕ) (A B : List Sym) (hA : Good A) : SG s (A ++ B) = SG s A + SG s B := by
  have ha := SQ_step_le s A
  have hb := SQ_step_le s B
  simp only [SG, SQ_append _ _ _ hA]
  omega

theorem SG_dk_antitone (D : List Bool) (hD : IsDyck D) (s : ℕ) :
    SG (s + 1) (dk D) ≤ SG s (dk D) := by
  simp only [SG, SQ_dk, ← MMN.Glider.gamma_VW D hD]
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro g hg hh
  simp only [decide_eq_true_eq] at hh ⊢
  omega

theorem SG_symU_antitone (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (s : ℕ) :
    SG (s + 1) (symU Ds) ≤ SG s (symU Ds) := by
  induction Ds with
  | nil => simp
  | cons D Ds ih =>
    rw [symU_cons, SG_free_cons, SG_free_cons, SG_append _ _ _ (good_dk _ (hD D (by simp))),
      SG_append _ _ _ (good_dk _ (hD D (by simp)))]
    exact Nat.add_le_add (SG_dk_antitone D (hD D (by simp)) s)
      (ih (fun E hE => hD E (by simp [hE])))

theorem SG_antitone (L : List Sym) (h : Good L) : Antitone (fun s => SG s L) := by
  apply antitone_nat_of_succ_le
  intro s
  obtain ⟨D, Ds, hd, hds, rfl⟩ := good_blocks L h
  rw [SG_append _ _ _ (good_dk _ hd), SG_append _ _ _ (good_dk _ hd)]
  exact Nat.add_le_add (SG_dk_antitone D hd s) (SG_symU_antitone Ds hds s)

/-- Any nonempty Dyck block loses at least one one in the first deletion. -/
theorem bq_first_drop (w : List Bool) (hw : Dp w) : 0 < MMN.bq 0 w - MMN.bq 1 w := by
  have hp := height_pos w hw
  have hh := hillOn_iff w hw.1 (hgt w)
  have hn : r10^[hgt w - 1] w ≠ [] := by
    rcases hh.mpr le_rfl with h | h
    · omega
    · exact h
  have hc : 0 < MMN.bq (hgt w - 1) w := by
    have hd := hw.1.iterate_r10 (hgt w - 1)
    obtain ⟨u, he⟩ := hd.shape hn
    simp [MMN.bq, he]
  have hz := bq_zero_of_height_le w hw.1 (hgt w) le_rfl
  have ha : Antitone (fun s => SG s (dk w)) := SG_antitone _ (good_dk w hw.1)
  have he : hgt w - 1 + 1 = hgt w := by omega
  have hpos : 0 < SG (hgt w - 1) (dk w) := by
    simpa only [SG, SQ_dk, he, hz, Nat.sub_zero] using hc
  have hh := lt_of_lt_of_le hpos (ha (Nat.zero_le (hgt w - 1)))
  simpa only [SG, SQ_dk, Nat.zero_add] using hh

end MMN.Rules
