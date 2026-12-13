import MMNRulesGoodQ
import MMNRulesMountain
import MMNRulesPartition

/-! The predecessor rules, including both image variants. -/
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]

attribute [local simp] good_append good_dk dyck_bb

@[simp] theorem SQ_var3 (s : ℕ) (v : Bool) : SQ s (var3 v) = if s = 0 then 1 else 0 := by
  have he : var3 false = dk (bb 1) ++ [.free] := rfl
  cases v
  · rw [he, SQ_append _ _ _ (by simp)]
    simp [bq_bb]; split_ifs <;> omega
  · change SQ s (.free :: dk (bb 1)) = _
    simp [bq_bb]; split_ifs <;> omega

theorem dk_bb_pos (a : ℕ) (ha : 1 ≤ a) :
    dk (bb a) = [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] := by
  rw [bb_hill a ha]
  simp [dk_append, dk_cons, dk_bb, List.append_assoc]

/-- The common count identity for rules 2 and 4. The suffix is recovered from the true matching. -/
theorem Q_mountain_split (x y : Finset (Fin n)) (hx : 2 * x.card < n)
    (r a : ℕ) (t : List Sym) (v : Bool) (ha : 1 ≤ a)
    (hs : (sym x).rotate r = dk (bb a) ++ [.free, .free, .free] ++ t)
    (hi : (sym y).rotate r = [.free] ++ dk (bb (a - 1)) ++ [.free] ++ var3 v ++ t) :
    ∀ s, Q s (MMN.word y) + (if s ≤ a - 1 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ 0 then 1 else 0) := by
  have ht : Good t := by
    have hh := good_tail x hx r (dk (bb a)) (.free :: .free :: t) (by simp)
      (by simpa [List.append_assoc] using hs)
    simpa using hh
  have hgs : Good (dk (bb a) ++ [.free, .free, .free] ++ t) := by
    apply good_append _ _ (good_append _ _ (by simp) ?_) ht
    simp only [good_free_cons]; exact good_nil
  have hgi : Good ([.free] ++ dk (bb (a - 1)) ++ [.free] ++ var3 v ++ t) := by
    apply good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ good_free (by simp)) good_free) (good_var3 v)) ht
  intro s
  rw [Q_of_symbols y r _ hi hgi (by simp) s, Q_of_symbols x r _ hs hgs (by simp) s]
  have hm : Good ([.free] ++ dk (bb (a - 1)) ++ [.free]) := by simp
  rw [SQ_append _ _ _ (good_append _ _ hm (good_var3 v)), SQ_append _ _ _ hm,
    SQ_append _ _ _ (good_append _ _ good_free (by simp)), SQ_append _ _ _ good_free]
  rw [SQ_append _ _ _ (good_append _ _ (by simp) (by simp only [good_free_cons]; exact good_nil)),
    SQ_append _ _ _ (by simp)]
  simp only [SQ_free_cons, SQ_nil, SQ_dk, bq_bb, SQ_var3, Nat.le_zero]
  split_ifs <;> omega

/-- **T9.7 (part2):** `ψ(V(α₂ x)) = ψ(V(x)) ⊟ 1`, both variants. -/
theorem part2 (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r a : ℕ)
    (t : List Sym) (hx : pat2 p x r a t) (hy : (sym y).rotate r = img2 v a t) :
    Succ x.card (psiX y) (psiX x) := by
  have hc := rule_card 2 v p x y hn ⟨r, a, t, hx, hy⟩
  obtain ⟨hr, ha, hs, hh, hnV, hav, heven⟩ := hx
  apply predecessor_of_counts x y (by omega) (by omega) (by omega) a hav (by omega)
  apply Q_mountain_split x y (by omega) r a t v ha
  · simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
      List.append_assoc] using hs
  · simpa only [img2, dk_bb, List.append_assoc] using hy

/-- **T9.9 (part4):** `⊟ 1` if `v₁ ≥ 3`, unchanged if `v₁ = 1`; both variants. -/
theorem part4 (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r a c : ℕ)
    (t : List Sym) (hx : pat4 p x r a c t) (hy : (sym y).rotate r = img4 v a c t) :
    (3 ≤ a → Succ x.card (psiX y) (psiX x)) ∧ (a = 1 → psiX y = psiX x) := by
  have hc := rule_card 4 v p x y hn ⟨r, a, c, t, hx, hy⟩
  obtain ⟨hr, ha, hs, hh, hnV, hav, hodd, hlast⟩ := hx
  have hQ := Q_mountain_split x y (by omega) r a (F c ++ t) v ha
    (by simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
      List.append_assoc] using hs)
    (by simpa only [img4, dk_bb, List.append_assoc] using hy)
  constructor
  · intro ha3
    exact predecessor_of_counts x y (by omega) (by omega) (by omega) a hav (by omega) hQ
  · intro ha1
    apply unchanged_of_counts x y 0
    simpa only [ha1, Nat.sub_self] using hQ

end MMN.Rules
