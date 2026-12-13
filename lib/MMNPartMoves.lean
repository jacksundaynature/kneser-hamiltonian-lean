import MMNPartDefs

namespace MMN.Part

/-- The comparison at the first changed part only uses entries above a cutoff. -/
private def above (b v : ℕ) : Bool := decide (b < v)

private theorem psi_perm (V : List ℕ) : (psi V).Perm V :=
  List.mergeSort_perm _ _

private theorem psi_desc (V : List ℕ) : (psi V).Pairwise (· ≥ ·) :=
  List.sortedGE_mergeSort.pairwise

private theorem desc_eq_of_perm {p q : List ℕ}
    (hp : p.Pairwise (· ≥ ·)) (hq : q.Pairwise (· ≥ ·)) (h : p.Perm q) : p = q :=
  List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ hab hba => Nat.le_antisymm hba hab)
    hp hq h

private theorem desc_cut (b : ℕ) {p : List ℕ} (hp : p.Pairwise (· ≥ ·)) :
    p.filter (above b) ++ p.filter (fun v => !above b v) = p := by
  refine desc_eq_of_perm (List.pairwise_append.mpr ⟨hp.filter _, hp.filter _, ?_⟩) hp
    (List.filter_append_perm _ _)
  intro x hx y hy
  have hx' : b < x := by simpa [above] using (List.mem_filter.mp hx).2
  have hy' : y ≤ b := by simpa [above] using (List.mem_filter.mp hy).2
  omega

/-- A single extra entry just above the cutoff makes the descending order strictly larger. -/
private theorem plt_psi_of_above {p q : List ℕ} {b : ℕ}
    (h : (q.filter (above b)).Perm (p.filter (above b) ++ [b + 1])) :
    PLT (psi p) (psi q) := by
  let common := (psi p).filter (above b)
  let plow := (psi p).filter (fun v => !above b v)
  let qlow := (psi q).filter (fun v => !above b v)
  have hcommon : ∀ v ∈ common, b < v := by
    intro v hv
    simpa [above] using (List.mem_filter.mp hv).2
  have hhigh : (psi q).filter (above b) = common ++ [b + 1] := by
    refine desc_eq_of_perm ((psi_desc q).filter _) ?_
      (((psi_perm q).filter _).trans (h.trans (((psi_perm p).filter _).symm.append_right _)))
    refine List.pairwise_append.mpr ⟨(psi_desc p).filter _, by simp, ?_⟩
    intro x hx y hy
    have hx' := hcommon x hx
    simp only [List.mem_singleton] at hy
    omega
  have hp : common ++ plow = psi p := desc_cut b (psi_desc p)
  have hq : common ++ ((b + 1) :: qlow) = psi q := by
    simpa [List.append_assoc, hhigh, qlow] using desc_cut b (psi_desc q)
  have hlow : ∀ v ∈ plow, v ≤ b := by
    intro v hv
    simpa [above] using (List.mem_filter.mp hv).2
  rw [← hp, ← hq]
  change List.Lex (· < ·) (common ++ plow) (common ++ ((b + 1) :: qlow))
  apply List.Lex.append_left _ _ common
  cases hl : plow with
  | nil => exact List.Lex.nil
  | cons x xs =>
    have hx : x ∈ plow := by rw [hl]; exact List.mem_cons_self
    exact List.Lex.rel (Nat.lt_succ_of_le (hlow x hx))

private theorem filter_above_erase {V : List ℕ} {b c : ℕ} (hc : c ≤ b) :
    (V.erase c).filter (above b) = V.filter (above b) := by
  rw [← List.erase_filter, List.erase_of_not_mem]
  intro h
  have : b < c := by simpa [above] using (List.mem_filter.mp h).2
  omega

private theorem filter_above_pos (V : List ℕ) (b : ℕ) :
    (V.filter (fun v => decide (0 < v))).filter (above b) = V.filter (above b) := by
  rw [List.filter_filter]
  congr 1
  funext v
  by_cases h : b < v
  · have hp : 0 < v := by omega
    simp [above, h, hp]
  · simp [above, h]

private theorem filter_above_mv {V : List ℕ} {a c b : ℕ}
    (ha : a + 1 ≤ b) (hc : c ≤ b) :
    (mv V a c).filter (above b) = V.filter (above b) ++ [c + 1].filter (above b) := by
  have ha' : ¬ above b a := by
    simp [above]
    omega
  rw [mv, filter_above_pos, List.filter_append, filter_above_erase hc, filter_above_erase ha,
    List.filter_cons_of_neg ha']

/-- **T6.1.** Moving a unit to a part at least as large increases the descending list. -/
theorem part_i (V : List ℕ) (hV : ∀ v ∈ V, 0 < v) (a b : ℕ) (ha : a + 1 ∈ V)
    (hb : b ∈ V.erase (a + 1)) (hab : a + 1 ≤ b) :
    PLT (psi V) (psi (mv V a b)) := by
  apply plt_psi_of_above (b := b)
  rw [filter_above_mv hab (Nat.le_refl b)]
  simp [above]

private theorem sum_filter_pos (V : List ℕ) :
    (V.filter (fun v => decide (0 < v))).sum = V.sum := by
  induction V with
  | nil => rfl
  | cons v V ih =>
    by_cases h : 0 < v
    · simp [h, ih]
    · have hv : v = 0 := by omega
      simp [hv, ih]

private theorem mv_sum {V : List ℕ} {a b : ℕ}
    (ha : a + 1 ∈ V) (hb : b ∈ V.erase (a + 1)) : (mv V a b).sum = V.sum := by
  have h1 := (List.perm_cons_erase ha).sum_eq
  have h2 := (List.perm_cons_erase hb).sum_eq
  rw [mv, sum_filter_pos, List.sum_append]
  simp only [List.sum_cons, List.sum_nil] at h1 h2 ⊢
  omega

private theorem asc_first_three (V : List ℕ) (h3 : 3 ≤ V.length) :
    ∃ d c t T, asc V = d :: c :: t :: T := by
  have hlen : 3 ≤ (asc V).length := by
    simpa [asc, List.length_mergeSort] using h3
  cases hs : asc V with
  | nil => simp [hs] at hlen
  | cons d xs =>
    cases xs with
    | nil => simp [hs] at hlen
    | cons c xs =>
      cases xs with
      | nil => simp [hs] at hlen
      | cons t T => exact ⟨d, c, t, T, rfl⟩

/-- **T6.2.** A move into the second-smallest part gives the intervening partition. -/
theorem part_ii (V : List ℕ) (hV : ∀ v ∈ V, 0 < v) (a b : ℕ) (ha : a + 1 ∈ V)
    (hb : b ∈ V.erase (a + 1)) (h3 : 3 ≤ V.length) (h23 : (asc V).getD 1 0 < (asc V).getD 2 0)
    (ha2 : a + 1 ≤ (asc V).getD 1 0) (hb3 : (asc V).getD 2 0 ≤ b) :
    Gap2 V.sum (psi V) (psi (mv V a b)) := by
  obtain ⟨d, c, t, T, hs⟩ := asc_first_three V h3
  simp only [hs, List.getD_cons_succ, List.getD_cons_zero] at h23 ha2 hb3
  have hperm : (d :: c :: t :: T).Perm V := by
    rw [← hs]
    exact List.mergeSort_perm _ _
  have hsort : (d :: c :: t :: T).Pairwise (· ≤ ·) := by
    rw [← hs]
    exact List.sortedLE_mergeSort.pairwise
  have hdc : d ≤ c := List.rel_of_pairwise_cons hsort List.mem_cons_self
  have hd : d ∈ V := hperm.mem_iff.mp List.mem_cons_self
  have hc : c ∈ V.erase d := (hperm.erase d).mem_iff.mp (by simp)
  have hadd : d - 1 + 1 = d := by have := hV d hd; omega
  let W := mv V (d - 1) c
  have hW : IsPart V.sum (psi W) := by
    refine ⟨psi_desc W, ?_, (psi_perm W).sum_eq.trans (mv_sum ?_ ?_)⟩
    · intro v hv
      have h := (psi_perm W).mem_iff.mp hv
      exact of_decide_eq_true (List.mem_filter.mp h).2
    · simpa only [hadd] using hd
    · simpa only [hadd] using hc
  refine ⟨psi W, hW, part_i V hV (d - 1) c ?_ ?_ (by omega), ?_⟩
  · simpa only [hadd] using hd
  · simpa only [hadd] using hc
  · have hWabove : W.filter (above b) = V.filter (above b) := by
      change (mv V (d - 1) c).filter (above b) = V.filter (above b)
      rw [filter_above_mv (by omega : d - 1 + 1 ≤ b) (by omega : c ≤ b)]
      simp [above, show ¬ b < c + 1 by omega]
    apply plt_psi_of_above (b := b)
    rw [hWabove, filter_above_mv (by omega : a + 1 ≤ b) (Nat.le_refl b)]
    simp [above]

#print axioms part_i
#print axioms part_ii

end MMN.Part
