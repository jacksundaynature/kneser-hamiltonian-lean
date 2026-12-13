import MMNPartDefs
namespace MMN.Part
private def above (b v : ℕ) : Bool := decide (b < v)
private theorem psi_perm (V : List ℕ) : (psi V).Perm V :=
  List.mergeSort_perm _ _
private theorem psi_desc (V : List ℕ) : (psi V).Pairwise (· ≥ ·) :=
  List.sortedGE_mergeSort.pairwise
private theorem desc_eq_of_perm {p q : List ℕ}
    (hp : p.Pairwise (· ≥ ·)) (hq : q.Pairwise (· ≥ ·)) (h : p.Perm q) : p = q :=
  h.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ a b => Nat.le_antisymm b a) hp hq
private theorem desc_cut (b : ℕ) {p : List ℕ} (hp : p.Pairwise (· ≥ ·)) :
    p.filter (above b) ++ p.filter (fun v => !above b v) = p :=
  desc_eq_of_perm (List.pairwise_append.mpr ⟨hp.filter _, hp.filter _, by simp [above]; omega⟩) hp
    (List.filter_append_perm _ _)
private theorem plt_psi_of_above {p q : List ℕ} {b : ℕ}
    (h : (q.filter (above b)).Perm (p.filter (above b) ++ [b + 1])) :
    PLT (psi p) (psi q) := by
  have hq := desc_cut b (psi_desc q)
  rw [desc_eq_of_perm ((psi_desc q).filter _) (List.pairwise_append.mpr ⟨(psi_desc p).filter _,
    by simp, by simp [above]⟩) (((psi_perm q).filter _).trans
    (h.trans (((psi_perm p).filter _).symm.append_right _)))] at hq
  rw [← desc_cut b (psi_desc p), ← hq, List.append_assoc]
  refine List.Lex.append_left _ ?_ _
  cases hl : (psi p).filter (fun v => !above b v) with
  | nil => exact .nil
  | cons x xs =>
    have := (List.mem_filter.mp (hl ▸ List.mem_cons_self : x ∈ _)).2
    exact .rel (by simp [above] at this; omega)
private theorem filter_above_mv {V : List ℕ} {a c b : ℕ}
    (ha : a + 1 ≤ b) (hc : c ≤ b) :
    (mv V a c).filter (above b) = V.filter (above b) ++ [c + 1].filter (above b) := by
  have e : ∀ {c}, c ≤ b → ∀ V : List ℕ, (V.erase c).filter (above b) = V.filter (above b) :=
    fun hc V => by
      rw [← List.erase_filter, List.erase_of_not_mem]
      simp [above]; omega
  rw [mv, List.filter_filter, List.filter_congr (q := above b) (by simp [above]; omega),
    List.filter_append, e hc, e ha]
  grind [above]
theorem part_i (V : List ℕ) (hV : ∀ v ∈ V, 0 < v) (a b : ℕ) (ha : a + 1 ∈ V)
    (hb : b ∈ V.erase (a + 1)) (hab : a + 1 ≤ b) :
    PLT (psi V) (psi (mv V a b)) :=
  plt_psi_of_above (by rw [filter_above_mv hab le_rfl]; simp [above])
theorem part_ii (V : List ℕ) (hV : ∀ v ∈ V, 0 < v) (a b : ℕ) (ha : a + 1 ∈ V)
    (hb : b ∈ V.erase (a + 1)) (h3 : 3 ≤ V.length) (h23 : (asc V).getD 1 0 < (asc V).getD 2 0)
    (ha2 : a + 1 ≤ (asc V).getD 1 0) (hb3 : (asc V).getD 2 0 ≤ b) :
    Gap2 V.sum (psi V) (psi (mv V a b)) := by
  have hl : 3 ≤ (asc V).length := by simpa [asc] using h3
  have hperm : (asc V).Perm V := List.mergeSort_perm _ _
  have hsort : (asc V).Pairwise (· ≤ ·) := List.sortedLE_mergeSort.pairwise
  rcases hs : asc V with _ | ⟨d, _ | ⟨c, _ | ⟨t, T⟩⟩⟩ <;> simp [hs] at hl
  simp only [hs, List.getD_cons_succ, List.getD_cons_zero] at h23 ha2 hb3 hperm hsort
  have hd : d ∈ V := hperm.mem_iff.mp List.mem_cons_self
  have hc : c ∈ V.erase d := (hperm.erase d).mem_iff.mp (by simp)
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := hV d hd; omega⟩
  have hdc : d + 1 ≤ c := List.rel_of_pairwise_cons hsort List.mem_cons_self
  refine ⟨psi (mv V d c), ⟨psi_desc _, fun v hv => of_decide_eq_true
    (List.mem_filter.mp ((psi_perm _).mem_iff.mp hv)).2, (psi_perm _).sum_eq.trans ?_⟩,
    part_i V hV d c hd hc (by omega), plt_psi_of_above (b := b) ?_⟩
  · have h1 := (List.perm_cons_erase hd).sum_eq
    have h2 := (List.perm_cons_erase hc).sum_eq
    have s : ∀ L : List ℕ, (L.filter fun v => decide (0 < v)).sum = L.sum := fun L => by
      induction L with | nil => rfl | cons v L ih => rcases v with _ | v <;> simp [ih]
    rw [mv, s]
    simp at h1 h2 ⊢; omega
  · rw [filter_above_mv (by omega : a + 1 ≤ b) le_rfl,
      filter_above_mv (by omega : d + 1 ≤ b) (by omega : c ≤ b)]
    simp [above, show ¬ b < c + 1 by omega]
end MMN.Part
