import MMNPartDefs

namespace MMN.Part

/-- A list between the two endpoints must agree with their common prefix. The remaining
positive parts sum to `m`, so a first part of `m - 1` forces the suffix `[m - 1, 1]`. -/
private theorem splitLast_no_between (m : ℕ) (hm : 2 ≤ m) (p : List ℕ) :
    ∀ r : List ℕ, (∀ v ∈ r, 0 < v) → r.sum = p.sum + m →
      PLT (p ++ [m - 1, 1]) r → PLT r (p ++ [m]) → False := by
  induction p with
  | nil =>
      intro r hpos hsum hlo hhi
      cases r with
      | nil => exact List.not_lex_nil hlo
      | cons c t =>
          change List.Lex (· < ·) [m - 1, 1] (c :: t) at hlo
          change List.Lex (· < ·) (c :: t) [m] at hhi
          have hl : m - 1 ≤ c := by
            rcases List.cons_lex_cons_iff.mp hlo with h | ⟨h, _⟩ <;> omega
          have hu : c < m :=
            (List.cons_lex_cons_iff.mp hhi).resolve_right fun ⟨_, h⟩ => List.not_lex_nil h
          have hc : c = m - 1 := by omega
          simp only [List.sum_cons, List.sum_nil, Nat.zero_add] at hsum
          have ht : t.sum = 1 := by omega
          have htail : t = [1] := by
            cases t with
            | nil => simp at ht
            | cons d u =>
                have hd := hpos d (by simp)
                simp only [List.sum_cons] at ht
                have hd1 : d = 1 := by omega
                have hu0 : u.sum = 0 := by omega
                cases u with
                | nil => simp [hd1]
                | cons e w =>
                    have he := hpos e (by simp)
                    simp only [List.sum_cons] at hu0
                    omega
          rw [hc, htail] at hlo
          exact List.lex_irrefl Nat.lt_irrefl _ hlo
  | cons a p ih =>
      intro r hpos hsum hlo hhi
      cases r with
      | nil => exact List.not_lex_nil hlo
      | cons c t =>
          change List.Lex (· < ·) (a :: (p ++ [m - 1, 1])) (c :: t) at hlo
          change List.Lex (· < ·) (c :: t) (a :: (p ++ [m])) at hhi
          rcases List.cons_lex_cons_iff.mp hlo with hac | ⟨rfl, htailLo⟩
          · rcases List.cons_lex_cons_iff.mp hhi with hca | ⟨hca, _⟩ <;> omega
          · have htailHi := ((List.cons_lex_cons_iff.mp hhi).resolve_left (Nat.lt_irrefl _)).2
            simp only [List.sum_cons] at hsum
            exact ih t (fun v hv => hpos v (List.mem_cons_of_mem _ hv)) (by omega) htailLo htailHi

private theorem splitLast_succ (p : List ℕ) (m : ℕ) (hm : 2 ≤ m) :
    Succ (p.sum + m) (p ++ [m - 1, 1]) (p ++ [m]) := by
  have hlt : List.Lex (· < ·) [m - 1, 1] [m] := List.Lex.rel (by omega)
  refine ⟨List.Lex.append_left _ hlt p, ?_⟩
  intro r hr ⟨hlo, hhi⟩
  exact splitLast_no_between m hm p r hr.2.1 hr.2.2 hlo hhi

private theorem psi_of_sorted_perm (V p : List ℕ) (hperm : V.Perm p)
    (hs : p.Pairwise (· ≥ ·)) : psi V = p := by
  refine List.Perm.eq_of_pairwise' (List.sortedGE_mergeSort (l := V)).pairwise hs ?_
  exact (List.mergeSort_perm V _).trans hperm

/-- **T6.3 (Lemma partition (iii)).** Splitting `1` off the smallest part `v₁ ≥ 2` gives the
predecessor `ψ(V) ⊟ 1`. (True for any number of parts.) -/
theorem part_iii (V : List ℕ) (hV : ∀ v ∈ V, 0 < v) (h2 : 2 ≤ (asc V).getD 0 0) :
    Succ V.sum (psi (mv V ((asc V).getD 0 0 - 1) 0)) (psi V) := by
  cases ha : asc V with
  | nil => simp [ha, List.getD] at h2
  | cons m t =>
      have hm : 2 ≤ m := by simpa only [ha, List.getD_cons_zero] using h2
      rw [List.getD_cons_zero]
      have haPerm : (m :: t).Perm V := by
        rw [← ha, asc]
        exact List.mergeSort_perm _ _
      have haSorted : (m :: t).Pairwise (· ≤ ·) := by
        rw [← ha, asc]
        exact (List.sortedLE_mergeSort (l := V)).pairwise
      have hUpper : psi V = t.reverse ++ [m] := by
        rw [← List.reverse_cons]
        exact psi_of_sorted_perm _ _ (haPerm.symm.trans (List.reverse_perm _).symm)
          (List.pairwise_reverse.mpr haSorted)
      have hmAdd : m - 1 + 1 = m := by omega
      have hn0 : 0 ∉ V.erase m := fun h => (Nat.lt_irrefl 0) (hV 0 (List.mem_of_mem_erase h))
      have hmove : mv V (m - 1) 0 = V.erase m ++ [m - 1, 1] := by
        rw [mv, hmAdd, List.erase_of_not_mem hn0]
        apply List.filter_eq_self.mpr
        intro v hv
        simp only [decide_eq_true_eq]
        rcases List.mem_append.mp hv with hv | hv
        · exact hV v (List.mem_of_mem_erase hv)
        · rw [List.mem_cons, List.mem_singleton] at hv
          rcases hv with rfl | rfl <;> omega
      have htPerm : (V.erase m).Perm t := by
        simpa only [List.erase_cons_head] using haPerm.symm.erase m
      have hLower : psi (mv V (m - 1) 0) = t.reverse ++ [m - 1, 1] := by
        rw [hmove]
        apply psi_of_sorted_perm _ _
          ((htPerm.trans (List.reverse_perm t).symm).append_right _)
        refine List.pairwise_append.mpr ⟨List.pairwise_reverse.mpr haSorted.tail, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
          intro v hv
          rw [List.mem_singleton] at hv
          omega
        · intro v hv w hw
          have hmin := (List.pairwise_cons.mp haSorted).1 v (List.mem_reverse.mp hv)
          rw [List.mem_cons, List.mem_singleton] at hw
          rcases hw with rfl | rfl <;> omega
      have hsum : V.sum = t.reverse.sum + m := by
        have hsPerm : (psi V).Perm V := List.mergeSort_perm _ _
        rw [← hsPerm.sum_nat, hUpper]
        simp [List.sum_append]
      rw [hUpper, hLower, hsum]
      exact splitLast_succ _ _ hm

#print axioms part_iii

end MMN.Part
