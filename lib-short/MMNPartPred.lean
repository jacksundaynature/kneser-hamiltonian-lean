import MMNPartDefs
namespace MMN.Part
private theorem splitLast_no_between (m : ℕ) (hm : 2 ≤ m) (p : List ℕ) :
    ∀ r : List ℕ, (∀ v ∈ r, 0 < v) → r.sum = p.sum + m →
      PLT (p ++ [m - 1, 1]) r → PLT r (p ++ [m]) → False := by
  induction p with
  | nil =>
    rintro (_ | ⟨c, t⟩) hpos hsum hlo hhi
    · exact List.not_lex_nil hlo
    have hu : c < m := (List.cons_lex_cons_iff.mp hhi).resolve_right fun ⟨_, h⟩ => List.not_lex_nil h
    rcases List.cons_lex_cons_iff.mp hlo with h | ⟨rfl, h⟩
    · omega
    rcases t with _ | ⟨d, _ | ⟨e, w⟩⟩
    · exact List.not_lex_nil h
    · obtain rfl : d = 1 := by simp at hsum; omega
      aesop
    · simp at hsum hpos; omega
  | cons a p ih =>
    rintro (_ | ⟨c, t⟩) hpos hsum hlo hhi
    · exact List.not_lex_nil hlo
    rcases List.cons_lex_cons_iff.mp hlo with hac | ⟨rfl, hl⟩ <;>
      rcases List.cons_lex_cons_iff.mp hhi with hca | ⟨hca, hh⟩ <;>
      first | omega | exact ih t (fun v hv => hpos v (.tail _ hv)) (by simp at hsum; omega) hl hh
private theorem psi_of_sorted_perm (V p : List ℕ) (hperm : V.Perm p)
    (hs : p.Pairwise (· ≥ ·)) : psi V = p :=
  List.Perm.eq_of_pairwise' List.sortedGE_mergeSort.pairwise hs ((List.mergeSort_perm V _).trans hperm)
theorem part_iii (V : List ℕ) (hV : ∀ v ∈ V, 0 < v) (h2 : 2 ≤ (asc V).getD 0 0) :
    Succ V.sum (psi (mv V ((asc V).getD 0 0 - 1) 0)) (psi V) := by
  rcases ha : asc V with _ | ⟨m, t⟩
  · grind
  simp only [ha, List.getD_cons_zero] at h2 ⊢
  have hP : (m :: t).Perm V := ha ▸ List.mergeSort_perm _ _
  have hS : (m :: t).Pairwise (· ≤ ·) := ha ▸ List.sortedLE_mergeSort.pairwise
  have hsum : V.sum = t.reverse.sum + m := by rw [← hP.sum_eq]; simp; omega
  have hmove : mv V (m - 1) 0 = V.erase m ++ [m - 1, 1] := by
    rw [mv, Nat.sub_add_cancel (by omega : 1 ≤ m),
      List.erase_of_not_mem fun h => (hV 0 (List.mem_of_mem_erase h)).false]
    exact List.filter_eq_self.mpr fun v hv => by grind
  rw [psi_of_sorted_perm V _ (hP.symm.trans (List.reverse_perm _).symm)
      (List.pairwise_reverse.mpr hS), List.reverse_cons, hmove,
    psi_of_sorted_perm _ (t.reverse ++ [m - 1, 1])
      (((by simpa using hP.symm.erase m : (V.erase m).Perm t).trans (List.reverse_perm t).symm).append_right _)
      (List.pairwise_append.mpr ⟨List.pairwise_reverse.mpr hS.tail, by simp; omega, fun v hv w hw => by
        have := (List.pairwise_cons.mp hS).1 v (List.mem_reverse.mp hv); simp at hw; omega⟩), hsum]
  exact ⟨List.Lex.append_left _ (.rel (by omega)) _, fun r hr ⟨hlo, hhi⟩ =>
    splitLast_no_between m h2 _ r hr.2.1 hr.2.2 hlo hhi⟩
end MMN.Part
