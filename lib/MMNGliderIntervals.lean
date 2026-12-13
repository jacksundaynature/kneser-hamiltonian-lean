import MMNGliderLists

namespace MMN.Glider

/-- The intervals between an increasing list's consecutive endpoints concatenate. -/
theorem adjacent_ranges (xs : List ℕ) (a b : ℕ)
    (hs : (a::xs).Pairwise (· ≤ ·)) (he : (a::xs).getLast? = some b) :
    ((a::xs).zip xs).flatMap (fun ab => List.range' ab.1 (ab.2-ab.1)) =
      List.range' a (b-a) := by
  induction xs generalizing a with
  | nil => simpa using congrArg (fun q => List.range' a (q-a)) (by simpa using he : a=b).symm
  | cons c xs ih =>
    have hsc := List.pairwise_cons.mp hs
    have hac : a ≤ c := hsc.1 c (by simp)
    have he' : (c::xs).getLast? = some b := by simpa using he
    have hcb : c ≤ b := by
      have hmem := List.mem_of_getLast? he'
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsc.2).1 b hmem
    simp only [List.zip_cons_cons, List.flatMap_cons]
    rw [ih c hsc.2 he']
    have hc : c = a+(c-a) := by omega
    conv_lhs => rhs; rw [hc]
    rw [List.range'_append_1]
    congr 1
    omega

/-- Mapping the left endpoints, then appending the final endpoint, recovers the list. -/
theorem adjacent_lefts (xs : List ℕ) (a b : ℕ) (he : (a::xs).getLast? = some b) :
    ((a::xs).zip xs).map Prod.fst ++ [b] = a::xs := by
  induction xs generalizing a with
  | nil => simpa using he.symm
  | cons c xs ih =>
    have he' : (c::xs).getLast? = some b := by simpa using he
    simpa using congrArg (a :: ·) (ih c he')

/-- Interleaving two lists per item does not change their total multiset. -/
theorem flatMap_append_perm {α β : Type*} (xs : List α) (f g : α → List β) :
    (xs.flatMap fun x => f x ++ g x).Perm (xs.flatMap f ++ xs.flatMap g) := by
  classical
  apply List.perm_iff_count.mpr
  intro b
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.count_append] at ih ⊢
    omega

/-- A sorted list of marked positions, together with all gaps, partitions its span. -/
theorem markers_and_gaps (xs : List ℕ) (a b : ℕ)
    (hs : (a::xs).Pairwise (· < ·)) (he : (a::xs).getLast? = some b) :
    ((a::xs) ++ (((a::xs).zip xs).flatMap fun ab =>
      List.range' (ab.1+1) (ab.2-(ab.1+1)))).Perm (List.range' a (b+1-a)) := by
  let ps := (a::xs).zip xs
  have hlt : ∀ ab ∈ ps, ab.1 < ab.2 := by
    intro ab hab
    exact zip_tail_lt hs hab
  have hsplit : ps.flatMap (fun ab => List.range' ab.1 (ab.2-ab.1)) =
      ps.flatMap (fun ab => [ab.1] ++ List.range' (ab.1+1) (ab.2-(ab.1+1))) := by
    apply List.flatMap_congr
    intro ab hab
    have h := hlt ab hab
    have hh : ab.2-ab.1 = (ab.2-(ab.1+1))+1 := by omega
    rw [hh, List.range'_succ]
    rfl
  have hr := adjacent_ranges xs a b (hs.imp Nat.le_of_lt) he
  have hp := flatMap_append_perm ps (fun ab => [ab.1])
    (fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1)))
  have hp' := hp.append_right [b]
  have hb : a ≤ b := by
    have hm := List.mem_of_getLast? he
    rcases List.mem_cons.mp hm with rfl | hm
    · exact le_rfl
    · exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 b hm)
  have hrange : List.range' a (b-a) ++ [b] = List.range' a (b+1-a) := by
    have hb' : b = a+(b-a) := by omega
    conv_lhs => rhs; rw [hb']
    rw [← List.range'_1_concat]
    congr 1
    omega
  have hm : ps.flatMap (fun ab => [ab.1]) ++ [b] = a::xs := by
    simpa only [← List.map_eq_flatMap] using adjacent_lefts xs a b he
  rw [← hsplit, hr, hrange] at hp'
  have hh : ((ps.flatMap (fun ab => [ab.1]) ++
      ps.flatMap (fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1)))) ++ [b]).Perm
      ((ps.flatMap (fun ab => [ab.1]) ++ [b]) ++
      ps.flatMap (fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1)))) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := ps.flatMap (fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1))))
        (l₂ := [b])).append_left (ps.flatMap (fun ab => [ab.1]))
  rw [hm] at hh
  exact hh.symm.trans hp'.symm

end MMN.Glider
