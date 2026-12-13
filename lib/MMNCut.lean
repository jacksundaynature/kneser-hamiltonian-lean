import KneserW

/-!
# Cut form of a vertex and its image (node N4 of the H1 blueprint, list part)

Reference: T. Merino, T. Mütze, Namrata, "Kneser graphs are Hamiltonian", arXiv:2212.03918, Sec. 2–3.

A position of a vertex `x` is read as a pair `(p ∈ x, p ∈ f x)`: `(true, false)` a one, `(false, true)`
a matched zero, `(false, false)` an unmatched zero. Starting at an unmatched zero, if the height
(`+1` per one, `-1` per matched zero) never drops below `0` and is `0` at every unmatched zero and at
the end, then the word is `0 D₁ 0 D₂ ⋯` and its image is `0 D̄₁ 0 D̄₂ ⋯` (`KneserW.xU`, `KneserW.fU`).
-/

namespace MMN

open List KneserW

/-- Height of a word of pairs. -/
def hsum : List (Bool × Bool) → ℤ
  | [] => 0
  | q :: l => (if q.1 then 1 else if q.2 then -1 else 0) + hsum l

@[simp] theorem hsum_nil : hsum [] = 0 := rfl
@[simp] theorem hsum_cons (q : Bool × Bool) (l : List (Bool × Bool)) :
    hsum (q :: l) = (if q.1 then 1 else if q.2 then -1 else 0) + hsum l := rfl

theorem hsum_append (u v : List (Bool × Bool)) : hsum (u ++ v) = hsum u + hsum v := by
  induction u with
  | nil => simp
  | cons q u ih => simp [ih]; ring

/-- Height conditions of a cut word. -/
structure CutOK (L : List (Bool × Bool)) : Prop where
  disj : ∀ q ∈ L, ¬ (q.1 = true ∧ q.2 = true)
  nonneg : ∀ P S, L = P ++ S → 0 ≤ hsum P
  sep : ∀ P S, L = P ++ (false, false) :: S → hsum P = 0
  tot : hsum L = 0

/-- A segment of non-separators that keeps a non-negative height and ends at height `0` is Dyck. -/
theorem dyck_of_seg (seg : List (Bool × Bool)) (hs : ∀ q ∈ seg, (q.1 || q.2) = true)
    (hd : ∀ q ∈ seg, ¬ (q.1 = true ∧ q.2 = true))
    (hn : ∀ P S, seg = P ++ S → 0 ≤ hsum P) (ht0 : hsum seg = 0) :
    IsDyck (seg.map Prod.fst) ∧ seg.map Prod.snd = (seg.map Prod.fst).map not := by
  have hpt : ∀ q ∈ seg, q.2 = !q.1 := by
    intro q hq
    have h1 := hs q hq; have h2 := hd q hq
    rcases q with ⟨a, b⟩; cases a <;> cases b <;> simp_all
  have hht : ∀ l : List (Bool × Bool), (∀ q ∈ l, q.2 = !q.1) → ht (l.map Prod.fst) = hsum l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons q l ih =>
      have := hl q (mem_cons_self ..)
      rcases q with ⟨a, b⟩
      simp only at this; subst this
      cases a <;> simp [ih (fun r hr => hl r (mem_cons_of_mem _ hr))]
  refine ⟨⟨by rw [hht seg hpt]; exact ht0, fun i => ?_⟩, ?_⟩
  · rw [← map_take, hht _ (fun q hq => hpt q (mem_of_mem_take hq))]
    exact hn _ _ (take_append_drop i seg).symm
  · rw [map_map]
    exact map_congr_left (fun q hq => by simp [hpt q hq])

/-- The first element after `dropWhile` fails the predicate. -/
theorem dropWhile_head_false {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (r : α) (t : List α), l.dropWhile p = r :: t → p r = false
  | [], r, t, h => by simp at h
  | a :: l, r, t, h => by
    cases hpa : p a
    · simp only [dropWhile, hpa, cons.injEq] at h
      rw [← h.1]; exact hpa
    · simp only [dropWhile, hpa] at h
      exact dropWhile_head_false p l r t h

theorem pair_eq_ff {r : Bool × Bool} (hr : (r.1 || r.2) = false) : r = (false, false) := by
  rcases r with ⟨a, b⟩
  cases a <;> cases b <;> simp at hr ⊢

/-- **Cut form.** A cut word starting with an unmatched zero is `xU Ds` in its first coordinate and
`fU Ds` in its second. -/
theorem cut_form : ∀ L : List (Bool × Bool), L.head? = some (false, false) → CutOK L →
    ∃ Ds : List (List Bool), Ds ≠ [] ∧ (∀ D ∈ Ds, IsDyck D) ∧
      L.map Prod.fst = xU Ds ∧ L.map Prod.snd = fU Ds
  | [], h, _ => by simp at h
  | q :: R, h, hL => by
    simp only [head?_cons, Option.some.injEq] at h
    subst h
    set seg := R.takeWhile (fun q => q.1 || q.2) with hseg
    set R' := R.dropWhile (fun q => q.1 || q.2) with hR'
    have hR : R = seg ++ R' := (takeWhile_append_dropWhile).symm
    have hsegp : ∀ r ∈ seg, (r.1 || r.2) = true := fun r hr =>
      List.mem_takeWhile_imp (p := fun q : Bool × Bool => q.1 || q.2) hr
    have hLs : (false, false) :: R = ((false, false) :: seg) ++ R' := by rw [hR]; rfl
    -- the height at the end of the segment is 0
    have hend : hsum seg = 0 := by
      rcases hR'nil : R' with _ | ⟨r, R''⟩
      · have := hL.tot; rw [hLs, hR'nil] at this; simpa [hsum_append] using this
      · have hr' : r = (false, false) :=
          pair_eq_ff (dropWhile_head_false _ R r R'' (by rw [← hR', hR'nil]))
        have := hL.sep ((false, false) :: seg) R'' (by rw [hLs, hR'nil, hr'])
        simpa using this
    obtain ⟨hD, hDs⟩ := dyck_of_seg seg hsegp
      (fun r hr => hL.disj r (by rw [hLs]; exact mem_append_left _ (mem_cons_of_mem _ hr)))
      (fun P S e => by
        have := hL.nonneg ((false, false) :: P) (S ++ R') (by rw [hLs, e]; simp)
        simpa using this) hend
    rcases hR'nil : R' with _ | ⟨r, R''⟩
    · refine ⟨[seg.map Prod.fst], by simp, by simpa using hD, ?_, ?_⟩
      · rw [hR, hR'nil]; simp [xU]
      · rw [hR, hR'nil]; simp [fU, hDs]
    · have hlt : (r :: R'').length < ((false, false) :: R).length := by
        rw [hR, ← hR'nil]; simp
      have hhead : (r :: R'').head? = some (false, false) := by
        have hr' : r = (false, false) :=
          pair_eq_ff (dropWhile_head_false _ R r R'' (by rw [← hR', hR'nil]))
        rw [hr']; rfl
      have hok : CutOK (r :: R'') := by
        have e : (false, false) :: R = ((false, false) :: seg) ++ (r :: R'') := by rw [hLs, hR'nil]
        refine ⟨fun q hq => hL.disj q (by rw [e]; exact mem_append_right _ hq), fun P S h => ?_,
          fun P S h => ?_, ?_⟩
        · have := hL.nonneg (((false, false) :: seg) ++ P) S (by rw [e, h, append_assoc])
          rw [hsum_append] at this; simp [hend] at this; exact this
        · have := hL.sep (((false, false) :: seg) ++ P) S (by rw [e, h, append_assoc])
          rw [hsum_append] at this; simp [hend] at this; exact this
        · have := hL.tot; rw [e, hsum_append] at this; simp [hend] at this; exact this
      obtain ⟨Ds, hne, hDy, h1, h2⟩ := cut_form (r :: R'') hhead hok
      refine ⟨seg.map Prod.fst :: Ds, by simp, ?_, ?_, ?_⟩
      · intro D hD'
        rcases mem_cons.mp hD' with rfl | hD'
        · exact hD
        · exact hDy D hD'
      · rw [hR, hR'nil, map_cons, map_append, h1]; simp [xU]
      · rw [hR, hR'nil, map_cons, map_append, h2, hDs]; simp [fU]
termination_by L => L.length
decreasing_by
  simp_wf
  have := hlt
  simp only [length_cons] at this
  omega

end MMN
