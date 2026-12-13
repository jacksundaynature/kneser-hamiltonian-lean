import KneserW
namespace MMN
open List KneserW
def hsum : List (Bool × Bool) → ℤ
  | [] => 0
  | q :: l => (if q.1 then 1 else if q.2 then -1 else 0) + hsum l
@[simp] theorem hsum_nil : hsum [] = 0 := rfl
@[simp] theorem hsum_cons (q : Bool × Bool) (l : List (Bool × Bool)) :
    hsum (q :: l) = (if q.1 then 1 else if q.2 then -1 else 0) + hsum l := rfl
theorem hsum_append (u v : List (Bool × Bool)) : hsum (u ++ v) = hsum u + hsum v := by
  induction u <;> simp [*, add_assoc]
structure CutOK (L : List (Bool × Bool)) : Prop where
  disj : ∀ q ∈ L, ¬ (q.1 = true ∧ q.2 = true)
  nonneg : ∀ P S, L = P ++ S → 0 ≤ hsum P
  sep : ∀ P S, L = P ++ (false, false) :: S → hsum P = 0
  tot : hsum L = 0
theorem dyck_of_seg (seg : List (Bool × Bool)) (hs : ∀ q ∈ seg, (q.1 || q.2) = true)
    (hd : ∀ q ∈ seg, ¬ (q.1 = true ∧ q.2 = true))
    (hn : ∀ P S, seg = P ++ S → 0 ≤ hsum P) (ht0 : hsum seg = 0) :
    IsDyck (seg.map Prod.fst) ∧ seg.map Prod.snd = (seg.map Prod.fst).map not := by
  have hpt : ∀ q ∈ seg, q.2 = !q.1 := fun ⟨a, b⟩ hq => by
    have := hs _ hq; have := hd _ hq; cases a <;> cases b <;> simp_all
  have hht : ∀ l : List (Bool × Bool), (∀ q ∈ l, q.2 = !q.1) → ht (l.map Prod.fst) = hsum l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons q l ih => rcases q with ⟨_ | _, _ | _⟩ <;> simp_all
  refine ⟨⟨(hht seg hpt).trans ht0, fun i => ?_⟩, by rw [map_map]; exact map_congr_left hpt⟩
  rw [← map_take, hht _ (fun q hq => hpt q (mem_of_mem_take hq))]
  exact hn _ _ (take_append_drop i seg).symm
theorem cut_form : ∀ L : List (Bool × Bool), L.head? = some (false, false) → CutOK L →
    ∃ Ds : List (List Bool), Ds ≠ [] ∧ (∀ D ∈ Ds, IsDyck D) ∧
      L.map Prod.fst = xU Ds ∧ L.map Prod.snd = fU Ds
  | [], h, _ => by simp at h
  | q :: R, h, hL => by
    obtain rfl : q = (false, false) := by simpa using h
    set seg := R.takeWhile (fun q => q.1 || q.2)
    obtain ⟨R', hR, hR'⟩ : ∃ R', (false, false) :: R = ((false, false) :: seg) ++ R' ∧
        (R' = [] ∨ ∃ R'', R' = (false, false) :: R'') := by
      refine ⟨R.dropWhile (fun q : Bool × Bool => q.1 || q.2), by simp [seg], ?_⟩
      have := head?_dropWhile_not (fun q : Bool × Bool => q.1 || q.2) R
      generalize R.dropWhile (fun q : Bool × Bool => q.1 || q.2) = R' at this ⊢
      rcases R' with _ | ⟨⟨_ | _, _ | _⟩, _⟩ <;> simp_all
    rw [hR] at hL ⊢
    have hend : hsum seg = 0 := by
      rcases hR' with rfl | ⟨R'', rfl⟩
      · simpa using hL.tot
      · simpa using hL.sep _ R'' rfl
    obtain ⟨hD, hDs⟩ := dyck_of_seg seg
      (fun r hr => List.mem_takeWhile_imp (p := fun q : Bool × Bool => q.1 || q.2) hr)
      (fun r hr => hL.disj r (by simp [hr]))
      (fun P S e => by simpa using hL.nonneg ((false, false) :: P) (S ++ R') (by simp [e])) hend
    rcases hR' with rfl | ⟨R'', rfl⟩
    · exact ⟨[seg.map Prod.fst], by simp, by simpa using hD, by simp [xU], by simp [fU, hDs]⟩
    · have hlt := congrArg length hR
      obtain ⟨Ds, hne, hDy, h1, h2⟩ := cut_form ((false, false) :: R'') rfl ⟨fun q hq => hL.disj q (by simp [hq]),
        fun P S e => by simpa [hsum_append, hend] using hL.nonneg ((false, false) :: seg ++ P) S (by simp [e]),
        fun P S e => by simpa [hsum_append, hend] using hL.sep ((false, false) :: seg ++ P) S (by simp [e]),
        by simpa [hsum_append, hend] using hL.tot⟩
      exact ⟨seg.map Prod.fst :: Ds, by simp, fun D hD' => (mem_cons.1 hD').elim (· ▸ hD) (hDy D),
        by rw [map_append, h1]; simp [xU], by rw [map_append, h2]; simp [fU, hDs]⟩
termination_by L => L.length
decreasing_by simp at hlt ⊢; omega
end MMN
