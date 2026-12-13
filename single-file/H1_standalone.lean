import Mathlib
namespace KneserW
open List
def r10 : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | true :: false :: t => r10 t
  | true :: true :: t => true :: r10 (true :: t)
  | false :: b :: t => false :: r10 (b :: t)
termination_by l => l.length
def r01 : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | false :: true :: t => r01 t
  | false :: false :: t => false :: r01 (false :: t)
  | true :: b :: t => true :: r01 (b :: t)
termination_by l => l.length
@[simp] theorem r10_nil : r10 [] = [] := by simp [r10]
@[simp] theorem r10_single (a : Bool) : r10 [a] = [a] := by simp [r10]
@[simp] theorem r10_tf (t : List Bool) : r10 (true :: false :: t) = r10 t := by simp [r10]
@[simp] theorem r10_tt (t : List Bool) : r10 (true :: true :: t) = true :: r10 (true :: t) := by
  simp [r10]
@[simp] theorem r10_f (t : List Bool) : r10 (false :: t) = false :: r10 t := by
  cases t with
  | nil => simp [r10]
  | cons b t => simp [r10]
@[simp] theorem r01_nil : r01 [] = [] := by simp [r01]
@[simp] theorem r01_ft (t : List Bool) : r01 (false :: true :: t) = r01 t := by simp [r01]
@[simp] theorem r01_ff (t : List Bool) : r01 (false :: false :: t) = false :: r01 (false :: t) := by
  simp [r01]
@[simp] theorem r01_t (t : List Bool) : r01 (true :: t) = true :: r01 t := by
  cases t with
  | nil => simp [r01]
  | cons b t => simp [r01]
theorem compl_r10 : ∀ l : List Bool, (r10 l).map not = r01 (l.map not)
  | [] => by simp
  | [a] => by cases a <;> simp [r01]
  | true :: false :: t => by simp [compl_r10 t]
  | true :: true :: t => by
      have := compl_r10 (true :: t)
      simp only [r10_tt, map_cons, Bool.not_true] at this ⊢
      rw [this]; simp
  | false :: b :: t => by
      have := compl_r10 (b :: t)
      simp only [r10_f, map_cons, Bool.not_false, r01_t] at this ⊢
      rw [this]
termination_by l => l.length
theorem r10_r01 : ∀ m : List Bool,
    r10 m = r01 (false :: (m ++ [true])) ∧ r10 (true :: m) = r01 (m ++ [true])
  | [] => by simp [r01]
  | false :: m => by
      obtain ⟨h1, -⟩ := r10_r01 m
      refine ⟨?_, ?_⟩
      · simp [h1]
      · simp [h1]
  | true :: m => by
      obtain ⟨-, h2⟩ := r10_r01 m
      refine ⟨?_, ?_⟩
      · simp [h2]
      · rw [r10_tt, h2]; simp
def Sep (u v : List Bool) : Prop := u.getLast? ≠ some true ∨ v.head? ≠ some false
theorem r10_append : ∀ u v : List Bool, Sep u v → r10 (u ++ v) = r10 u ++ r10 v
  | [], v, _ => by simp
  | [a], v, h => by
      cases a with
      | false => simp
      | true =>
        cases v with
        | nil => simp
        | cons b t =>
          cases b with
          | false => simp [Sep] at h
          | true => simp
  | true :: false :: t, v, h => by
      have h' : Sep t v := by
        rcases h with h | h
        · cases t with
          | nil => left; simp
          | cons c t => left; simpa [List.getLast?_cons_cons] using h
        · right; exact h
      simp [r10_append t v h']
  | true :: true :: t, v, h => by
      have h' : Sep (true :: t) v := by
        rcases h with h | h
        · left; simpa [List.getLast?_cons_cons] using h
        · right; exact h
      have := r10_append (true :: t) v h'
      simp only [cons_append, r10_tt] at this ⊢
      rw [this]
  | false :: b :: t, v, h => by
      have h' : Sep (b :: t) v := by
        rcases h with h | h
        · left; simpa [List.getLast?_cons_cons] using h
        · right; exact h
      have := r10_append (b :: t) v h'
      simp only [cons_append, r10_f] at this ⊢
      rw [this]
termination_by u => u.length
def rc (y : List Bool) : List Bool :=
  if y.getLast? = some true ∧ y.head? = some false then r10 y.tail.dropLast else r10 y
theorem rc_of_not (y : List Bool) (h : y.getLast? ≠ some true) : rc y = r10 y := by
  simp [rc, h]
theorem rc_of_head (y : List Bool) (h : y.head? ≠ some false) : rc y = r10 y := by
  simp [rc, h]
theorem rc_wrap (m : List Bool) : rc (false :: (m ++ [true])) = r10 m := by
  have h1 : (false :: (m ++ [true])).getLast? = some true := by
    rw [← List.cons_append, List.getLast?_append]; simp
  rw [rc, if_pos ⟨h1, by simp⟩]
  simp
theorem rc_end_false (m : List Bool) : rc (m ++ [false]) = r10 (m ++ [false]) :=
  rc_of_not _ (by simp)
theorem isRotated_cons_concat (a : Bool) (l : List Bool) : (a :: l) ~r (l ++ [a]) :=
  ⟨1, by simp⟩
theorem rc_rotate_one (a : Bool) (t : List Bool) : rc (t ++ [a]) ~r rc (a :: t) := by
  rcases List.eq_nil_or_concat t with rfl | ⟨L, b, rfl⟩
  · exact List.IsRotated.refl _
  simp only [List.concat_eq_append]
  cases a with
  | true =>
    cases L with
    | nil =>
      cases b with
      | true => exact List.IsRotated.refl _
      | false =>
        have e1 : rc ([] ++ [false] ++ [true]) = [] := by
          have := rc_wrap []; simpa using this
        have e2 : rc (true :: ([] ++ [false])) = [] := by
          rw [rc_of_head _ (by simp)]; simp
        rw [e1, e2]
    | cons c L =>
      cases c with
      | false =>
        have e1 : rc (false :: L ++ [b] ++ [true]) = r10 (L ++ [b]) := by
          have := rc_wrap (L ++ [b]); simpa using this
        have e2 : rc (true :: (false :: L ++ [b])) = r10 (L ++ [b]) := by
          rw [rc_of_head _ (by simp)]; simp
        rw [e1, e2]
      | true =>
        have e1 : rc (true :: L ++ [b] ++ [true]) = r10 (true :: (L ++ [b])) ++ [true] := by
          rw [rc_of_head _ (by simp)]
          have := r10_append (true :: (L ++ [b])) [true] (Or.inr (by simp))
          simpa using this
        have e2 : rc (true :: (true :: L ++ [b])) = true :: r10 (true :: (L ++ [b])) := by
          rw [rc_of_head _ (by simp)]; simp
        rw [e1, e2]; exact (isRotated_cons_concat _ _).symm
  | false =>
    cases b with
    | true =>
      have e1 : rc (L ++ [true] ++ [false]) = r10 L := by
        rw [rc_end_false]
        have := r10_append L [true, false] (Or.inr (by simp))
        simpa using this
      have e2 : rc (false :: (L ++ [true])) = r10 L := rc_wrap L
      rw [e1, e2]
    | false =>
      have e1 : rc (L ++ [false] ++ [false]) = r10 (L ++ [false]) ++ [false] := by
        rw [rc_end_false]
        have := r10_append (L ++ [false]) [false] (Or.inl (by simp))
        simpa using this
      have e2 : rc (false :: (L ++ [false])) = false :: r10 (L ++ [false]) := by
        have := rc_end_false (false :: L); simpa using this
      rw [e1, e2]; exact (isRotated_cons_concat _ _).symm
theorem rc_rotate (y : List Bool) : ∀ n, rc (y.rotate n) ~r rc y
  | 0 => by simp only [rotate_zero]; exact List.IsRotated.refl _
  | n + 1 => by
      have ih := rc_rotate y n
      rw [← List.rotate_rotate]
      refine List.IsRotated.trans ?_ ih
      generalize y.rotate n = z
      cases z with
      | nil => exact List.IsRotated.refl _
      | cons a t => simpa using rc_rotate_one a t
theorem rc_isRotated {y y' : List Bool} (h : y ~r y') : rc y ~r rc y' := by
  obtain ⟨n, rfl⟩ := h
  exact (rc_rotate y n).symm
def Q (s : ℕ) (y : List Bool) : ℕ := (rc^[s] y).count true
theorem Q_isRotated (s : ℕ) : ∀ {y y' : List Bool}, y ~r y' → Q s y = Q s y' := by
  induction s with
  | zero => intro y y' h; exact h.perm.count_eq true
  | succ s ih =>
    intro y y' h
    simp only [Q, Function.iterate_succ_apply]
    exact ih (rc_isRotated h)
def ht : List Bool → ℤ
  | [] => 0
  | a :: l => (if a then 1 else -1) + ht l
@[simp] theorem ht_nil : ht [] = 0 := rfl
@[simp] theorem ht_cons (a : Bool) (l : List Bool) : ht (a :: l) = (if a then 1 else -1) + ht l := rfl
theorem ht_append (u v : List Bool) : ht (u ++ v) = ht u + ht v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]; ring
def IsDyck (D : List Bool) : Prop := ht D = 0 ∧ ∀ i, 0 ≤ ht (D.take i)
theorem ht_r10 : ∀ l : List Bool, ht (r10 l) = ht l
  | [] => by simp
  | [a] => by simp
  | true :: false :: t => by simp [ht_r10 t]
  | true :: true :: t => by
      have := ht_r10 (true :: t)
      rw [r10_tt, ht_cons, this]; simp
  | false :: b :: t => by
      have := ht_r10 (b :: t)
      rw [r10_f, ht_cons, this]; simp
termination_by l => l.length
theorem prefix_r10 : ∀ (l : List Bool) (h : ℤ), (∀ i, 0 ≤ h + ht (l.take i)) →
    ∀ i, 0 ≤ h + ht ((r10 l).take i)
  | [], h, H => by simpa using H
  | [a], h, H => by simpa using H
  | true :: false :: t, h, H => by
      rw [r10_tf]
      refine prefix_r10 t h fun i => ?_
      have := H (i + 2); simpa using this
  | true :: true :: t, h, H => by
      intro i
      rw [r10_tt]
      cases i with
      | zero => simpa using H 0
      | succ i =>
        have := prefix_r10 (true :: t) (h + 1) (fun j => by
          have := H (j + 1); simp only [take_succ_cons, ht_cons] at this; simp at this ⊢; linarith) i
        simp only [take_succ_cons, ht_cons, if_true]; linarith
  | false :: b :: t, h, H => by
      intro i
      rw [r10_f]
      cases i with
      | zero => simpa using H 0
      | succ i =>
        have := prefix_r10 (b :: t) (h - 1) (fun j => by
          have := H (j + 1); simp only [take_succ_cons, ht_cons] at this; simp at this ⊢; linarith) i
        simp only [take_succ_cons, ht_cons]; simp; linarith
termination_by l => l.length
theorem IsDyck.del {D : List Bool} (hD : IsDyck D) : IsDyck (r10 D) :=
  ⟨by rw [ht_r10]; exact hD.1, fun i => by simpa using prefix_r10 D 0 (by simpa using hD.2) i⟩
theorem IsDyck.iterate_r10 {D : List Bool} (hD : IsDyck D) : ∀ s, IsDyck (r10^[s] D)
  | 0 => hD
  | s + 1 => by rw [Function.iterate_succ_apply']; exact (hD.iterate_r10 s).del
theorem IsDyck.shape {D : List Bool} (hD : IsDyck D) (hne : D ≠ []) :
    ∃ m, D = true :: (m ++ [false]) := by
  obtain ⟨a, E, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha : a = true := by
    have := hD.2 1; cases a <;> simp at this ⊢
  subst ha
  rcases List.eq_nil_or_concat E with rfl | ⟨m, b, rfl⟩
  · have := hD.1; simp at this
  simp only [List.concat_eq_append] at *
  · refine ⟨m, ?_⟩
    cases b with
    | false => rfl
    | true =>
      have h1 := hD.1
      have h2 := hD.2 (m.length + 1)
      rw [← cons_append, ht_append] at h1
      have : (true :: (m ++ [true])).take (m.length + 1) = true :: m := by
        rw [take_succ_cons, take_left' rfl]
      rw [this] at h2
      exfalso; simp at h1 h2; linarith
theorem IsDyck.getLast {D : List Bool} (hD : IsDyck D) : (false :: D).getLast? = some false := by
  rcases eq_or_ne D [] with rfl | hne
  · simp
  · obtain ⟨m, rfl⟩ := hD.shape hne
    rw [show false :: true :: (m ++ [false]) = (false :: true :: m) ++ [false] from rfl,
      List.getLast?_append]
    simp
def xU (Ds : List (List Bool)) : List Bool := (Ds.map (false :: ·)).flatten
def fU (Ds : List (List Bool)) : List Bool := (Ds.map fun D => false :: D.map not).flatten
theorem r10_flatten : ∀ Us : List (List Bool), (∀ U ∈ Us, U.getLast? = some false) →
    r10 Us.flatten = (Us.map r10).flatten
  | [], _ => by simp
  | U :: Us, h => by
      rw [flatten_cons, r10_append U _ (Or.inl (by rw [h U (mem_cons_self ..)]; simp)),
        r10_flatten Us (fun V hV => h V (mem_cons_of_mem _ hV))]
      simp
theorem getLast_flatten : ∀ Us : List (List Bool), Us ≠ [] → (∀ U ∈ Us, U.getLast? = some false) →
    Us.flatten.getLast? = some false
  | [], h, _ => (h rfl).elim
  | [U], _, h => by simpa using h U (mem_cons_self ..)
  | U :: V :: Us, _, h => by
      rw [flatten_cons, getLast?_append,
        getLast_flatten (V :: Us) (by simp) (fun W hW => h W (mem_cons_of_mem _ hW))]
      rfl
theorem unit_r10 {D : List Bool} (hD : IsDyck D) :
    r10 (D.map not ++ [false]) = false :: (r10 D).map not := by
  rcases eq_or_ne D [] with rfl | hne
  · simp
  obtain ⟨m, rfl⟩ := hD.shape hne
  have e : (true :: (m ++ [false])).map not ++ [false] = (false :: m.map not) ++ [true, false] := by
    simp
  rw [e, r10_append _ _ (Or.inr (by simp)), r10_f, (r10_r01 (m.map not)).1, compl_r10]
  simp
theorem rc_xU (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D) :
    rc (xU Ds) = xU (Ds.map r10) := by
  have hl : ∀ U ∈ Ds.map (false :: ·), U.getLast? = some false := by
    intro U hU
    obtain ⟨D, hD', rfl⟩ := List.mem_map.mp hU
    exact (hD D hD').getLast
  rw [xU, rc_of_not _ (by rw [getLast_flatten _ (by simpa using hne) hl]; simp),
    r10_flatten _ hl, xU, map_map, map_map]
  congr 1
  apply map_congr_left
  intro D _
  simp
theorem fU_isRotated (Ds : List (List Bool)) (hne : Ds ≠ []) :
    fU Ds ~r ((Ds.map fun D => D.map not ++ [false]).flatten) := by
  have key : ∀ Es : List (List Bool),
      (Es.map fun D => false :: D.map not).flatten ++ [false] =
        false :: (Es.map fun D => D.map not ++ [false]).flatten := by
    intro Es
    induction Es with
    | nil => simp
    | cons E Es ih => simp [ih]
  obtain ⟨D, Es, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨1, ?_⟩
  have : fU (D :: Es) = false :: (D.map not ++ (Es.map fun D => false :: D.map not).flatten) := by
    simp [fU]
  rw [this, rotate_cons_succ, rotate_zero, append_assoc, key]
  simp
theorem rc_fU (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D) :
    rc (fU Ds) ~r fU (Ds.map r10) := by
  have hl : ∀ U ∈ Ds.map (fun D => D.map not ++ [false]), U.getLast? = some false := by
    intro U hU
    obtain ⟨D, -, rfl⟩ := List.mem_map.mp hU
    simp
  refine (rc_isRotated (fU_isRotated Ds hne)).trans ?_
  rw [rc_of_not _ (by rw [getLast_flatten _ (by simpa using hne) hl]; simp), r10_flatten _ hl,
    fU, map_map, map_map]
  have : ∀ D ∈ Ds, (r10 ∘ fun D => D.map not ++ [false]) D =
      ((fun D => false :: D.map not) ∘ r10) D := fun D hD' => unit_r10 (hD D hD')
  rw [map_congr_left this]
theorem count_fU (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) :
    (fU Ds).count true = (xU Ds).count true := by
  have hc : ∀ D : List Bool, (D.map not).count true = D.count false := by
    intro D; induction D with
    | nil => rfl
    | cons a D ih => cases a <;> simp [count_cons, ih]
  have hb : ∀ D : List Bool, ht D = (D.count true : ℤ) - D.count false := by
    intro D; induction D with
    | nil => simp
    | cons a D ih => cases a <;> simp [count_cons, ih] <;> ring
  induction Ds with
  | nil => rfl
  | cons D Ds ih =>
    have h1 := ih (fun E hE => hD E (mem_cons_of_mem _ hE))
    have h2 : D.count false = D.count true := by
      have := (hD D (mem_cons_self ..)).1; rw [hb] at this; omega
    simp only [fU, xU, map_cons, flatten_cons, count_append, count_cons] at h1 ⊢
    rw [h1, hc, h2]
theorem Q_fU (s : ℕ) : ∀ Ds : List (List Bool), Ds ≠ [] → (∀ D ∈ Ds, IsDyck D) →
    Q s (fU Ds) = Q s (xU Ds) := by
  induction s with
  | zero => intro Ds _ hD; exact count_fU Ds hD
  | succ s ih =>
    intro Ds hne hD
    have hD' : ∀ D ∈ Ds.map r10, IsDyck D := by
      intro D hD''
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD''
      exact (hD E hE).del
    have hne' : Ds.map r10 ≠ [] := by simpa using hne
    simp only [Q, Function.iterate_succ_apply]
    rw [show (rc^[s] (rc (fU Ds))).count true = Q s (rc (fU Ds)) from rfl,
      Q_isRotated s (rc_fU Ds hne hD), ih _ hne' hD', rc_xU Ds hne hD]
    rfl
theorem Q_xU (s : ℕ) : ∀ Ds : List (List Bool), Ds ≠ [] → (∀ D ∈ Ds, IsDyck D) →
    Q s (xU Ds) = (Ds.map fun D => (r10^[s] D).count true).sum := by
  intro Ds hne hD
  have hit : ∀ j, rc^[j] (xU Ds) = xU (Ds.map (r10^[j])) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, rc_xU _ (by simpa using hne)
        (fun D hD' => by
          obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD'
          exact (hD E hE).iterate_r10 j), map_map]
      congr 1
      apply map_congr_left
      intro D _
      simp [Function.iterate_succ_apply']
  rw [Q, hit, xU, count_flatten, map_map, map_map]
  congr 1
end KneserW
namespace MMN
open List KneserW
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
structure CutOK (L : List (Bool × Bool)) : Prop where
  disj : ∀ q ∈ L, ¬ (q.1 = true ∧ q.2 = true)
  nonneg : ∀ P S, L = P ++ S → 0 ≤ hsum P
  sep : ∀ P S, L = P ++ (false, false) :: S → hsum P = 0
  tot : hsum L = 0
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
namespace KneserFactor
open Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
def sgn (x : Finset (Fin n)) (p : Fin n) : ℤ := if p ∈ x then 1 else -1
def wsum (x : Finset (Fin n)) (i : Fin n) (d : ℕ) : ℤ :=
  ∑ e ∈ range d, sgn x (i + (e : Fin n))
theorem sgn_cases (x : Finset (Fin n)) (p : Fin n) : sgn x p = 1 ∨ sgn x p = -1 := by
  unfold sgn; split_ifs <;> simp
theorem wsum_zero (x : Finset (Fin n)) (i : Fin n) : wsum x i 0 = 0 := by simp [wsum]
theorem wsum_succ (x : Finset (Fin n)) (i : Fin n) (d : ℕ) :
    wsum x i (d + 1) = wsum x i d + sgn x (i + (d : Fin n)) := by
  simp [wsum, sum_range_succ]
theorem wsum_add (x : Finset (Fin n)) (i : Fin n) (a b : ℕ) :
    wsum x i (a + b) = wsum x i a + wsum x (i + (a : Fin n)) b := by
  simp only [wsum, sum_range_add, Nat.cast_add, add_assoc]
theorem wsum_one (x : Finset (Fin n)) (i : Fin n) (hi : i ∈ x) : wsum x i 1 = 1 := by
  simp [wsum, sgn, hi]
theorem wsum_full (x : Finset (Fin n)) (i : Fin n) :
    wsum x i n = 2 * (x.card : ℤ) - n := by
  have hbij : ∑ e ∈ range n, sgn x (i + (e : Fin n)) = ∑ p : Fin n, sgn x p := by
    refine Finset.sum_bij (fun e _ => i + (e : Fin n)) (by simp) ?_ ?_ (by simp)
    · intro a ha b hb hab
      have h := add_left_cancel hab
      have := congrArg Fin.val h
      simp only [Fin.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt (mem_range.mp hb)] at this
    · intro p _
      refine ⟨(p - i).val, mem_range.mpr (p - i).isLt, ?_⟩
      simp
  rw [wsum, hbij]
  simp only [sgn]
  rw [Finset.sum_ite]
  simp only [sum_const, smul_eq_mul, mul_one, mul_neg]
  have h1 : (univ.filter fun p : Fin n => p ∈ x) = x := by ext; simp
  have h2 : (univ.filter fun p : Fin n => p ∉ x).card = n - x.card := by
    rw [filter_not, h1, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  rw [h1, h2]
  have : x.card ≤ n := by simpa using card_le_univ x
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  rw [Nat.cast_sub this]
  ring
theorem wsum_step (x : Finset (Fin n)) (i : Fin n) (d : ℕ) :
    wsum x i (d + 1) = wsum x i d + 1 ∨ wsum x i (d + 1) = wsum x i d - 1 := by
  rw [wsum_succ]; rcases sgn_cases x (i + (d : Fin n)) with h | h <;> simp [h, sub_eq_add_neg]
theorem exists_zero_of_pos_neg (g : ℕ → ℤ) (hg : ∀ d, g (d + 1) = g d + 1 ∨ g (d + 1) = g d - 1)
    (a b : ℕ) (hab : a ≤ b) (ha : 0 < g a) (hb : g b < 0) : ∃ c, a < c ∧ c < b ∧ g c = 0 := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    rcases lt_trichotomy (g b) 0 with h | h | h
    · obtain ⟨c, h1, h2, h3⟩ := ih h; exact ⟨c, h1, by omega, h3⟩
    · refine ⟨b, ?_, by omega, h⟩
      rcases Nat.eq_or_lt_of_le hab with e | e
      · subst e; omega
      · exact e
    · rcases hg b with e | e <;> omega
variable (x : Finset (Fin n))
noncomputable def ret (i : Fin n) : ℕ := by
  classical
  exact if h : ∃ d, 1 ≤ d ∧ wsum x i d = 0 then Nat.find h else 0
theorem exists_ret (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) :
    ∃ d, 1 ≤ d ∧ wsum x i d = 0 := by
  obtain ⟨c, h1, -, h3⟩ := exists_zero_of_pos_neg (wsum x i) (wsum_step x i) 1 n
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) (by rw [wsum_one x i hi]; norm_num)
    (by rw [wsum_full]; omega)
  exact ⟨c, by omega, h3⟩
theorem ret_spec (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) :
    2 ≤ ret x i ∧ ret x i < n ∧ wsum x i (ret x i) = 0 ∧
      ∀ d, 1 ≤ d → d < ret x i → 0 < wsum x i d := by
  classical
  have hex := exists_ret x hx i hi
  have hr : ret x i = Nat.find hex := by simp [ret, hex]
  have hspec := Nat.find_spec hex
  have hmin : ∀ d, 1 ≤ d → d < Nat.find hex → wsum x i d ≠ 0 := fun d h1 h2 h3 =>
    Nat.find_min hex h2 ⟨h1, h3⟩
  rw [hr]
  have h1 : wsum x i 1 = 1 := wsum_one x i hi
  have hge2 : 2 ≤ Nat.find hex := by
    rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · have : Nat.find hex = 1 := by omega
      rw [this] at hspec; rw [h1] at hspec; simp at hspec
    · exact h
  have hpos : ∀ d, 1 ≤ d → d < Nat.find hex → 0 < wsum x i d := by
    intro d hd1 hd2
    induction d, hd1 using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ d hd ih =>
      have := ih (by omega)
      have hne := hmin (d + 1) (by omega) hd2
      rcases wsum_step x i d with e | e <;> omega
  refine ⟨hge2, ?_, hspec.2, hpos⟩
  by_contra hcon
  simp only [not_lt] at hcon
  have := hpos n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  rcases Nat.eq_or_lt_of_le hcon with e | e
  · rw [← e, wsum_full] at hspec; omega
  · have := this e; rw [wsum_full] at this; omega
noncomputable def mate (i : Fin n) : Fin n := i + ((ret x i - 1 : ℕ) : Fin n)
noncomputable def fac : Finset (Fin n) := by
  classical
  exact x.image (mate x)
theorem mate_not_mem (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) : mate x i ∉ x := by
  obtain ⟨h2, -, h0, hpos⟩ := ret_spec x hx i hi
  have hp := hpos (ret x i - 1) (by omega) (by omega)
  have hs := wsum_succ x i (ret x i - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ ret x i), h0] at hs
  intro hm
  have : sgn x (i + ((ret x i - 1 : ℕ) : Fin n)) = 1 := by simp [sgn, mate] at hm ⊢; exact hm
  omega
theorem mate_injOn (hx : 2 * x.card < n) : Set.InjOn (mate x) x := by
  intro i hi i' hi' h
  obtain ⟨a2, alt, a0, apos⟩ := ret_spec x hx i hi
  obtain ⟨b2, blt, b0, bpos⟩ := ret_spec x hx i' hi'
  simp only [mate] at h
  have key : ∀ (i i' : Fin n) (hi : i ∈ x) (hi' : i' ∈ x),
      i + ((ret x i - 1 : ℕ) : Fin n) = i' + ((ret x i' - 1 : ℕ) : Fin n) →
      ret x i' < ret x i → False := by
    intro i i' hi hi' h hlt
    obtain ⟨a2, alt, a0, apos⟩ := ret_spec x hx i hi
    obtain ⟨b2, blt, b0, bpos⟩ := ret_spec x hx i' hi'
    set D := ret x i
    set D' := ret x i'
    have hcast : ((D - 1 : ℕ) : Fin n) = ((D - D' : ℕ) : Fin n) + ((D' - 1 : ℕ) : Fin n) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [hcast, ← add_assoc] at h
    have hi'eq : i' = i + ((D - D' : ℕ) : Fin n) := (add_right_cancel h).symm
    have hsplit := wsum_add x i (D - D') D'
    rw [Nat.sub_add_cancel hlt.le, ← hi'eq, a0, b0] at hsplit
    have := apos (D - D') (by omega) (by omega)
    omega
  rcases lt_trichotomy (ret x i) (ret x i') with hl | he | hl
  · exact (key i' i hi' hi h.symm hl).elim
  · rw [he] at h; exact add_right_cancel h
  · exact (key i i' hi hi' h hl).elim
theorem card_fac (hx : 2 * x.card < n) : (fac x).card = x.card := by
  classical
  simp only [fac]
  exact card_image_of_injOn (mate_injOn x hx)
theorem disjoint_fac (hx : 2 * x.card < n) : Disjoint x (fac x) := by
  classical
  rw [disjoint_right]
  intro j hj
  simp only [fac, mem_image] at hj
  obtain ⟨i, hi, rfl⟩ := hj
  exact mate_not_mem x hx i hi
theorem ret_eq_of (i : Fin n) (d : ℕ) (hd : 1 ≤ d) (h0 : wsum x i d = 0)
    (hpos : ∀ t, 1 ≤ t → t < d → wsum x i t ≠ 0) : ret x i = d := by
  classical
  have hex : ∃ d, 1 ≤ d ∧ wsum x i d = 0 := ⟨d, hd, h0⟩
  have hr : ret x i = Nat.find hex := by simp [ret, hex]
  rw [hr, Nat.find_eq_iff]
  exact ⟨⟨hd, h0⟩, fun t ht ⟨h1, h2⟩ => hpos t h1 ht h2⟩
theorem mem_fac_of_window (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) (e : ℕ)
    (he : e < ret x i) (hp : i + (e : Fin n) ∉ x) : i + (e : Fin n) ∈ fac x := by
  classical
  obtain ⟨r2, rlt, r0, rpos⟩ := ret_spec x hx i hi
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at hp; exact (hp hi).elim
    · exact h
  have hwe : 0 < wsum x i e := rpos e he1 he
  have hstep : wsum x i (e + 1) = wsum x i e - 1 := by
    rw [wsum_succ]; simp [sgn, hp]; ring
  set h := wsum x i (e + 1) with hh
  have hS : ((range (e + 1)).filter fun t => wsum x i t = h).Nonempty := by
    rcases eq_or_lt_of_le (show (0 : ℤ) ≤ h by omega) with h0 | h0
    · exact ⟨0, by simp [wsum_zero, ← h0]⟩
    · obtain ⟨c, -, hc2, hc3⟩ := exists_zero_of_pos_neg (fun t => h - wsum x i t)
        (fun t => by rcases wsum_step x i t with q | q <;> simp only [q] <;> omega) 0 e
        (Nat.zero_le _) (by simp [wsum_zero]; omega) (by simp; omega)
      exact ⟨c, by simp; constructor <;> omega⟩
  set e' := ((range (e + 1)).filter fun t => wsum x i t = h).max' hS with he'
  have he'mem := max'_mem _ hS
  rw [← he', mem_filter, mem_range] at he'mem
  have he'max : ∀ t, t ≤ e → wsum x i t = h → t ≤ e' := fun t ht1 ht2 =>
    le_max' _ t (by simp; exact ⟨by omega, ht2⟩)
  have he'lt : e' < e := by
    rcases Nat.lt_or_ge e' e with q | q
    · exact q
    · have : e' = e := by omega
      rw [this] at he'mem; omega
  have habove : ∀ t, e' < t → t ≤ e → h < wsum x i t := by
    intro t ht1 ht2
    by_contra hcon
    simp only [not_lt] at hcon
    rcases eq_or_lt_of_le hcon with q | q
    · have := he'max t ht2 q; omega
    · obtain ⟨c, hc1, hc2, hc3⟩ := exists_zero_of_pos_neg (fun s => h - wsum x i s)
        (fun s => by rcases wsum_step x i s with q | q <;> rw [q] <;> omega) t e ht2
        (by omega) (by omega)
      have := he'max c (by omega) (by omega)
      omega
  have hsplit : ∀ t, wsum x i (e' + t) = h + wsum x (i + (e' : Fin n)) t := by
    intro t; rw [wsum_add, he'mem.2]
  have hq : i + (e' : Fin n) ∈ x := by
    have h1 := habove (e' + 1) (by omega) (by omega)
    have h2 := wsum_succ x i e'
    rw [he'mem.2] at h2
    by_contra hc
    have : sgn x (i + (e' : Fin n)) = -1 := by simp [sgn, hc]
    omega
  have hret : ret x (i + (e' : Fin n)) = e + 1 - e' := by
    apply ret_eq_of x _ _ (by omega)
    · have := hsplit (e + 1 - e'); rw [Nat.add_sub_cancel' (by omega)] at this; omega
    · intro t ht1 ht2
      have := hsplit t
      have := habove (e' + t) (by omega) (by omega)
      omega
  simp only [fac, mem_image]
  refine ⟨i + (e' : Fin n), hq, ?_⟩
  simp only [mate, hret, add_assoc, ← Nat.cast_add]
  congr 2; omega
theorem mem_fac_iff_window (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) (e : ℕ)
    (he : e < ret x i) : i + (e : Fin n) ∈ fac x ↔ i + (e : Fin n) ∉ x := by
  constructor
  · intro h hm; exact Finset.disjoint_left.mp (disjoint_fac x hx) hm h
  · exact mem_fac_of_window x hx i hi e he
def bsum (y : Finset (Fin n)) (j : Fin n) (d : ℕ) : ℤ :=
  ∑ e ∈ range d, sgn y (j - (e : Fin n))
noncomputable def rret (y : Finset (Fin n)) (j : Fin n) : ℕ := by
  classical
  exact if h : ∃ d, 1 ≤ d ∧ bsum y j d = 0 then Nat.find h else 0
noncomputable def rmate (y : Finset (Fin n)) (j : Fin n) : Fin n :=
  j - ((rret y j - 1 : ℕ) : Fin n)
theorem rmate_mate (hx : 2 * x.card < n) (i : Fin n) (hi : i ∈ x) :
    rmate (fac x) (mate x i) = i := by
  classical
  obtain ⟨r2, rlt, r0, rpos⟩ := ret_spec x hx i hi
  set D := ret x i with hD
  have hb : ∀ d, d ≤ D → bsum (fac x) (mate x i) d = wsum x i (D - d) := by
    intro d hd
    induction d with
    | zero => simp [bsum, r0]
    | succ d ih =>
      have ih := ih (by omega)
      have hpos : (mate x i) - (d : Fin n) = i + ((D - 1 - d : ℕ) : Fin n) := by
        simp only [mate, ← hD]
        rw [sub_eq_iff_eq_add, add_assoc, ← Nat.cast_add]
        congr 2; omega
      have hc := mem_fac_iff_window x hx i hi (D - 1 - d) (by omega)
      have hw := wsum_succ x i (D - 1 - d)
      rw [show D - 1 - d + 1 = D - d by omega] at hw
      rw [bsum, sum_range_succ, ← bsum, ih, hpos, show D - (d + 1) = D - 1 - d by omega]
      set p := i + ((D - 1 - d : ℕ) : Fin n)
      by_cases hm : p ∈ x
      · have : p ∉ fac x := fun h => (hc.mp h) hm
        rw [show sgn x p = 1 from if_pos hm] at hw
        rw [show sgn (fac x) p = -1 from if_neg this]; omega
      · have : p ∈ fac x := hc.mpr hm
        rw [show sgn x p = -1 from if_neg hm] at hw
        rw [show sgn (fac x) p = 1 from if_pos this]; omega
  have hex : ∃ d, 1 ≤ d ∧ bsum (fac x) (mate x i) d = 0 := ⟨D, by omega, by rw [hb D le_rfl]; simp [wsum_zero]⟩
  have hr : rret (fac x) (mate x i) = D := by
    simp only [rret, hex, dif_pos]
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, by rw [hb D le_rfl]; simp [wsum_zero]⟩, ?_⟩
    intro t ht ⟨h1, h2⟩
    rw [hb t (by omega)] at h2
    have := rpos (D - t) (by omega) (by omega)
    omega
  unfold rmate; rw [hr]; unfold mate; rw [← hD]
  exact add_sub_cancel_right _ _
theorem fac_inj {x x' : Finset (Fin n)} (hx : 2 * x.card < n) (hx' : 2 * x'.card < n)
    (h : fac x = fac x') : x = x' := by
  classical
  have key : ∀ z : Finset (Fin n), 2 * z.card < n → z = (fac z).image (rmate (fac z)) := by
    intro z hz
    ext i
    simp only [mem_image]
    constructor
    · intro hi
      exact ⟨mate z i, by simp only [fac, mem_image]; exact ⟨i, hi, rfl⟩, rmate_mate z hz i hi⟩
    · rintro ⟨j, hj, rfl⟩
      simp only [fac, mem_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      rw [rmate_mate z hz i hi]; exact hi
  rw [key x hx, key x' hx', h]
def kneser (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1
theorem exists_factor (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k < n) :
    ∃ σ : Equiv.Perm {s : Finset (Fin n) // s.card = k},
      (∀ s, (σ s).1 = fac s.1) ∧ ∀ s, (kneser n k).Adj s (σ s) := by
  let F : {s : Finset (Fin n) // s.card = k} → {s : Finset (Fin n) // s.card = k} :=
    fun s => ⟨fac s.1, by rw [card_fac s.1 (by rw [s.2]; exact hn), s.2]⟩
  have hF : Function.Injective F := fun s t h =>
    Subtype.ext (fac_inj (by rw [s.2]; exact hn) (by rw [t.2]; exact hn) (congrArg Subtype.val h))
  have hbij : Function.Bijective F := hF.bijective_of_finite
  refine ⟨Equiv.ofBijective F hbij, fun s => rfl, fun s => ?_⟩
  simp only [kneser, SimpleGraph.fromRel_adj]
  have hd : Disjoint s.1 (fac s.1) := disjoint_fac s.1 (by rw [s.2]; exact hn)
  refine ⟨fun h => ?_, Or.inl hd⟩
  have h' : s.1 = fac s.1 := congrArg Subtype.val h
  have : s.1 = ∅ := by
    rw [← h'] at hd; exact disjoint_self.mp hd
  have := s.2; rw [‹s.1 = ∅›] at this; simp at this; omega
end KneserFactor
namespace MMN
open Finset KneserFactor KneserW Fin.CommRing
variable {n : ℕ} [NeZero n]
def word (x : Finset (Fin n)) : List Bool := List.ofFn fun j : Fin n => decide (j ∈ x)
noncomputable def pt (x : Finset (Fin n)) (c : Fin n) (s : ℕ) : Bool × Bool :=
  (decide (c + (s : Fin n) ∈ x), decide (c + (s : Fin n) ∈ fac x))
noncomputable def cutL (x : Finset (Fin n)) (c : Fin n) : List (Bool × Bool) := List.ofFn fun t : Fin n => pt x c t.val
def off (c j : Fin n) : ℕ := (j - c).val
theorem add_off (c j : Fin n) : c + ((off c j : ℕ) : Fin n) = j := by
  simp only [off, Fin.cast_val_eq_self]; ring
theorem off_add {c : Fin n} {s : ℕ} (hs : s < n) : off c (c + (s : Fin n)) = s := by
  simp only [off, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hs]
theorem off_lt (c j : Fin n) : off c j < n := (j - c).isLt
section Window
variable (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n) (hcx : c ∉ x) (hcf : c ∉ fac x)
include hx hcx hcf
theorem window_mem (i : Fin n) (hi : i ∈ x) (e : ℕ) (he : e < ret x i) : i + (e : Fin n) ≠ c := by
  intro h
  by_cases hm : i + (e : Fin n) ∈ x
  · exact hcx (h ▸ hm)
  · exact hcf (h ▸ mem_fac_of_window x hx i hi e he hm)
theorem window_off (i : Fin n) (hi : i ∈ x) (e : ℕ) (he : e < ret x i) :
    off c i + e < n ∧ off c (i + (e : Fin n)) = off c i + e := by
  have hlt : off c i + e < n := by
    by_contra hge
    push_neg at hge
    have hoi := off_lt c i
    have he' : n - off c i < ret x i := by omega
    apply window_mem x hx c hcx hcf i hi (n - off c i) he'
    rw [show i + ((n - off c i : ℕ) : Fin n) = c + ((off c i + (n - off c i) : ℕ) : Fin n) by
      rw [Nat.cast_add, ← add_assoc, add_off], Nat.add_sub_cancel' hoi.le, Fin.natCast_self, add_zero]
  refine ⟨hlt, ?_⟩
  have : i + (e : Fin n) = c + ((off c i + e : ℕ) : Fin n) := by
    rw [Nat.cast_add, ← add_assoc, add_off]
  rw [this, off_add hlt]
theorem off_mate (i : Fin n) (hi : i ∈ x) :
    off c (mate x i) = off c i + (ret x i - 1) ∧ off c i < off c (mate x i) := by
  have h2 := (ret_spec x hx i hi).1
  have := window_off x hx c hcx hcf i hi (ret x i - 1) (by omega)
  refine ⟨this.2, ?_⟩
  rw [mate, this.2]; omega
end Window
def cnt (y : Finset (Fin n)) (c : Fin n) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s : ℕ => c + (s : Fin n) ∈ y).card
theorem cnt_succ (y : Finset (Fin n)) (c : Fin n) (t : ℕ) :
    cnt y c (t + 1) = cnt y c t + if c + (t : Fin n) ∈ y then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl
theorem hsum_take (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n) :
    ∀ t, t ≤ n → hsum ((cutL x c).take t) = (cnt x c t : ℤ) - cnt (fac x) c t
  | 0, _ => by simp [cnt]
  | t + 1, ht => by
    have hlen : t < (cutL x c).length := by simp [cutL]; omega
    rw [List.take_succ_eq_append_getElem hlen, hsum_append, hsum_take x hx c t (by omega),
      cnt_succ, cnt_succ]
    have hd : ¬ (c + (t : Fin n) ∈ x ∧ c + (t : Fin n) ∈ fac x) := fun h =>
      Finset.disjoint_left.mp (disjoint_fac x hx) h.1 h.2
    simp only [cutL, List.getElem_ofFn, pt, hsum_cons, hsum_nil, decide_eq_true_eq]
    by_cases h1 : c + (t : Fin n) ∈ x
    · have h2 : c + (t : Fin n) ∉ fac x := fun h => hd ⟨h1, h⟩
      simp [h1, h2]; ring
    · by_cases h2 : c + (t : Fin n) ∈ fac x <;> simp [h1, h2] <;> ring
theorem word_rotate (c : Fin n) (y : Finset (Fin n)) :
    (word y).rotate c.val = List.ofFn fun t : Fin n => decide (c + ((t.val : ℕ) : Fin n) ∈ y) := by
  apply List.ext_getElem (by simp [word])
  intro k h1 h2
  have hk : k < n := by simpa using h2
  simp only [List.getElem_rotate, word, List.getElem_ofFn, List.length_ofFn]
  congr 2
  ext
  simp only [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hk]
  rw [Nat.add_comm]
section Counts
variable (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n) (hcx : c ∉ x) (hcf : c ∉ fac x)
include hx hcx hcf
theorem cnt_fac_le (t : ℕ) (ht : t ≤ n) : cnt (fac x) c t ≤ cnt x c t := by
  classical
  let D := (Finset.range t).filter fun s : ℕ => c + (s : Fin n) ∈ x ∧ off c (mate x (c + (s : Fin n))) < t
  have h1 : cnt (fac x) c t ≤ D.card := by
    apply card_le_card_of_surjOn (fun s : ℕ => off c (mate x (c + (s : Fin n))))
    intro s' hs'
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hs'
    obtain ⟨hs't, hs'f⟩ := hs'
    obtain ⟨i, hi, hmi⟩ : ∃ i ∈ x, mate x i = c + (s' : Fin n) := by
      simpa [fac] using hs'f
    have hs'n : s' < n := by omega
    have hom := (off_mate x hx c hcx hcf i hi).2
    rw [hmi, off_add hs'n] at hom
    refine ⟨off c i, ?_, ?_⟩
    · simp only [coe_filter, mem_range, Set.mem_setOf_eq, D, add_off]
      refine ⟨by omega, hi, ?_⟩
      rw [hmi, off_add hs'n]; exact hs't
    · simp only [add_off, hmi, off_add hs'n]
  have h2 : D.card ≤ cnt x c t := card_le_card (fun s hs => by
    simp only [D, mem_filter] at hs; simp only [cnt, mem_filter]; exact ⟨hs.1, hs.2.1⟩)
  omega
theorem cnt_le_fac (t : ℕ) (ht : t ≤ n)
    (hsep : t = n ∨ (c + (t : Fin n) ∉ x ∧ c + (t : Fin n) ∉ fac x)) :
    cnt x c t ≤ cnt (fac x) c t := by
  classical
  apply card_le_card_of_injOn (fun s : ℕ => off c (mate x (c + (s : Fin n))))
  · intro s hs
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hs ⊢
    obtain ⟨hst, hsx⟩ := hs
    have hsn : s < n := by omega
    have hom := (off_mate x hx c hcx hcf _ hsx).1
    rw [off_add hsn] at hom
    refine ⟨?_, by rw [add_off]; exact mem_image_of_mem _ hsx⟩
    rcases hsep with rfl | ⟨h1, h2⟩
    · exact off_lt _ _
    · by_contra hge; push_neg at hge
      have h2r := (ret_spec x hx _ hsx).1
      have he : t - s < ret x (c + (s : Fin n)) := by omega
      apply window_mem x hx c hcx hcf _ hsx (t - s) he |> fun hne => ?_
      by_cases hm : c + (s : Fin n) + ((t - s : ℕ) : Fin n) ∈ x
      · apply h1
        rwa [show c + (s : Fin n) + ((t - s : ℕ) : Fin n) = c + (t : Fin n) by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]] at hm
      · have := mem_fac_of_window x hx _ hsx (t - s) he hm
        apply h2
        rwa [show c + (s : Fin n) + ((t - s : ℕ) : Fin n) = c + (t : Fin n) by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]] at this
  · intro s hs s' hs' h
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hs hs'
    have h' : mate x (c + (s : Fin n)) = mate x (c + (s' : Fin n)) := by
      rw [← add_off c (mate x _), ← add_off c (mate x (c + (s' : Fin n)))]
      exact congrArg (fun m : ℕ => c + (m : Fin n)) h
    have := mate_injOn x hx hs.2 hs'.2 h'
    have := congrArg (off c) this
    rwa [off_add (by omega), off_add (by omega)] at this
theorem cutOK : CutOK (cutL x c) := by
  have hlen : (cutL x c).length = n := by simp [cutL]
  refine ⟨fun q hq => ?_, fun P S h => ?_, fun P S h => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
    simp only [pt, decide_eq_true_eq]
    exact fun h => Finset.disjoint_left.mp (disjoint_fac x hx) h.1 h.2
  · have hP : P = (cutL x c).take P.length := by rw [h]; simp
    have hl : P.length ≤ n := by rw [← hlen, h]; simp
    rw [hP, hsum_take x hx c _ hl]
    have := cnt_fac_le x hx c hcx hcf P.length hl; omega
  · have hP : P = (cutL x c).take P.length := by rw [h]; simp
    have hl : P.length < n := by rw [← hlen, h]; simp
    have hget : (cutL x c)[P.length]'(by omega) = (false, false) := by simp [h]
    simp only [cutL, List.getElem_ofFn, pt, Prod.mk.injEq, decide_eq_false_iff_not] at hget
    rw [hP, hsum_take x hx c _ hl.le]
    have := cnt_fac_le x hx c hcx hcf P.length hl.le
    have := cnt_le_fac x hx c hcx hcf P.length hl.le (Or.inr hget); omega
  · have : cutL x c = (cutL x c).take n := (List.take_of_length_le (by rw [hlen])).symm
    rw [this, hsum_take x hx c n le_rfl]
    have := cnt_fac_le x hx c hcx hcf n le_rfl
    have := cnt_le_fac x hx c hcx hcf n le_rfl (Or.inl rfl); omega
theorem cut_exists : ∃ Ds : List (List Bool), Ds ≠ [] ∧ (∀ D ∈ Ds, IsDyck D) ∧
    (word x).rotate c.val = xU Ds ∧ (word (fac x)).rotate c.val = fU Ds := by
  have hhead : (cutL x c).head? = some (false, false) := by
    have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [List.head?_eq_getElem?, cutL, List.getElem?_ofFn]
    simp [hn0, pt, hcx, hcf]
  obtain ⟨Ds, hne, hD, h1, h2⟩ := cut_form (cutL x c) hhead (cutOK x hx c hcx hcf)
  refine ⟨Ds, hne, hD, ?_, ?_⟩
  · rw [word_rotate c, ← h1, cutL, List.map_ofFn]; rfl
  · rw [word_rotate c, ← h2, cutL, List.map_ofFn]; rfl
end Counts
theorem exists_unmatched (x : Finset (Fin n)) (hx : 2 * x.card < n) : ∃ c, c ∉ x ∧ c ∉ fac x := by
  classical
  by_contra h
  push_neg at h
  have : (univ : Finset (Fin n)) ⊆ x ∪ fac x := fun c _ => by
    by_cases hc : c ∈ x
    · exact mem_union_left _ hc
    · exact mem_union_right _ (h c hc)
  have h1 := card_le_card this
  have h2 := card_union_le x (fac x)
  rw [card_univ, Fintype.card_fin, card_fac x hx] at *
  omega
theorem Q_word_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (s : ℕ) :
    Q s (word (fac x)) = Q s (word x) := by
  obtain ⟨c, hcx, hcf⟩ := exists_unmatched x hx
  obtain ⟨Ds, hne, hD, h1, h2⟩ := cut_exists x hx c hcx hcf
  rw [Q_isRotated s (⟨c.val, rfl⟩ : word (fac x) ~r (word (fac x)).rotate c.val),
    Q_isRotated s (⟨c.val, rfl⟩ : word x ~r (word x).rotate c.val), h1, h2, Q_fU s Ds hne hD]
end MMN
namespace MMN
open Finset KneserFactor KneserW Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem xU_cons (D : List Bool) (Ds : List (List Bool)) : xU (D :: Ds) = false :: (D ++ xU Ds) := by
  simp [xU]
theorem ht_xU : ∀ Ds : List (List Bool), (∀ D ∈ Ds, IsDyck D) → ht (xU Ds) = -(Ds.length : ℤ)
  | [], _ => by simp [xU]
  | D :: Ds, h => by
    rw [xU_cons, ht_cons, ht_append, (h D (by simp)).1,
      ht_xU Ds (fun E hE => h E (by simp [hE]))]
    simp
theorem ht_take_xU : ∀ Ds : List (List Bool), (∀ D ∈ Ds, IsDyck D) → ∀ o,
    ht (xU Ds) ≤ ht ((xU Ds).take o)
  | [], _, o => by simp [xU]
  | D :: Ds, h, o => by
    have hD := h D (by simp)
    have hDs : ∀ E ∈ Ds, IsDyck E := fun E hE => h E (by simp [hE])
    have h0 := ht_xU Ds hDs
    rw [xU_cons]
    rcases o with _ | o
    · simp only [ht_cons, ht_append, hD.1, h0, List.take_zero, ht_nil]; simp
    · rw [List.take_succ_cons, ht_cons, ht_cons, ht_append, hD.1, List.take_append, ht_append]
      have h1 := hD.2 o
      have h2 := ht_take_xU Ds hDs (o - D.length)
      simp only [Bool.false_eq_true, if_false]
      linarith
theorem ht_drop_xU (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (o : ℕ) :
    ht ((xU Ds).drop o) ≤ 0 := by
  have h := ht_append ((xU Ds).take o) ((xU Ds).drop o)
  rw [List.take_append_drop] at h
  have := ht_take_xU Ds hD o
  linarith
theorem wsum_eq_ht (y : Finset (Fin n)) (c : Fin n) (o : ℕ) : ∀ d, o + d ≤ n →
    wsum y (c + (o : Fin n)) d = ht ((((word y).rotate c.val).drop o).take d)
  | 0, _ => by simp [wsum_zero]
  | d + 1, h => by
    rw [wsum_succ, wsum_eq_ht y c o d (by omega), List.take_succ, ht_append, List.getElem?_drop,
      word_rotate, List.getElem?_ofFn]
    have hlt : o + d < n := by omega
    simp only [hlt, dite_true, Option.toList_some, ht_cons, ht_nil, add_zero, sgn]
    congr 1
    have : c + (o : Fin n) + (d : Fin n) = c + (((o + d : ℕ) : Fin n)) := by push_cast; ring
    rw [this]
    by_cases hm : c + (((o + d : ℕ) : Fin n)) ∈ y <;> simp [hm]
theorem unmatched_of_cut (y : Finset (Fin n)) (hy : 2 * y.card < n) (c : Fin n)
    (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D)
    (hcut : (word y).rotate c.val = xU Ds) : c ∉ y ∧ c ∉ fac y := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcy : c ∉ y := by
    have h := congrArg (fun l => l[0]?) hcut
    obtain ⟨D, Ds', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [word_rotate, List.getElem?_ofFn, xU_cons] at h
    simpa [hn0] using h
  refine ⟨hcy, fun hcf => ?_⟩
  obtain ⟨i, hi, hmi⟩ : ∃ i ∈ y, mate y i = c := by simpa [fac] using hcf
  obtain ⟨h2, hlt, h0, -⟩ := ret_spec y hy i hi
  have hs := wsum_succ y i (ret y i - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ ret y i), h0] at hs
  have hsg : sgn y (i + ((ret y i - 1 : ℕ) : Fin n)) = -1 := by
    have : i + ((ret y i - 1 : ℕ) : Fin n) = c := hmi
    simp only [sgn, this, hcy, if_false]
  have hic : i = c + ((n - (ret y i - 1) : ℕ) : Fin n) := by
    have : c = i + ((ret y i - 1 : ℕ) : Fin n) := hmi.symm
    rw [this, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega), Fin.natCast_self, add_zero]
  have hw := wsum_eq_ht y c (n - (ret y i - 1)) (ret y i - 1) (by omega)
  rw [← hic] at hw
  have hlen : (((word y).rotate c.val).drop (n - (ret y i - 1))).length ≤ ret y i - 1 := by
    simp [word]; omega
  rw [List.take_of_length_le hlen, hcut] at hw
  have := ht_drop_xU Ds hD (n - (ret y i - 1))
  linarith
def bq (s : ℕ) (D : List Bool) : ℕ := (r10^[s] D).count true
theorem r10_nil : r10 [] = [] := by simp [r10]
theorem iterate_r10_nil : ∀ s, r10^[s] [] = []
  | 0 => rfl
  | s + 1 => by rw [Function.iterate_succ_apply', iterate_r10_nil s, r10_nil]
theorem dyck_sep {D : List Bool} (hD : IsDyck D) (E : List Bool) : Sep D E := by
  left
  rcases eq_or_ne D [] with rfl | hne
  · simp
  · obtain ⟨m, rfl⟩ := hD.shape hne
    rw [← List.cons_append, List.getLast?_append]; simp
theorem dyck_append {D E : List Bool} (hD : IsDyck D) (hE : IsDyck E) : IsDyck (D ++ E) := by
  refine ⟨by rw [ht_append, hD.1, hE.1]; simp, fun i => ?_⟩
  rw [List.take_append, ht_append]
  have := hD.2 i
  by_cases hi : i ≤ D.length
  · have : D.take i ++ E.take (i - D.length) = D.take i := by
      rw [show i - D.length = 0 by omega]; simp
    have h2 := hE.2 (i - D.length)
    linarith
  · rw [List.take_of_length_le (by omega), hD.1]
    simpa using hE.2 (i - D.length)
theorem iterate_r10_append {D E : List Bool} (hD : IsDyck D) (hE : IsDyck E) :
    ∀ s, r10^[s] (D ++ E) = r10^[s] D ++ r10^[s] E
  | 0 => rfl
  | s + 1 => by
    rw [Function.iterate_succ_apply', iterate_r10_append hD hE s,
      r10_append _ _ (dyck_sep (hD.iterate_r10 s) _), Function.iterate_succ_apply',
      Function.iterate_succ_apply']
theorem bq_append {D E : List Bool} (hD : IsDyck D) (hE : IsDyck E) (s : ℕ) :
    bq s (D ++ E) = bq s D + bq s E := by
  simp [bq, iterate_r10_append hD hE s, List.count_append]
theorem r10_hill {u : List Bool} (hu : IsDyck u) (hne : u ≠ []) :
    r10 (true :: (u ++ [false])) = true :: (r10 u ++ [false]) := by
  obtain ⟨m, hm⟩ := hu.shape hne
  have h1 : true :: (u ++ [false]) = true :: true :: ((m ++ [false]) ++ [false]) := by
    rw [hm]; simp
  rw [h1, r10_tt, show true :: ((m ++ [false]) ++ [false]) = u ++ [false] by rw [hm]; simp,
    r10_append u [false] (dyck_sep hu _)]
  simp
def hillOn (u : List Bool) (s : ℕ) : Prop := s = 0 ∨ r10^[s - 1] u ≠ []
instance (u : List Bool) (s : ℕ) : Decidable (hillOn u s) := by unfold hillOn; infer_instance
theorem hillOn_of_ne {u : List Bool} {s : ℕ} (h : r10^[s] u ≠ []) : hillOn u s := by
  rcases s with _ | s
  · left; rfl
  · right
    intro h0
    apply h
    simp only [Nat.add_sub_cancel] at h0
    rw [Function.iterate_succ_apply', h0, r10_nil]
theorem iterate_hill {u : List Bool} (hu : IsDyck u) : ∀ s, hillOn u s →
    r10^[s] (true :: (u ++ [false])) = true :: (r10^[s] u ++ [false])
  | 0, _ => rfl
  | s + 1, h => by
    have h' : r10^[s] u ≠ [] := by
      rcases h with h | h
      · omega
      · simpa using h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_hill hu s (hillOn_of_ne h'), r10_hill (hu.iterate_r10 s) h']
theorem iterate_hill_off {u : List Bool} (hu : IsDyck u) :
    ∀ s, r10^[s] u = [] → r10^[s + 1] (true :: (u ++ [false])) = []
  | 0, h => by
    simp only [Function.iterate_zero, id] at h
    subst h
    simp [r10_nil]
  | s + 1, h => by
    by_cases h' : r10^[s] u = []
    · rw [Function.iterate_succ_apply', iterate_hill_off hu s h', r10_nil]
    · rw [Function.iterate_succ_apply', iterate_hill hu (s + 1) (Or.inr (by simpa using h')), h]
      simp [r10_nil]
theorem bq_hill {u : List Bool} (hu : IsDyck u) (s : ℕ) :
    bq s (true :: (u ++ [false])) = bq s u + if hillOn u s then 1 else 0 := by
  by_cases hc : hillOn u s
  · rw [bq, iterate_hill hu s hc, if_pos hc, bq]
    simp [List.count_cons, List.count_append]
  · rw [if_neg hc]
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by unfold hillOn at hc; omega⟩
    have h0 : r10^[s'] u = [] := by unfold hillOn at hc; push_neg at hc; simpa using hc.2
    rw [bq, iterate_hill_off hu s' h0, bq, Function.iterate_succ_apply', h0, r10_nil]
    simp
end MMN
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
def hAt (l : List Bool) (t : ℕ) : ℤ := ht (l.take t)
def maxH (l : List Bool) : ℕ :=
  ((List.range (l.length + 1)).map fun t => (hAt l t).toNat).foldr max 0
def peak (l : List Bool) : ℕ :=
  ((List.range (l.length + 1)).find? fun t => decide (hAt l t = (maxH l : ℤ))).getD 0
def lastUp (l : List Bool) (lev : ℕ) : ℕ :=
  (((List.range (peak l)).filter fun t =>
      l.getD t false && decide (hAt l (t + 1) = (lev : ℤ))).getLast?).getD 0
def lastDown (l : List Bool) (lev : ℕ) : ℕ :=
  (((List.range l.length).filter fun t =>
      decide (peak l ≤ t) && !(l.getD t true) && decide (hAt l t = (lev : ℤ))).getLast?).getD 0
def seg (l : List Bool) (a b : ℕ) : List Bool := (l.drop a).take (b - a)
def hills (l : List Bool) : List (ℕ × List Bool) :=
  let zs := (List.range (l.length + 1)).filter fun t => decide (hAt l t = 0)
  (zs.zip zs.tail).map fun ab => (ab.1, seg l ab.1 ab.2)
structure Gl where
  A : List ℕ
  B : List ℕ
deriving DecidableEq, Repr
def Gl.shift (o : ℕ) (g : Gl) : Gl := ⟨g.A.map (o + ·), g.B.map (o + ·)⟩
def Gl.speed (g : Gl) : ℕ := g.A.length
def gammaF : ℕ → List Bool → List Gl
  | 0, _ => []
  | fuel + 1, l => (hills l).flatMap fun oh =>
      let h := oh.2
      let H := maxH h
      let A := (List.range H).map fun j => lastUp h (j + 1)
      let B := (List.range H).reverse.map fun j => lastDown h (j + 1)
      let bul := (A.zip A.tail).flatMap fun ab =>
        (gammaF fuel (seg h (ab.1 + 1) ab.2)).map (Gl.shift (ab.1 + 1))
      let den := (B.zip B.tail).flatMap fun ab =>
        (gammaF fuel ((seg h (ab.1 + 1) ab.2).map not)).map (Gl.shift (ab.1 + 1))
      let top := (gammaF fuel ((seg h (peak h) (B.headD 0)).map not)).map (Gl.shift (peak h))
      (⟨A, B⟩ :: (bul ++ den ++ top)).map (Gl.shift oh.1)
def gamma (D : List Bool) : List Gl := gammaF (D.length + 1) D
variable {n : ℕ} [NeZero n]
noncomputable def cut0 (x : Finset (Fin n)) : Fin n := by
  classical
  exact if h : ∃ c, c ∉ x ∧ c ∉ fac x then Classical.choose h else 0
def isSep (L : List Bool) (t : ℕ) : Bool :=
  (List.range (t + 1)).all fun t' => decide (hAt L (t + 1) < hAt L t')
def blocks (L : List Bool) : List (ℕ × List Bool) :=
  let s := (List.range L.length).filter (isSep L) ++ [L.length]
  (s.zip s.tail).map fun ab => (ab.1 + 1, seg L (ab.1 + 1) ab.2)
structure GlV (n : ℕ) where
  A : List (Fin n)
  B : List (Fin n)
def GlV.speed (g : GlV n) : ℕ := g.A.length
noncomputable def gliders (x : Finset (Fin n)) : List (GlV n) :=
  let c := cut0 x
  (blocks ((word x).rotate c.val)).flatMap fun oD =>
    (gamma oD.2).map fun g =>
      ⟨g.A.map fun a => c + ((oD.1 + a : ℕ) : Fin n), g.B.map fun b => c + ((oD.1 + b : ℕ) : Fin n)⟩
noncomputable def vmin (x : Finset (Fin n)) : ℕ :=
  ((gliders x).map GlV.speed).foldr (fun a b => if b = 0 then a else min a b) 0
end MMN.Glider
namespace MMN.Glider
open KneserW
@[simp] theorem hAt_zero (l : List Bool) : hAt l 0 = 0 := by simp [hAt]
@[simp] theorem hAt_length (l : List Bool) : hAt l l.length = ht l := by simp [hAt]
theorem hAt_step (l : List Bool) (t : ℕ) (ht : t < l.length) (d : Bool) :
    hAt l (t + 1) = hAt l t + if l.getD t d then 1 else -1 := by
  unfold hAt
  rw [List.take_succ_eq_append_getElem ht, KneserW.ht_append]
  simp only [KneserW.ht_cons, KneserW.ht_nil, add_zero,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
theorem ht_not (l : List Bool) : ht (l.map not) = -ht l := by
  induction l with
  | nil => simp
  | cons a l ih => cases a <;> simp [ih] <;> omega
theorem hAt_not (l : List Bool) (t : ℕ) : hAt (l.map not) t = - hAt l t := by
  simp [hAt, ← List.map_take, ht_not]
theorem hAt_seg (l : List Bool) (a b t : ℕ) :
    hAt (seg l a b) t = hAt l (a + min t (b - a)) - hAt l a := by
  have h := ht_append (l.take a) ((l.drop a).take (min t (b-a)))
  rw [← List.take_add] at h
  simpa [hAt, seg, List.take_take, Nat.min_comm] using (show
    ht ((l.drop a).take (min t (b-a))) =
      ht (l.take (a + min t (b-a))) - ht (l.take a) by omega)
theorem ht_seg (l : List Bool) {a b : ℕ} (hab : a ≤ b) :
    ht (seg l a b) = hAt l b - hAt l a := by
  have h := ht_append (l.take a) ((l.drop a).take (b-a))
  rw [← List.take_add, Nat.add_sub_of_le hab] at h
  dsimp [seg, hAt]
  omega
theorem dyck_seg (l : List Bool) {a b : ℕ} (hab : a ≤ b)
    (heq : hAt l b = hAt l a)
    (hge : ∀ t, a ≤ t → t ≤ b → hAt l a ≤ hAt l t) : IsDyck (seg l a b) := by
  refine ⟨by rw [ht_seg l hab, heq]; omega, ?_⟩
  intro t
  change 0 ≤ hAt (seg l a b) t
  rw [hAt_seg]
  have := hge (a + min t (b-a)) (by omega) (by omega)
  omega
theorem dyck_not_seg (l : List Bool) {a b : ℕ} (hab : a ≤ b)
    (heq : hAt l b = hAt l a)
    (hle : ∀ t, a ≤ t → t ≤ b → hAt l t ≤ hAt l a) : IsDyck ((seg l a b).map not) := by
  refine ⟨by rw [ht_not, ht_seg l hab, heq]; omega, ?_⟩
  intro t
  change 0 ≤ hAt ((seg l a b).map not) t
  rw [hAt_not, hAt_seg]
  have := hle (a + min t (b-a)) (by omega) (by omega)
  omega
theorem up_cross (l : List Bool) (a b : ℕ) (k : ℤ) (hab : a ≤ b)
    (hb : b ≤ l.length) (ha : hAt l a < k) (hk : k ≤ hAt l b) :
    ∃ t, a ≤ t ∧ t < b ∧ l.getD t false = true ∧ hAt l (t+1) = k := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    omega
  | succ b ih =>
    have hab' : a ≤ b := by
      by_contra h
      have : a = b+1 := by omega
      subst a; omega
    by_cases hh : k ≤ hAt l b
    · obtain ⟨t, h1, h2, h3, h4⟩ := ih hab' (by omega) hh
      exact ⟨t, h1, by omega, h3, h4⟩
    · have hs := hAt_step l b (by omega) false
      cases he : l.getD b false with
      | false => simp only [he, Bool.false_eq_true, ite_false] at hs; omega
      | true =>
        simp only [he, ite_true] at hs
        exact ⟨b, hab', by omega, he, by omega⟩
theorem down_cross (l : List Bool) (a b : ℕ) (k : ℤ) (hab : a ≤ b)
    (hb : b ≤ l.length) (ha : k ≤ hAt l a) (hk : hAt l b < k) :
    ∃ t, a ≤ t ∧ t < b ∧ l.getD t true = false ∧ hAt l t = k := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    omega
  | succ b ih =>
    have hab' : a ≤ b := by
      by_contra h
      have : a = b+1 := by omega
      subst a; omega
    by_cases hh : hAt l b < k
    · obtain ⟨t, h1, h2, h3, h4⟩ := ih hab' (by omega) hh
      exact ⟨t, h1, by omega, h3, h4⟩
    · have hs := hAt_step l b (by omega) true
      cases he : l.getD b true with
      | false =>
        simp only [he, Bool.false_eq_true, ite_false] at hs
        exact ⟨b, hab', by omega, he, by omega⟩
      | true => simp only [he, ite_true] at hs; omega
private theorem mem_le_fold_max (xs : List ℕ) {a : ℕ} (ha : a ∈ xs) :
    a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    simp only [List.foldr_cons]
    rcases ha with rfl | ha
    · exact Nat.le_max_left _ _
    · exact (ih ha).trans (Nat.le_max_right _ _)
private theorem fold_max_zero_or_mem (xs : List ℕ) :
    xs.foldr max 0 = 0 ∨ xs.foldr max 0 ∈ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    by_cases h : xs.foldr max 0 ≤ x
    · right; rw [max_eq_left h]; simp
    · rw [max_eq_right (by omega : x ≤ xs.foldr max 0)]
      rcases ih with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem hAt_le_maxH (l : List Bool) {t : ℕ} (ht : t ≤ l.length) :
    hAt l t ≤ (maxH l : ℤ) := by
  have h := mem_le_fold_max
    ((List.range (l.length+1)).map fun t => (hAt l t).toNat)
    (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩)
  change (hAt l t).toNat ≤ maxH l at h
  omega
theorem maxH_attained (l : List Bool) :
    ∃ t, t ≤ l.length ∧ hAt l t = (maxH l : ℤ) := by
  rcases fold_max_zero_or_mem ((List.range (l.length+1)).map fun t => (hAt l t).toNat) with h | h
  · exact ⟨0, Nat.zero_le _, by simp [maxH, h]⟩
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    have ht' : t ≤ l.length := by have := List.mem_range.mp ht; omega
    by_cases hz : maxH l = 0
    · exact ⟨0, Nat.zero_le _, by simp [hz]⟩
    · exact ⟨t, ht', by change (hAt l t).toNat = maxH l at he; omega⟩
theorem peak_spec (l : List Bool) : peak l ≤ l.length ∧ hAt l (peak l) = (maxH l : ℤ) := by
  obtain ⟨t, ht, he⟩ := maxH_attained l
  have hn : (List.range (l.length+1)).find? (fun t => decide (hAt l t = (maxH l : ℤ))) ≠ none := by
    intro hn
    have hf := List.find?_eq_none.mp hn
    have := hf t (List.mem_range.mpr (by omega))
    simp [he] at this
  cases hf : (List.range (l.length+1)).find? (fun t => decide (hAt l t = (maxH l : ℤ))) with
  | none => exact (hn hf).elim
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [List.mem_range] at hp
    simp only [decide_eq_true_eq] at he
    simp [peak, hf, he, Nat.le_of_lt_succ hp]
theorem last_filter_range (N : ℕ) (p : ℕ → Bool) (hex : ∃ t, t < N ∧ p t = true) :
    let a := (((List.range N).filter p).getLast?).getD 0
    a < N ∧ p a = true ∧ ∀ t, t < N → p t = true → t ≤ a := by
  let xs := (List.range N).filter p
  have hn : xs ≠ [] := by
    obtain ⟨t, ht, hp⟩ := hex
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr ht, hp⟩)
  have hm := List.getLast_mem hn
  have hm' := List.mem_filter.mp hm
  have hs : xs.Pairwise (· ≤ ·) := List.pairwise_le_range.filter p
  change (xs.getLast?).getD 0 < N ∧ _
  rw [List.getLast?_eq_some_getLast hn]
  simp only [Option.getD_some]
  refine ⟨List.mem_range.mp hm'.1, hm'.2, ?_⟩
  intro t ht hp
  exact hs.rel_getLast (List.mem_filter.mpr ⟨List.mem_range.mpr ht, hp⟩)
end MMN.Glider
namespace MMN.Glider
open KneserW
theorem mem_zip_tail {α : Type*} {xs : List α} {a b : α}
    (h : (a,b) ∈ xs.zip xs.tail) :
    ∃ i, ∃ hi : i+1 < xs.length, xs[i] = a ∧ xs[i+1] = b := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  have hi' : i+1 < xs.length := by
    simp only [List.length_zip, List.length_tail] at hi
    omega
  refine ⟨i, hi', ?_⟩
  simpa only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] using he
theorem zip_tail_lt {xs : List ℕ} (hs : xs.Pairwise (· < ·)) {a b : ℕ}
    (h : (a,b) ∈ xs.zip xs.tail) : a < b := by
  obtain ⟨i, hi, ha, hb⟩ := mem_zip_tail h
  have hlt := List.pairwise_iff_getElem.mp hs i (i+1) (by omega) hi (by omega)
  simpa [ha, hb] using hlt
theorem hills_spec {D : List Bool} (hD : IsDyck D) {o : ℕ} {h : List Bool}
    (hh : (o,h) ∈ hills D) : IsDyck h ∧ h ≠ [] := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  have hm := List.of_mem_zip hab
  have hma := List.mem_filter.mp hm.1
  have hmb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hza : hAt D a = 0 := by simpa using hma.2
  have hzb : hAt D b = 0 := by simpa using hmb.2
  have hbl : b ≤ D.length := by have := List.mem_range.mp hmb.1; omega
  have hlt : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have hdy : IsDyck (seg D a b) := dyck_seg D hlt.le (by omega)
    (fun t _ _ => by rw [hza]; exact hD.2 t)
  have hne : seg D a b ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp only [seg, List.length_take, List.length_drop, List.length_nil] at hh
    omega
  exact ⟨he.2 ▸ hdy, he.2 ▸ hne⟩
theorem maxH_pos {D : List Bool} (hD : IsDyck D) (hne : D ≠ []) : 1 ≤ maxH D := by
  obtain ⟨m, hm⟩ := hD.shape hne
  have h := hAt_le_maxH D (t := 1) (by rw [hm]; simp)
  have he : hAt D 1 = 1 := by rw [hm]; simp [hAt]
  rw [he] at h
  omega
theorem up_pair {l : List Bool} {a b : ℕ}
    (hh : (a,b) ∈ ((List.range (maxH l)).map (fun j => lastUp l (j+1))).zip
      (((List.range (maxH l)).map (fun j => lastUp l (j+1))).tail)) :
    ∃ k, 1 ≤ k ∧ k+1 ≤ maxH l ∧ a = lastUp l k ∧ b = lastUp l (k+1) := by
  obtain ⟨i, hi, ha, hb⟩ := mem_zip_tail hh
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range] at ha hb
  exact ⟨i+1, by omega, by omega, ha.symm, hb.symm⟩
theorem down_pair {l : List Bool} {a b : ℕ}
    (hh : (a,b) ∈ ((List.range (maxH l)).reverse.map (fun j => lastDown l (j+1))).zip
      (((List.range (maxH l)).reverse.map (fun j => lastDown l (j+1))).tail)) :
    ∃ k, 1 ≤ k ∧ k+1 ≤ maxH l ∧ a = lastDown l (k+1) ∧ b = lastDown l k := by
  obtain ⟨i, hi, ha, hb⟩ := mem_zip_tail hh
  simp only [List.length_map, List.length_reverse, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range] at ha hb
  refine ⟨maxH l - (i+1), by omega, by omega, ?_, ?_⟩
  · rw [← ha]
    congr 1
    omega
  · rw [← hb]
    congr 1
    omega
theorem down_head (l : List Bool) (hH : 1 ≤ maxH l) :
    ((List.range (maxH l)).reverse.map (fun j => lastDown l (j+1))).headD 0 =
      lastDown l (maxH l) := by
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp only [List.length_map, List.length_reverse, List.length_range]; omega)]
  simp only [Option.getD_some, List.getElem_map, List.getElem_reverse,
    List.length_range, List.getElem_range]
  congr 1
  omega
end MMN.Glider
namespace MMN.Glider
open KneserW
theorem lastUp_spec (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k ≤ maxH l) :
    lastUp l k < peak l ∧ l.getD (lastUp l k) false = true ∧
    hAt l (lastUp l k + 1) = (k : ℤ) ∧
    ∀ t, t < peak l → l.getD t false = true → hAt l (t+1) = (k : ℤ) →
      t ≤ lastUp l k := by
  have hp := peak_spec l
  obtain ⟨t, _, ht, hb, he⟩ := up_cross l 0 (peak l) k (Nat.zero_le _) hp.1
    (by simp; omega) (by rw [hp.2]; exact_mod_cast hH)
  have hs := last_filter_range (peak l)
    (fun t => l.getD t false && decide (hAt l (t+1) = (k : ℤ)))
    ⟨t, ht, by simp only [hb, he, decide_true, Bool.and_self]⟩
  change lastUp l k < peak l ∧ _ at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨hs.1, hs.2.1.1, hs.2.1.2, fun t ht hb he => hs.2.2 t ht ⟨hb, he⟩⟩
theorem lastDown_spec (l : List Bool) (hl : ht l = 0) {k : ℕ}
    (hk : 1 ≤ k) (hH : k ≤ maxH l) :
    peak l ≤ lastDown l k ∧ lastDown l k < l.length ∧
    l.getD (lastDown l k) true = false ∧ hAt l (lastDown l k) = (k : ℤ) ∧
    ∀ t, t < l.length → peak l ≤ t → l.getD t true = false →
      hAt l t = (k : ℤ) → t ≤ lastDown l k := by
  have hp := peak_spec l
  obtain ⟨t, hp', ht, hb, he⟩ := down_cross l (peak l) l.length k hp.1 le_rfl
    (by rw [hp.2]; exact_mod_cast hH) (by simp [hl]; omega)
  have hs := last_filter_range l.length
    (fun t => decide (peak l ≤ t) && !(l.getD t true) && decide (hAt l t = (k : ℤ)))
    ⟨t, ht, by simp only [hp', hb, he, decide_true, Bool.not_false, Bool.and_self]⟩
  change lastDown l k < l.length ∧ _ at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
  exact ⟨hs.2.1.1.1, hs.1, hs.2.1.1.2, hs.2.1.2,
    fun t ht hp hb he => hs.2.2 t ht ⟨⟨hp, hb⟩, he⟩⟩
theorem lastUp_floor (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k ≤ maxH l)
    {t : ℕ} (hat : lastUp l k + 1 ≤ t) (htp : t ≤ peak l) :
    (k : ℤ) ≤ hAt l t := by
  have hs := lastUp_spec l hk hH
  have hp := peak_spec l
  by_contra h
  obtain ⟨u, htu, hup, hb, he⟩ := up_cross l t (peak l) k htp hp.1
    (by omega) (by rw [hp.2]; exact_mod_cast hH)
  have := hs.2.2.2 u hup hb he
  omega
theorem lastDown_ceiling (l : List Bool) (hl : ht l = 0) {k : ℕ}
    (hk : 1 ≤ k) (hH : k ≤ maxH l) {t : ℕ}
    (hbt : lastDown l k + 1 ≤ t) (htl : t ≤ l.length) :
    hAt l t < (k : ℤ) := by
  have hs := lastDown_spec l hl hk hH
  by_contra h
  obtain ⟨u, htu, hul, hb, he⟩ := down_cross l t l.length k htl le_rfl
    (by omega) (by simp [hl]; omega)
  have := hs.2.2.2.2 u hul (by omega) hb he
  omega
theorem lastUp_order (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    lastUp l k < lastUp l (k+1) := by
  have hs := lastUp_spec l hk (by omega : k ≤ maxH l)
  have hs' := lastUp_spec l (by omega : 1 ≤ k+1) hH
  have ht := hAt_step l (lastUp l k) (by have := (peak_spec l).1; omega) false
  rw [hs.2.1] at ht
  simp only [ite_true] at ht
  by_contra h
  rcases eq_or_lt_of_le (by omega : lastUp l (k+1) ≤ lastUp l k) with he | he
  · rw [he] at hs'
    have := hs'.2.2.1
    have := hs.2.2.1
    omega
  · have := lastUp_floor l (by omega : 1 ≤ k+1) hH
      (by omega : lastUp l (k+1)+1 ≤ lastUp l k) (by omega)
    have := hs.2.2.1
    omega
theorem lastDown_order (l : List Bool) (hl : ht l = 0) {k : ℕ}
    (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) : lastDown l (k+1) < lastDown l k := by
  have hs := lastDown_spec l hl hk (by omega : k ≤ maxH l)
  have hs' := lastDown_spec l hl (by omega : 1 ≤ k+1) hH
  by_contra h
  rcases eq_or_lt_of_le (by omega : lastDown l k ≤ lastDown l (k+1)) with he | he
  · rw [he] at hs
    have := hs.2.2.2.1
    have := hs'.2.2.2.1
    omega
  · have := lastDown_ceiling l hl hk (by omega : k ≤ maxH l)
      (by omega : lastDown l k+1 ≤ lastDown l (k+1)) hs'.2.1.le
    have := hs'.2.2.2.1
    omega
theorem bulge_dyck (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    IsDyck (seg l (lastUp l k + 1) (lastUp l (k+1))) := by
  have hs := lastUp_spec l hk (by omega : k ≤ maxH l)
  have hs' := lastUp_spec l (by omega : 1 ≤ k+1) hH
  have ho := lastUp_order l hk hH
  have ht := hAt_step l (lastUp l (k+1)) (by have := (peak_spec l).1; omega) false
  rw [hs'.2.1] at ht
  simp only [ite_true] at ht
  apply dyck_seg l (by omega)
  · have := hs.2.2.1; have := hs'.2.2.1; push_cast at *; omega
  · intro t hat htb
    rw [hs.2.2.1]
    exact lastUp_floor l hk (by omega) hat (by omega)
theorem dent_dyck (l : List Bool) (hl : ht l = 0) {k : ℕ}
    (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    IsDyck ((seg l (lastDown l (k+1) + 1) (lastDown l k)).map not) := by
  have hs := lastDown_spec l hl hk (by omega : k ≤ maxH l)
  have hs' := lastDown_spec l hl (by omega : 1 ≤ k+1) hH
  have ho := lastDown_order l hl hk hH
  have ht := hAt_step l (lastDown l (k+1)) hs'.2.1 true
  rw [hs'.2.2.1] at ht
  simp only [Bool.false_eq_true, ite_false] at ht
  apply dyck_not_seg l (by omega)
  · have := hs.2.2.2.1; have := hs'.2.2.2.1; push_cast at *; omega
  · intro t hat htb
    have := lastDown_ceiling l hl (by omega : 1 ≤ k+1) hH hat (by omega)
    have := hs'.2.2.2.1
    push_cast at *; omega
theorem top_dyck (l : List Bool) (hl : ht l = 0) (hH : 1 ≤ maxH l) :
    IsDyck ((seg l (peak l) (lastDown l (maxH l))).map not) := by
  have hs := lastDown_spec l hl hH le_rfl
  have hp := peak_spec l
  apply dyck_not_seg l hs.1
  · rw [hs.2.2.2.1, hp.2]
  · intro t _ ht
    rw [hp.2]
    exact hAt_le_maxH l (by omega)
end MMN.Glider
namespace MMN.Glider
open KneserW
theorem no_between_zip_tail {xs : List ℕ} (hs : xs.Pairwise (· < ·)) {a b c : ℕ}
    (hab : (a,b) ∈ xs.zip xs.tail) (hc : c ∈ xs) : ¬ (a < c ∧ c < b) := by
  obtain ⟨i, hi, ha, hb⟩ := mem_zip_tail hab
  obtain ⟨j,hj,hc⟩ := List.mem_iff_getElem.mp hc
  intro h
  have hrel := List.pairwise_iff_getElem.mp hs
  by_cases hji : j < i
  · have hh := hrel j i hj (by omega) hji
    rw [hc, ha] at hh
    omega
  · by_cases hij : i+1 < j
    · have hh := hrel (i+1) j hi hj hij
      rw [hb, hc] at hh
      omega
    · have he : j = i ∨ j = i+1 := by omega
      rcases he with rfl | rfl
      · rw [ha] at hc; omega
      · rw [hb] at hc; omega
theorem hills_primitive {D : List Bool} (hD : IsDyck D) {o : ℕ} {h : List Bool}
    (hh : (o,h) ∈ hills D) : ∀ t, 0 < t → t < h.length → 0 < hAt h t := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  rw [← he.2]
  intro t ht htl
  have hm := List.of_mem_zip hab
  have ha := List.mem_filter.mp hm.1
  have hb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hza : hAt D a = 0 := by simpa using ha.2
  have hzb : hAt D b = 0 := by simpa using hb.2
  have hbl : b ≤ D.length := by have := List.mem_range.mp hb.1; omega
  have hlt : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have hlen : (seg D a b).length = b-a := by simp [seg]; omega
  rw [hlen] at htl
  rw [hAt_seg, Nat.min_eq_left (by omega), hza, sub_zero]
  have hnonneg := hD.2 (a+t)
  change 0 ≤ hAt D (a+t) at hnonneg
  have hne : hAt D (a+t) ≠ 0 := by
    intro hz
    have hm : a+t ∈ (List.range (D.length+1)).filter (fun u => decide (hAt D u = 0)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hz]⟩
    exact no_between_zip_tail (List.pairwise_lt_range.filter _) hab hm ⟨by omega, by omega⟩
  omega
theorem peak_first (l : List Bool) {t : ℕ} (ht : t < peak l) :
    hAt l t ≠ (maxH l : ℤ) := by
  have hp := peak_spec l
  have hn : (List.range (l.length+1)).find? (fun t => decide (hAt l t = (maxH l : ℤ))) ≠ none := by
    intro hn
    have := List.find?_eq_none.mp hn (peak l) (List.mem_range.mpr (by omega))
    simp [hp.2] at this
  cases hf : (List.range (l.length+1)).find? (fun t => decide (hAt l t = (maxH l : ℤ))) with
  | none => exact (hn hf).elim
  | some p =>
    have he : peak l = p := by simp [peak, hf]
    have hfirst := (List.find?_range_eq_some.mp hf).2.2 t (by omega)
    simpa using hfirst
theorem lastUp_top (l : List Bool) (hH : 1 ≤ maxH l) :
    lastUp l (maxH l) + 1 = peak l := by
  have hs := lastUp_spec l hH le_rfl
  by_contra h
  have hlt : lastUp l (maxH l)+1 < peak l := by omega
  exact peak_first l hlt hs.2.2.1
theorem lastUp_one (l : List Bool) (hl : IsDyck l) (hne : l ≠ [])
    (hpr : ∀ t, 0 < t → t < l.length → 0 < hAt l t) : lastUp l 1 = 0 := by
  have hs := lastUp_spec l le_rfl (maxH_pos hl hne)
  have hb : lastUp l 1 < l.length := hs.1.trans_le (peak_spec l).1
  have hstep := hAt_step l (lastUp l 1) hb false
  rw [hs.2.1] at hstep
  have he := hs.2.2.1
  simp only [ite_true, Nat.cast_one] at hstep he
  by_contra hn
  have := hpr (lastUp l 1) (by omega) hb
  omega
theorem lastDown_one (l : List Bool) (hl : IsDyck l) (hne : l ≠ []) :
    lastDown l 1 + 1 = l.length := by
  have hs := lastDown_spec l hl.1 le_rfl (maxH_pos hl hne)
  obtain ⟨m,hm⟩ := hl.shape hne
  have he : l.getD (l.length-1) true = false := by
    rw [hm]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append]
  have hlast : l.length-1 < l.length := by rw [hm]; simp
  have hstep := hAt_step l (l.length-1) hlast true
  have hlen : l.length-1+1 = l.length := by omega
  rw [he, hlen, hAt_length, hl.1] at hstep
  simp only [Bool.false_eq_true, ite_false] at hstep
  have hm' := hs.2.2.2.2 (l.length-1) hlast (by omega) he (by simp; omega)
  omega
end MMN.Glider
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
@[simp] theorem shift_length_A (o : ℕ) (g : Gl) : (g.shift o).A.length = g.A.length := by
  simp [Gl.shift]
@[simp] theorem shift_length_B (o : ℕ) (g : Gl) : (g.shift o).B.length = g.B.length := by
  simp [Gl.shift]
@[simp] theorem shift_speed (o : ℕ) (g : Gl) : (g.shift o).speed = g.speed := by
  simp [Gl.speed]
theorem gammaF_length_eq (fuel : ℕ) (D : List Bool) :
    ∀ g ∈ gammaF fuel D, g.A.length = g.B.length := by
  induction fuel generalizing D with
  | zero => simp [gammaF]
  | succ fuel ih =>
    intro g hg
    simp only [gammaF, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨oh, _, g', hg', rfl⟩ := hg
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hg'
    rcases hg' with rfl | ((hbul | hden) | htop)
    · simp [Gl.shift]
    · obtain ⟨ab, _, h, hh, rfl⟩ := hbul
      simpa using ih _ h hh
    · obtain ⟨ab, _, h, hh, rfl⟩ := hden
      simpa using ih _ h hh
    · obtain ⟨h, hh, rfl⟩ := htop
      simpa using ih _ h hh
theorem gammaF_pos (fuel : ℕ) (D : List Bool) (hD : IsDyck D) :
    ∀ g ∈ gammaF fuel D, 1 ≤ g.A.length := by
  induction fuel generalizing D with
  | zero => simp [gammaF]
  | succ fuel ih =>
    intro g hg
    simp only [gammaF, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨⟨o,h⟩, ho, g', hg', rfl⟩ := hg
    have hh := hills_spec hD ho
    have hH := maxH_pos hh.1 hh.2
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hg'
    rcases hg' with rfl | ((hbul | hden) | htop)
    · simpa [Gl.shift] using hH
    · obtain ⟨⟨a,b⟩, hab, q, hq, rfl⟩ := hbul
      obtain ⟨k, hk, hkH, rfl, rfl⟩ := up_pair hab
      simpa using ih _ (bulge_dyck h hk hkH) q hq
    · obtain ⟨⟨a,b⟩, hab, q, hq, rfl⟩ := hden
      obtain ⟨k, hk, hkH, rfl, rfl⟩ := down_pair hab
      simpa using ih _ (dent_dyck h hh.1.1 hk hkH) q hq
    · obtain ⟨q, hq, rfl⟩ := htop
      rw [down_head h hH] at hq
      simpa using ih _ (top_dyck h hh.1.1 hH) q hq
theorem gamma_wf (D : List Bool) (hD : IsDyck D) :
    ∀ g ∈ gamma D, g.A.length = g.B.length ∧ 1 ≤ g.A.length := by
  intro g hg
  exact ⟨gammaF_length_eq _ _ g hg, gammaF_pos _ _ hD g hg⟩
theorem cut0_spec {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    cut0 x ∉ x ∧ cut0 x ∉ fac x := by
  classical
  have hex := MMN.exists_unmatched x hx
  simpa [cut0, dif_pos hex] using Classical.choose_spec hex
end MMN.Glider
namespace MMN.Glider
open KneserW
def ups (l : List Bool) : List ℕ := (List.range (maxH l)).map fun j => lastUp l (j+1)
def dns (l : List Bool) : List ℕ := (List.range (maxH l)).reverse.map fun j => lastDown l (j+1)
def children (l : List Bool) : List (ℕ × List Bool) :=
  ((ups l).zip (ups l).tail).map (fun ab => (ab.1+1, seg l (ab.1+1) ab.2)) ++
  ((dns l).zip (dns l).tail).map (fun ab => (ab.1+1, (seg l (ab.1+1) ab.2).map not)) ++
  [(peak l, (seg l (peak l) ((dns l).headD 0)).map not)]
def positions (gs : List Gl) : List ℕ := gs.flatMap fun g => g.A ++ g.B
theorem gammaF_succ (f : ℕ) (D : List Bool) : gammaF (f+1) D =
    (hills D).flatMap (fun oh =>
      (⟨ups oh.2, dns oh.2⟩ :: ((children oh.2).flatMap fun oE =>
        (gammaF f oE.2).map (Gl.shift oE.1))).map (Gl.shift oh.1)) := by
  simp [gammaF, children, ups, dns, List.flatMap_append, List.flatMap_map]
theorem children_dyck (D : List Bool) (hD : IsDyck D) (hne : D ≠ []) :
    ∀ oE ∈ children D, IsDyck oE.2 := by
  intro oE ho
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at ho
  rcases ho with (ho | ho) | rfl
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := ho
    obtain ⟨k,hk,hH,rfl,rfl⟩ := up_pair hab
    exact bulge_dyck D hk hH
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := ho
    obtain ⟨k,hk,hH,rfl,rfl⟩ := down_pair hab
    exact dent_dyck D hD.1 hk hH
  · dsimp
    rw [show (dns D).headD 0 = lastDown D (maxH D) from down_head D (maxH_pos hD hne)]
    exact top_dyck D hD.1 (maxH_pos hD hne)
theorem length_seg (D : List Bool) (a : ℕ) {b : ℕ} (hb : b ≤ D.length) :
    (seg D a b).length = b-a := by
  simp only [seg, List.length_take, List.length_drop]
  omega
theorem children_short (D : List Bool) (hD : IsDyck D) (hne : D ≠ []) :
    ∀ oE ∈ children D, oE.2.length < D.length := by
  intro oE ho
  have hlen : 0 < D.length := List.length_pos_iff.mpr hne
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at ho
  rcases ho with (ho | ho) | rfl
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := ho
    simp only [seg, List.length_take, List.length_drop]
    omega
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := ho
    simp only [List.length_map, seg, List.length_take, List.length_drop]
    omega
  · dsimp
    have hp : 0 < peak D := by
      have hh := peak_spec D
      have hH := maxH_pos hD hne
      by_contra h
      have hz : peak D = 0 := by omega
      rw [hz, hAt_zero] at hh
      omega
    simp only [List.length_map, seg, List.length_take, List.length_drop]
    omega
theorem lastUp_strict (l : List Bool) {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hH : m ≤ maxH l) : lastUp l k < lastUp l m := by
  have hs := lastUp_spec l hk (by omega : k ≤ maxH l)
  have hs' := lastUp_spec l (by omega : 1 ≤ m) hH
  have ht := hAt_step l (lastUp l k) (by have := (peak_spec l).1; omega) false
  rw [hs.2.1] at ht
  simp only [ite_true] at ht
  by_contra h
  rcases eq_or_lt_of_le (by omega : lastUp l m ≤ lastUp l k) with he | he
  · rw [he] at hs'
    have := hs'.2.2.1; have := hs.2.2.1; omega
  · have := lastUp_floor l (by omega : 1 ≤ m) hH
      (by omega : lastUp l m+1 ≤ lastUp l k) (by omega)
    have := hs.2.2.1
    omega
theorem lastDown_strict (l : List Bool) (hl : ht l = 0) {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) (hH : m ≤ maxH l) : lastDown l m < lastDown l k := by
  have hs := lastDown_spec l hl hk (by omega : k ≤ maxH l)
  have hs' := lastDown_spec l hl (by omega : 1 ≤ m) hH
  by_contra h
  rcases eq_or_lt_of_le (by omega : lastDown l k ≤ lastDown l m) with he | he
  · rw [he] at hs
    have := hs.2.2.2.1; have := hs'.2.2.2.1; omega
  · have := lastDown_ceiling l hl hk (by omega : k ≤ maxH l)
      (by omega : lastDown l k+1 ≤ lastDown l m) hs'.2.1.le
    have := hs'.2.2.2.1
    omega
theorem ups_pairwise (l : List Bool) : (ups l).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [ups, List.length_map, List.length_range] at hi hj
  simp only [ups, List.getElem_map, List.getElem_range]
  exact lastUp_strict l (by omega) (by omega) (by omega)
theorem dns_pairwise (l : List Bool) (hl : ht l = 0) : (dns l).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [dns, List.length_map, List.length_reverse, List.length_range] at hi hj
  simp only [dns, List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
  exact lastDown_strict l hl (by omega) (by omega) (by omega)
theorem roots_pairwise (l : List Bool) (hl : ht l = 0) : (ups l ++ dns l).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨ups_pairwise l, dns_pairwise l hl, ?_⟩
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  simp only [List.mem_range] at hi
  simp only [List.mem_reverse, List.mem_range] at hj
  have ha := lastUp_spec l (by omega : 1 ≤ i+1) (by omega : i+1 ≤ maxH l)
  have hb := lastDown_spec l hl (by omega : 1 ≤ j+1) (by omega : j+1 ≤ maxH l)
  omega
theorem ups_head (l : List Bool) (hH : 1 ≤ maxH l) :
    (ups l).head? = some (lastUp l 1) := by
  simp only [ups, List.head?_map, List.head?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp
theorem ups_last (l : List Bool) (hH : 1 ≤ maxH l) :
    (ups l).getLast? = some (lastUp l (maxH l)) := by
  simp only [ups, List.getLast?_map, List.getLast?_range]
  rw [if_neg (by omega)]
  simp only [Option.map_some]
  congr 2
  omega
theorem dns_last (l : List Bool) (hH : 1 ≤ maxH l) :
    (dns l).getLast? = some (lastDown l 1) := by
  simp only [dns, List.getLast?_map, List.getLast?_reverse, List.head?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp
end MMN.Glider
namespace MMN.Glider
open KneserW
private theorem fold_max_le (xs : List ℕ) (N : ℕ) (h : ∀ a ∈ xs, a ≤ N) :
    xs.foldr max 0 ≤ N := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨h a (by simp), ih (fun b hb => h b (by simp [hb]))⟩
theorem maxH_le_of_bound (D : List Bool) (N : ℕ)
    (h : ∀ t, t ≤ D.length → hAt D t ≤ (N : ℤ)) : maxH D ≤ N := by
  apply fold_max_le
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  have hh := h t (by have := List.mem_range.mp ht; omega)
  omega
theorem hills_maxH_le (D : List Bool) {o : ℕ} {h : List Bool} (hh : (o,h) ∈ hills D) :
    maxH h ≤ maxH D := by
  obtain ⟨⟨a,b⟩,hab,he⟩ := List.mem_map.mp hh
  have hm := List.of_mem_zip hab
  have ha := List.mem_filter.mp hm.1
  have hb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hza : hAt D a = 0 := by simpa using ha.2
  have hbl : b ≤ D.length := by have := List.mem_range.mp hb.1; omega
  have halt : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have he' := (Prod.mk.inj he).2
  rw [← he']
  apply maxH_le_of_bound
  intro t _
  rw [hAt_seg, hza, sub_zero]
  exact hAt_le_maxH D (by omega)
theorem children_maxH_lt (D : List Bool) (hD : IsDyck D) (hne : D ≠ [])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) :
    ∀ oE ∈ children D, maxH oE.2 < maxH D := by
  intro oE ho
  have hH := maxH_pos hD hne
  suffices maxH oE.2 ≤ maxH D - 1 by omega
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at ho
  rcases ho with (ho | ho) | rfl
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := ho
    obtain ⟨k,hk,hkH,rfl,rfl⟩ := up_pair hab
    dsimp only
    apply maxH_le_of_bound
    intro t _
    rw [hAt_seg, (lastUp_spec D hk (by omega)).2.2.1]
    have ho := lastUp_order D hk hkH
    have hb := (lastUp_spec D (by omega : 1 ≤ k+1) hkH).1
    have hp := (peak_spec D).1
    have hh := hAt_le_maxH D (t := lastUp D k+1 + min t (lastUp D (k+1) - (lastUp D k+1)))
      (by omega)
    omega
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := ho
    obtain ⟨k,hk,hkH,rfl,rfl⟩ := down_pair hab
    dsimp only
    apply maxH_le_of_bound
    intro t _
    rw [hAt_not, hAt_seg]
    have hs := lastDown_spec D hD.1 (by omega : 1 ≤ k+1) hkH
    have he := hAt_step D (lastDown D (k+1)) hs.2.1 true
    rw [hs.2.2.1] at he
    simp only [Bool.false_eq_true, ite_false] at he
    have hstart := hs.2.2.2.1
    have hh := hD.2 (lastDown D (k+1)+1 + min t (lastDown D k - (lastDown D (k+1)+1)))
    change 0 ≤ hAt D _ at hh
    push_cast at hstart
    omega
  · dsimp
    rw [show (dns D).headD 0 = lastDown D (maxH D) from down_head D hH]
    apply maxH_le_of_bound
    intro t _
    rw [hAt_not, hAt_seg, (peak_spec D).2]
    have hs := lastDown_spec D hD.1 hH le_rfl
    have hp : 0 < peak D := by
      by_contra hn
      have hz : peak D = 0 := by omega
      have hh := (peak_spec D).2
      rw [hz,hAt_zero] at hh
      omega
    have hh := hpr (peak D + min t (lastDown D (maxH D) - peak D)) (by omega) (by omega)
    omega
theorem gammaF_speed_le (fuel : ℕ) (D : List Bool) (hD : IsDyck D) :
    ∀ g ∈ gammaF fuel D, g.speed ≤ maxH D := by
  induction fuel generalizing D with
  | zero => simp [gammaF]
  | succ fuel ih =>
    intro g hg
    rw [gammaF_succ] at hg
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons] at hg
    obtain ⟨⟨o,h⟩,ho,q,hq,rfl⟩ := hg
    rw [shift_speed]
    have hh := hills_spec hD ho
    have hm := hills_maxH_le D ho
    rcases hq with rfl | hq
    · simpa [Gl.speed, ups] using hm
    · obtain ⟨oE,hE,r,hr,rfl⟩ := hq
      rw [shift_speed]
      have hi := ih _ (children_dyck h hh.1 hh.2 oE hE) r hr
      have hc := children_maxH_lt h hh.1 hh.2 (hills_primitive hD ho) oE hE
      omega
end MMN.Glider
namespace MMN.Glider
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
theorem adjacent_lefts (xs : List ℕ) (a b : ℕ) (he : (a::xs).getLast? = some b) :
    ((a::xs).zip xs).map Prod.fst ++ [b] = a::xs := by
  induction xs generalizing a with
  | nil => simpa using he.symm
  | cons c xs ih =>
    have he' : (c::xs).getLast? = some b := by simpa using he
    simpa using congrArg (a :: ·) (ih c he')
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
namespace MMN.Glider
open KneserW
theorem zip_tail_append (xs ys : List ℕ) (a b : ℕ)
    (ha : xs.getLast? = some a) (hb : ys.head? = some b) :
    (xs++ys).zip (xs++ys).tail = xs.zip xs.tail ++ [(a,b)] ++ ys.zip ys.tail := by
  obtain ⟨zs,rfl⟩ := List.head?_eq_some_iff.mp hb
  induction xs with
  | nil => simp at ha
  | cons c xs ih =>
    cases xs with
    | nil => simp at ha; subst a; simp
    | cons d xs =>
      have he : (d::xs).getLast? = some a := by simpa using ha
      simpa using congrArg ((c,d) :: ·) (ih he)
theorem children_ranges (D : List Bool) (hD : IsDyck D) (hne : D ≠ []) :
    (children D).flatMap (fun oE => List.range' oE.1 oE.2.length) =
      (((ups D).zip (ups D).tail).flatMap fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1))) ++
      (((dns D).zip (dns D).tail).flatMap fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1))) ++
      List.range' (peak D) ((dns D).headD 0 - peak D) := by
  simp only [children, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Function.comp_apply, List.length_map]
  congr 2
  · apply List.flatMap_congr
    intro ab hab
    obtain ⟨k,hk,hH,ha,hb⟩ := up_pair hab
    have hbl : ab.2 ≤ D.length := by
      rw [hb]
      exact (lastUp_spec D (by omega) hH).1.le.trans (peak_spec D).1
    rw [length_seg D _ hbl]
  · apply List.flatMap_congr
    intro ab hab
    obtain ⟨k,hk,hH,ha,hb⟩ := down_pair hab
    have hbl : ab.2 ≤ D.length := by
      rw [hb]
      exact (lastDown_spec D hD.1 hk (by omega)).2.1.le
    rw [length_seg D _ hbl]
  · have hbl : (dns D).headD 0 ≤ D.length := by
      rw [show (dns D).headD 0 = lastDown D (maxH D) from down_head D (maxH_pos hD hne)]
      exact (lastDown_spec D hD.1 (maxH_pos hD hne) le_rfl).2.1.le
    rw [length_seg D _ hbl]
theorem hill_frame_partition (D : List Bool) (hD : IsDyck D) (hne : D ≠ [])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) :
    ((ups D ++ dns D) ++
      ((children D).flatMap fun oE => List.range' oE.1 oE.2.length)).Perm (List.range D.length) := by
  have hH := maxH_pos hD hne
  have hA := ups_head D hH
  rw [lastUp_one D hD hne hpr] at hA
  have hB := dns_last D hH
  have hn : (dns D) ≠ [] := by
    intro he
    rw [he] at hB
    contradiction
  have hroothead : (ups D ++ dns D).head? = some 0 := by simp [List.head?_append, hA]
  have hrootlast : (ups D ++ dns D).getLast? = some (D.length-1) := by
    have hl : lastDown D 1 = D.length-1 := by have := lastDown_one D hD hne; omega
    simp [List.getLast?_append, hB, hl]
  obtain ⟨xs,hxs⟩ := List.head?_eq_some_iff.mp hroothead
  have hpart := markers_and_gaps xs 0 (D.length-1) (by rw [← hxs]; exact roots_pairwise D hD.1)
    (by rw [← hxs]; exact hrootlast)
  have hlen : D.length-1+1 = D.length := by have := List.length_pos_iff.mpr hne; omega
  rw [hlen, Nat.sub_zero, ← List.range_eq_range'] at hpart
  rw [← hxs] at hpart
  have hdb : (dns D).head? = some ((dns D).headD 0) := by
    rw [List.headD_eq_head?_getD]
    cases h : (dns D).head? with
    | none => have := List.head?_eq_none_iff.mp h; exact (hn this).elim
    | some v => rfl
  have hz := zip_tail_append (ups D) (dns D) (lastUp D (maxH D)) ((dns D).headD 0)
    (ups_last D hH) hdb
  rw [show xs = (ups D ++ dns D).tail by rw [hxs]; rfl] at hpart
  rw [hz, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, lastUp_top D hH] at hpart
  rw [children_ranges D hD hne]
  apply List.Perm.trans ?_ hpart
  apply List.Perm.append_left
  simpa only [List.append_assoc] using
    (List.perm_append_comm (l₁ := ((dns D).zip (dns D).tail).flatMap
      (fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1))))
      (l₂ := List.range' (peak D) ((dns D).headD 0 - peak D))).append_left
      (((ups D).zip (ups D).tail).flatMap fun ab => List.range' (ab.1+1) (ab.2-(ab.1+1)))
theorem hills_ranges (D : List Bool) (hD : IsDyck D) :
    ((hills D).flatMap fun oh => List.range' oh.1 oh.2.length) = List.range D.length := by
  let zs := (List.range (D.length+1)).filter fun t => decide (hAt D t = 0)
  have hzhead : zs.head? = some 0 := by
    dsimp [zs]
    rw [List.range_eq_range', List.range'_succ]
    simp
  have hzlast : zs.getLast? = some D.length := by
    dsimp [zs]
    rw [List.range_succ, List.filter_append]
    simp [hAt_length, hD.1]
  obtain ⟨xs,hxs⟩ := List.head?_eq_some_iff.mp hzhead
  have hr := adjacent_ranges xs 0 D.length (by rw [← hxs]; exact List.pairwise_le_range.filter _)
    (by rw [← hxs]; exact hzlast)
  rw [Nat.sub_zero, ← List.range_eq_range'] at hr
  rw [← hxs] at hr
  change ((zs.zip zs.tail).map (fun ab => (ab.1, seg D ab.1 ab.2))).flatMap _ = _
  rw [List.flatMap_map]
  trans (zs.zip zs.tail).flatMap fun ab => List.range' ab.1 (ab.2-ab.1)
  · apply List.flatMap_congr
    intro ab hab
    have hb := (List.of_mem_zip hab).2
    have hb' := List.mem_filter.mp (List.mem_of_mem_tail hb)
    have hbl : ab.2 ≤ D.length := by have := List.mem_range.mp hb'.1; omega
    simp only [Function.comp_apply]
    rw [length_seg D _ hbl]
  · simpa only [show zs.tail = xs by rw [hxs]; rfl] using hr
end MMN.Glider
namespace MMN.Glider
open KneserW
theorem positions_shift (gs : List Gl) (o : ℕ) :
    positions (gs.map (Gl.shift o)) = (positions gs).map (o+·) := by
  simp [positions, Gl.shift, List.flatMap_map, List.map_flatMap, List.map_append]
theorem positions_flatMap {α : Type*} (xs : List α) (f : α → List Gl) :
    positions (xs.flatMap f) = xs.flatMap fun x => positions (f x) := by
  simp only [positions, List.flatMap_assoc]
theorem hills_length_le {D : List Bool} {o : ℕ} {h : List Bool}
    (hh : (o,h) ∈ hills D) : h.length ≤ D.length := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  rw [← he.2]
  simp only [seg, List.length_take, List.length_drop]
  omega
theorem gammaF_partition (fuel : ℕ) (D : List Bool) (hD : IsDyck D) (hf : D.length < fuel) :
    (positions (gammaF fuel D)).Perm (List.range D.length) := by
  induction fuel generalizing D with
  | zero => omega
  | succ fuel ih =>
    rw [gammaF_succ, positions_flatMap]
    apply List.Perm.trans (l₂ := (hills D).flatMap fun oh => List.range' oh.1 oh.2.length)
    · apply List.Perm.flatMap_left
      intro oh ho
      have hh := hills_spec hD ho
      have hlen := hills_length_le ho
      rw [positions_shift]
      have hp : (positions (⟨ups oh.2,dns oh.2⟩ ::
          ((children oh.2).flatMap fun oE => (gammaF fuel oE.2).map (Gl.shift oE.1)))).Perm
          (List.range oh.2.length) := by
        change ((ups oh.2 ++ dns oh.2) ++ positions
          ((children oh.2).flatMap fun oE => (gammaF fuel oE.2).map (Gl.shift oE.1))).Perm _
        rw [positions_flatMap]
        apply List.Perm.trans (l₂ := (ups oh.2 ++ dns oh.2) ++
          ((children oh.2).flatMap fun oE => List.range' oE.1 oE.2.length))
        · apply List.Perm.append_left
          apply List.Perm.flatMap_left
          intro oE hE
          rw [positions_shift, List.range'_eq_map_range]
          apply List.Perm.map
          exact ih _ (children_dyck oh.2 hh.1 hh.2 oE hE)
            (by have := children_short oh.2 hh.1 hh.2 oE hE; omega)
        · exact hill_frame_partition oh.2 hh.1 hh.2 (hills_primitive hD ho)
      rw [List.range'_eq_map_range]
      exact hp.map _
    · rw [hills_ranges D hD]
theorem gamma_partition (D : List Bool) (hD : IsDyck D) :
    ((gamma D).flatMap fun g => g.A ++ g.B).Perm (List.range D.length) :=
  gammaF_partition _ D hD (by omega)
end MMN.Glider
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem isSep_iff (L : List Bool) (t : ℕ) :
    isSep L t = true ↔ ∀ u, u ≤ t → hAt L (t+1) < hAt L u := by
  simp only [isSep, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor <;> intro h u hu <;> exact h u (by omega)
theorem no_sep_floor (L : List Bool) (a b : ℕ) (ha : isSep L a = true)
    (hn : ∀ t, a < t → t < b → isSep L t ≠ true) :
    ∀ t, a+1 ≤ t → t ≤ b → hAt L (a+1) ≤ hAt L t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro hat htb
    by_cases he : t = a+1
    · rw [he]
    · have htn : isSep L (t-1) ≠ true := hn (t-1) (by omega) (by omega)
      have hnot : ¬ (∀ u, u ≤ t-1 → hAt L ((t-1)+1) < hAt L u) := by
        intro h
        exact htn ((isSep_iff L (t-1)).mpr h)
      push_neg at hnot
      obtain ⟨u,hu,hut⟩ := hnot
      have ht0 : t-1+1 = t := by omega
      rw [ht0] at hut
      by_cases hua : u ≤ a
      · have hh := (isSep_iff L a).mp ha u hua
        omega
      · have hh := ih u (by omega) (by omega) (by omega)
        omega
theorem blocks_dyck (L : List Bool) (hmin : ∀ t, ht L ≤ hAt L t) :
    ∀ oD ∈ blocks L, IsDyck oD.2 := by
  intro oD hoD
  let ss := (List.range L.length).filter (isSep L) ++ [L.length]
  have hss : ss.Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_lt_range.filter _, by simp, ?_⟩
    intro a ha b hb
    have ha' := List.mem_range.mp (List.mem_filter.mp ha).1
    have he : b = L.length := by simpa using hb
    omega
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hoD
  change (a,b) ∈ ss.zip ss.tail at hab
  have hab' := zip_tail_lt hss hab
  have hm := List.of_mem_zip hab
  have ha : a ∈ ss := hm.1
  have hb : b ∈ ss := List.mem_of_mem_tail hm.2
  have hbl : b ≤ L.length := by
    rcases List.mem_append.mp hb with h | h
    · have := List.mem_range.mp (List.mem_filter.mp h).1; omega
    · have he : b = L.length := by simpa using h
      omega
  have has : isSep L a = true := by
    rcases List.mem_append.mp ha with h | h
    · exact (List.mem_filter.mp h).2
    · have : a = L.length := by simpa using h
      omega
  have hnone : ∀ t, a < t → t < b → isSep L t ≠ true := by
    intro t hat htb hsep
    have ht : t ∈ ss := List.mem_append_left _
      (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hsep⟩)
    exact no_between_zip_tail hss hab ht ⟨hat,htb⟩
  have hfloor := no_sep_floor L a b has hnone
  have hend : hAt L b = hAt L (a+1) := by
    have hge := hfloor b (by omega) le_rfl
    rcases List.mem_append.mp hb with hb | hb
    · have hbs := (List.mem_filter.mp hb).2
      have hbl' := List.mem_range.mp (List.mem_filter.mp hb).1
      have hlt := (isSep_iff L b).mp hbs (a+1) (by omega)
      have hstep := hAt_step L b hbl' false
      split at hstep <;> omega
    · have he : b = L.length := by simpa using hb
      have hle := hmin (a+1)
      rw [he, hAt_length]
      rw [he, hAt_length] at hge
      omega
  rw [← he]
  exact dyck_seg L (by omega) hend hfloor
theorem cut_word_min {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) :
    ∀ t, ht ((word x).rotate (cut0 x).val) ≤ hAt ((word x).rotate (cut0 x).val) t := by
  have hc := cut0_spec x hx
  obtain ⟨Ds,hne,hD,hword,_⟩ := MMN.cut_exists x hx (cut0 x) hc.1 hc.2
  rw [hword]
  exact MMN.ht_take_xU Ds hD
theorem cut_blocks_dyck {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) :
    ∀ oD ∈ blocks ((word x).rotate (cut0 x).val), IsDyck oD.2 :=
  blocks_dyck _ (cut_word_min x hx)
theorem gliders_wf {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) :
    ∀ g ∈ gliders x, g.A.length = g.B.length ∧ 1 ≤ g.A.length := by
  intro g hg
  simp only [gliders, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨oD,hoD,q,hq,rfl⟩ := hg
  simpa only [List.length_map] using gamma_wf oD.2 (cut_blocks_dyck x hx oD hoD) q hq
end MMN.Glider
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
def Clean (g : Gl) : Prop := ∃ st : ℕ,
  g.A = (List.range g.speed).map (st+·) ∧
  g.B = (List.range g.speed).map (fun j => st+(g.speed+j))
theorem clean_shift {g : Gl} (hg : Clean g) (o : ℕ) : Clean (g.shift o) := by
  unfold Clean
  rw [shift_speed]
  obtain ⟨st,ha,hb⟩ := hg
  refine ⟨o+st, ?_, ?_⟩ <;>
    simp only [Gl.shift, ha, hb, List.map_map, Function.comp_def, Nat.add_assoc]
theorem root_clean (D : List Bool) (hD : IsDyck D) (hne : D ≠ [])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t)
    (hempty : ∀ oE ∈ children D, oE.2 = []) : Clean ⟨ups D,dns D⟩ := by
  have hgaps : (children D).flatMap (fun oE => List.range' oE.1 oE.2.length) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro oE hE
    rw [hempty oE hE]
    simp
  have hp := hill_frame_partition D hD hne hpr
  rw [hgaps, List.append_nil] at hp
  have he : ups D ++ dns D = List.range D.length :=
    List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ hab hba => Nat.le_antisymm hab hba)
      ((roots_pairwise D hD.1).imp Nat.le_of_lt) List.pairwise_le_range hp
  have hlen := congrArg List.length he
  simp only [List.length_append, ups, dns, List.length_map, List.length_reverse,
    List.length_range] at hlen
  have ha := congrArg (List.take (maxH D)) he
  have hb := congrArg (List.drop (maxH D)) he
  have hla : (ups D).length = maxH D := by simp [ups]
  have hlb : (dns D).length = maxH D := by simp [dns]
  have ha' : ups D = List.range (maxH D) := by
    simpa [List.take_append, hla, List.take_range, Nat.min_eq_left (by omega : maxH D ≤ D.length)] using ha
  have hb' : dns D = (List.range (maxH D)).map (maxH D+·) := by
    rw [← hla, List.drop_left] at hb
    rw [hla, List.range_eq_range', List.drop_range'] at hb
    simpa [show D.length-maxH D = maxH D by omega, List.range'_eq_map_range] using hb
  refine ⟨0, ?_, ?_⟩
  · simpa [Gl.speed, hla] using ha'
  · simpa [Gl.speed, hla] using hb'
theorem mem_gammaF_child {fuel : ℕ} {D : List Bool} {o : ℕ} {h : List Bool}
    (ho : (o,h) ∈ hills D) {oE : ℕ × List Bool} (hE : oE ∈ children h)
    {q : Gl} (hq : q ∈ gammaF fuel oE.2) :
    (q.shift oE.1).shift o ∈ gammaF (fuel+1) D := by
  rw [gammaF_succ]
  apply List.mem_flatMap.mpr
  refine ⟨(o,h),ho,List.mem_map.mpr ⟨q.shift oE.1,?_,rfl⟩⟩
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨oE,hE,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
theorem gammaF_min_clean (fuel : ℕ) (D : List Bool) (hD : IsDyck D) (hf : D.length < fuel)
    (g : Gl) (hg : g ∈ gammaF fuel D)
    (hmin : ∀ q ∈ gammaF fuel D, g.speed ≤ q.speed) : Clean g := by
  induction fuel generalizing D g with
  | zero => omega
  | succ fuel ih =>
    rw [gammaF_succ] at hg
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons] at hg
    obtain ⟨⟨o,h⟩,ho,q,hq,rfl⟩ := hg
    have hh := hills_spec hD ho
    have hpr := hills_primitive hD ho
    have hlen := hills_length_le ho
    rcases hq with rfl | hq
    · apply clean_shift
      apply root_clean h hh.1 hh.2 hpr
      intro oE hE
      by_contra hne
      have hdy := children_dyck h hh.1 hh.2 oE hE
      have hshort := children_short h hh.1 hh.2 oE hE
      have hfu : oE.2.length < fuel := by omega
      have hnonempty : gammaF fuel oE.2 ≠ [] := by
        intro hz
        have hp := gammaF_partition fuel oE.2 hdy hfu
        rw [hz] at hp
        have hl := hp.length_eq
        simp [positions] at hl
        exact hne ((by simpa using hl.symm))
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hnonempty
      have hm := hmin _ (mem_gammaF_child ho hE hr)
      simp only [shift_speed] at hm
      simp only [Gl.speed, ups, List.length_map, List.length_range] at hm
      have hspeed := gammaF_speed_le fuel oE.2 hdy r hr
      have hlt := children_maxH_lt h hh.1 hh.2 hpr oE hE
      change r.A.length ≤ maxH oE.2 at hspeed
      omega
    · obtain ⟨oE,hE,r,hr,rfl⟩ := hq
      apply clean_shift
      apply clean_shift
      apply ih _ (children_dyck h hh.1 hh.2 oE hE)
        (by have := children_short h hh.1 hh.2 oE hE; omega) r hr
      intro q hq
      simpa only [shift_speed] using hmin _ (mem_gammaF_child ho hE hq)
theorem gamma_min_clean (D : List Bool) (hD : IsDyck D) (g : Gl) (hg : g ∈ gamma D)
    (hmin : ∀ q ∈ gamma D, g.speed ≤ q.speed) : Clean g :=
  gammaF_min_clean _ D hD (by omega) g hg hmin
private theorem fold_min_spec (xs : List ℕ) (hp : ∀ a ∈ xs, 0 < a) :
    (xs = [] ∧ xs.foldr (fun a b => if b=0 then a else min a b) 0 = 0) ∨
    (0 < xs.foldr (fun a b => if b=0 then a else min a b) 0 ∧
      ∀ a ∈ xs, xs.foldr (fun a b => if b=0 then a else min a b) 0 ≤ a) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hp a (by simp)
    have ht : ∀ b ∈ xs, 0 < b := fun b hb => hp b (by simp [hb])
    rcases ih ht with ⟨rfl,hz⟩ | ⟨hpos,hle⟩
    · right; simp [ha]
    · right
      rw [List.foldr_cons, if_neg (by omega)]
      refine ⟨by omega, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.min_le_left _ _
      · exact (Nat.min_le_right _ _).trans (hle b hb)
theorem vmin_le {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g : GlV n) (hg : g ∈ gliders x) : vmin x ≤ g.speed := by
  have hp : ∀ a ∈ (gliders x).map GlV.speed, 0 < a := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    exact (gliders_wf x hx q hq).2
  have hm : g.speed ∈ (gliders x).map GlV.speed := List.mem_map.mpr ⟨g,hg,rfl⟩
  rcases fold_min_spec _ hp with ⟨hz,_⟩ | ⟨_,hle⟩
  · rw [hz] at hm; contradiction
  · exact hle _ hm
theorem gliders_clean {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (g : GlV n) (hg : g ∈ gliders x) (hmin : g.speed = vmin x) :
    ∃ st : Fin n, g.A = (List.range g.speed).map (fun j => st + (j : Fin n)) ∧
      g.B = (List.range g.speed).map (fun j => st + ((g.speed + j : ℕ) : Fin n)) := by
  classical
  simp only [gliders, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨oD,hoD,q,hq,rfl⟩ := hg
  have hm : ∀ r ∈ gamma oD.2, q.speed ≤ r.speed := by
    intro r hr
    have hmem : (⟨r.A.map (fun a => cut0 x + ((oD.1+a : ℕ) : Fin n)),
      r.B.map (fun b => cut0 x + ((oD.1+b : ℕ) : Fin n))⟩ : GlV n) ∈ gliders x := by
      exact List.mem_flatMap.mpr ⟨oD,hoD,List.mem_map.mpr ⟨r,hr,rfl⟩⟩
    have hh := vmin_le x hx _ hmem
    rw [← hmin] at hh
    simpa only [GlV.speed, Gl.speed, List.length_map] using hh
  obtain ⟨st,ha,hb⟩ := gamma_min_clean oD.2 (cut_blocks_dyck x hx oD hoD) q hq hm
  refine ⟨cut0 x + ((oD.1+st : ℕ) : Fin n), ?_, ?_⟩ <;>
    simp [GlV.speed, ha, hb, List.map_map, Nat.cast_add, add_assoc] <;>
    simp only [← List.map_eq_flatMap, List.map_map, Function.comp_def, Nat.cast_add]
end MMN.Glider
namespace MMN.Glider
open KneserW
end MMN.Glider
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem hAt_prepend_dyck (D L : List Bool) (hD : IsDyck D) (u : ℕ) :
    hAt (false :: (D ++ L)) (D.length + 1 + u) = -1 + hAt L u := by
  rw [show D.length + 1 + u = (D.length + u) + 1 by omega]
  simp [hAt, List.take_append, List.take_of_length_le (Nat.le_add_right D.length u), ht_append, hD.1]
theorem isSep_prepend_zero (D L : List Bool) :
    isSep (false :: (D ++ L)) 0 = true := by
  simp [isSep, hAt]
theorem isSep_prepend_inside (D L : List Bool) (hD : IsDyck D)
    (t : ℕ) (ht : 0 < t) (htD : t < D.length + 1) :
    isSep (false :: (D ++ L)) t = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  have hh := (isSep_iff _ _).mp hs 1 (by omega)
  have hd := hD.2 t
  simp only [hAt, List.take_succ_cons, ht_cons, Bool.false_eq_true, if_false,
    List.take_zero, ht_nil, add_zero] at hh
  rw [List.take_append_of_le_length (by omega)] at hh
  omega
theorem isSep_prepend_tail (D L : List Bool) (hD : IsDyck D) (t : ℕ) :
    isSep (false :: (D ++ L)) (D.length + 1 + t) = isSep L t := by
  apply Bool.eq_iff_iff.mpr
  rw [isSep_iff, isSep_iff]
  constructor
  · intro hs u hu
    have hh := hs (D.length+1+u) (by omega)
    rw [show D.length+1+t+1 = D.length+1+(t+1) by omega,
      hAt_prepend_dyck D L hD, hAt_prepend_dyck D L hD] at hh
    omega
  · intro hs u hu
    rw [show D.length+1+t+1 = D.length+1+(t+1) by omega,
      hAt_prepend_dyck D L hD]
    by_cases hb : D.length + 1 ≤ u
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hb
      rw [hAt_prepend_dyck D L hD]
      have hh := hs v (by omega)
      omega
    · have hh := hs 0 (by omega)
      rw [hAt_zero] at hh
      cases u with
      | zero => simp only [hAt_zero]; omega
      | succ u =>
        change ht (L.take (t+1)) < 0 at hh
        have hd := hD.2 u
        simp only [hAt, List.take_succ_cons, ht_cons, Bool.false_eq_true, if_false]
        rw [List.take_append_of_le_length (by omega)]
        omega
def sepEnds (L : List Bool) : List ℕ :=
  (List.range L.length).filter (isSep L) ++ [L.length]
theorem sepEnds_prepend (D L : List Bool) (hD : IsDyck D) :
    sepEnds (false :: (D ++ L)) =
      0 :: (sepEnds L).map (D.length + 1 + ·) := by
  have hprefix : (List.range (D.length+1)).filter (isSep (false :: (D++L))) = [0] := by
    rw [List.range_succ_eq_map, List.filter_cons]
    simp only [isSep_prepend_zero, ↓reduceIte]
    congr 1
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    simp only [isSep_prepend_inside D L hD (b+1) (by omega) (by
      have := List.mem_range.mp hb; omega), Bool.false_eq_true, not_false_eq_true]
  unfold sepEnds
  rw [show (false :: (D++L)).length = D.length+1+L.length by simp; omega,
    List.range_add, List.filter_append, hprefix, List.filter_map]
  have hp : (isSep (false :: (D++L))) ∘ (D.length+1+·) = isSep L := by
    funext t
    exact isSep_prepend_tail D L hD t
  rw [hp]
  simp
theorem sepEnds_xU_head (Ds : List (List Bool)) : (sepEnds (xU Ds)).head? = some 0 := by
  cases Ds with
  | nil => simp [sepEnds, xU]
  | cons D Ds =>
    rw [xU_cons]
    unfold sepEnds
    rw [show (false :: (D++xU Ds)).length = (D++xU Ds).length+1 from rfl,
      List.range_succ_eq_map, List.filter_cons]
    simp [isSep_prepend_zero]
theorem seg_prepend_tail (D L : List Bool) (a b : ℕ) :
    seg (false :: (D++L)) (D.length+1+a) (D.length+1+b) = seg L a b := by
  unfold seg
  rw [show D.length+1+b-(D.length+1+a) = b-a by omega,
    show D.length+1+a = (D.length+a)+1 by omega, List.drop_succ_cons,
    List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right D.length a)]
  simp
theorem blocks_xU_cons (D : List Bool) (Ds : List (List Bool)) (hD : IsDyck D) :
    blocks (xU (D::Ds)) = (1,D) ::
      (blocks (xU Ds)).map (fun oE => (D.length+1+oE.1, oE.2)) := by
  have hh := sepEnds_xU_head Ds
  obtain ⟨ss, hs⟩ : ∃ ss, sepEnds (xU Ds) = 0::ss := by
    cases he : sepEnds (xU Ds) with
    | nil => simp [he] at hh
    | cons a ss => exact ⟨ss, by simpa [he] using hh⟩
  change ((sepEnds (xU (D::Ds))).zip (sepEnds (xU (D::Ds))).tail).map _ = _
  rw [xU_cons, sepEnds_prepend D (xU Ds) hD, hs]
  simp only [List.map_cons, Nat.add_zero, List.tail_cons, List.zip_cons_cons, List.map_cons]
  congr 1
  · simp [seg]
  · change (((0::ss).map (D.length+1+·)).zip (ss.map (D.length+1+·))).map _ = _
    rw [List.zip_map, List.map_map]
    change _ = (((sepEnds (xU Ds)).zip (sepEnds (xU Ds)).tail).map _).map _
    rw [hs, List.tail_cons, List.map_map]
    apply List.map_congr_left
    intro ab hab
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
    rw [show D.length+1+ab.1+1 = D.length+1+(ab.1+1) by omega,
      seg_prepend_tail]
theorem blocks_xU_words (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) :
    (blocks (xU Ds)).map Prod.snd = Ds := by
  induction Ds with
  | nil => simp [blocks, xU]
  | cons D Ds ih =>
    rw [blocks_xU_cons D Ds (hD D (by simp))]
    simp only [List.map_cons, List.map_map, Function.comp_def]
    rw [ih (fun E hE => hD E (by simp [hE]))]
theorem block_Q {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) (s : ℕ) :
    Q s (word x) =
      ((blocks ((word x).rotate (cut0 x).val)).map fun oD => bq s oD.2).sum := by
  obtain ⟨Ds,hne,hD,hword,_⟩ := cut_exists x hx (cut0 x) (cut0_spec x hx).1 (cut0_spec x hx).2
  rw [hword]
  have hq : Q s (word x) = Q s (xU Ds) := by
    rw [← hword]
    exact Q_isRotated s ⟨(cut0 x).val, rfl⟩
  rw [hq, Q_xU s Ds hne hD]
  change (Ds.map (fun D => (r10^[s] D).count true)).sum = _
  simpa only [List.map_map, Function.comp_def, bq] using
    congrArg (fun Es : List (List Bool) => (Es.map (fun D => (r10^[s] D).count true)).sum)
      (blocks_xU_words Ds hD).symm
end MMN.Glider
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem count_r10_le : ∀ D : List Bool, (r10 D).count true ≤ D.count true
  | [] => by simp
  | [a] => by simp
  | true :: false :: t => by
    have h := count_r10_le t
    simpa using (show (r10 t).count true ≤ t.count true + 1 by omega)
  | true :: true :: t => by
    have h := count_r10_le (true :: t)
    simpa using h
  | false :: b :: t => by
    simpa using count_r10_le (b :: t)
termination_by D => D.length
theorem bq_step_le (D : List Bool) (s : ℕ) : bq (s+1) D ≤ bq s D := by
  simpa only [bq, Function.iterate_succ_apply'] using count_r10_le (r10^[s] D)
theorem sum_sub_eq {α : Type*} (xs : List α) (f g : α → ℕ)
    (h : ∀ x ∈ xs, g x ≤ f x) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ xs, g x ≤ f x := fun x hx => h x (by simp [hx])
    have hs : (xs.map g).sum ≤ (xs.map f).sum := List.sum_le_sum ht
    simp only [List.map_cons, List.sum_cons]
    rw [ih ht]
    omega
theorem gliders_VW_of_block_identities {n : ℕ} [NeZero n] (x : Finset (Fin n))
    (hVW : ∀ D ∈ (blocks ((word x).rotate (cut0 x).val)).map Prod.snd, ∀ s,
      ((gamma D).filter fun g => decide (s < g.speed)).length = bq s D - bq (s+1) D)
    (hQ : ∀ s, Q s (word x) =
      ((blocks ((word x).rotate (cut0 x).val)).map fun oD => bq s oD.2).sum) (s : ℕ) :
    ((gliders x).filter fun g => decide (s < g.speed)).length =
      Q s (word x) - Q (s+1) (word x) := by
  rw [hQ s, hQ (s+1)]
  rw [← sum_sub_eq (blocks ((word x).rotate (cut0 x).val))
    (fun oD => bq s oD.2) (fun oD => bq (s+1) oD.2)
    (fun oD _ => bq_step_le oD.2 s)]
  simp only [gliders, List.filter_flatMap, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro oD hoD
  have hv := hVW oD.2 (List.mem_map.mpr ⟨oD,hoD,rfl⟩) s
  simp only [List.filter_map, List.length_map]
  calc
    _ = ((gamma oD.2).filter fun g => decide (s < g.speed)).length := by
      congr 1
      apply List.filter_congr
      intro q hq
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_def, decide_eq_true_eq, GlV.speed, Gl.speed, List.length_map]
      exact Iff.of_eq (decide_eq_true_eq (p := s < q.A.length)).symm
    _ = _ := hv
end MMN.Glider
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
noncomputable def blockPositions {n : ℕ} [NeZero n] (x : Finset (Fin n)) : List (Fin n) :=
  (blocks ((word x).rotate (cut0 x).val)).flatMap fun oD =>
    (List.range oD.2.length).map fun j => cut0 x + ((oD.1+j : ℕ) : Fin n)
theorem glider_positions_perm_blocks {n : ℕ} [NeZero n]
    (x : Finset (Fin n)) (hx : 2*x.card < n) :
    ((gliders x).flatMap fun g => g.A ++ g.B).Perm (blockPositions x) := by
  classical
  rw [gliders, List.flatMap_assoc]
  unfold blockPositions
  apply List.Perm.flatMap_left
  intro oD hoD
  have hp := (gamma_partition oD.2 (cut_blocks_dyck x hx oD hoD)).map
    (fun j => cut0 x + ((oD.1+j : ℕ) : Fin n))
  simpa only [List.flatMap_map, List.map_flatMap, List.map_append, Function.comp_apply] using hp
theorem gliders_partition_of_blocks {n : ℕ} [NeZero n]
    (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hblocks : (blockPositions x).Nodup ∧
      ∀ j, j ∈ blockPositions x ↔ (j ∈ x ∨ j ∈ fac x)) :
    ((gliders x).flatMap fun g => g.A ++ g.B).Nodup ∧
      ∀ j, j ∈ (gliders x).flatMap (fun g => g.A ++ g.B) ↔ (j ∈ x ∨ j ∈ fac x) := by
  have hp := glider_positions_perm_blocks x hx
  exact ⟨hp.nodup_iff.mpr hblocks.1, fun j => hp.mem_iff.trans (hblocks.2 j)⟩
end MMN.Glider
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
def blockIndices (L : List Bool) : List ℕ :=
  (blocks L).flatMap fun oD => (List.range oD.2.length).map (oD.1+·)
theorem blockIndices_cons (D : List Bool) (Ds : List (List Bool)) (hD : IsDyck D) :
    blockIndices (xU (D::Ds)) =
      (List.range D.length).map (1+·) ++ (blockIndices (xU Ds)).map (D.length+1+·) := by
  simp only [blockIndices, blocks_xU_cons D Ds hD, List.flatMap_cons,
    List.flatMap_map, Function.comp_def, List.map_flatMap, List.map_map]
  congr 1
  apply List.flatMap_congr
  intro oD hoD
  apply List.map_congr_left
  intro j hj
  omega
theorem blockIndices_sublist (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) :
    (blockIndices (xU Ds)).Sublist (List.range (xU Ds).length) := by
  induction Ds with
  | nil => simp [blockIndices, blocks, xU]
  | cons D Ds ih =>
    rw [blockIndices_cons D Ds (hD D (by simp))]
    rw [xU_cons, show (false :: (D++xU Ds)).length = D.length+1+(xU Ds).length by simp; omega,
      List.range_add]
    apply List.Sublist.append
    · rw [List.range_succ_eq_map]
      simpa only [Nat.add_comm 1, Nat.succ_eq_add_one] using
        (List.sublist_cons_self 0 ((List.range D.length).map Nat.succ))
    · exact (ih (fun E hE => hD E (by simp [hE]))).map _
theorem fU_cons (D : List Bool) (Ds : List (List Bool)) :
    fU (D::Ds) = false :: (D.map not ++ fU Ds) := by simp [fU]
theorem fU_length (Ds : List (List Bool)) : (fU Ds).length = (xU Ds).length := by
  simp [fU, xU, List.length_flatten, List.map_map, Function.comp_def]
theorem getD_compl_or (D : List Bool) (j : ℕ) (hj : j < D.length) :
    D.getD j false = true ∨ (D.map not).getD j false = true := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getElem?_map, Option.map_some, Option.getD_some]
  cases D[j] <;> simp
theorem blockIndices_mem (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (j : ℕ) :
    j ∈ blockIndices (xU Ds) ↔ j < (xU Ds).length ∧
      ((xU Ds).getD j false = true ∨ (fU Ds).getD j false = true) := by
  induction Ds generalizing j with
  | nil => simp [blockIndices, blocks, xU, fU]
  | cons D Ds ih =>
    rw [blockIndices_cons D Ds (hD D (by simp)), xU_cons, fU_cons]
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.getD_cons_succ, List.length_cons, List.length_append]
      by_cases hj : j < D.length
      · rw [List.getD_append _ _ _ _ hj,
          List.getD_append _ _ _ _ (by simpa using hj)]
        constructor
        · intro h
          exact ⟨by omega, getD_compl_or D j hj⟩
        · intro h
          exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,by omega⟩)
      · rw [List.getD_append_right _ _ _ _ (by omega),
          List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hj), List.length_map]
        rw [List.mem_append, List.mem_map, List.mem_map]
        have hn : ¬ ∃ a, a ∈ List.range D.length ∧ 1+a = j+1 := by
          rintro ⟨a,ha,he⟩
          have := List.mem_range.mp ha
          omega
        simp only [hn, false_or]
        constructor
        · rintro ⟨a,ha,he⟩
          have hh := (ih (fun E hE => hD E (by simp [hE])) a).mp ha
          have heq : j-D.length = a := by omega
          rw [heq]
          exact ⟨by omega,hh.2⟩
        · rintro ⟨hl,hm⟩
          refine ⟨j-D.length, (ih (fun E hE => hD E (by simp [hE])) _).mpr ⟨by omega,hm⟩, ?_⟩
          omega
theorem word_rotate_getD {n : ℕ} [NeZero n] (x : Finset (Fin n)) (c : Fin n)
    (t : ℕ) (ht : t < n) :
    ((word x).rotate c.val).getD t false = decide (c + (t : Fin n) ∈ x) := by
  have he : (⟨t,ht⟩ : Fin n) = (t : Fin n) := by
    apply Fin.ext
    simp [Fin.val_natCast, Nat.mod_eq_of_lt ht]
  simp [word_rotate, List.getD_eq_getElem?_getD, List.getElem?_ofFn, ht, he]
theorem blockPositions_eq {n : ℕ} [NeZero n] (x : Finset (Fin n)) :
    blockPositions x = (blockIndices ((word x).rotate (cut0 x).val)).map
      (fun t : ℕ => cut0 x + (t : Fin n)) := by
  simp only [blockPositions, blockIndices, List.map_flatMap, List.map_map, Function.comp_def]
theorem block_positions {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) :
    (blockPositions x).Nodup ∧ ∀ j, j ∈ blockPositions x ↔ (j ∈ x ∨ j ∈ fac x) := by
  obtain ⟨Ds,hne,hD,hword,hfac⟩ := cut_exists x hx (cut0 x) (cut0_spec x hx).1 (cut0_spec x hx).2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hsub := blockIndices_sublist Ds hD
  have hbound : ∀ t ∈ blockIndices (xU Ds), t < n := by
    intro t ht
    simpa [hlen] using List.mem_range.mp (hsub.subset ht)
  have hm : ∀ t, t < n → (t ∈ blockIndices (xU Ds) ↔
      cut0 x + (t : Fin n) ∈ x ∨ cut0 x + (t : Fin n) ∈ fac x) := by
    intro t ht
    rw [blockIndices_mem Ds hD, hlen]
    rw [← hword, ← hfac, word_rotate_getD x _ t ht, word_rotate_getD (fac x) _ t ht]
    simp [ht]
  rw [blockPositions_eq, hword]
  constructor
  · apply List.Nodup.map_on _ (List.nodup_range.sublist hsub)
    intro a ha b hb he
    have he' : (a : Fin n) = (b : Fin n) := add_left_cancel he
    have hv := congrArg Fin.val he'
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt (hbound a ha), Nat.mod_eq_of_lt (hbound b hb)] using hv
  · intro j
    constructor
    · rintro hj
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
      exact (hm t (hbound t ht)).mp ht
    · intro hj
      refine List.mem_map.mpr ⟨off (cut0 x) j, ?_, add_off _ _⟩
      apply (hm _ (off_lt _ _)).mpr
      simpa [add_off] using hj
theorem gliders_partition {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ((gliders x).flatMap fun g => g.A ++ g.B).Nodup ∧
      ∀ j, j ∈ (gliders x).flatMap (fun g => g.A ++ g.B) ↔ (j ∈ x ∨ j ∈ fac x) :=
  gliders_partition_of_blocks x hx (block_positions x hx)
end MMN.Glider
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem xU_append (P S : List (List Bool)) : xU (P++S) = xU P ++ xU S := by
  simp [xU]
theorem nonblock_split (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D)
    (t : ℕ) (ht : t < (xU Ds).length) (hn : t ∉ blockIndices (xU Ds)) :
    ∃ P S, Ds = P++S ∧ S ≠ [] ∧ t = (xU P).length := by
  induction Ds generalizing t with
  | nil => simp [xU] at ht
  | cons D Ds ih =>
    cases t with
    | zero => exact ⟨[],D::Ds,by simp,by simp,by simp [xU]⟩
    | succ t =>
      have hlt : D.length ≤ t := by
        by_contra h
        apply hn
        rw [blockIndices_cons D Ds (hD D (by simp))]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨t,List.mem_range.mpr (by omega),by omega⟩)
      have htail : t-D.length < (xU Ds).length := by
        rw [xU_cons] at ht
        simp only [List.length_cons, List.length_append] at ht
        omega
      have hnt : t-D.length ∉ blockIndices (xU Ds) := by
        intro hm
        apply hn
        rw [blockIndices_cons D Ds (hD D (by simp))]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨t-D.length,hm,by omega⟩)
      obtain ⟨P,S,hps,hs,he⟩ := ih (fun E hE => hD E (by simp [hE])) _ htail hnt
      refine ⟨D::P,S,by simp [hps],hs,?_⟩
      simp only [xU_cons, List.length_cons, List.length_append]
      omega
variable {n : ℕ} [NeZero n]
def atCut (L : List Bool) (c : Fin n) : List (List (Fin n) × List (Fin n)) :=
  (blocks L).flatMap fun oD => (gamma oD.2).map fun g =>
    (g.A.map (fun a => c + ((oD.1+a : ℕ) : Fin n)),
     g.B.map (fun b => c + ((oD.1+b : ℕ) : Fin n)))
def scanGliders : List (List Bool) → Fin n → List (List (Fin n) × List (Fin n))
  | [], _ => []
  | D::Ds, c =>
    (gamma D).map (fun g =>
      (g.A.map (fun a => c + ((1+a : ℕ) : Fin n)),
       g.B.map (fun b => c + ((1+b : ℕ) : Fin n)))) ++
      scanGliders Ds (c + ((D.length+1 : ℕ) : Fin n))
theorem atCut_xU (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (c : Fin n) :
    atCut (xU Ds) c = scanGliders Ds c := by
  induction Ds generalizing c with
  | nil => simp [atCut, blocks, xU, scanGliders]
  | cons D Ds ih =>
    unfold atCut
    rw [blocks_xU_cons D Ds (hD D (by simp))]
    simp only [List.flatMap_cons, List.flatMap_map, Function.comp_def, scanGliders]
    congr 1
    rw [← ih (fun E hE => hD E (by simp [hE]))]
    unfold atCut
    apply List.flatMap_congr
    intro oE hoE
    apply List.map_congr_left
    intro g hg
    congr 1 <;> apply List.map_congr_left <;> intro a ha <;> push_cast <;> ring
theorem scanGliders_append (P S : List (List Bool)) (c : Fin n) :
    scanGliders (P++S) c = scanGliders P c ++
      scanGliders S (c + (((xU P).length : ℕ) : Fin n)) := by
  induction P generalizing c with
  | nil => simp [scanGliders, xU]
  | cons D P ih =>
    simp only [List.cons_append, scanGliders, ih, List.append_assoc]
    congr 2
    simp only [xU_cons, List.length_cons, List.length_append]
    push_cast
    ring
theorem word_rotate_offset (x : Finset (Fin n)) (c : Fin n) (t : ℕ) :
    ((word x).rotate c.val).rotate t = (word x).rotate (c+(t : Fin n)).val := by
  rw [List.rotate_rotate]
  have hl : (word x).length = n := by simp [word]
  rw [← List.rotate_mod _ (c.val+t), hl]
  congr 1
  simp [Fin.val_add, Fin.val_natCast, Nat.add_mod]
theorem gliders_cut_indep (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n) (hc : c ∉ x)
    (hcf : c ∉ fac x) :
    ((blocks ((word x).rotate c.val)).flatMap fun oD =>
      (gamma oD.2).map fun g =>
        ((g.A.map fun a => c + ((oD.1 + a : ℕ) : Fin n)), g.B.map fun b => c + ((oD.1 + b : ℕ) : Fin n))).Perm
      ((gliders x).map fun g => (g.A, g.B)) := by
  obtain ⟨Ds,hne,hD,hword,hfac⟩ := cut_exists x hx (cut0 x) (cut0_spec x hx).1 (cut0_spec x hx).2
  let t := off (cut0 x) c
  have ht : t < n := off_lt _ _
  have hec : cut0 x + (t : Fin n) = c := add_off _ _
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hn : t ∉ blockIndices (xU Ds) := by
    intro hm
    have hh := (blockIndices_mem Ds hD t).mp hm
    rw [← hword, ← hfac, word_rotate_getD x _ t ht,
      word_rotate_getD (fac x) _ t ht, hec] at hh
    simpa [hc,hcf] using hh.2
  obtain ⟨P,S,hps,hs,he⟩ := nonblock_split Ds hD t (by omega) hn
  have hP : ∀ D ∈ P, IsDyck D := fun D h => hD D (by rw [hps]; simp [h])
  have hS : ∀ D ∈ S, IsDyck D := fun D h => hD D (by rw [hps]; simp [h])
  have hcword : (word x).rotate c.val = xU (S++P) := by
    rw [← hec, ← word_rotate_offset, hword, hps, he, xU_append,
      List.rotate_append_length_eq, xU_append]
  have hclose : c + (((xU S).length : ℕ) : Fin n) = cut0 x := by
    rw [← hec, he, add_assoc, ← Nat.cast_add]
    have htotal : (xU P).length + (xU S).length = n := by
      rw [hps, xU_append, List.length_append] at hlen
      exact hlen
    rw [htotal, Fin.natCast_self, add_zero]
  change (atCut ((word x).rotate c.val) c).Perm _
  have hgl : (gliders x).map (fun g => (g.A,g.B)) =
      atCut ((word x).rotate (cut0 x).val) (cut0 x) := by
    simp [gliders, atCut, List.map_flatMap, List.map_map, Function.comp_def]
  rw [hgl, hcword, hword, hps,
    atCut_xU (S++P) (fun D hd => (List.mem_append.mp hd).elim (hS D) (hP D)),
    atCut_xU (P++S) (fun D hd => (List.mem_append.mp hd).elim (hP D) (hS D)),
    scanGliders_append, scanGliders_append, hclose, ← he, hec]
  exact List.perm_append_comm
end MMN.Glider
namespace MMN.Glider
open KneserW
theorem r10_upper : ∀ (D : List Bool) (H : ℤ), 0 ≤ H → ht D < H →
    (∀ t, ht (D.take t) ≤ H) → ∀ t, ht ((r10 D).take t) ≤ max 0 (H-1)
  | [], H, hH, he, hb, t => by simp <;> omega
  | [true], H, hH, he, hb, t => by
    simp only [ht_cons, ht_nil, Bool.true_eq, if_true, add_zero] at he
    cases t <;> simp <;> omega
  | [false], H, hH, he, hb, t => by cases t <;> simp <;> omega
  | true::false::D, H, hH, he, hb, t => by
    have he' : ht D < H := by simpa using he
    have hb' : ∀ u, ht (D.take u) ≤ H := by
      intro u
      simpa using hb (u+2)
    simpa using r10_upper D H hH he' hb' t
  | true::true::D, H, hH, he, hb, t => by
    have hh := hb 2
    simp at hh
    have he' : ht (true::D) < H-1 := by simp only [ht_cons] at he ⊢; simp at he ⊢; omega
    have hb' : ∀ u, ht ((true::D).take u) ≤ H-1 := by
      intro u
      have hu := hb (u+1)
      simp only [List.take_succ_cons, ht_cons, Bool.true_eq, if_true] at hu
      omega
    cases t with
    | zero => simp <;> omega
    | succ t =>
      have ih := r10_upper (true::D) (H-1) (by omega) he' hb' t
      simp only [r10_tt, List.take_succ_cons, ht_cons, Bool.true_eq, if_true]
      omega
  | false::b::D, H, hH, he, hb, t => by
    have he' : ht (b::D) < H+1 := by
      change -1 + ht (b::D) < H at he
      omega
    have hb' : ∀ u, ht ((b::D).take u) ≤ H+1 := by
      intro u
      have hu := hb (u+1)
      simp only [List.take_succ_cons, ht_cons, Bool.false_eq_true, if_false] at hu
      omega
    cases t with
    | zero => simp <;> omega
    | succ t =>
      have ih := r10_upper (b::D) (H+1) (by omega) he' hb' t
      simp only [r10_f, List.take_succ_cons, ht_cons, Bool.false_eq_true, if_false]
      omega
termination_by D => D.length
theorem r10_maxH_le (D : List Bool) (hD : IsDyck D) (N : ℕ) (hN : maxH D ≤ N+1) :
    maxH (r10 D) ≤ N := by
  obtain ⟨t,htlen,he⟩ := maxH_attained (r10 D)
  have hu := r10_upper D (N+1) (by omega) (by rw [hD.1]; omega) (fun u => by
    by_cases hb : u ≤ D.length
    · have hh := hAt_le_maxH D hb
      change ht (D.take u) ≤ _ at hh
      omega
    · rw [List.take_of_length_le (by omega), hD.1]
      omega) t
  change ht ((r10 D).take t) = _ at he
  omega
theorem iterate_r10_empty (D : List Bool) (hD : IsDyck D) (N : ℕ) (hN : maxH D ≤ N) :
    r10^[N] D = [] := by
  induction N generalizing D with
  | zero =>
    by_cases hd : D=[]
    · simpa using hd
    · have := maxH_pos hD hd; omega
  | succ N ih =>
    rw [Function.iterate_succ_apply]
    exact ih (r10 D) hD.del (r10_maxH_le D hD N hN)
end MMN.Glider
namespace MMN.Glider
open KneserW
theorem seg_append (D : List Bool) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    seg D a b ++ seg D b c = seg D a c := by
  unfold seg
  have he : D.drop b = (D.drop a).drop (b-a) := by
    rw [List.drop_drop, Nat.add_sub_of_le hab]
  rw [he, ← List.take_add]
  congr 1
  omega
theorem adjacent_segs (D : List Bool) (xs : List ℕ) (a b : ℕ)
    (hs : (a::xs).Pairwise (· ≤ ·)) (he : (a::xs).getLast? = some b) :
    (((a::xs).zip xs).map fun ab => seg D ab.1 ab.2).flatten = seg D a b := by
  induction xs generalizing a with
  | nil =>
    have hab : a=b := by simpa using he
    simp [seg,hab]
  | cons c xs ih =>
    have hsc := List.pairwise_cons.mp hs
    have hac : a ≤ c := hsc.1 c (by simp)
    have he' : (c::xs).getLast? = some b := by simpa using he
    have hcb : c ≤ b := by
      have hm := List.mem_of_getLast? he'
      rcases List.mem_cons.mp hm with rfl | hm
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsc.2).1 b hm
    simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons]
    rw [ih c hsc.2 he', seg_append D hac hcb]
theorem hills_flatten (D : List Bool) (hD : IsDyck D) :
    ((hills D).map Prod.snd).flatten = D := by
  let zs := (List.range (D.length+1)).filter fun t => decide (hAt D t = 0)
  have hh : zs.head? = some 0 := by
    dsimp [zs]
    rw [List.range_eq_range', List.range'_succ]
    simp
  have hl : zs.getLast? = some D.length := by
    dsimp [zs]
    rw [List.range_succ, List.filter_append]
    simp [hAt_length,hD.1]
  obtain ⟨xs,hxs⟩ := List.head?_eq_some_iff.mp hh
  have he := adjacent_segs D xs 0 D.length
    (by rw [← hxs]; exact List.pairwise_le_range.filter _) (by rw [← hxs]; exact hl)
  change (((zs.zip zs.tail).map (fun ab => (ab.1,seg D ab.1 ab.2))).map Prod.snd).flatten = D
  rw [List.map_map, hxs]
  simpa only [List.tail_cons, Function.comp_def, seg, Nat.sub_zero, List.drop_zero,
    List.take_length] using he
theorem dyck_flatten (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) :
    IsDyck Ds.flatten := by
  induction Ds with
  | nil => simp [IsDyck]
  | cons D Ds ih =>
    exact dyck_append (hD D (by simp)) (ih (fun E hE => hD E (by simp [hE])))
theorem bq_flatten (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) (s : ℕ) :
    bq s Ds.flatten = (Ds.map (bq s)).sum := by
  induction Ds with
  | nil => simp [bq, iterate_r10_nil]
  | cons D Ds ih =>
    have ht : ∀ E ∈ Ds, IsDyck E := fun E hE => hD E (by simp [hE])
    simp only [List.flatten_cons, List.map_cons, List.sum_cons]
    rw [bq_append (hD D (by simp)) (dyck_flatten Ds ht), ih ht]
theorem bq_hills (D : List Bool) (hD : IsDyck D) (s : ℕ) :
    bq s D = ((hills D).map fun oh => bq s oh.2).sum := by
  have hd : ∀ E ∈ (hills D).map Prod.snd, IsDyck E := by
    intro E hE
    obtain ⟨oh,ho,rfl⟩ := List.mem_map.mp hE
    exact (hills_spec hD ho).1
  have hh := bq_flatten ((hills D).map Prod.snd) hd s
  rw [hills_flatten D hD, List.map_map] at hh
  exact hh
def speedMass (s : ℕ) (gs : List Gl) : ℕ := (gs.map fun g => g.speed-s).sum
theorem speedMass_shift (s o : ℕ) (gs : List Gl) :
    speedMass s (gs.map (Gl.shift o)) = speedMass s gs := by
  simp [speedMass, List.map_map, Function.comp_def]
theorem speedMass_flatMap {α : Type*} (s : ℕ) (xs : List α) (f : α → List Gl) :
    speedMass s (xs.flatMap f) = (xs.map fun x => speedMass s (f x)).sum := by
  induction xs with
  | nil => simp [speedMass]
  | cons a xs ih => simpa [speedMass, List.map_append, List.sum_append] using congrArg ((speedMass s (f a)) + ·) ih
theorem gammaF_mass_of_hill_identity
    (hframe : ∀ (D : List Bool), IsDyck D → D ≠ [] →
      (∀ t, 0 < t → t < D.length → 0 < hAt D t) → ∀ s,
      bq s D = maxH D-s + ((children D).map fun oE => bq s oE.2).sum)
    (fuel : ℕ) (D : List Bool) (hD : IsDyck D) (hf : D.length < fuel) (s : ℕ) :
    speedMass s (gammaF fuel D) = bq s D := by
  induction fuel generalizing D with
  | zero => omega
  | succ fuel ih =>
    rw [gammaF_succ, speedMass_flatMap, bq_hills D hD s]
    congr 1
    apply List.map_congr_left
    intro oh ho
    have hh := hills_spec hD ho
    have hlen := hills_length_le ho
    rw [speedMass_shift, hframe oh.2 hh.1 hh.2 (hills_primitive hD ho)]
    have hroot : (⟨ups oh.2, dns oh.2⟩ : Gl).speed = maxH oh.2 := by simp [Gl.speed, ups]
    change (⟨ups oh.2, dns oh.2⟩ : Gl).speed-s + speedMass s _ = _
    rw [hroot]
    rw [speedMass_flatMap]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro oE hE
    rw [speedMass_shift]
    exact ih oE.2 (children_dyck oh.2 hh.1 hh.2 oE hE)
      (by have := children_short oh.2 hh.1 hh.2 oE hE; omega)
theorem speedMass_diff (s : ℕ) (gs : List Gl) :
    ((gs.filter fun g => decide (s < g.speed)).length) = speedMass s gs - speedMass (s+1) gs := by
  rw [speedMass, speedMass, ← sum_sub_eq gs (fun g => g.speed-s) (fun g => g.speed-(s+1))
    (by intro g hg; omega)]
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : s < g.speed
    · simp only [h, decide_true, ↓reduceIte, List.length_cons]
      rw [ih]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      omega
theorem gamma_VW_of_hill_identity
    (hframe : ∀ (D : List Bool), IsDyck D → D ≠ [] →
      (∀ t, 0 < t → t < D.length → 0 < hAt D t) → ∀ s,
      bq s D = maxH D-s + ((children D).map fun oE => bq s oE.2).sum)
    (D : List Bool) (hD : IsDyck D) (s : ℕ) :
    ((gamma D).filter fun g => decide (s < g.speed)).length = bq s D - bq (s+1) D := by
  rw [speedMass_diff]
  exact congrArg₂ (·-·)
    (gammaF_mass_of_hill_identity hframe _ D hD (by simp) s)
    (gammaF_mass_of_hill_identity hframe _ D hD (by simp) (s+1))
end MMN.Glider
namespace MMN.Glider
open KneserW
def rise (Us : List (List Bool)) : List Bool := (Us.map (true :: ·)).flatten
def fall (Vs : List (List Bool)) : List Bool :=
  (Vs.map fun V => V.map not ++ [false]).flatten
theorem rise_append (Us Us' : List (List Bool)) : rise (Us++Us') = rise Us ++ rise Us' := by
  simp [rise]
theorem rise_head (Us : List (List Bool)) (L : List Bool) :
    (rise Us ++ true::L).head? = some true := by
  cases Us <;> simp [rise]
theorem dyck_prefix_head (D L : List Bool) (hD : IsDyck D) (hL : L.head? = some true) :
    (D++L).head? = some true := by
  by_cases hd : D=[]
  · simp [hd,hL]
  · obtain ⟨m,rfl⟩ := hD.shape hd
    simp
theorem r10_true_of_head (L : List Bool) (hL : L.head? = some true) :
    r10 (true::L) = true::r10 L := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hL
  exact r10_tt t
theorem r10_rise_prefix (Us : List (List Bool)) (hU : ∀ U ∈ Us, IsDyck U) (L : List Bool) :
    r10 (rise Us ++ true::L) = rise (Us.map r10) ++ r10 (true::L) := by
  induction Us with
  | nil => simp [rise]
  | cons U Us ih =>
    have hu := hU U (by simp)
    have ht : ∀ V ∈ Us, IsDyck V := fun V hV => hU V (by simp [hV])
    change r10 (true :: (U ++ rise Us ++ true::L)) =
      true :: (r10 U ++ rise (Us.map r10) ++ r10 (true::L))
    rw [List.append_assoc, r10_true_of_head _ (dyck_prefix_head U _ hu (rise_head Us L)),
      r10_append U _ (dyck_sep hu _), ih ht, List.append_assoc]
theorem r10_fall (Vs : List (List Bool)) (hV : ∀ V ∈ Vs, IsDyck V) :
    r10 (fall Vs) = fU (Vs.map r10) := by
  unfold fall
  rw [r10_flatten _ (by
    intro U hU
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hU
    simp)]
  simp only [List.map_map, fU]
  congr 1
  apply List.map_congr_left
  intro V hv
  exact unit_r10 (hV V hv)
theorem fall_head (Vs : List (List Bool)) (hV : ∀ V ∈ Vs, IsDyck V) (hne : Vs ≠ []) :
    (fall Vs).head? = some false := by
  obtain ⟨V,Vs,rfl⟩ := List.exists_cons_of_ne_nil hne
  have hv := hV V (by simp)
  by_cases he : V=[]
  · simp [fall,he]
  · obtain ⟨m,rfl⟩ := hv.shape he
    simp [fall]
theorem r10_true_false_head (L : List Bool) (hL : L.head? = some false) :
    r10 (true::L) = (r10 L).tail := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hL
  simp
theorem fU_tail_end_empty (Vs : List (List Bool)) :
    (fU (Vs++[[]])).tail = fall Vs := by
  induction Vs with
  | nil => simp [fU,fall]
  | cons V Vs ih =>
    have he : fU (Vs++[[]]) = false :: fall Vs := by
      have hh : (fU (Vs++[[]])).head? = some false := by cases Vs <;> simp [fU]
      obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp hh
      rw [ht] at ih
      simpa using ht.trans (congrArg (false :: ·) ih)
    change (V.map not ++ fU (Vs++[[]])) = (V.map not ++ [false]) ++ fall Vs
    rw [he]
    simp
theorem r10_frame (Us Vs : List (List Bool))
    (hU : ∀ U ∈ Us, IsDyck U) (hV : ∀ V ∈ Vs, IsDyck V) :
    r10 (rise (Us++[[]]) ++ fall (Vs++[[]])) =
      rise (Us.map r10) ++ fall (Vs.map r10) := by
  rw [rise_append]
  change r10 (rise Us ++ (true :: []) ++ fall (Vs++[[]])) = _
  rw [List.append_assoc]
  change r10 (rise Us ++ true :: fall (Vs++[[]])) = _
  rw [r10_rise_prefix Us hU, r10_true_false_head _ (fall_head _ (by
    intro V hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hV V hv
    · have he : V=[] := by simpa using hv
      simp [he,IsDyck]) (by simp)), r10_fall _ (by
    intro V hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hV V hv
    · have he : V=[] := by simpa using hv
      simp [he,IsDyck])]
  simp only [List.map_append, List.map_cons, List.map_nil, KneserW.r10_nil]
  rw [fU_tail_end_empty]
end MMN.Glider
namespace MMN.Glider
open KneserW
def Slope (Us : List (List Bool)) : Prop :=
  ∀ (i : ℕ) (hi : i < Us.length), maxH Us[i] + i < Us.length
theorem slope_last_empty (Us : List (List Bool)) (U : List Bool)
    (hU : IsDyck U) (hs : Slope (Us++[U])) : U=[] := by
  have hh := hs Us.length (by simp)
  simp only [List.length_append, List.length_singleton, List.getElem_append_right (Nat.le_refl Us.length),
    Nat.sub_self, List.getElem_cons_zero] at hh
  by_contra hn
  have := maxH_pos hU hn
  omega
theorem slope_del_init (Us : List (List Bool))
    (hU : ∀ U ∈ Us, IsDyck U) (hs : Slope (Us++[[]])) : Slope (Us.map r10) := by
  intro i hi
  have hi' : i < Us.length := by simpa using hi
  have hb := hs i (by simp; omega)
  simp only [List.length_append, List.length_singleton, List.getElem_append_left hi'] at hb
  have hd := r10_maxH_le Us[i] (hU Us[i] (List.getElem_mem hi')) (Us.length-1-i) (by omega)
  simp only [List.getElem_map, List.length_map]
  omega
theorem count_rise (Us : List (List Bool)) :
    (rise Us).count true = Us.length + (Us.map fun U => U.count true).sum := by
  induction Us with
  | nil => simp [rise]
  | cons U Us ih =>
    simp [rise] at ih ⊢
    omega
theorem count_fall (Vs : List (List Bool)) (hV : ∀ V ∈ Vs, IsDyck V) :
    (fall Vs).count true = (Vs.map fun V => V.count true).sum := by
  induction Vs with
  | nil => simp [fall]
  | cons V Vs ih =>
    have hc := count_fU [V] (by simpa using hV V (by simp))
    have hc' : (V.map not).count true = V.count true := by simpa [fU,xU] using hc
    simp only [fall, List.map_cons, List.flatten_cons, List.count_append, List.sum_cons] at ih ⊢
    rw [hc', ih (fun U hU => hV U (by simp [hU]))]
    simp
@[simp] theorem bq_nil (s : ℕ) : bq s [] = 0 := by simp [bq,iterate_r10_nil]
theorem bq_succ (s : ℕ) (D : List Bool) : bq (s+1) D = bq s (r10 D) := by
  simp only [bq,Function.iterate_succ_apply]
theorem split_last {α : Type*} (xs : List α) (hne : xs ≠ []) :
    ∃ ys a, xs = ys++[a] := by
  induction xs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ys a => exact ⟨ys,a,rfl⟩
theorem bq_frame (s : ℕ) (Us Vs : List (List Bool))
    (hlen : Us.length = Vs.length)
    (hU : ∀ U ∈ Us, IsDyck U) (hV : ∀ V ∈ Vs, IsDyck V)
    (hsU : Slope Us) (hsV : Slope Vs) :
    bq s (rise Us ++ fall Vs) = Us.length-s +
      (Us.map (bq s)).sum + (Vs.map (bq s)).sum := by
  induction s generalizing Us Vs with
  | zero =>
    simp only [bq,Function.iterate_zero, id_eq, Nat.sub_zero, List.count_append]
    rw [count_rise, count_fall Vs hV]
    rfl
  | succ s ih =>
    by_cases hu : Us=[]
    · have hv : Vs=[] := by simpa [hu] using hlen.symm
      simp [hu,hv,rise,fall]
    · obtain ⟨Us',U,rfl⟩ := split_last Us hu
      have hv : Vs ≠ [] := by intro hv; simp [hv] at hlen
      obtain ⟨Vs',V,rfl⟩ := split_last Vs hv
      have hu := slope_last_empty Us' U (hU U (by simp)) hsU
      have hv := slope_last_empty Vs' V (hV V (by simp)) hsV
      subst U; subst V
      have hU' : ∀ U ∈ Us', IsDyck U := fun U h => hU U (by simp [h])
      have hV' : ∀ V ∈ Vs', IsDyck V := fun V h => hV V (by simp [h])
      rw [bq_succ, r10_frame Us' Vs' hU' hV']
      rw [ih (Us'.map r10) (Vs'.map r10) (by simpa using hlen)
        (by intro D h; obtain ⟨E,hE,rfl⟩ := List.mem_map.mp h; exact (hU' E hE).del)
        (by intro D h; obtain ⟨E,hE,rfl⟩ := List.mem_map.mp h; exact (hV' E hE).del)
        (slope_del_init Us' hU' hsU) (slope_del_init Vs' hV' hsV)]
      have he : bq (s+1) = fun D => bq s (r10 D) := funext (bq_succ s)
      simp only [he, List.length_map, List.length_append, List.length_singleton,
        List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, KneserW.r10_nil, bq_nil, add_zero, List.map_map, Function.comp_def]
      congr 2
      omega
end MMN.Glider
namespace MMN.Glider
open KneserW
def upWords (D : List Bool) : List (List Bool) :=
  ((ups D).zip ((ups D).tail ++ [peak D])).map fun ab => seg D (ab.1+1) ab.2
def downWords (D : List Bool) : List (List Bool) :=
  ((peak D :: (dns D).map (·+1)).zip (dns D)).map fun ab => (seg D ab.1 ab.2).map not
theorem zip_with_last (xs : List ℕ) (b a : ℕ) (ha : xs.getLast? = some a) :
    xs.zip (xs.tail++[b]) = xs.zip xs.tail ++ [(a,b)] := by
  induction xs with
  | nil => simp at ha
  | cons c xs ih =>
    cases xs with
    | nil =>
      have he : c=a := by simpa using ha
      simp [he]
    | cons d xs =>
      have hh : (d::xs).getLast? = some a := by simpa using ha
      simpa using congrArg ((c,d) :: ·) (ih hh)
theorem upWords_eq (D : List Bool) (hH : 0 < maxH D) :
    upWords D = (((ups D).zip (ups D).tail).map fun ab => seg D (ab.1+1) ab.2) ++ [[]] := by
  unfold upWords
  rw [zip_with_last _ _ _ (ups_last D hH), List.map_append, List.map_singleton,
    lastUp_top D hH]
  simp [seg]
theorem downWords_eq (D : List Bool) (hH : 0 < maxH D) :
    downWords D = ((seg D (peak D) ((dns D).headD 0)).map not) ::
      (((dns D).zip (dns D).tail).map fun ab => (seg D (ab.1+1) ab.2).map not) := by
  have hh : (dns D).head? = some ((dns D).headD 0) := by
    have hn : dns D ≠ [] := by simp [dns]; omega
    cases he : dns D with
    | nil => contradiction
    | cons b bs => simp
  obtain ⟨bs,he⟩ := List.head?_eq_some_iff.mp hh
  unfold downWords
  rw [he]
  simp only [List.zip_cons_cons, List.map_cons, List.tail_cons]
  congr 1
  change (((((dns D).headD 0)::bs).map (fun x : ℕ => x+1)).zip bs).map _ = _
  rw [List.zip_map_left, List.map_map]
  rfl
theorem upWords_length (D : List Bool) : (upWords D).length = maxH D := by
  simp only [upWords, List.length_map, List.length_zip, List.length_append, List.length_tail,
    List.length_singleton, ups, List.length_map, List.length_range]
  omega
theorem downWords_length (D : List Bool) : (downWords D).length = maxH D := by
  simp [downWords,dns]
theorem gapWords_dyck (D : List Bool) (hD : IsDyck D) (hne : D≠[]) :
    (∀ U ∈ upWords D, IsDyck U) ∧ (∀ V ∈ downWords D, IsDyck V) := by
  have hH := maxH_pos hD hne
  have hc := children_dyck D hD hne
  constructor
  · intro U hU
    rw [upWords_eq D hH] at hU
    rcases List.mem_append.mp hU with hU | hU
    · obtain ⟨ab,hab,rfl⟩ := List.mem_map.mp hU
      apply hc (ab.1+1,seg D (ab.1+1) ab.2)
      simp only [children, List.mem_append]
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨ab,hab,rfl⟩))
    · have he : U=[] := by simpa using hU
      simp [he,IsDyck]
  · intro V hV
    rw [downWords_eq D hH] at hV
    rcases List.mem_cons.mp hV with rfl | hV
    · apply hc (peak D,(seg D (peak D) ((dns D).headD 0)).map not)
      simp [children]
    · obtain ⟨ab,hab,rfl⟩ := List.mem_map.mp hV
      apply hc (ab.1+1,(seg D (ab.1+1) ab.2).map not)
      simp only [children, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨ab,hab,rfl⟩))
theorem gapWords_sum (D : List Bool) (hH : 0 < maxH D) (s : ℕ) :
    ((upWords D).map (bq s)).sum + ((downWords D).map (bq s)).sum =
      ((children D).map fun oE => bq s oE.2).sum := by
  rw [upWords_eq D hH, downWords_eq D hH]
  simp only [children, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, List.map_map, Function.comp_def, bq_nil, add_zero]
  omega
end MMN.Glider
namespace MMN.Glider
open KneserW
theorem dns_get (D : List Bool) (i : ℕ) (hi : i < (dns D).length) :
    (dns D)[i] = lastDown D (maxH D-i) := by
  have hi' : i < maxH D := by simpa [dns] using hi
  simp only [dns,List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range]
  congr 1
  omega
theorem upWords_slope (D : List Bool) : Slope (upWords D) := by
  intro i hi
  have hiH : i < maxH D := by simpa only [upWords_length] using hi
  have hiA : i < (ups D).length := by simpa [ups] using hiH
  let bs := (ups D).tail ++ [peak D]
  have hiB : i < bs.length := by simp [bs,ups]; omega
  have he : (upWords D)[i] = seg D (lastUp D (i+1)+1) bs[i] := by
    simp [upWords,bs,ups]
  rw [upWords_length, he]
  have hu := lastUp_spec D (k := i+1) (by omega) (by omega)
  have hp := (peak_spec D).1
  have hb : bs[i] ≤ D.length := by
    have hm := List.getElem_mem hiB
    rcases List.mem_append.mp hm with hm | hm
    · have hm' := List.mem_of_mem_tail hm
      obtain ⟨j,hj,heq⟩ := List.mem_map.mp hm'
      have hjH := List.mem_range.mp hj
      rw [← heq]
      exact ((lastUp_spec D (by omega : 1 ≤ j+1) (by omega)).1.le.trans hp)
    · have hb : bs[i] = peak D := by simpa using hm
      rw [hb]; exact hp
  have hh : maxH (seg D (lastUp D (i+1)+1) bs[i]) ≤ maxH D-1-i := by
    apply maxH_le_of_bound
    intro t ht
    rw [hAt_seg,hu.2.2.1]
    have hz := hAt_le_maxH D (t := lastUp D (i+1)+1 + min t (bs[i]-(lastUp D (i+1)+1)))
      (by omega)
    omega
  omega
theorem peak_pos (D : List Bool) (hH : 0 < maxH D) : 0 < peak D := by
  have hh := (peak_spec D).2
  by_contra hn
  have hz : peak D=0 := by omega
  rw [hz,hAt_zero] at hh
  omega
theorem downWords_slope (D : List Bool) (hD : IsDyck D) (hne : D≠[])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) : Slope (downWords D) := by
  intro i hi
  have hiH : i < maxH D := by simpa only [downWords_length] using hi
  have hiB : i < (dns D).length := by simpa [dns] using hiH
  have hH := maxH_pos hD hne
  let a := (peak D :: (dns D).map (·+1))[i]'(by simp [dns]; omega)
  have he : (downWords D)[i] = (seg D a (lastDown D (maxH D-i))).map not := by
    simp only [downWords,List.getElem_map,List.getElem_zip]
    rw [dns_get]
  have hs := lastDown_spec D hD.1 (k := maxH D-i) (by omega) (by omega)
  have ha : 0 < a ∧ a ≤ lastDown D (maxH D-i) ∧ hAt D a = ((maxH D-i : ℕ) : ℤ) := by
    cases i with
    | zero =>
      simp only [a,List.getElem_cons_zero,Nat.sub_zero]
      exact ⟨peak_pos D hH,hs.1,(peak_spec D).2⟩
    | succ i =>
      have hi' : i < (dns D).length := by simp [dns]; omega
      have hae : a = lastDown D (maxH D-i)+1 := by
        simp only [a,List.getElem_cons_succ,List.getElem_map,dns_get]
      rw [hae]
      have hl : maxH D-i = (maxH D-(i+1))+1 := by omega
      have hp := lastDown_spec D hD.1 (k := maxH D-i) (by omega) (by omega)
      have ho := lastDown_order D hD.1 (k := maxH D-(i+1)) (by omega) (by omega)
      rw [← hl] at ho
      have hh := hAt_step D (lastDown D (maxH D-i)) hp.2.1 true
      rw [hp.2.2.1,hp.2.2.2.1] at hh
      simp only [Bool.false_eq_true,if_false] at hh
      exact ⟨by omega,by omega,by push_cast at hh ⊢; omega⟩
  rw [downWords_length, he]
  have hh : maxH ((seg D a (lastDown D (maxH D-i))).map not) ≤ maxH D-1-i := by
    apply maxH_le_of_bound
    intro t ht
    rw [hAt_not,hAt_seg,ha.2.2]
    have hp := hpr (a+min t (lastDown D (maxH D-i)-a)) (by omega) (by omega)
    omega
  omega
end MMN.Glider
namespace MMN.Glider
open KneserW
theorem zip_endpoints (xs : List ℕ) (b : ℕ) :
    (xs++[b]).zip (xs++[b]).tail = xs.zip (xs.tail++[b]) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons c xs => simpa using congrArg ((a,c) :: ·) ih
theorem seg_front (D : List Bool) {a b : ℕ} (hab : a < b) (ha : a < D.length)
    (v : Bool) (hv : D.getD a false = v) :
    seg D a b = v :: seg D (a+1) b := by
  have he : D[a] = v := by simpa [List.getD_eq_getElem?_getD,ha] using hv
  unfold seg
  rw [List.drop_eq_getElem_cons ha, show b-a = (b-(a+1))+1 by omega,
    List.take_succ_cons, he]
theorem seg_back (D : List Bool) {a b : ℕ} (hab : a ≤ b) (hb : b < D.length)
    (hv : D.getD b true = false) :
    seg D a (b+1) = seg D a b ++ [false] := by
  rw [← seg_append D hab (by omega)]
  have he : D[b] = false := by simpa [List.getD_eq_getElem?_getD,hb] using hv
  congr 1
  simp [seg,List.drop_eq_getElem_cons hb,he]
theorem rise_upWords (D : List Bool) (hD : IsDyck D) (hne : D≠[])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) :
    rise (upWords D) = seg D 0 (peak D) := by
  have hH := maxH_pos hD hne
  let zs := ups D ++ [peak D]
  have hs : zs.Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨ups_pairwise D,by simp,?_⟩
    intro a ha b hb
    have hb' : b=peak D := by simpa using hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have hi' := List.mem_range.mp hi
    rw [hb']
    exact (lastUp_spec D (by omega : 1 ≤ i+1) (by omega)).1
  have hh : zs.head? = some 0 := by
    have hu := ups_head D hH
    rw [lastUp_one D hD hne hpr] at hu
    simp [zs,List.head?_append,hu]
  have hl : zs.getLast? = some (peak D) := by simp [zs]
  obtain ⟨ts,hts⟩ := List.head?_eq_some_iff.mp hh
  have hi := adjacent_segs D ts 0 (peak D) (by rw [← hts]; exact hs.imp Nat.le_of_lt)
    (by rw [← hts]; exact hl)
  have hz : zs.zip zs.tail = (ups D).zip ((ups D).tail++[peak D]) := zip_endpoints _ _
  have he : rise (upWords D) = ((zs.zip zs.tail).map fun ab => seg D ab.1 ab.2).flatten := by
    unfold rise upWords
    rw [List.map_map,hz]
    congr 1
    apply List.map_congr_left
    intro ab hab
    have hab' : ab.1 < ab.2 := zip_tail_lt hs (by rw [hz]; exact hab)
    have hm := (List.of_mem_zip hab).1
    obtain ⟨i,hi,ha⟩ := List.mem_map.mp hm
    have hi' := List.mem_range.mp hi
    have hu := lastUp_spec D (k := i+1) (by omega) (by omega)
    have hp := (peak_spec D).1
    simp only [Function.comp_apply]
    apply Eq.symm (seg_front D hab' (by rw [← ha]; omega) true _)
    rw [← ha]
    exact hu.2.1
  rw [he,hts]
  exact hi
theorem fall_downWords (D : List Bool) (hD : IsDyck D) (hne : D≠[]) :
    fall (downWords D) = seg D (peak D) D.length := by
  have hH := maxH_pos hD hne
  let zs := peak D :: (dns D).map (·+1)
  have hs : zs.Pairwise (· < ·) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
      have hh := lastDown_spec D hD.1 (k := i+1) (by omega) (by omega)
      omega
    · apply List.pairwise_map.mpr
      exact (dns_pairwise D hD.1).imp (fun hab => by omega)
  have hl : zs.getLast? = some D.length := by
    have hb := dns_last D hH
    have he := lastDown_one D hD hne
    have hn : dns D ≠ [] := by simp [dns]; omega
    simp only [zs,List.getLast?_cons,List.getLast?_map]
    rw [hb]
    simp only [Option.map_some]
    simpa only [Option.getD_some] using congrArg some he
  have hz : zs.zip zs.tail = ((zs.zip (dns D)).map fun ab => (ab.1,ab.2+1)) := by
    change zs.zip ((dns D).map (·+1)) = _
    rw [List.zip_map_right]
    rfl
  have hi := adjacent_segs D ((dns D).map (·+1)) (peak D) D.length
    (hs.imp Nat.le_of_lt) hl
  have he : fall (downWords D) = ((zs.zip zs.tail).map fun ab => seg D ab.1 ab.2).flatten := by
    unfold fall downWords
    rw [List.map_map,hz,List.map_map]
    congr 1
    apply List.map_congr_left
    intro ab hab
    have hm := (List.of_mem_zip hab).2
    obtain ⟨i,hi,hb⟩ := List.mem_map.mp hm
    have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
    have hb' := lastDown_spec D hD.1 (k := i+1) (by omega) (by omega)
    have hab' : ab.1 < ab.2+1 := zip_tail_lt hs (by rw [hz]; exact List.mem_map.mpr ⟨ab,hab,rfl⟩)
    simp only [Function.comp_apply]
    have hn : ∀ L : List Bool, (L.map not).map not = L := by
      intro L
      induction L with
      | nil => rfl
      | cons b L ih => cases b <;> simp [ih]
    rw [hn]
    exact (seg_back D (a := ab.1) (b := ab.2) (by omega) (by rw [← hb]; exact hb'.2.1)
      (by rw [← hb]; exact hb'.2.2.1)).symm
  rw [he]
  exact hi
theorem gapWords_reassemble (D : List Bool) (hD : IsDyck D) (hne : D≠[])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) :
    rise (upWords D) ++ fall (downWords D) = D := by
  rw [rise_upWords D hD hne hpr,fall_downWords D hD hne,
    seg_append D (Nat.zero_le _) (peak_spec D).1]
  simp [seg]
end MMN.Glider
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem hill_mass (D : List Bool) (hD : IsDyck D) (hne : D≠[])
    (hpr : ∀ t, 0 < t → t < D.length → 0 < hAt D t) (s : ℕ) :
    bq s D = maxH D-s + ((children D).map fun oE => bq s oE.2).sum := by
  have hd := gapWords_dyck D hD hne
  have hh := bq_frame s (upWords D) (downWords D)
    (by rw [upWords_length,downWords_length]) hd.1 hd.2
    (upWords_slope D) (downWords_slope D hD hne hpr)
  rw [gapWords_reassemble D hD hne hpr,upWords_length,add_assoc,
    gapWords_sum D (maxH_pos hD hne) s] at hh
  exact hh
theorem gamma_VW (D : List Bool) (hD : IsDyck D) (s : ℕ) :
    ((gamma D).filter fun g => decide (s < g.speed)).length = bq s D - bq (s + 1) D :=
  gamma_VW_of_hill_identity hill_mass D hD s
theorem gliders_VW {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2 * x.card < n) (s : ℕ) :
    ((gliders x).filter fun g => decide (s < g.speed)).length = Q s (word x) - Q (s + 1) (word x) := by
  apply gliders_VW_of_block_identities x ?_ (block_Q x hx) s
  intro D hD t
  obtain ⟨oD,hoD,rfl⟩ := List.mem_map.mp hD
  exact gamma_VW oD.2 (cut_blocks_dyck x hx oD hoD) t
end MMN.Glider
namespace MMN.Part
open KneserW KneserFactor Fin.CommRing
def gap (y : List Bool) (s : ℕ) : ℕ := Q s y - Q (s + 1) y
def Vl (y : List Bool) : List ℕ :=
  (List.range (gap y 0)).map fun i => ((List.range y.length).filter fun s => decide (i < gap y s)).length
def psi (V : List ℕ) : List ℕ := V.mergeSort fun a b => decide (b ≤ a)
def asc (V : List ℕ) : List ℕ := V.mergeSort fun a b => decide (a ≤ b)
def mv (V : List ℕ) (a b : ℕ) : List ℕ :=
  (((V.erase (a + 1)).erase b) ++ [a, b + 1]).filter fun v => decide (0 < v)
def IsPart (k : ℕ) (q : List ℕ) : Prop := q.Pairwise (· ≥ ·) ∧ (∀ v ∈ q, 0 < v) ∧ q.sum = k
def PLT (p q : List ℕ) : Prop := List.Lex (· < ·) p q
def Gap2 (k : ℕ) (p q : List ℕ) : Prop := ∃ r, IsPart k r ∧ PLT p r ∧ PLT r q
def Succ (k : ℕ) (p q : List ℕ) : Prop := PLT p q ∧ ∀ r, IsPart k r → ¬ (PLT p r ∧ PLT r q)
def hgt (u : List Bool) : ℕ :=
  ((List.range (u.length + 1)).filter fun s => decide (r10^[s] u ≠ [])).length
end MMN.Part
namespace MMN.Part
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
end MMN.Part
namespace MMN.Part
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
end MMN.Part
namespace MMN.Part
open KneserW KneserFactor Fin.CommRing
theorem dyck_hill {u : List Bool} (hu : IsDyck u) : IsDyck (true :: (u ++ [false])) := by
  constructor
  · simp [ht_append, hu.1]
  · intro i
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, ht_cons, Bool.true_eq, if_true, List.take_append, ht_append]
      have h := hu.2 i
      cases he : i - u.length with
      | zero => simp [he]; omega
      | succ j => simp [he]; omega
theorem ht_le_length (D : List Bool) : ht D ≤ (D.length : ℤ) := by
  induction D with
  | nil => simp
  | cons b D ih => cases b <;> simp at * <;> omega
theorem maxH_le_length (D : List Bool) : MMN.Glider.maxH D ≤ D.length := by
  apply MMN.Glider.maxH_le_of_bound
  intro t ht
  have h := ht_le_length (D.take t)
  have hl : (D.take t).length ≤ D.length := by simp
  unfold MMN.Glider.hAt
  omega
theorem iterate_empty_mono (u : List Bool) {i j : ℕ} (hij : i ≤ j)
    (hi : r10^[i] u = []) : r10^[j] u = [] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm i d, Function.iterate_add_apply, hi, MMN.iterate_r10_nil]
theorem filter_range_lt (N h : ℕ) :
    ((List.range N).filter fun s => decide (s < h)) = List.range (min N h) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hN : N < h
    · simp [hN, Nat.min_eq_left (by omega : N ≤ h), Nat.min_eq_left (by omega : N+1 ≤ h), List.range_succ]
    · simp [hN, Nat.min_eq_right (by omega : h ≤ N), Nat.min_eq_right (by omega : h ≤ N+1)]
theorem hillOn_iff (u : List Bool) (hu : IsDyck u) (s : ℕ) : MMN.hillOn u s ↔ s ≤ hgt u := by
  have hex : ∃ t, r10^[t] u = [] :=
    ⟨u.length, MMN.Glider.iterate_r10_empty u hu _ (maxH_le_length u)⟩
  let h := Nat.find hex
  have hh : r10^[h] u = [] := Nat.find_spec hex
  have hb : h ≤ u.length := Nat.find_min' hex (MMN.Glider.iterate_r10_empty u hu _ (maxH_le_length u))
  have he : ∀ t, r10^[t] u ≠ [] ↔ t < h := by
    intro t
    constructor
    · intro hn
      by_contra hlt
      exact hn (iterate_empty_mono u (by omega) hh)
    · intro hlt
      exact Nat.find_min hex hlt
  have hheight : hgt u = h := by
    unfold hgt
    simp_rw [he]
    rw [filter_range_lt, List.length_range, Nat.min_eq_right (by omega)]
  rw [hheight, MMN.hillOn, he]
  omega
end MMN.Part
namespace MMN.Part
open KneserW
private theorem r10_sublist : ∀ w : List Bool, (r10 w).Sublist w
  | [] => by simp
  | [a] => by simp
  | true :: false :: t => by
      rw [r10_tf]
      exact ((r10_sublist t).cons false).cons true
  | true :: true :: t => by
      rw [r10_tt]
      exact (r10_sublist (true :: t)).cons_cons true
  | false :: b :: t => by
      rw [r10_f]
      exact (r10_sublist (b :: t)).cons_cons false
termination_by w => w.length
private theorem rc_sublist (w : List Bool) : (rc w).Sublist w := by
  unfold rc
  split
  · exact (r10_sublist w.tail.dropLast).trans
      ((List.dropLast_sublist w.tail).trans (List.tail_sublist w))
  · exact r10_sublist w
theorem Q_step_le (w : List Bool) (s : ℕ) : Q (s + 1) w ≤ Q s w := by
  simpa only [Q, Function.iterate_succ_apply'] using (rc_sublist (rc^[s] w)).count_le true
private theorem rc_fixed_of_length_le (s : ℕ) (w : List Bool) (h : w.length ≤ s) :
    rc (rc^[s] w) = rc^[s] w := by
  induction s generalizing w with
  | zero =>
      have hw : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      subst w
      simp [rc]
  | succ s ih =>
      by_cases hw : rc w = w
      · rw [Function.iterate_fixed hw, hw]
      · rw [Function.iterate_succ_apply]
        have hs := rc_sublist w
        have hlt : (rc w).length < w.length := by
          by_contra! hge
          exact hw (hs.eq_of_length_le hge)
        exact ih (rc w) (by omega)
theorem gap_eq_zero_of_length_le (w : List Bool) (s : ℕ) (h : w.length ≤ s) :
    gap w s = 0 := by
  rw [gap, Q, Q, Function.iterate_succ_apply', rc_fixed_of_length_le s w h, Nat.sub_self]
theorem Vl_pairwise (w : List Bool) : (Vl w).Pairwise (· ≥ ·) := by
  rw [Vl, List.pairwise_map]
  refine List.pairwise_lt_range.imp ?_
  intro i j hij
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  intro s _ h
  exact hij.trans h
theorem Vl_pos (w : List Bool) (hw : 0 < w.length) (v : ℕ) (hv : v ∈ Vl w) :
    0 < v := by
  rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
  rw [← List.countP_eq_length_filter, List.countP_pos_iff]
  exact ⟨0, List.mem_range.mpr hw, decide_eq_true_eq.mpr (List.mem_range.mp hi)⟩
private theorem filter_range_lt_conj (n k : ℕ) :
    ((List.range n).filter fun j => decide (j < k)) = List.range (min n k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases h : n < k
      · have hn : n ≤ k := by omega
        have hs : n + 1 ≤ k := by omega
        simp [h, Nat.min_eq_left hn, Nat.min_eq_left hs, ← List.range_succ]
      · have hn : k ≤ n := by omega
        have hs : k ≤ n + 1 := by omega
        simp [h, Nat.min_eq_right hn, Nat.min_eq_right hs]
private theorem lt_column_length_iff (w : List Bool) (hg : Antitone (gap w)) (i s : ℕ) :
    s < ((List.range w.length).filter fun t => decide (i < gap w t)).length ↔
      i < gap w s := by
  constructor
  · intro h
    by_contra! hge
    have hle :
        (List.range w.length).countP (fun t => decide (i < gap w t)) ≤
          (List.range w.length).countP (fun t => decide (t < s)) := by
      apply List.countP_mono_left
      simp only [decide_eq_true_eq]
      intro t _ ht
      by_contra! hs
      have hts := hg hs
      omega
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, filter_range_lt_conj,
      List.length_range] at hle
    exact (not_lt_of_ge (hle.trans (min_le_right _ _))) h
  · intro h
    have hs : s + 1 ≤ w.length := by
      by_contra! hs
      have hz := gap_eq_zero_of_length_le w s (by omega)
      omega
    have hsub := (List.range_sublist.mpr hs).filter (fun t => decide (i < gap w t))
    have hall :
        ((List.range (s + 1)).filter fun t => decide (i < gap w t)) = List.range (s + 1) := by
      apply List.filter_eq_self.mpr
      intro t ht
      exact decide_eq_true_eq.mpr (h.trans_le (hg (by have := List.mem_range.mp ht; omega)))
    rw [hall] at hsub
    simpa only [List.length_range, Nat.succ_le_iff] using hsub.length_le
theorem Vl_count_gt (w : List Bool) (hw : ∀ s, gap w (s + 1) ≤ gap w s) (s : ℕ) :
    (Vl w).countP (fun v => decide (s < v)) = gap w s := by
  have hg := antitone_nat_of_succ_le hw
  rw [Vl, List.countP_map]
  trans (List.range (gap w 0)).countP (fun i => decide (i < gap w s))
  · apply List.countP_congr
    intro i _
    simpa only [Function.comp_apply, decide_eq_true_eq] using lt_column_length_iff w hg i s
  · rw [List.countP_eq_length_filter, filter_range_lt_conj, List.length_range,
      Nat.min_eq_right (hg (Nat.zero_le s))]
theorem count_succ_add_count_gt (V : List ℕ) (s : ℕ) :
    V.count (s + 1) + V.countP (fun v => decide (s + 1 < v)) =
      V.countP (fun v => decide (s < v)) := by
  induction V with
  | nil => simp
  | cons v V ih =>
      simp only [List.count_cons, List.countP_cons, beq_iff_eq, decide_eq_true_eq]
      split_ifs <;> omega
theorem perm_of_count_gt {V W : List ℕ} (hV : ∀ v ∈ V, 0 < v) (hW : ∀ w ∈ W, 0 < w)
    (h : ∀ s, V.countP (fun v => decide (s < v)) = W.countP (fun w => decide (s < w))) :
    V.Perm W := by
  apply List.perm_iff_count.mpr
  intro t
  cases t with
  | zero =>
      rw [List.count_eq_zero_of_not_mem (by intro ht; exact (Nat.lt_irrefl 0) (hV 0 ht)),
        List.count_eq_zero_of_not_mem (by intro ht; exact (Nat.lt_irrefl 0) (hW 0 ht))]
  | succ s =>
      have h₁ := count_succ_add_count_gt V s
      have h₂ := count_succ_add_count_gt W s
      have h₃ := h s
      have h₄ := h (s + 1)
      omega
end MMN.Part
namespace MMN.Part
open KneserW
private theorem gap_move (x y : List Bool) (a b : ℕ)
    (hQ : ∀ s, Q s y + (if s ≤ a then 1 else 0) = Q s x + (if s ≤ b then 1 else 0))
    (s : ℕ) :
    gap y s + (if s = a then 1 else 0) = gap x s + (if s = b then 1 else 0) := by
  have cutoff (t : ℕ) :
      (if s ≤ t then 1 else 0) =
        (if s + 1 ≤ t then 1 else 0) + (if s = t then 1 else 0) := by
    split_ifs <;> omega
  have h := hQ s
  rw [cutoff a, cutoff b] at h
  have hs := hQ (s + 1)
  have hx := Q_step_le x s
  have hy := Q_step_le y s
  unfold gap
  omega
private theorem Vl_count_succ_add_gap (w : List Bool)
    (hw : ∀ s, gap w (s + 1) ≤ gap w s) (s : ℕ) :
    (Vl w).count (s + 1) + gap w (s + 1) = gap w s := by
  simpa only [Vl_count_gt w hw] using count_succ_add_count_gt (Vl w) s
private theorem mv_count_gt (V : List ℕ) (hV : ∀ v ∈ V, 0 < v)
    (a b s : ℕ) (ha : a + 1 ∈ V) (hb : b = 0 ∨ b ∈ V.erase (a + 1)) :
    (mv V a b).countP (fun v => decide (s < v)) + (if s = a then 1 else 0) =
      V.countP (fun v => decide (s < v)) + (if s = b then 1 else 0) := by
  let p : ℕ → Bool := fun v => decide (s < v)
  change (mv V a b).countP p + (if s = a then 1 else 0) =
    V.countP p + (if s = b then 1 else 0)
  have h₁ : V.countP p = (V.erase (a + 1)).countP p + (if s < a + 1 then 1 else 0) := by
    simpa only [List.countP_cons, p, decide_eq_true_eq] using (List.perm_cons_erase ha).countP_eq p
  have h₂ :
      (V.erase (a + 1)).countP p =
        ((V.erase (a + 1)).erase b).countP p + (if s < b then 1 else 0) := by
    rcases hb with rfl | hb
    · have hz : 0 ∉ V.erase (a + 1) := by
        intro hm
        exact (Nat.lt_irrefl 0) (hV 0 (List.mem_of_mem_erase hm))
      rw [List.erase_of_not_mem hz]
      simp
    · simpa only [List.countP_cons, p, decide_eq_true_eq] using (List.perm_cons_erase hb).countP_eq p
  have hmv :
      (mv V a b).countP p = ((V.erase (a + 1)).erase b).countP p +
        ((if s < b + 1 then 1 else 0) + (if s < a then 1 else 0)) := by
    rw [mv, List.countP_filter]
    have hp : (fun v => p v && decide (0 < v)) = p := by
      funext v
      apply Bool.eq_iff_iff.mpr
      simp only [p, Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [hp, List.countP_append]
    simp [List.countP_cons, p]
  have step (t : ℕ) :
      (if s < t + 1 then 1 else 0) = (if s < t then 1 else 0) + (if s = t then 1 else 0) := by
    split_ifs <;> omega
  rw [step a] at h₁
  rw [hmv, step b]
  omega
theorem Vl_move (x y : List Bool) (a b : ℕ) (hab : a ≠ b) (hlen : x.length = y.length)
    (hx : ∀ s, gap x (s + 1) ≤ gap x s) (hy : ∀ s, gap y (s + 1) ≤ gap y s)
    (hQ : ∀ s, Q s y + (if s ≤ a then 1 else 0) = Q s x + (if s ≤ b then 1 else 0)) :
    a + 1 ∈ Vl x ∧ (b = 0 ∨ b ∈ (Vl x).erase (a + 1)) ∧ (Vl y).Perm (mv (Vl x) a b) := by
  have hgap := gap_move x y a b hQ
  have ha : a + 1 ∈ Vl x := by
    have h₁ := hgap a
    have h₂ := hgap (a + 1)
    have h₃ := hy a
    have h₄ := Vl_count_succ_add_gap x hx a
    simp [hab] at h₁
    rw [if_neg (by omega : a + 1 ≠ a), Nat.add_zero] at h₂
    apply List.count_pos_iff.mp
    split at h₂ <;> omega
  have hb : b = 0 ∨ b ∈ (Vl x).erase (a + 1) := by
    cases b with
    | zero => exact Or.inl rfl
    | succ c =>
        right
        have h₁ := hgap c
        have h₂ := hgap (c + 1)
        have h₃ := hy c
        have h₄ := Vl_count_succ_add_gap x hx c
        rw [if_neg (by omega : c ≠ c + 1), Nat.add_zero] at h₁
        simp [hab.symm] at h₂
        apply List.count_pos_iff.mp
        simp only [List.count_erase, beq_iff_eq]
        split_ifs at h₁ ⊢ <;> omega
  have hposx : 0 < x.length := by
    by_contra! h
    have hzero := gap_eq_zero_of_length_le x 0 h
    simp [Vl, hzero] at ha
  have hposy : 0 < y.length := hlen ▸ hposx
  refine ⟨ha, hb, perm_of_count_gt (Vl_pos y hposy) ?_ ?_⟩
  · intro v hv
    exact decide_eq_true_eq.mp (List.mem_filter.mp hv).2
  · intro s
    rw [Vl_count_gt y hy s]
    have hm := mv_count_gt (Vl x) (Vl_pos x hposx) a b s ha hb
    rw [Vl_count_gt x hx s] at hm
    have h := hgap s
    omega
end MMN.Part
namespace MMN.Part
open KneserW KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
def psiX (x : Finset (Fin n)) : List ℕ := psi (Vl (MMN.word x))
def nuV (x : Finset (Fin n)) : ℕ := gap (MMN.word x) 0
def vv (x : Finset (Fin n)) (j : ℕ) : ℕ := (Vl (MMN.word x)).getD (nuV x - j) 0
end MMN.Part
namespace MMN.Part
open KneserW KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem gap_antitone (x : Finset (Fin n)) (hx : 2 * x.card < n) (s : ℕ) :
    gap (MMN.word x) (s + 1) ≤ gap (MMN.word x) s := by
  unfold gap
  rw [← MMN.Glider.gliders_VW x hx (s+1), ← MMN.Glider.gliders_VW x hx s]
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  intro g _ hg
  omega
theorem count_word (x : Finset (Fin n)) : (MMN.word x).count true = x.card := by
  rw [MMN.word, List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  have he : ((List.finRange n).toFinset.filter (fun j => j ∈ x)).card =
      (List.finRange n).countP (fun j => decide (j ∈ x)) :=
    (List.nodup_finRange n).card_eq_countP
  simpa [Function.comp_def] using he.symm
theorem block_length_le (Ds : List (List Bool)) (D : List Bool) (hD : D ∈ Ds) :
    D.length ≤ (xU Ds).length := by
  induction Ds with
  | nil => simp at hD
  | cons E Ds ih =>
    rw [MMN.xU_cons]
    simp only [List.length_cons, List.length_append]
    rcases List.mem_cons.mp hD with rfl | hD
    · omega
    · have := ih hD; omega
theorem Q_word_length (x : Finset (Fin n)) (hx : 2*x.card < n) : Q n (MMN.word x) = 0 := by
  obtain ⟨c, hcx, hcf⟩ := MMN.exists_unmatched x hx
  obtain ⟨Ds, hne, hD, hcut, _⟩ := MMN.cut_exists x hx c hcx hcf
  have hl : (xU Ds).length = n := by rw [← hcut]; simp [MMN.word]
  have hrot : Q n (MMN.word x) = Q n (xU Ds) := by
    rw [← hcut]
    exact Q_isRotated n ⟨c.val, rfl⟩
  rw [hrot, Q_xU n Ds hne hD]
  apply List.sum_eq_zero_iff.mpr
  intro a ha
  obtain ⟨D, hmem, rfl⟩ := List.mem_map.mp ha
  have hb := block_length_le Ds D hmem
  have hz := MMN.Glider.iterate_r10_empty D (hD D hmem) n
    (le_trans (maxH_le_length D) (by omega))
  rw [hz]
  rfl
theorem sum_gap_add (w : List Bool) (N : ℕ) :
    ((List.range N).map (gap w)).sum + Q N w = Q 0 w := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hm := Q_step_le w N
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil]
    unfold gap
    unfold gap at ih
    omega
theorem sum_filter_swap {α β : Type*} (A : List α) (B : List β) (p : α → β → Bool) :
    (A.map fun a => (B.filter (p a)).length).sum =
      (B.map fun b => (A.filter fun a => p a b).length).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    clear ih
    induction B with
    | nil => simp
    | cons b B ihB =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons] at *
      cases hp : p a b <;> simp [hp] at * <;> omega
theorem sum_Vl_eq_sum_gap (w : List Bool) (hw : ∀ s, gap w (s+1) ≤ gap w s) :
    (Vl w).sum = ((List.range w.length).map (gap w)).sum := by
  rw [Vl, sum_filter_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [filter_range_lt, List.length_range,
    Nat.min_eq_right ((antitone_nat_of_succ_le hw) (Nat.zero_le s))]
theorem isPart_psiX (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    psiX x = Vl (MMN.word x) ∧ IsPart x.card (psiX x) := by
  have hs := Vl_pairwise (MMN.word x)
  have he : psiX x = Vl (MMN.word x) := List.mergeSort_eq_self (r := (· ≥ ·)) hs
  refine ⟨he, ?_⟩
  rw [he]
  refine ⟨hs, Vl_pos (MMN.word x) (by simpa [MMN.word] using Nat.pos_of_ne_zero (NeZero.ne n)), ?_⟩
  rw [sum_Vl_eq_sum_gap _ (gap_antitone x hx)]
  have hh := sum_gap_add (MMN.word x) n
  rw [Q_word_length x hx, Nat.add_zero] at hh
  simpa [MMN.word, Q] using hh.trans (count_word x)
end MMN.Part
namespace MMN.Part
variable {n : ℕ} [NeZero n]
theorem vv_one_of_pos (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < nuV x) :
    vv x 1 = ((List.range n).filter fun s => decide (gap (MMN.word x) s = nuV x)).length := by
  change 0 < gap (MMN.word x) 0 at hpos
  have hidx : gap (MMN.word x) 0 - 1 < gap (MMN.word x) 0 := by omega
  have hlen : (MMN.word x).length = n := by simp [MMN.word]
  simp only [vv, Vl, nuV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
    Option.map_some, Option.getD_some, hlen]
  apply congrArg List.length
  apply List.filter_congr
  intro s _
  have hle := (antitone_nat_of_succ_le (gap_antitone x hx)) (Nat.zero_le s)
  have heq : (gap (MMN.word x) 0 - 1 < gap (MMN.word x) s) ↔
      gap (MMN.word x) s = gap (MMN.word x) 0 := by omega
  exact decide_eq_decide.mpr heq
theorem vv_one_of_nonempty (x : Finset (Fin n)) (hx : 2 * x.card < n) (hne : x.Nonempty) :
    vv x 1 = ((List.range n).filter fun s => decide (gap (MMN.word x) s = nuV x)).length := by
  apply vv_one_of_pos x hx
  apply Nat.pos_of_ne_zero
  intro hzero
  change gap (MMN.word x) 0 = 0 at hzero
  obtain ⟨he, hp⟩ := isPart_psiX x hx
  have hsum : (psiX x).sum = x.card := hp.2.2
  rw [he] at hsum
  have hc : x.card = 0 := by simpa [Vl, hzero] using hsum.symm
  exact (Finset.card_pos.mpr hne).ne' hc
end MMN.Part
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
inductive Sym
  | one
  | zero
  | free
  deriving DecidableEq, Repr
variable {n : ℕ} [NeZero n]
noncomputable def symAt (x : Finset (Fin n)) (j : Fin n) : Sym := by
  classical
  exact if j ∈ x then .one else if j ∈ fac x then .zero else .free
noncomputable def sym (x : Finset (Fin n)) : List Sym := List.ofFn (symAt x)
def dk (u : List Bool) : List Sym := u.map fun b => if b then Sym.one else Sym.zero
def O (m : ℕ) : List Sym := List.replicate m Sym.one
def Z (m : ℕ) : List Sym := List.replicate m Sym.zero
def F (m : ℕ) : List Sym := List.replicate m Sym.free
def bb (b : ℕ) : List Bool := List.replicate b true ++ List.replicate b false
def ell (x : Finset (Fin n)) : ℕ := n - 2 * x.card
def hits (p : Fin n) (r lo hi : ℕ) : Prop := ∃ j, lo ≤ j ∧ j < hi ∧ ((r + j : ℕ) : Fin n) = p
def Dp (u : List Bool) : Prop := IsDyck u ∧ u ≠ []
def EndsF (t : List Sym) : Prop := t = [] ∨ t.getLast? = some Sym.free
def V23 (x : Finset (Fin n)) : Prop := 3 ≤ nuV x ∧ vv x 2 < vv x 3
def var3 (v : Bool) : List Sym := if v then [.free, .one, .zero] else [.one, .zero, .free]
def pat1 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) : Prop :=
  r < n ∧ Dp u ∧ (sym x).rotate r = dk u ++ [.free, .one, .zero] ++ F (ell x - 1) ∧
    hits p r u.length (u.length + 1)
def img1 (x : Finset (Fin n)) (u : List Bool) : List Sym :=
  dk u ++ [.zero, .free, .free] ++ F (ell x - 2) ++ [.one]
def pat2 (p : Fin n) (x : Finset (Fin n)) (r a : ℕ) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ a ∧ (sym x).rotate r = [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 3 ++ t ∧
    hits p r a (2 * a) ∧ 2 ≤ nuV x ∧ a = vv x 1 ∧ a % 2 = 0
def img2 (v : Bool) (a : ℕ) (t : List Sym) : List Sym :=
  [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ var3 v ++ t
def pat3 (p : Fin n) (x : Finset (Fin n)) (r a c : ℕ) (w : List Bool) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ a ∧
    (sym x).rotate r = [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F c ++ [.free] ++ dk w ++
      [.free] ++ t ∧
    hits p r a (2 * a) ∧ a = vv x 1 ∧ a % 2 = 0 ∧ c ≤ 1 ∧ Dp w
def img3 (a c : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ F c ++ [.one] ++ dk w ++ [.zero] ++ t
def pat4 (p : Fin n) (x : Finset (Fin n)) (r a c : ℕ) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ a ∧
    (sym x).rotate r = [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 3 ++ F c ++ t ∧
    hits p r 0 a ∧ 2 ≤ nuV x ∧ a = vv x 1 ∧ a % 2 = 1 ∧ (3 ≤ a ∨ c = ell x - 3)
def img4 (v : Bool) (a c : ℕ) (t : List Sym) : List Sym :=
  [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ var3 v ++ F c ++ t
def pat5 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool)
    (t : List Sym) : Prop :=
  r < n ∧ IsDyck u ∧ 1 ≤ a ∧
    (sym x).rotate r = dk u ++ [.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F c ++ [.free] ++
      dk w ++ [.free] ++ t ∧
    hits p r u.length (u.length + a) ∧ Dp w ∧ EndsF t ∧ a = vv x 1 ∧ a % 2 = 1 ∧ (a = 1 ∨ c ≤ 1) ∧
    ¬ (a = 1 ∧ c = 0 ∧ V23 x ∧ u = bb (vv x 2)) ∧
    (¬ (a = 1 ∧ V23 x ∧ w = bb (vv x 2)) ∨ (c = 0 ∧ w = [true, false]))
def img5 (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  dk u ++ [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ F c ++ [.one] ++ dk w ++ [.zero] ++ t
def pat6 (p : Fin n) (x : Finset (Fin n)) (r b : ℕ) (w : List Bool) (t : List Sym) : Prop :=
  r < n ∧ 1 ≤ b ∧
    (sym x).rotate r = [.one] ++ O (b - 1) ++ Z (b - 1) ++ [.zero] ++ [.one, .zero, .free] ++
      dk w ++ [.free] ++ t ∧
    hits p r (2 * b) (2 * b + 1) ∧ Dp w ∧ EndsF t ∧ V23 x ∧ b = vv x 2
def img6 (b : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  [.free] ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ [.one, .zero, .one] ++ dk w ++ [.zero] ++ t
def pat7 (p : Fin n) (x : Finset (Fin n)) (r c b e : ℕ) (w : List Bool) (t : List Sym) : Prop :=
  r < n ∧
    (sym x).rotate r = [.one, .zero] ++ F c ++ [.free] ++ O b ++ Z b ++ F e ++ [.free] ++ dk w ++
      [.free] ++ t ∧
    hits p r 0 1 ∧ Dp w ∧ V23 x ∧ b = vv x 2 ∧ (2 ≤ b ∨ 1 ≤ c)
def img7 (c b e : ℕ) (w : List Bool) (t : List Sym) : List Sym :=
  [.free, .free] ++ F c ++ [.free] ++ O b ++ Z b ++ F e ++ [.one] ++ dk w ++ [.zero] ++ t
def pat8 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) (c b e : ℕ) : Prop :=
  r < n ∧ Dp u ∧ 1 ≤ b ∧
    (sym x).rotate r = dk u ++ [.one, .zero, .free] ++ F c ++ [.one] ++ O (b - 1) ++ Z (b - 1) ++
      [.zero] ++ F e ++ [.free] ∧
    hits p r u.length (u.length + 1) ∧ V23 x ∧ b = vv x 2 ∧ (2 ≤ b ∨ c = 1)
def img8 (u : List Bool) (c b e : ℕ) : List Sym :=
  dk u ++ [.one, .zero, .zero] ++ F c ++ [.free] ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ F e ++
    [.one]
def pat9 (p : Fin n) (x : Finset (Fin n)) (r : ℕ) (u : List Bool) (c e : ℕ) : Prop :=
  r < n ∧ Dp u ∧
    (sym x).rotate r = dk u ++ [.one, .zero] ++ F c ++ F 3 ++ [.one, .zero] ++ F e ++ [.free] ∧
    hits p r u.length (u.length + 1) ∧ 3 ≤ nuV x ∧ 1 < vv x 3
def img9 (u : List Bool) (c e : ℕ) : List Sym :=
  dk u ++ [.free, .free] ++ F c ++ [.one, .zero, .free] ++ [.one, .zero] ++ F e ++ [.free]
def Pat (i : ℕ) (p : Fin n) (x : Finset (Fin n)) : Prop :=
  match i with
  | 1 => ∃ r u, pat1 p x r u
  | 2 => ∃ r a t, pat2 p x r a t
  | 3 => ∃ r a c w t, pat3 p x r a c w t
  | 4 => ∃ r a c t, pat4 p x r a c t
  | 5 => ∃ r u a c w t, pat5 p x r u a c w t
  | 6 => ∃ r b w t, pat6 p x r b w t
  | 7 => ∃ r c b e w t, pat7 p x r c b e w t
  | 8 => ∃ r u c b e, pat8 p x r u c b e
  | 9 => ∃ r u c e, pat9 p x r u c e
  | _ => False
def Rel (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) : Prop :=
  match i with
  | 1 => ∃ r u, pat1 p x r u ∧ (sym y).rotate r = img1 x u
  | 2 => ∃ r a t, pat2 p x r a t ∧ (sym y).rotate r = img2 v a t
  | 3 => ∃ r a c w t, pat3 p x r a c w t ∧ (sym y).rotate r = img3 a c w t
  | 4 => ∃ r a c t, pat4 p x r a c t ∧ (sym y).rotate r = img4 v a c t
  | 5 => ∃ r u a c w t, pat5 p x r u a c w t ∧ (sym y).rotate r = img5 u a c w t
  | 6 => ∃ r b w t, pat6 p x r b w t ∧ (sym y).rotate r = img6 b w t
  | 7 => ∃ r c b e w t, pat7 p x r c b e w t ∧ (sym y).rotate r = img7 c b e w t
  | 8 => ∃ r u c b e, pat8 p x r u c b e ∧ (sym y).rotate r = img8 u c b e
  | 9 => ∃ r u c e, pat9 p x r u c e ∧ (sym y).rotate r = img9 u c e
  | _ => False
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
@[simp] theorem sym_length (x : Finset (Fin n)) : (sym x).length = n := by
  simp [sym]
@[simp] theorem symAt_one (x : Finset (Fin n)) (j : Fin n) :
    symAt x j = .one ↔ j ∈ x := by
  classical
  simp only [symAt]
  split_ifs <;> simp_all
@[simp] theorem symAt_zero (x : Finset (Fin n)) (j : Fin n) :
    symAt x j = .zero ↔ j ∉ x ∧ j ∈ fac x := by
  classical
  simp only [symAt]
  split_ifs <;> simp_all
@[simp] theorem symAt_free (x : Finset (Fin n)) (j : Fin n) :
    symAt x j = .free ↔ j ∉ x ∧ j ∉ fac x := by
  classical
  simp only [symAt]
  split_ifs <;> simp_all
theorem sym_word (x : Finset (Fin n)) :
    (sym x).map (fun s => decide (s = .one)) = MMN.word x := by
  classical
  simp [sym, MMN.word, List.map_ofFn, Function.comp_def]
theorem sym_word_rotate (x : Finset (Fin n)) (r : ℕ) :
    ((sym x).rotate r).map (fun s => decide (s = .one)) = (MMN.word x).rotate r := by
  rw [List.map_rotate, sym_word]
theorem sym_injective : Function.Injective (sym : Finset (Fin n) → List Sym) := by
  intro x y h
  have hh := List.ofFn_injective h
  ext j
  have := congrFun hh j
  simpa only [symAt_one] using (congrArg (fun s => s = Sym.one) this).to_iff
def ones (s : List Sym) : ℕ := (s.map fun a => if a = .one then 1 else 0).sum
@[simp] theorem ones_nil : ones [] = 0 := rfl
@[simp] theorem ones_cons (a : Sym) (s : List Sym) :
    ones (a :: s) = (if a = .one then 1 else 0) + ones s := by simp [ones]
@[simp] theorem ones_append (s t : List Sym) : ones (s ++ t) = ones s + ones t := by
  simp [ones]
@[simp] theorem ones_replicate (a : Sym) (m : ℕ) :
    ones (List.replicate m a) = m * (if a = .one then 1 else 0) := by simp [ones]
@[simp] theorem ones_O (m : ℕ) : ones (O m) = m := by simp [O]
@[simp] theorem ones_Z (m : ℕ) : ones (Z m) = 0 := by simp [Z]
@[simp] theorem ones_F (m : ℕ) : ones (F m) = 0 := by simp [F]
@[simp] theorem ones_var3 (v : Bool) : ones (var3 v) = 1 := by cases v <;> simp [var3]
@[simp] theorem ones_rotate (s : List Sym) (r : ℕ) : ones (s.rotate r) = ones s := by
  exact ((List.rotate_perm s r).map _).sum_eq
@[simp] theorem ones_sym (x : Finset (Fin n)) : ones (sym x) = x.card := by
  classical
  simp [ones, sym, List.map_ofFn, Function.comp_def, List.sum_ofFn]
def Compatible (a b : Sym) : Prop :=
  ¬ (a = .one ∧ b = .zero) ∧ ¬ (a = .zero ∧ b = .one)
@[simp] theorem compatible_self (a : Sym) : Compatible a a := by cases a <;> simp [Compatible]
@[simp] theorem compatible_same (s : List Sym) : List.Forall₂ Compatible s s :=
  List.forall₂_same.mpr (fun _ _ => compatible_self _)
theorem forall₂_rotate {α β : Type*} {R : α → β → Prop} {s : List α} {t : List β}
    (h : List.Forall₂ R s t) (r : ℕ) : List.Forall₂ R (s.rotate r) (t.rotate r) := by
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod, ← h.length_eq]
  exact List.rel_append (List.forall₂_drop _ h) (List.forall₂_take _ h)
theorem forall₂_unrotate {α β : Type*} {R : α → β → Prop} {s : List α} {t : List β}
    (r : ℕ) (h : List.Forall₂ R (s.rotate r) (t.rotate r)) : List.Forall₂ R s t := by
  have hl : s.length = t.length := by simpa using h.length_eq
  by_cases hz : s.length = 0
  · have hs : s = [] := List.length_eq_zero_iff.mp hz
    have ht : t = [] := List.length_eq_zero_iff.mp (hl.symm.trans hz)
    simp [hs, ht]
  · have hm : r % s.length < s.length := Nat.mod_lt _ (Nat.pos_of_ne_zero hz)
    rw [← List.rotate_mod s r, ← List.rotate_mod t r, ← hl] at h
    have hh := forall₂_rotate h (s.length - r % s.length)
    rw [List.rotate_rotate, List.rotate_rotate,
      Nat.add_sub_of_le (Nat.le_of_lt hm), List.rotate_length, hl, List.rotate_length] at hh
    exact hh
theorem disjoint_of_compatible (x y : Finset (Fin n))
    (hx : 2 * x.card < n) (hy : 2 * y.card < n)
    (h : List.Forall₂ Compatible (sym x) (sym y)) :
    Disjoint x (fac y) ∧ Disjoint y (fac x) := by
  have hj (j : Fin n) : Compatible (symAt x j) (symAt y j) := by
    have := h.get (i := j.val) (by simpa using j.isLt) (by simpa using j.isLt)
    simpa [sym, List.get_eq_getElem] using this
  constructor
  · rw [Finset.disjoint_left]
    intro j h1 h2
    have hn : j ∉ y := fun h => Finset.disjoint_left.mp (disjoint_fac y hy) h h2
    exact (hj j).1 ⟨(symAt_one x j).mpr h1, (symAt_zero y j).mpr ⟨hn, h2⟩⟩
  · rw [Finset.disjoint_left]
    intro j h1 h2
    have hn : j ∉ x := fun h => Finset.disjoint_left.mp (disjoint_fac x hx) h h2
    exact (hj j).2 ⟨(symAt_zero x j).mpr ⟨hn, h2⟩, (symAt_one y j).mpr h1⟩
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rule_card (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : Rel i v p x y) : y.card = x.card := by
  unfold Rel at h
  split at h
  · obtain ⟨r, u, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img1] at hc hd
    omega
  · obtain ⟨r, a, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img2] at hc hd
    omega
  · obtain ⟨r, a, c, w, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img3] at hc hd
    omega
  · obtain ⟨r, a, c, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img4] at hc hd
    omega
  · obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.2.1
    have hd := congrArg ones hy
    simp [img5] at hc hd
    omega
  · obtain ⟨r, b, w, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img6] at hc hd
    omega
  · obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
    have hc := congrArg ones hx.2.1
    have hd := congrArg ones hy
    simp [img7] at hc hd
    omega
  · obtain ⟨r, u, c, b, e, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.2.1
    have hd := congrArg ones hy
    simp [img8] at hc hd
    omega
  · obtain ⟨r, u, c, e, hx, hy⟩ := h
    have hc := congrArg ones hx.2.2.1
    have hd := congrArg ones hy
    simp [img9] at hc hd
    omega
  · contradiction
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
@[simp] theorem compatible_prefix (s t u : List Sym) :
    List.Forall₂ Compatible (s ++ t) (s ++ u) ↔ List.Forall₂ Compatible t u := by
  induction s with
  | nil => simp
  | cons a s ih => simp [List.forall₂_cons, ih]
theorem rule_conn (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : Rel i v p x y) : Disjoint x (fac y) ∧ Disjoint y (fac x) := by
  have hc := rule_card i v p x y hn h
  apply disjoint_of_compatible x y (by omega) (by omega)
  unfold Rel at h
  split at h
  · obtain ⟨r, u, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    have he : ell x - 1 = (ell x - 2) + 1 := by unfold ell; omega
    rw [he]
    simp [img1, F, List.replicate_add, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, a, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    cases v <;> simp [img2, F, var3, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, a, c, w, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    simp [img3, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, a, c, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    cases v <;> simp [img4, F, var3, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.2.1, hy]
    simp [img5, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, b, w, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    simp [img6, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.1, hy]
    simp [img7, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, u, c, b, e, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.2.1, hy]
    simp [img8, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · obtain ⟨r, u, c, e, hx, hy⟩ := h
    apply forall₂_unrotate r
    rw [hx.2.2.1, hy]
    simp [img9, F, List.append_assoc, List.forall₂_cons, Compatible] <;> intro z hz <;> cases z <;> simp
  · contradiction
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem pat1_anchor (p : Fin n) (x x' : Finset (Fin n)) (r r' : ℕ) (u u' : List Bool)
    (he : ell x = ell x') (hx : pat1 p x r u) (hx' : pat1 p x' r' u') :
    u.length = u'.length ∧ r = r' := by
  have hlen := congrArg List.length hx.2.2.1
  have hlen' := congrArg List.length hx'.2.2.1
  simp only [List.length_rotate, sym_length, List.length_append, dk, List.length_map,
    List.length_cons, List.length_nil, F, List.length_replicate] at hlen hlen'
  have hu : u.length = u'.length := by omega
  refine ⟨hu, ?_⟩
  obtain ⟨j, hlo, hhi, hj⟩ := hx.2.2.2
  obtain ⟨j', hlo', hhi', hj'⟩ := hx'.2.2.2
  have hje : j = u.length := by omega
  have hje' : j' = u'.length := by omega
  have hr : (r : Fin n) = (r' : Fin n) := by
    apply add_right_cancel (b := (u.length : Fin n))
    simpa only [hje, hje', ← hu, Nat.cast_add] using hj.trans hj'.symm
  have hv := congrArg Fin.val hr
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hx'.1] using hv
theorem rule_unique_one (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : Rel 1 v p x y) (h' : Rel 1 v p x y') : y = y' := by
  obtain ⟨r, u, hx, hy⟩ := h
  obtain ⟨r', u', hx', hy'⟩ := h'
  obtain ⟨_, hr⟩ := pat1_anchor p x x r r' u u' rfl hx hx'
  subst r'
  have hu : dk u = dk u' :=
    List.append_cancel_right (List.append_cancel_right (hx.2.2.1.symm.trans hx'.2.2.1))
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hy, hy']
  simp only [img1, hu]
theorem rule_inj_one (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (h : Rel 1 v p x y) (h' : Rel 1 v' p x' y) : x = x' := by
  have hc : x.card = x'.card := (rule_card 1 v p x y hn h).symm.trans
    (rule_card 1 v' p x' y hn' h')
  have he : ell x = ell x' := by simp only [ell, hc]
  obtain ⟨r, u, hx, hy⟩ := h
  obtain ⟨r', u', hx', hy'⟩ := h'
  obtain ⟨_, hr⟩ := pat1_anchor p x x' r r' u u' he hx hx'
  subst r'
  have hh := hy.symm.trans hy'
  simp only [img1, he] at hh
  have hu : dk u = dk u' := List.append_cancel_right
    (List.append_cancel_right (List.append_cancel_right hh))
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hx.2.2.1, hx'.2.2.1, hu, he]
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
def readBits (s : List Sym) : List Bool := s.map fun a => decide (a = .one)
@[simp] theorem readBits_dk (u : List Bool) : readBits (dk u) = u := by
  simp only [readBits, dk, List.map_map]
  have h : (fun b : Bool => decide ((if b then Sym.one else .zero) = .one)) = id := by
    funext b; cases b <;> rfl
  simpa [Function.comp_def, h]
@[simp] theorem readBits_F (m : ℕ) : readBits (F m) = List.replicate m false := by
  simp [readBits, F]
@[simp] theorem readBits_append (s t : List Sym) :
    readBits (s ++ t) = readBits s ++ readBits t := by simp [readBits]
@[simp] theorem readBits_cons (a : Sym) (s : List Sym) :
    readBits (a :: s) = decide (a = .one) :: readBits s := rfl
@[simp] theorem readBits_nil : readBits [] = [] := rfl
theorem psi_eq_of_Q_eq (a b : List Bool) (hl : a.length = b.length)
    (hq : ∀ s, Q s a = Q s b) : psi (Vl a) = psi (Vl b) := by
  have hg : gap a = gap b := by funext s; simp only [gap, hq]
  simp only [Vl, hg, hl]
theorem Q_eq_of_rc_eq (a b : List Bool) (h0 : a.count true = b.count true)
    (h1 : rc a = rc b) (s : ℕ) : Q s a = Q s b := by
  cases s with
  | zero => exact h0
  | succ s => simp only [Q, Function.iterate_succ_apply, h1]
@[simp] theorem r10_falses (m : ℕ) : r10 (List.replicate m false) = List.replicate m false := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]
theorem r10_falses_append (m : ℕ) (l : List Bool) :
    r10 (List.replicate m false ++ l) = List.replicate m false ++ r10 l := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]
theorem rc_rule9 (u : List Bool) (hu : IsDyck u) (c e : ℕ) :
    rc (u ++ [true, false] ++ List.replicate c false ++ [false, false, false] ++
      [true, false] ++ List.replicate e false ++ [false]) =
    rc (u ++ [false, false] ++ List.replicate c false ++ [true, false, false] ++
      [true, false] ++ List.replicate e false ++ [false]) := by
  rw [rc_of_not _ (by rw [List.getLast?_append]; simp),
    rc_of_not _ (by rw [List.getLast?_append]; simp)]
  simp only [List.append_assoc]
  rw [r10_append _ _ (MMN.dyck_sep hu _), r10_append _ _ (MMN.dyck_sep hu _)]
  simp only [r10_tf, r10_f, r10_falses_append, List.cons_append, List.nil_append]
  induction c with
  | zero => simp
  | succ c ih => simpa [List.replicate_succ] using congrArg (false :: ·) ih
theorem part9 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : Rel 9 false p x y) : psiX y = psiX x := by
  obtain ⟨r, u, c, e, hx, hy⟩ := h
  have hxb := congrArg readBits hx.2.2.1
  have hyb := congrArg readBits hy
  have hr (z : Finset (Fin n)) : readBits ((sym z).rotate r) = (MMN.word z).rotate r :=
    sym_word_rotate z r
  simp only [hr, readBits_append, readBits_dk, readBits_cons, readBits_nil, readBits_F,
    List.replicate_succ, List.replicate_zero, decide_true, decide_false] at hxb
  simp only [hr, img9, readBits_append, readBits_dk, readBits_cons, readBits_nil, readBits_F,
    decide_true, decide_false] at hyb
  have h0 : ((MMN.word y).rotate r).count true = ((MMN.word x).rotate r).count true := by
    rw [hxb, hyb]
    simp [List.count_append, List.count_cons, List.count_replicate]
  have h1 : rc ((MMN.word y).rotate r) = rc ((MMN.word x).rotate r) := by
    rw [hxb, hyb]
    exact (rc_rule9 u hx.2.1.1 c e).symm
  apply psi_eq_of_Q_eq _ _ (by simp [MMN.word])
  intro s
  calc
    Q s (MMN.word y) = Q s ((MMN.word y).rotate r) :=
      (Q_isRotated s (List.IsRotated.forall _ r)).symm
    _ = Q s ((MMN.word x).rotate r) := Q_eq_of_rc_eq _ _ h0 h1 s
    _ = Q s (MMN.word x) := Q_isRotated s (List.IsRotated.forall _ r)
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
@[simp] theorem dyck_nil : IsDyck [] := by simp [IsDyck]
theorem dyck_hill (u : List Bool) (hu : IsDyck u) : IsDyck (true :: (u ++ [false])) := by
  refine ⟨by simp [ht_append, hu.1], ?_⟩
  intro i
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.take_succ_cons, ht_cons, if_true]
    by_cases hi : i ≤ u.length
    · rw [List.take_append_of_le_length hi]
      have := hu.2 i
      omega
    · rw [List.take_of_length_le (by simp; omega)]
      simp [ht_append, hu.1]
@[simp] theorem xU_append (A B : List (List Bool)) : xU (A ++ B) = xU A ++ xU B := by
  simp [xU]
@[simp] theorem xU_empties (m : ℕ) : xU (List.replicate m []) = List.replicate m false := by
  induction m with
  | zero => simp [xU]
  | succ m ih => simp [List.replicate_succ, MMN.xU_cons, ih]
@[simp] theorem bq_empty (s : ℕ) : MMN.bq s [] = 0 := by simp [MMN.bq, MMN.iterate_r10_nil]
theorem Q_two_blocks (s : ℕ) (u w : List Bool) (hu : IsDyck u) (hw : IsDyck w) (m : ℕ) :
    Q s (u ++ [false] ++ w ++ List.replicate m false ++ [false]) =
      MMN.bq s u + MMN.bq s w := by
  have hr := Q_isRotated s (List.isRotated_append (l := u ++ [false] ++ w ++
    List.replicate m false) (l' := [false]))
  rw [hr]
  have he : [false] ++ (u ++ [false] ++ w ++ List.replicate m false) =
      xU ([u, w] ++ List.replicate m []) := by
    simp [MMN.xU_cons, xU, List.append_assoc]
  rw [he, Q_xU s _ (by simp)]
  · simp [MMN.bq, List.map_replicate, MMN.iterate_r10_nil]
  · intro D hD
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.mem_replicate, List.not_mem_nil, or_false] at hD
    rcases hD with (rfl | rfl) | ⟨_, rfl⟩
    · exact hu
    · exact hw
    · exact dyck_nil
theorem Q_one_block (s : ℕ) (u : List Bool) (hu : IsDyck u) (m : ℕ) :
    Q s (u ++ List.replicate (m + 1) false) = MMN.bq s u := by
  have hr := Q_isRotated s (List.isRotated_append (l := u) (l' := List.replicate (m + 1) false))
  rw [hr]
  have he : List.replicate (m + 1) false ++ u = xU (List.replicate m [] ++ [u]) := by
    rw [xU_append, xU_empties]
    simp [xU, List.replicate_succ', List.append_assoc]
  rw [he, Q_xU s _ (by simp)]
  · simp [MMN.bq, List.map_replicate, MMN.iterate_r10_nil]
  · intro D hD
    simp only [List.mem_append, List.mem_singleton, List.mem_replicate, List.not_mem_nil, or_false] at hD
    rcases hD with ⟨_, rfl⟩ | rfl
    · exact dyck_nil
    · exact hu
theorem iterate_at_height (u : List Bool) (hu : IsDyck u) : r10^[hgt u] u = [] := by
  have hh := hillOn_iff u hu (hgt u + 1)
  by_contra h
  have hon : MMN.hillOn u (hgt u + 1) := Or.inr (by simpa using h)
  have := hh.mp hon
  omega
theorem height_pos (u : List Bool) (hu : Dp u) : 0 < hgt u := by
  by_contra h
  have hh := iterate_at_height u hu.1
  have hz : hgt u = 0 := by omega
  simp [hz] at hh
  exact hu.2 hh
theorem bq_zero_of_height_le (u : List Bool) (hu : IsDyck u) (s : ℕ) (hs : hgt u ≤ s) :
    MMN.bq s u = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm]
  simp [MMN.bq, Function.iterate_add_apply, iterate_at_height u hu, MMN.iterate_r10_nil]
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem psi_perm {a b : List ℕ} (h : a.Perm b) : psi a = psi b := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
    (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)
  exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)
theorem asc_eq_reverse {V : List ℕ} (hV : V.Pairwise (· ≥ ·)) : asc V = V.reverse := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_mergeSort' _ _)
  · simpa only [List.pairwise_reverse] using hV
  · exact (List.mergeSort_perm _ _).trans (List.reverse_perm V).symm
@[simp] theorem Vl_length (a : List Bool) : (Vl a).length = gap a 0 := by simp [Vl]
theorem asc_vv (x : Finset (Fin n)) (hx : 2 * x.card < n) (j : ℕ)
    (hj : j < nuV x) : (asc (Vl (MMN.word x))).getD j 0 = vv x (j + 1) := by
  obtain ⟨he, hv⟩ := isPart_psiX x hx
  rw [he] at hv
  rw [asc_eq_reverse hv.1, List.getD_reverse j (by simpa [nuV] using hj)]
  simp only [Vl_length, vv, nuV, Nat.sub_sub]
  congr 1 <;> omega
theorem Vl_positive (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∀ a ∈ Vl (MMN.word x), 0 < a := by
  obtain ⟨he, hv⟩ := isPart_psiX x hx
  rw [he] at hv
  exact hv.2.1
theorem Vl_sum (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    (Vl (MMN.word x)).sum = x.card := by
  obtain ⟨he, hv⟩ := isPart_psiX x hx
  rw [he] at hv
  exact hv.2.2
theorem Vl_le_of_Q_zero (a : List Bool) (b : ℕ) (hb : ∀ s, b ≤ s → Q s a = 0) :
    ∀ v ∈ Vl a, v ≤ b := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  let L := (List.range a.length).filter fun s => decide (i < gap a s)
  have hsub : L ⊆ List.range b := by
    intro s hs
    have hs' := List.mem_filter.mp hs
    have hsi : i < gap a s := of_decide_eq_true hs'.2
    have hsb : s < b := by
      by_contra h
      have hq := hb s (by omega)
      simp [gap, hq] at hsi
    simpa using hsb
  simpa using (List.subperm_of_subset ((List.nodup_range (n := a.length)).filter _) hsub).length_le
theorem part_from_one (x y : Finset (Fin n)) (hx : 2 * x.card < n) (hy : 2 * y.card < n)
    (hc : y.card = x.card) (b : ℕ) (hb : 0 < b)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ 0 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ b then 1 else 0))
    (hbound : ∀ a ∈ Vl (MMN.word x), a ≤ b) :
    PLT (psiX x) (psiX y) ∧ (V23 x → Gap2 x.card (psiX x) (psiX y)) := by
  obtain ⟨ha, hb', hp⟩ := Vl_move (MMN.word x) (MMN.word y) 0 b (by omega)
    (by simp [MMN.word]) (gap_antitone x hx) (gap_antitone y hy) hQ
  have hrec : b ∈ (Vl (MMN.word x)).erase 1 := by rcases hb' with h | h; omega; exact h
  have hpsi : psiX y = psi (mv (Vl (MMN.word x)) 0 b) := psi_perm hp
  rw [hpsi]
  refine ⟨part_i _ (Vl_positive x hx) 0 b ha hrec (by omega), ?_⟩
  intro hv
  have hlen : 3 ≤ (Vl (MMN.word x)).length := by simpa [nuV] using hv.1
  have hmem (j : ℕ) (hj : j < (Vl (MMN.word x)).length) :
      (asc (Vl (MMN.word x))).getD j 0 ∈ Vl (MMN.word x) := by
    have hh : j < (asc (Vl (MMN.word x))).length := by simpa [asc] using hj
    have hm := List.getElem_mem (l := asc (Vl (MMN.word x))) (n := j) hh
    rw [List.getD_eq_getElem _ _ hh]
    simpa only [asc, List.mem_mergeSort] using hm
  have h2 : 0 < (asc (Vl (MMN.word x))).getD 1 0 := Vl_positive x hx _ (hmem 1 (by omega))
  have h3 := hbound _ (hmem 2 (by omega))
  have h23 : (asc (Vl (MMN.word x))).getD 1 0 < (asc (Vl (MMN.word x))).getD 2 0 := by
    rw [asc_vv x hx 1 (by have := hv.1; omega), asc_vv x hx 2 (by have := hv.1; omega)]
    exact hv.2
  have ht := part_ii _ (Vl_positive x hx) 0 b ha hrec hlen h23 (by omega) h3
  simpa only [Vl_sum x hx, psiX] using ht
theorem predecessor_of_counts (x y : Finset (Fin n))
    (hx : 2 * x.card < n) (hy : 2 * y.card < n) (hnu : 1 ≤ nuV x)
    (a : ℕ) (ha : a = vv x 1) (ha2 : 2 ≤ a)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ a - 1 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ 0 then 1 else 0)) :
    Succ x.card (psiX y) (psiX x) := by
  have hmin : (asc (Vl (MMN.word x))).getD 0 0 = a := by
    rw [asc_vv x hx 0 (by omega)]
    exact ha.symm
  obtain ⟨_, _, hp⟩ := Vl_move (MMN.word x) (MMN.word y) (a - 1) 0 (by omega)
    (by simp [MMN.word]) (gap_antitone x hx) (gap_antitone y hy) hQ
  have hpsi : psiX y = psi (mv (Vl (MMN.word x)) (a - 1) 0) := psi_perm hp
  have ht := part_iii _ (Vl_positive x hx) (by rw [hmin]; exact ha2)
  rw [hpsi]
  simpa only [Vl_sum x hx, hmin, psiX] using ht
theorem unchanged_of_counts (x y : Finset (Fin n)) (a : ℕ)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ a then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ a then 1 else 0)) : psiX y = psiX x := by
  apply psi_eq_of_Q_eq _ _ (by simp [MMN.word])
  intro s
  exact Nat.add_right_cancel (hQ s)
theorem increase_of_counts (x y : Finset (Fin n))
    (hx : 2 * x.card < n) (hy : 2 * y.card < n) (a b : ℕ) (hab : a + 1 ≤ b)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ a then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ b then 1 else 0)) : PLT (psiX x) (psiX y) := by
  obtain ⟨ha, hb, hp⟩ := Vl_move (MMN.word x) (MMN.word y) a b (by omega)
    (by simp [MMN.word]) (gap_antitone x hx) (gap_antitone y hy) hQ
  have hrec : b ∈ (Vl (MMN.word x)).erase (a + 1) := by rcases hb with h | h; omega; exact h
  have hpsi : psiX y = psi (mv (Vl (MMN.word x)) a b) := psi_perm hp
  rw [hpsi]
  exact part_i _ (Vl_positive x hx) a b ha hrec hab
theorem gap_of_counts (x y : Finset (Fin n))
    (hx : 2 * x.card < n) (hy : 2 * y.card < n) (hv : V23 x)
    (a b : ℕ) (ha : a + 1 ≤ vv x 2) (hb : vv x 3 ≤ b)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ a then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ b then 1 else 0)) : Gap2 x.card (psiX x) (psiX y) := by
  have h23 := hv.2
  have hn := hv.1
  have hab : a + 1 < b := by omega
  obtain ⟨ha', hb', hp⟩ := Vl_move (MMN.word x) (MMN.word y) a b (by omega)
    (by simp [MMN.word]) (gap_antitone x hx) (gap_antitone y hy) hQ
  have hrec : b ∈ (Vl (MMN.word x)).erase (a + 1) := by rcases hb' with h | h; omega; exact h
  have hpsi : psiX y = psi (mv (Vl (MMN.word x)) a b) := psi_perm hp
  rw [hpsi]
  have hvv1 := asc_vv x hx 1 (by omega)
  have hvv2 := asc_vv x hx 2 (by omega)
  have ht := part_ii _ (Vl_positive x hx) a b ha' hrec
    (by simpa only [Vl_length, nuV] using hn)
    (by simpa only [hvv1, hvv2] using h23)
    (by simpa only [hvv1] using ha) (by simpa only [hvv2] using hb)
  simpa only [Vl_sum x hx, psiX] using ht
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
@[simp] theorem bq_ten (s : ℕ) : MMN.bq s [true, false] = if s = 0 then 1 else 0 := by
  cases s with
  | zero => simp [MMN.bq]
  | succ s => simp [MMN.bq, Function.iterate_succ_apply, MMN.iterate_r10_nil]
theorem Q_pat1 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (hx : pat1 p x r u) (s : ℕ) :
    Q s (MMN.word x) = MMN.bq s u + if s = 0 then 1 else 0 := by
  have he : ell x - 1 = (ell x - 2) + 1 := by unfold ell; omega
  have hxb := congrArg readBits hx.2.2.1
  have hr : readBits ((sym x).rotate r) = (MMN.word x).rotate r := sym_word_rotate x r
  simp only [hr, readBits_append, readBits_dk, readBits_cons, readBits_nil,
    readBits_F, decide_true, decide_false] at hxb
  calc
    Q s (MMN.word x) = Q s ((MMN.word x).rotate r) :=
      (Q_isRotated s (List.IsRotated.forall _ r)).symm
    _ = Q s (u ++ [false] ++ [true, false] ++ List.replicate (ell x - 2) false ++ [false]) := by
      rw [hxb, he, List.replicate_succ']
      simp [List.append_assoc]
    _ = MMN.bq s u + if s = 0 then 1 else 0 := by
      rw [Q_two_blocks s u [true, false] hx.2.1.1 (dyck_hill [] dyck_nil), bq_ten]
theorem Q_img1 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (hx : pat1 p x r u)
    (hy : (sym y).rotate r = img1 x u) (s : ℕ) :
    Q s (MMN.word y) = MMN.bq s u + if s ≤ hgt u then 1 else 0 := by
  have he : ell x - 2 + 2 = ell x := by unfold ell; omega
  have he' : ell x - 1 + 1 = ell x := by unfold ell; omega
  have hyb := congrArg readBits hy
  have hr : readBits ((sym y).rotate r) = (MMN.word y).rotate r := sym_word_rotate y r
  simp only [hr, img1, readBits_append, readBits_dk, readBits_cons, readBits_nil,
    readBits_F, decide_true, decide_false] at hyb
  calc
    Q s (MMN.word y) = Q s ((MMN.word y).rotate r) :=
      (Q_isRotated s (List.IsRotated.forall _ r)).symm
    _ = Q s ((u ++ [false, false, false] ++ List.replicate (ell x - 2) false) ++ [true]) := by rw [hyb]; rfl
    _ = Q s ([true] ++ (u ++ [false, false, false] ++ List.replicate (ell x - 2) false)) :=
      Q_isRotated s List.isRotated_append
    _ = Q s ((true :: (u ++ [false])) ++ List.replicate (ell x - 1 + 1) false) := by
      have hf : [false, false] ++ List.replicate (ell x - 2) false =
          List.replicate (ell x - 1 + 1) false := by
        rw [he', ← he]
        simp only [List.replicate_succ, Nat.add_sub_cancel, List.cons_append, List.nil_append]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        congrArg (fun l => Q s (true :: (u ++ false :: l))) hf
    _ = MMN.bq s (true :: (u ++ [false])) :=
      Q_one_block s _ (dyck_hill u hx.2.1.1) (ell x - 1)
    _ = MMN.bq s u + if s ≤ hgt u then 1 else 0 := by
      rw [MMN.bq_hill hx.2.1.1 s]
      simp only [hillOn_iff u hx.2.1.1 s]
theorem part1 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool)
    (hx : pat1 p x r u) (hy : (sym y).rotate r = img1 x u) :
    PLT (psiX x) (psiX y) ∧ (V23 x → Gap2 x.card (psiX x) (psiX y)) := by
  have hc := rule_card 1 false p x y hn ⟨r, u, hx, hy⟩
  have hb := height_pos u hx.2.1
  apply part_from_one x y (by omega) (by omega) hc (hgt u) hb
  · intro s
    rw [Q_pat1 p x hn r u hx s, Q_img1 p x y hn r u hx hy s]
    simp only [Nat.le_zero]
    omega
  · apply Vl_le_of_Q_zero
    intro s hs
    rw [Q_pat1 p x hn r u hx s, bq_zero_of_height_le u hx.2.1.1 s hs]
    simp [show s ≠ 0 by omega]
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
def symU (Ds : List (List Bool)) : List Sym :=
  (Ds.map fun D => Sym.free :: dk D).flatten
def zeroBits (s : List Sym) : List Bool := s.map fun a => decide (a = .zero)
@[simp] theorem symU_nil : symU [] = [] := rfl
@[simp] theorem symU_cons (D : List Bool) (Ds : List (List Bool)) :
    symU (D :: Ds) = .free :: (dk D ++ symU Ds) := by simp [symU]
@[simp] theorem symU_append (A B : List (List Bool)) : symU (A ++ B) = symU A ++ symU B := by
  simp [symU]
@[simp] theorem readBits_symU (Ds : List (List Bool)) : readBits (symU Ds) = xU Ds := by
  induction Ds with
  | nil => rfl
  | cons D Ds ih => simp [MMN.xU_cons, ih]
@[simp] theorem zeroBits_dk (D : List Bool) : zeroBits (dk D) = D.map not := by
  simp only [zeroBits, dk, List.map_map]
  congr 1
  funext b; cases b <;> rfl
@[simp] theorem zeroBits_symU (Ds : List (List Bool)) : zeroBits (symU Ds) = fU Ds := by
  induction Ds with
  | nil => rfl
  | cons D Ds ih =>
    simp only [symU_cons, zeroBits, List.map_cons, List.map_append, decide_false]
    change false :: (zeroBits (dk D) ++ zeroBits (symU Ds)) = _
    rw [zeroBits_dk, ih]
    simp [fU]
theorem sym_eq_of_bits (a b : List Sym) (h1 : readBits a = readBits b)
    (h0 : zeroBits a = zeroBits b) : a = b := by
  induction a generalizing b with
  | nil => simpa [readBits] using h1.symm
  | cons a as ih =>
    cases b with
    | nil => simp [readBits] at h1
    | cons b bs =>
      simp only [readBits_cons, List.cons.injEq] at h1
      have h0 : (decide (a = .zero) = decide (b = .zero)) ∧ zeroBits as = zeroBits bs :=
        List.cons.inj h0
      have hab : a = b := by cases a <;> cases b <;> simp_all
      exact congrArg₂ List.cons hab (ih bs h1.2 h0.2)
theorem zeroBits_sym (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    zeroBits (sym x) = MMN.word (fac x) := by
  classical
  have hd := disjoint_fac x hx
  simp only [zeroBits, sym, MMN.word, List.map_ofFn, Function.comp_def]
  congr 1
  funext j
  by_cases hj : j ∈ x
  · have hjf : j ∉ fac x := fun h => Finset.disjoint_left.mp hd hj h
    simp [symAt, hj, hjf]
  · simp [symAt, hj]
theorem sym_rotate (x : Finset (Fin n)) (c : Fin n) :
    (sym x).rotate c.val = List.ofFn (fun j : Fin n => symAt x (c + j)) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < n := by simpa using h2
  simp only [List.getElem_rotate, sym, List.getElem_ofFn, List.length_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.val_add]
  exact Nat.add_comm _ _ |> congrArg (· % n)
theorem sym_cut_exists (x : Finset (Fin n)) (hx : 2 * x.card < n) (c : Fin n)
    (hc : symAt x c = .free) :
    ∃ Ds, Ds ≠ [] ∧ (∀ D ∈ Ds, IsDyck D) ∧ (sym x).rotate c.val = symU Ds := by
  obtain ⟨hcx, hcf⟩ := (symAt_free x c).mp hc
  obtain ⟨Ds, hne, hD, h1, h0⟩ := MMN.cut_exists x hx c hcx hcf
  refine ⟨Ds, hne, hD, sym_eq_of_bits _ _ ?_ ?_⟩
  · rw [readBits_symU]
    exact (sym_word_rotate x c.val).trans h1
  · rw [show zeroBits ((sym x).rotate c.val) = (zeroBits (sym x)).rotate c.val from
      List.map_rotate _ _ _, zeroBits_sym x hx, zeroBits_symU]
    exact h0
theorem sym_cut_exists_nat (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ)
    (L : List Sym) (h : (sym x).rotate r = .free :: L) :
    ∃ Ds, Ds ≠ [] ∧ (∀ D ∈ Ds, IsDyck D) ∧ .free :: L = symU Ds := by
  have hr : (sym x).rotate (r : Fin n).val = (sym x).rotate r := by
    simpa only [Fin.val_natCast, sym_length] using List.rotate_mod (sym x) r
  have hc : symAt x (r : Fin n) = .free := by
    have hh := congrArg (fun l => l[0]?) (hr.trans h)
    rw [sym_rotate] at hh
    simpa [List.getElem?_ofFn, Nat.pos_of_neZero n] using hh
  obtain ⟨Ds, hn, hd, he⟩ := sym_cut_exists x hx (r : Fin n) hc
  exact ⟨Ds, hn, hd, h.symm.trans (hr.symm.trans he)⟩
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
def sh (L : List Sym) : ℤ :=
  (L.map fun a => match a with | .one => 1 | .zero => -1 | .free => 0).sum
@[simp] theorem sh_nil : sh [] = 0 := rfl
@[simp] theorem sh_cons (a : Sym) (L : List Sym) :
    sh (a :: L) = (match a with | .one => 1 | .zero => -1 | .free => 0) + sh L := by simp [sh]
@[simp] theorem sh_append (L R : List Sym) : sh (L ++ R) = sh L + sh R := by simp [sh]
@[simp] theorem sh_dk (D : List Bool) : sh (dk D) = ht D := by
  induction D with
  | nil => rfl
  | cons b D ih => cases b <;> simp [dk, ht_cons, ← ih]
structure Good (L : List Sym) : Prop where
  tot : sh L = 0
  nonneg : ∀ A B, L = A ++ B → 0 ≤ sh A
  sep : ∀ A B, L = A ++ .free :: B → sh A = 0
@[simp] theorem good_nil : Good [] := by
  constructor
  · rfl
  · intro A B h; simp_all
  · intro A B h; simp_all
theorem free_not_mem_dk (D : List Bool) : Sym.free ∉ dk D := by
  simp only [dk, List.mem_map, not_exists, not_and]
  intro b hb; cases b <;> decide
theorem good_dk (D : List Bool) (hD : IsDyck D) : Good (dk D) := by
  refine ⟨by simpa using hD.1, ?_, ?_⟩
  · intro A B he
    have hh : A = dk (D.take A.length) := by
      have hh := congrArg (List.take A.length) he
      simpa [dk, ← List.map_take] using hh.symm
    rw [hh, sh_dk]
    exact hD.2 _
  · intro A B he
    exact False.elim (free_not_mem_dk D (by rw [he]; simp))
theorem good_split (A B : List Sym) (h : Good (A ++ B)) (hA : sh A = 0) :
    Good A ∧ Good B := by
  constructor
  · refine ⟨hA, ?_, ?_⟩
    · intro P S he; exact h.nonneg P (S ++ B) (by rw [he, List.append_assoc])
    · intro P S he; exact h.sep P (S ++ B) (by rw [he]; simp [List.append_assoc])
  · refine ⟨by have := h.tot; simp only [sh_append, hA, zero_add] at this; exact this, ?_, ?_⟩
    · intro P S he
      have hh := h.nonneg (A ++ P) S (by rw [he, List.append_assoc])
      simpa [hA] using hh
    · intro P S he
      have hh := h.sep (A ++ P) S (by rw [he, List.append_assoc])
      simpa [hA] using hh
theorem good_prefix (A B : List Sym) (h : Good (A ++ B)) (hB : sh B = 0) : Good A := by
  exact (good_split A B h (by have := h.tot; simpa [hB] using this)).1
theorem good_append (A B : List Sym) (ha : Good A) (hb : Good B) : Good (A ++ B) := by
  refine ⟨by simp [ha.tot, hb.tot], ?_, ?_⟩
  · intro P S he
    rcases List.append_eq_append_iff.mp he with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · rw [h1, sh_append, ha.tot, zero_add]
      exact hb.nonneg C S h2
    · exact ha.nonneg P C h1
  · intro P S he
    rcases List.append_eq_append_iff.mp he with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · rw [h1, sh_append, ha.tot, zero_add]
      exact hb.sep C S h2
    · cases C with
      | nil => simpa using (congrArg sh h1.symm).trans ha.tot
      | cons c C =>
        have hc : c = .free := by simpa using (congrArg List.head? h2).symm
        subst c
        exact ha.sep P C h1
@[simp] theorem good_free : Good [.free] := by
  constructor
  · simp
  · intro A B he
    cases A with
    | nil => simp
    | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at he
      have ha := he.1.symm
      have hA : A = [] := List.append_eq_nil_iff.mp he.2.symm |>.1
      simp [ha, hA]
  · intro A B he
    have hl := congrArg List.length he
    have : A = [] := List.length_eq_zero_iff.mp (by simp at hl; omega)
    simp [this]
@[simp] theorem good_free_cons (L : List Sym) : Good (.free :: L) ↔ Good L := by
  constructor
  · intro h; exact (good_split [.free] L h (by simp)).2
  · intro h; exact good_append [.free] L good_free h
theorem good_symU (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) : Good (symU Ds) := by
  induction Ds with
  | nil => exact good_nil
  | cons D Ds ih =>
    simp only [symU_cons, good_free_cons]
    exact good_append _ _ (good_dk D (hD D (by simp)))
      (ih (fun E hE => hD E (by simp [hE])))
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
def symPair (a : Sym) : Bool × Bool := (decide (a = .one), decide (a = .zero))
def pairSym (q : Bool × Bool) : Sym := if q.1 then .one else if q.2 then .zero else .free
@[simp] theorem pairSym_symPair (a : Sym) : pairSym (symPair a) = a := by cases a <;> rfl
@[simp] theorem decode_encode (L : List Sym) : (L.map symPair).map pairSym = L := by simp [Function.comp_def]
theorem sh_decode (L : List (Bool × Bool)) : sh (L.map pairSym) = MMN.hsum L := by
  induction L with
  | nil => rfl
  | cons q L ih => cases q with | mk a b => cases a <;> cases b <;> simp [pairSym, ih]
theorem good_cutOK (L : List Sym) (h : Good L) : MMN.CutOK (L.map symPair) := by
  constructor
  · intro q hq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
    cases a <;> decide
  · intro P S he
    rw [← sh_decode]
    apply h.nonneg _ (S.map pairSym)
    simpa only [decode_encode, List.map_append] using congrArg (List.map pairSym) he
  · intro P S he
    rw [← sh_decode]
    apply h.sep _ (S.map pairSym)
    simpa only [decode_encode, List.map_append, List.map_cons, pairSym, Bool.false_eq_true, ↓reduceIte] using congrArg (List.map pairSym) he
  · rw [← sh_decode, decode_encode]
    exact h.tot
theorem good_blocks (L : List Sym) (h : Good L) :
    ∃ D Ds, IsDyck D ∧ (∀ E ∈ Ds, IsDyck E) ∧ L = dk D ++ symU Ds := by
  have hc := good_cutOK (.free :: L) ((good_free_cons _).mpr h)
  obtain ⟨Ds, hne, hd, h1, h0⟩ := MMN.cut_form ((.free :: L).map symPair) rfl hc
  have he : .free :: L = symU Ds := by
    apply sym_eq_of_bits
    · rw [readBits_symU]
      simpa only [List.map_map, Function.comp_def, symPair, readBits, zeroBits] using h1
    · rw [zeroBits_symU]
      simpa only [List.map_map, Function.comp_def, symPair, readBits, zeroBits] using h0
  obtain ⟨D, Ds, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨D, Ds, hd D (by simp), fun E hE => hd E (by simp [hE]), ?_⟩
  simpa only [symU_cons, List.cons.injEq, true_and] using he
theorem good_tail (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (r : ℕ) (A t : List Sym) (hA : Good A)
    (h : (sym x).rotate r = A ++ .free :: t) : Good t := by
  have hc : (sym x).rotate (r + A.length) = .free :: (t ++ A) := by
    rw [← List.rotate_rotate, h, List.rotate_append_length_eq]
    rfl
  obtain ⟨Ds, _, hD, he⟩ := sym_cut_exists_nat x hx _ _ hc
  have hg : Good (.free :: (t ++ A)) := he ▸ good_symU Ds hD
  exact good_prefix t A ((good_free_cons _).mp hg) hA.tot
@[simp] theorem good_F (m : ℕ) : Good (F m) := by
  induction m with
  | zero => exact good_nil
  | succ m ih => simpa only [F, List.replicate_succ, good_free_cons] using ih
theorem dk_append (D E : List Bool) : dk (D ++ E) = dk D ++ dk E := by simp [dk]
theorem dk_cons (b : Bool) (D : List Bool) :
    dk (b :: D) = (if b then Sym.one else .zero) :: dk D := rfl
@[simp] theorem dk_nil : dk [] = [] := rfl
theorem dk_bb (a : ℕ) : dk (bb a) = O a ++ Z a := by simp [bb, dk, O, Z]
theorem dyck_bb (a : ℕ) : IsDyck (bb a) := by
  induction a with
  | zero => exact dyck_nil
  | succ a ih =>
    have he : bb (a + 1) = true :: (bb a ++ [false]) := by
      rw [bb, List.replicate_succ, List.replicate_succ']
      simp [bb, List.append_assoc]
    rw [he]
    exact dyck_hill _ ih
theorem bb_hill (a : ℕ) (ha : 1 ≤ a) : bb a = true :: (bb (a - 1) ++ [false]) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [bb, List.replicate_succ, List.replicate_succ']
  simp [bb, List.append_assoc]
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
def SQ (s : ℕ) (L : List Sym) : ℕ := MMN.bq s (readBits L)
@[simp] theorem iterate_false_cons (s : ℕ) (L : List Bool) :
    r10^[s] (false :: L) = false :: r10^[s] L := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [Function.iterate_succ_apply', ih, r10_f]
theorem iterate_dyck_append_any (s : ℕ) (D E : List Bool) (hD : IsDyck D) :
    r10^[s] (D ++ E) = r10^[s] D ++ r10^[s] E := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact r10_append _ _ (MMN.dyck_sep (hD.iterate_r10 s) _)
theorem iterate_xU_append_any (s : ℕ) (Ds : List (List Bool))
    (hD : ∀ D ∈ Ds, IsDyck D) (E : List Bool) :
    r10^[s] (xU Ds ++ E) = r10^[s] (xU Ds) ++ r10^[s] E := by
  induction Ds with
  | nil => simp [xU, MMN.iterate_r10_nil]
  | cons D Ds ih =>
    simp only [MMN.xU_cons, List.cons_append, iterate_false_cons, List.append_assoc]
    rw [iterate_dyck_append_any s D _ (hD D (by simp)),
      iterate_dyck_append_any s D _ (hD D (by simp)), ih (fun F hF => hD F (by simp [hF]))]
    simp [List.append_assoc]
theorem bq_xU (s : ℕ) (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D) :
    MMN.bq s (xU Ds) = (Ds.map (MMN.bq s)).sum := by
  induction Ds with
  | nil => simp [xU]
  | cons D Ds ih =>
    simp only [MMN.xU_cons, MMN.bq, iterate_false_cons,
      iterate_dyck_append_any s D _ (hD D (by simp)), List.count_cons, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero, List.count_append, List.map_cons, List.sum_cons]
    exact congrArg ((MMN.bq s D) + ·) (ih (fun F hF => hD F (by simp [hF])))
theorem SQ_append (s : ℕ) (A B : List Sym) (hA : Good A) : SQ s (A ++ B) = SQ s A + SQ s B := by
  obtain ⟨D, Ds, hd, hds, rfl⟩ := good_blocks A hA
  simp only [SQ, readBits_append, readBits_dk, readBits_symU, MMN.bq, List.append_assoc]
  rw [iterate_dyck_append_any s D _ hd, iterate_dyck_append_any s D _ hd,
    iterate_xU_append_any s Ds hds]
  simp [List.count_append, Nat.add_assoc]
@[simp] theorem SQ_nil (s : ℕ) : SQ s [] = 0 := by simp [SQ]
@[simp] theorem SQ_dk (s : ℕ) (D : List Bool) : SQ s (dk D) = MMN.bq s D := by simp [SQ]
@[simp] theorem SQ_free_cons (s : ℕ) (L : List Sym) : SQ s (.free :: L) = SQ s L := by
  simp [SQ, MMN.bq, iterate_false_cons]
@[simp] theorem SQ_F (s m : ℕ) : SQ s (F m) = 0 := by
  induction m with
  | zero => exact SQ_nil s
  | succ m ih => simpa only [F, List.replicate_succ, SQ_free_cons] using ih
theorem Q_good_free (s : ℕ) (A B : List Sym) (hA : Good A) (hB : Good B) :
    Q s (readBits (A ++ .free :: B)) = SQ s A + SQ s B := by
  have hr : Q s (readBits (A ++ .free :: B)) = Q s (false :: readBits (B ++ A)) := by
    simpa only [readBits_append, readBits_cons, show decide (Sym.free = Sym.one) = false from rfl, List.cons_append]
      using Q_isRotated s (List.isRotated_append (l := readBits A) (l' := false :: readBits B))
  rw [hr]
  obtain ⟨D, Ds, hd, hds, he⟩ := good_blocks (B ++ A) (good_append B A hB hA)
  have hb : false :: readBits (B ++ A) = xU (D :: Ds) := by
    rw [he]; simp [MMN.xU_cons]
  rw [hb, Q_xU s _ (by simp) (by simpa using And.intro hd hds)]
  have heq : SQ s (B ++ A) = MMN.bq s D + (Ds.map (MMN.bq s)).sum := by
    rw [he, SQ_append _ _ _ (good_dk D hd)]
    rw [SQ_dk]
    change MMN.bq s D + MMN.bq s (readBits (symU Ds)) = _
    rw [readBits_symU, bq_xU s Ds hds]
  rw [SQ_append s B A hB] at heq
  change MMN.bq s D + (Ds.map (MMN.bq s)).sum = _
  omega
theorem Q_good (s : ℕ) (L : List Sym) (h : Good L) (hf : Sym.free ∈ L) :
    Q s (readBits L) = SQ s L := by
  obtain ⟨A, B, he⟩ := List.mem_iff_append.mp hf
  subst L
  have ha : sh A = 0 := h.sep A B rfl
  obtain ⟨hA, hB⟩ := good_split A (.free :: B) h ha
  rw [Q_good_free s A B hA ((good_free_cons _).mp hB), SQ_append s A _ hA, SQ_free_cons]
theorem Q_of_symbols (x : Finset (Fin n)) (r : ℕ) (L : List Sym)
    (he : (sym x).rotate r = L) (hg : Good L) (hf : Sym.free ∈ L) (s : ℕ) :
    Q s (MMN.word x) = SQ s L := by
  rw [← Q_isRotated s (List.IsRotated.forall (MMN.word x) r)]
  rw [← sym_word_rotate x r]
  change Q s (readBits ((sym x).rotate r)) = _
  rw [he]
  exact Q_good s L hg hf
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
@[simp] theorem bb_eq_nil (a : ℕ) : bb a = [] ↔ a = 0 := by simp [bb]
@[simp] theorem r10_bb (a : ℕ) : r10 (bb a) = bb (a - 1) := by
  induction a with
  | zero => simp [bb]
  | succ a ih =>
    rw [bb_hill (a + 1) (by omega)]
    simp only [Nat.add_sub_cancel]
    by_cases ha : a = 0
    · subst a; simp [bb]
    · rw [MMN.r10_hill (dyck_bb a) (by simpa using ha), ih]
      simpa using (bb_hill a (by omega)).symm
@[simp] theorem iterate_bb (s a : ℕ) : r10^[s] (bb a) = bb (a - s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, r10_bb]
    congr 1
@[simp] theorem height_bb (a : ℕ) : hgt (bb a) = a := by
  have he (s : ℕ) : s ≤ hgt (bb a) ↔ s ≤ a := by
    rw [← hillOn_iff _ (dyck_bb a), MMN.hillOn, iterate_bb, ne_eq, bb_eq_nil]
    omega
  exact Nat.le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)
@[simp] theorem bq_bb (s a : ℕ) : MMN.bq s (bb a) = a - s := by
  rw [MMN.bq, iterate_bb]
  simp [bb, List.count_replicate]
@[simp] theorem good_var3 (v : Bool) : Good (var3 v) := by
  have hd := good_dk [true, false] (dyck_hill [] dyck_nil)
  cases v
  · simpa [var3, dk] using good_append _ _ hd good_free
  · simpa [var3, dk] using good_append _ _ good_free hd
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
@[local simp] private theorem MMNRulesPart24_ls1 : type_of% @good_append := @good_append
@[local simp] private theorem MMNRulesPart24_ls2 : type_of% @good_dk := @good_dk
@[local simp] private theorem MMNRulesPart24_ls3 : type_of% @dyck_bb := @dyck_bb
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
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem dyck_boundary_length (D E A B : List Bool) (hD : ht D = 0) (hE : IsDyck E)
    (h : D ++ false :: A = E ++ B) : E.length ≤ D.length := by
  by_contra hle
  have hn : D.length + 1 ≤ E.length := by omega
  have hh := congrArg (List.take (D.length + 1)) h
  rw [List.take_append_of_le_length hn] at hh
  have hd : (D ++ false :: A).take (D.length + 1) = D ++ [false] := by
    simp [List.take_append]
  rw [hd] at hh
  have hp := hE.2 (D.length + 1)
  rw [← hh, ht_append, hD] at hp
  simp at hp
theorem xU_injective_dyck (Ds Es : List (List Bool))
    (hD : ∀ D ∈ Ds, IsDyck D) (hE : ∀ E ∈ Es, IsDyck E)
    (h : xU Ds = xU Es) : Ds = Es := by
  have hl : Ds.length = Es.length := by
    have hh := congrArg ht h
    rw [MMN.ht_xU Ds hD, MMN.ht_xU Es hE] at hh
    omega
  induction Ds generalizing Es with
  | nil => exact (List.length_eq_zero_iff.mp (by simpa using hl.symm)).symm
  | cons D Ds ih =>
    cases Es with
    | nil => simp at hl
    | cons E Es =>
      have hd := hD D (by simp)
      have he := hE E (by simp)
      have hds : ∀ F ∈ Ds, IsDyck F := fun F hF => hD F (by simp [hF])
      have hes : ∀ F ∈ Es, IsDyck F := fun F hF => hE F (by simp [hF])
      have heq : D ++ xU Ds = E ++ xU Es := by simpa only [MMN.xU_cons, List.cons.injEq, true_and] using h
      have hde : D = E := by
        cases Ds with
        | nil =>
          have : Es = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
          simpa [this, xU] using heq
        | cons D' Ds =>
          cases Es with
          | nil => simp at hl
          | cons E' Es =>
            have hl1 := dyck_boundary_length D E (D' ++ xU Ds) (xU (E' :: Es)) hd.1 he heq
            have hl2 := dyck_boundary_length E D (E' ++ xU Es) (xU (D' :: Ds)) he.1 hd heq.symm
            have hlen : D.length = E.length := by omega
            have hh := congrArg (List.take D.length) heq
            simpa [hlen] using hh
      subst E
      have hrest := List.append_cancel_left heq
      exact congrArg (D :: ·) (ih Es hds hes hrest (by simpa using hl))
theorem sym_of_cut (y : Finset (Fin n)) (hy : 2 * y.card < n) (c : Fin n)
    (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D)
    (h : (MMN.word y).rotate c.val = xU Ds) : (sym y).rotate c.val = symU Ds := by
  obtain ⟨hc1, hc0⟩ := MMN.unmatched_of_cut y hy c Ds hne hD h
  obtain ⟨Es, _, hE, h1, h0⟩ := MMN.cut_exists y hy c hc1 hc0
  have he : Es = Ds := xU_injective_dyck Es Ds hE hD (h1.symm.trans h)
  subst Es
  apply sym_eq_of_bits
  · rw [readBits_symU]
    exact (sym_word_rotate y c.val).trans h
  · rw [show zeroBits ((sym y).rotate c.val) = (zeroBits (sym y)).rotate c.val from
      List.map_rotate _ _ _, zeroBits_sym y hy, zeroBits_symU]
    exact h0
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
@[simp] theorem count_readBits (L : List Sym) : (readBits L).count true = ones L := by
  induction L with
  | nil => rfl
  | cons a L ih => cases a <;> simp [ih, Nat.add_comm]
@[simp] theorem count_word (x : Finset (Fin n)) : (MMN.word x).count true = x.card := by
  rw [← sym_word x]
  exact (count_readBits (sym x)).trans (ones_sym x)
theorem ht_count (L : List Bool) : ht L = 2 * (L.count true : ℤ) - L.length := by
  induction L with
  | nil => simp
  | cons b L ih => cases b <;> simp [ih] <;> omega
theorem sparse_of_cut (y : Finset (Fin n)) (r : ℕ) (Ds : List (List Bool))
    (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D)
    (h : (MMN.word y).rotate r = xU Ds) : 2 * y.card < n := by
  have hh := congrArg ht h
  rw [ht_count, MMN.ht_xU Ds hD] at hh
  have hc : ((MMN.word y).rotate r).count true = y.card := by
    exact (List.rotate_perm (MMN.word y) r).count_eq true |>.trans (count_word y)
  have hl : ((MMN.word y).rotate r).length = n := by simp [MMN.word]
  rw [hc, hl] at hh
  have hp : 0 < Ds.length := List.length_pos_iff.mpr hne
  omega
theorem sym_of_cut_nat (y : Finset (Fin n)) (r : ℕ)
    (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D)
    (h : (MMN.word y).rotate r = xU Ds) : (sym y).rotate r = symU Ds := by
  have hrw : (MMN.word y).rotate (r : Fin n).val = (MMN.word y).rotate r := by
    simpa only [Fin.val_natCast, MMN.word, List.length_ofFn] using List.rotate_mod (MMN.word y) r
  have hrs : (sym y).rotate (r : Fin n).val = (sym y).rotate r := by
    simpa only [Fin.val_natCast, sym_length] using List.rotate_mod (sym y) r
  rw [← hrs]
  exact sym_of_cut y (sparse_of_cut y r Ds hne hD h) (r : Fin n) Ds hne hD (hrw.trans h)
theorem exists_word (L : List Bool) (hl : L.length = n) : ∃ y : Finset (Fin n), MMN.word y = L := by
  classical
  let y : Finset (Fin n) := Finset.univ.filter fun j => L[j.val]'(by omega) = true
  refine ⟨y, ?_⟩
  apply List.ext_getElem (by simp [MMN.word, hl])
  intro j hj hj'
  simp only [MMN.word, List.getElem_ofFn, y, Finset.mem_filter, Finset.mem_univ, true_and]
  simp
theorem exists_word_rotate (L : List Bool) (hl : L.length = n) (r : ℕ) :
    ∃ y : Finset (Fin n), (MMN.word y).rotate r = L := by
  obtain ⟨y, hy⟩ := exists_word (L.rotate (n - r % n)) (by simpa using hl)
  refine ⟨y, ?_⟩
  rw [hy, ← List.rotate_mod _ r]
  simp only [List.length_rotate, hl]
  rw [List.rotate_rotate, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_neZero n)))]
  simpa only [← hl] using List.rotate_length L
theorem exists_sym_rotate_cut (L : List Sym) (hl : L.length = n) (r c : ℕ)
    (t : List Sym) (he : L.rotate c = .free :: t) (ht : Good t) :
    ∃ y : Finset (Fin n), (sym y).rotate r = L := by
  obtain ⟨y, hy⟩ := exists_word_rotate (readBits L) (by simpa [readBits] using hl) r
  obtain ⟨D, Ds, hd, hds, htD⟩ := good_blocks t ht
  have hcut : (MMN.word y).rotate (r + c) = xU (D :: Ds) := by
    rw [← List.rotate_rotate, hy]
    change ((L.map fun a => decide (a = .one)).rotate c) = _
    rw [← List.map_rotate, he]
    change readBits (.free :: t) = _
    rw [readBits_cons, htD]
    simp [MMN.xU_cons]
  have hs := sym_of_cut_nat y (r + c) (D :: Ds) (by simp) (by simpa using And.intro hd hds) hcut
  refine ⟨y, List.rotate_injective c ?_⟩
  dsimp only
  rw [List.rotate_rotate, hs, he, htD, symU_cons]
theorem exists_sym_rotate_good (L : List Sym) (hl : L.length = n) (r : ℕ)
    (hg : Good L) (hf : Sym.free ∈ L) : ∃ y : Finset (Fin n), (sym y).rotate r = L := by
  obtain ⟨A, B, he⟩ := List.mem_iff_append.mp hf
  subst L
  have hA := hg.sep A B rfl
  obtain ⟨hga, hgb⟩ := good_split A (.free :: B) hg hA
  exact exists_sym_rotate_cut _ hl r A.length (B ++ A)
    (by rw [List.rotate_append_length_eq]; rfl)
    (good_append B A ((good_free_cons _).mp hgb) hga)
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
@[local simp] private theorem MMNRulesExists_ls1 : type_of% @good_append := @good_append
@[local simp] private theorem MMNRulesExists_ls2 : type_of% @good_dk := @good_dk
@[local simp] private theorem MMNRulesExists_ls3 : type_of% @dyck_bb := @dyck_bb
@[local simp] private theorem MMNRulesExists_ls4 : type_of% @dyck_hill := @dyck_hill
@[local simp] private theorem MMNRulesExists_ls5 : type_of% @MMN.dyck_append := @MMN.dyck_append
private theorem good_ten : Good [.one, .zero] := good_dk [true, false] (dyck_hill [] dyck_nil)
private theorem len_dk (u : List Bool) : (dk u).length = u.length := by simp [dk]
private theorem exists_image1 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (hx : pat1 p x r u) :
    ∃ y : Finset (Fin n), (sym y).rotate r = img1 x u := by
  have hu := hx.2.1.1
  have he : 3 ≤ ell x := by unfold ell; omega
  have hl : (img1 x u).length = n := by
    have hh := congrArg List.length hx.2.2.1
    simp only [List.length_rotate, sym_length, List.length_append, len_dk,
      List.length_cons, List.length_nil, F, List.length_replicate] at hh
    simp only [img1, List.length_append, len_dk, List.length_cons, List.length_nil,
      F, List.length_replicate]
    omega
  let A := dk u ++ [.zero]
  let B := [.free] ++ F (ell x - 2) ++ [.one]
  have hi : img1 x u = A ++ .free :: B := by simp [dk_append, dk_cons, img1, A, B, List.append_assoc]
  apply exists_sym_rotate_cut _ hl r A.length (B ++ A)
  · rw [hi, List.rotate_append_length_eq]; rfl
  · have hh : B ++ A = [.free] ++ F (ell x - 2) ++ dk (true :: (u ++ [false])) := by
      simp [dk_append, dk_cons, A, B, List.append_assoc]
    rw [hh]
    exact (good_append _ _ (good_append _ _ good_free (good_F _)) (good_dk _ (dyck_hill _ hu)))
private theorem exists_image24 (x : Finset (Fin n)) (hn : 2 * x.card < n) (r a : ℕ)
    (t : List Sym) (v : Bool) (ha : 1 ≤ a)
    (hs : (sym x).rotate r = dk (bb a) ++ [.free, .free, .free] ++ t) :
    ∃ y : Finset (Fin n), (sym y).rotate r = [.free] ++ dk (bb (a - 1)) ++ [.free] ++ var3 v ++ t := by
  have ht : Good t := by
    have hh := good_tail x hn r (dk (bb a)) (.free :: .free :: t) (by simp)
      (by simpa [List.append_assoc] using hs)
    simpa using hh
  apply exists_sym_rotate_good
  · have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, len_dk,
      bb, List.length_replicate, List.length_cons, List.length_nil] at hh
    have hv : (var3 v).length = 3 := by cases v <;> rfl
    simp only [List.length_append, len_dk, bb, List.length_replicate,
      List.length_cons, List.length_nil, hv]
    omega
  · simp [ht]
  · simp
private theorem exists_image35 (x : Finset (Fin n)) (hn : 2 * x.card < n) (r a c : ℕ)
    (u w : List Bool) (t : List Sym) (ha : 1 ≤ a) (hu : IsDyck u) (hw : IsDyck w)
    (hs : (sym x).rotate r = dk u ++ dk (bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t) :
    ∃ y : Finset (Fin n), (sym y).rotate r = dk u ++ [.free] ++ dk (bb (a - 1)) ++ [.free] ++ F c ++
      dk (true :: (w ++ [false])) ++ t := by
  have ht : Good t := by
    apply good_tail x hn r (dk u ++ dk (bb a) ++ F c ++ [.free] ++ dk w) t
    · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hu) (good_dk _ (dyck_bb _))) (good_F _)) good_free) (good_dk _ hw))
    · simpa only [List.append_assoc, List.singleton_append] using hs
  apply exists_sym_rotate_good
  · have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, len_dk,
      bb, F, List.length_replicate, List.length_cons, List.length_nil] at hh
    simp only [List.length_append, len_dk, bb, F, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hu) good_free) (good_dk _ (dyck_bb _))) good_free) (good_F _)) (good_dk _ (dyck_hill _ hw))) ht)
  · simp
private theorem exists_image6 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r b : ℕ) (w : List Bool) (t : List Sym) (hx : pat6 p x r b w t) :
    ∃ y : Finset (Fin n), (sym y).rotate r = img6 b w t := by
  obtain ⟨hr, hb, hs, hp, hw, htf, hv, hbv⟩ := hx
  have ht : Good t := by
    apply good_tail x (by omega) r (dk (bb b) ++ [.one, .zero] ++ [.free] ++ dk w) t
    · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ (dyck_bb _)) good_ten) good_free) (good_dk _ hw.1))
    · simpa [dk_bb_pos b hb, List.append_assoc] using hs
  have hi : img6 b w t = [.free] ++ dk (bb (b - 1)) ++ [.free] ++
      dk ([true, false] ++ (true :: (w ++ [false]))) ++ t := by
    simp [dk_append, dk_cons, img6, dk_bb, List.append_assoc]
  rw [hi]
  apply exists_sym_rotate_good
  · have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, List.length_cons,
      List.length_nil, O, Z, List.length_replicate, len_dk] at hh
    simp only [List.length_append, List.length_cons, List.length_nil, len_dk,
      bb, List.length_replicate]
    omega
  · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ good_free (good_dk _ (dyck_bb _))) good_free) (good_dk _ (MMN.dyck_append (dyck_hill [] dyck_nil) (dyck_hill _ hw.1)))) ht)
  · simp
private theorem exists_image7 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r c b e : ℕ) (w : List Bool) (t : List Sym) (hx : pat7 p x r c b e w t) :
    ∃ y : Finset (Fin n), (sym y).rotate r = img7 c b e w t := by
  obtain ⟨hr, hs, hp, hw, hv, hb, hbc⟩ := hx
  have ht : Good t := by
    apply good_tail x (by omega) r
      ([.one, .zero] ++ F c ++ [.free] ++ dk (bb b) ++ F e ++ [.free] ++ dk w) t
    · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ good_ten (good_F _)) good_free) (good_dk _ (dyck_bb _))) (good_F _)) good_free) (good_dk _ hw.1))
    · simpa [dk_bb, List.append_assoc] using hs
  have hi : img7 c b e w t = [.free, .free] ++ F c ++ [.free] ++ dk (bb b) ++ F e ++
      dk (true :: (w ++ [false])) ++ t := by
    simp [dk_append, dk_cons, img7, dk_bb, List.append_assoc]
  rw [hi]
  apply exists_sym_rotate_good
  · have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, List.length_cons,
      List.length_nil, O, Z, F, List.length_replicate, len_dk] at hh
    simp only [List.length_append, List.length_cons, List.length_nil, len_dk,
      bb, F, List.length_replicate]
    omega
  · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ good_free good_free) (good_F _)) good_free) (good_dk _ (dyck_bb _))) (good_F _)) (good_dk _ (dyck_hill _ hw.1))) ht)
  · simp
private theorem exists_image8 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (c b e : ℕ) (hx : pat8 p x r u c b e) :
    ∃ y : Finset (Fin n), (sym y).rotate r = img8 u c b e := by
  obtain ⟨hr, hu, hb, hs, hp, hv, hbv, hbc⟩ := hx
  have hl : (img8 u c b e).length = n := by
    have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, List.length_cons,
      List.length_nil, O, Z, F, List.length_replicate, len_dk] at hh
    simp only [img8, List.length_append, List.length_cons, List.length_nil, len_dk,
      O, Z, F, List.length_replicate]
    omega
  let A := dk u ++ [.one, .zero, .zero] ++ F c
  let B := dk (bb (b - 1)) ++ [.free] ++ F e ++ [.one]
  have hi : img8 u c b e = A ++ .free :: B := by
    simp [dk_append, dk_cons, img8, A, B, dk_bb, List.append_assoc]
  apply exists_sym_rotate_cut _ hl r A.length (B ++ A)
  · rw [hi, List.rotate_append_length_eq]; rfl
  · have hh : B ++ A = dk (bb (b - 1)) ++ [.free] ++ F e ++
        dk (true :: ((u ++ [true, false]) ++ [false])) ++ F c := by
      simp [dk_append, dk_cons, A, B, List.append_assoc]
    rw [hh]
    exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ (dyck_bb _)) good_free) (good_F _)) (good_dk _ (dyck_hill _ (MMN.dyck_append hu.1 (dyck_hill [] dyck_nil))))) (good_F _))
private theorem exists_image9 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (c e : ℕ) (hx : pat9 p x r u c e) :
    ∃ y : Finset (Fin n), (sym y).rotate r = img9 u c e := by
  obtain ⟨hr, hu, hs, hp, hv, h3⟩ := hx
  have hi : img9 u c e = dk u ++ [.free, .free] ++ F c ++ [.one, .zero] ++ [.free] ++
      [.one, .zero] ++ F e ++ [.free] := by simp [img9, List.append_assoc]
  rw [hi]
  apply exists_sym_rotate_good
  · have hh := congrArg List.length hs
    simp only [List.length_rotate, sym_length, List.length_append, List.length_cons,
      List.length_nil, F, List.length_replicate, len_dk] at hh
    simp only [List.length_append, List.length_cons, List.length_nil, len_dk,
      F, List.length_replicate]
    omega
  · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hu.1) (good_append _ _ good_free good_free)) (good_F _)) good_ten) good_free) good_ten) (good_F _)) good_free)
  · simp
theorem rule_exists (i : ℕ) (v : Bool) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : Pat i p x) : ∃ y, Rel i v p x y := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp only [Pat, Rel] at hx ⊢
  · obtain ⟨r, u, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image1 p x hn r u hx
    exact ⟨y, r, u, hx, hy⟩
  · obtain ⟨r, a, t, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image24 x (by omega) r a t v hx.2.1
      (by simpa [dk_bb_pos a hx.2.1, F, List.append_assoc] using hx.2.2.1)
    refine ⟨y, r, a, t, hx, ?_⟩
    simpa [img2, dk_bb, List.append_assoc] using hy
  · obtain ⟨r, a, c, w, t, hx⟩ := hx
    have hpat := hx
    obtain ⟨_, ha, hs, _, _, _, _, hw⟩ := hx
    obtain ⟨y, hy⟩ := exists_image35 x (by omega) r a c [] w t ha dyck_nil hw.1
      (by simpa [dk_bb_pos a ha, List.append_assoc] using hs)
    refine ⟨y, r, a, c, w, t, hpat, ?_⟩
    simpa [dk_append, dk_cons, img3, dk_bb, List.append_assoc] using hy
  · obtain ⟨r, a, c, t, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image24 x (by omega) r a (F c ++ t) v hx.2.1
      (by simpa [dk_bb_pos a hx.2.1, F, List.append_assoc] using hx.2.2.1)
    refine ⟨y, r, a, c, t, hx, ?_⟩
    simpa [img4, dk_bb, List.append_assoc] using hy
  · obtain ⟨r, u, a, c, w, t, hx⟩ := hx
    have hpat := hx
    obtain ⟨_, hu, ha, hs, _, hw, _⟩ := hx
    obtain ⟨y, hy⟩ := exists_image35 x (by omega) r a c u w t ha hu hw.1
      (by simpa [dk_bb_pos a ha, List.append_assoc] using hs)
    refine ⟨y, r, u, a, c, w, t, hpat, ?_⟩
    simpa [dk_append, dk_cons, img5, dk_bb, List.append_assoc] using hy
  · obtain ⟨r, b, w, t, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image6 p x hn r b w t hx
    exact ⟨y, r, b, w, t, hx, hy⟩
  · obtain ⟨r, c, b, e, w, t, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image7 p x hn r c b e w t hx
    exact ⟨y, r, c, b, e, w, t, hx, hy⟩
  · obtain ⟨r, u, c, b, e, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image8 p x hn r u c b e hx
    exact ⟨y, r, u, c, b, e, hx, hy⟩
  · obtain ⟨r, u, c, e, hx⟩ := hx
    obtain ⟨y, hy⟩ := exists_image9 p x hn r u c e hx
    exact ⟨y, r, u, c, e, hx, hy⟩
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
@[local simp] private theorem MMNRulesSwap_ls1 : type_of% @good_append := @good_append
@[local simp] private theorem MMNRulesSwap_ls2 : type_of% @good_dk := @good_dk
@[local simp] private theorem MMNRulesSwap_ls3 : type_of% @dyck_bb := @dyck_bb
@[local simp] private theorem MMNRulesSwap_ls4 : type_of% @dyck_hill := @dyck_hill
theorem Q_swap_hills (x y : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ)
    (A d B w : List Bool) (C t : List Sym)
    (hA : IsDyck A) (hd : IsDyck d) (hB : IsDyck B) (hw : IsDyck w) (hC : Good C)
    (hs : (sym x).rotate r = dk A ++ dk (true :: (d ++ [false])) ++ dk B ++ C ++ [.free] ++
      dk w ++ [.free] ++ t)
    (hi : (sym y).rotate r = dk A ++ [.free] ++ dk d ++ [.free] ++ dk B ++ C ++
      dk (true :: (w ++ [false])) ++ t) :
    ∀ s, Q s (MMN.word y) + (if s ≤ hgt d then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
  have ht : Good t := by
    apply good_tail x hx r
      (dk A ++ dk (true :: (d ++ [false])) ++ dk B ++ C ++ [.free] ++ dk w) t
    · exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC) good_free) (good_dk _ hw))
    · simpa only [List.append_assoc, List.singleton_append] using hs
  have hgs : Good (dk A ++ dk (true :: (d ++ [false])) ++ dk B ++ C ++ [.free] ++
      dk w ++ [.free] ++ t) := by exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC) good_free) (good_dk _ hw)) good_free) ht)
  have hgi : Good (dk A ++ [.free] ++ dk d ++ [.free] ++ dk B ++ C ++
      dk (true :: (w ++ [false])) ++ t) := by exact (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)) good_free) (good_dk _ hB)) hC) (good_dk _ (dyck_hill _ hw))) ht)
  intro s
  rw [Q_of_symbols y r _ hi hgi (by simp) s, Q_of_symbols x r _ hs hgs (by simp) s]
  simp only [SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC) good_free) (good_dk _ hw)) good_free),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC) good_free) (good_dk _ hw)),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC) good_free),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)) hC),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))) (good_dk _ hB)),
    SQ_append s _ _ (good_append _ _ (good_dk _ hA) (good_dk _ (dyck_hill _ hd))),
    SQ_append s _ _ (good_dk _ hA),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)) good_free) (good_dk _ hB)) hC) (good_dk _ (dyck_hill _ hw))),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)) good_free) (good_dk _ hB)) hC),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)) good_free) (good_dk _ hB)),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)) good_free),
    SQ_append s _ _ (good_append _ _ (good_append _ _ (good_dk _ hA) good_free) (good_dk _ hd)),
    SQ_append s _ _ (good_append _ _ (good_dk _ hA) good_free),
    SQ_append s _ _ (good_dk _ hA), SQ_dk, SQ_free_cons, SQ_nil]
  rw [MMN.bq_hill hd s, MMN.bq_hill hw s]
  simp only [hillOn_iff d hd s, hillOn_iff w hw s]
  omega
theorem Q_rule3 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat3 p x r a c w t)
    (hy : (sym y).rotate r = img3 a c w t) :
    ∀ s, Q s (MMN.word y) + (if s ≤ a - 1 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx
  have hQ := Q_swap_hills x y (by omega) r [] (bb (a - 1)) [] w (F c) t
    dyck_nil (dyck_bb _) dyck_nil hw.1 (good_F c)
    (by simpa [← bb_hill a ha, dk_bb_pos a ha, dk_append, dk_cons, List.append_assoc] using hs)
    (by simpa [img3, dk_bb, dk_append, dk_cons, List.append_assoc] using hy)
  simpa only [height_bb] using hQ
theorem Q_rule5 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym)
    (hx : pat5 p x r u a c w t) (hy : (sym y).rotate r = img5 u a c w t) :
    ∀ s, Q s (MMN.word y) + (if s ≤ a - 1 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, hu, ha, hs, hp, hw, rest⟩ := hx
  have hQ := Q_swap_hills x y (by omega) r u (bb (a - 1)) [] w (F c) t
    hu (dyck_bb _) dyck_nil hw.1 (good_F c)
    (by simpa [← bb_hill a ha, dk_bb_pos a ha, dk_append, dk_cons, List.append_assoc] using hs)
    (by simpa [img5, dk_bb, dk_append, dk_cons, List.append_assoc] using hy)
  simpa only [height_bb] using hQ
theorem Q_rule6 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r b : ℕ) (w : List Bool) (t : List Sym) (hx : pat6 p x r b w t)
    (hy : (sym y).rotate r = img6 b w t) :
    ∀ s, Q s (MMN.word y) + (if s ≤ b - 1 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, hb, hs, hp, hw, rest⟩ := hx
  have hQ := Q_swap_hills x y (by omega) r [] (bb (b - 1)) [true, false] w [] t
    dyck_nil (dyck_bb _) (dyck_hill [] dyck_nil) hw.1 good_nil
    (by simpa [← bb_hill b hb, dk_bb_pos b hb, dk_append, dk_cons, List.append_assoc] using hs)
    (by simpa [img6, dk_bb, dk_append, dk_cons, List.append_assoc] using hy)
  simpa only [height_bb] using hQ
theorem Q_rule7 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r c b e : ℕ) (w : List Bool) (t : List Sym) (hx : pat7 p x r c b e w t)
    (hy : (sym y).rotate r = img7 c b e w t) :
    ∀ s, Q s (MMN.word y) + (if s ≤ 0 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
  obtain ⟨hr, hs, hp, hw, rest⟩ := hx
  have hQ := Q_swap_hills x y (by omega) r [] [] [] w (F c ++ [.free] ++ dk (bb b) ++ F e) t
    dyck_nil dyck_nil dyck_nil hw.1 (good_append _ _ (good_append _ _ (good_append _ _ (good_F c) good_free) (good_dk _ (dyck_bb b))) (good_F e))
    (by simpa [dk_bb, dk_append, dk_cons, List.append_assoc] using hs)
    (by simpa [img7, dk_bb, dk_append, dk_cons, List.append_assoc] using hy)
  have hh : hgt [] = 0 := height_bb 0
  simpa only [hh] using hQ
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem Q_source_block (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ)
    (P : List Sym) (w : List Bool) (t : List Sym) (hP : Good P) (hw : IsDyck w)
    (hs : (sym x).rotate r = P ++ [.free] ++ dk w ++ [.free] ++ t) :
    Good t ∧ ∀ s, Q s (MMN.word x) = SQ s P + MMN.bq s w + SQ s t := by
  have hP1 := good_append _ _ hP good_free
  have hP2 := good_append _ _ hP1 (good_dk w hw)
  have hP3 := good_append _ _ hP2 good_free
  have ht : Good t := good_tail x hx r _ t hP2 (by simpa [List.append_assoc] using hs)
  refine ⟨ht, ?_⟩
  intro s
  rw [Q_of_symbols x r _ hs (good_append _ _ hP3 ht) (by simp) s]
  rw [SQ_append _ _ _ hP3, SQ_append _ _ _ hP2, SQ_append _ _ _ hP1, SQ_append _ _ _ hP]
  simp [SQ_dk]
theorem source3 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat3 p x r a c w t) :
    Good t ∧ ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb a) + SQ s t := by
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk (bb a) ++ F c) w t
    (good_append _ _ (good_dk _ (dyck_bb a)) (good_F c)) hw.1
    (by simpa [dk_bb_pos a ha, List.append_assoc] using hs)
  refine ⟨ht, fun s => ?_⟩
  rw [hQ, SQ_append _ _ _ (good_dk _ (dyck_bb a))]
  simp only [SQ_dk, SQ_F]
  omega
theorem source5 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym)
    (hx : pat5 p x r u a c w t) :
    Good t ∧ ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s u + MMN.bq s (bb a) + SQ s t := by
  obtain ⟨hr, hu, ha, hs, hp, hw, rest⟩ := hx
  have hP := good_append _ _ (good_dk _ hu) (good_dk _ (dyck_bb a))
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk u ++ dk (bb a) ++ F c) w t
    (good_append _ _ hP (good_F c)) hw.1
    (by simpa [dk_bb_pos a ha, List.append_assoc] using hs)
  refine ⟨ht, fun s => ?_⟩
  rw [hQ, SQ_append _ _ _ hP, SQ_append _ _ _ (good_dk _ hu)]
  simp only [SQ_dk, SQ_F]
  omega
theorem source6 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r b : ℕ) (w : List Bool) (t : List Sym) (hx : pat6 p x r b w t) :
    Good t ∧ ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb b) + MMN.bq s (bb 1) + SQ s t := by
  obtain ⟨hr, hb, hs, hp, hw, rest⟩ := hx
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk (bb b) ++ dk (bb 1)) w t
    (good_append _ _ (good_dk _ (dyck_bb b)) (good_dk _ (dyck_bb 1))) hw.1
    (by simpa only [dk_bb_pos b hb, show dk (bb 1) = [.one, .zero] by simp [dk, bb],
      List.append_assoc, List.cons_append, List.nil_append] using hs)
  refine ⟨ht, fun s => ?_⟩
  rw [hQ, SQ_append _ _ _ (good_dk _ (dyck_bb b))]
  simp only [SQ_dk]
  omega
theorem source7 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r c b e : ℕ) (w : List Bool) (t : List Sym) (hx : pat7 p x r c b e w t) :
    Good t ∧ ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb b) + MMN.bq s (bb 1) + SQ s t := by
  obtain ⟨hr, hs, hp, hw, rest⟩ := hx
  have h1 := good_dk (bb 1) (dyck_bb 1)
  have h2 := good_append _ _ h1 (good_F c)
  have h3 := good_append _ _ h2 good_free
  have h4 := good_append _ _ h3 (good_dk _ (dyck_bb b))
  obtain ⟨ht, hQ⟩ := Q_source_block x (by omega) r (dk (bb 1) ++ F c ++ [.free] ++ dk (bb b) ++ F e) w t
    (good_append _ _ h4 (good_F e)) hw.1
    (by simpa [dk_bb, O, Z, List.append_assoc] using hs)
  refine ⟨ht, fun s => ?_⟩
  rw [hQ, SQ_append _ _ _ h4, SQ_append _ _ _ h3, SQ_append _ _ _ h2, SQ_append _ _ _ h1]
  simp only [SQ_dk, SQ_F, SQ_free_cons, SQ_nil]
  omega
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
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
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem asc_mem (V : List ℕ) (v : ℕ) : v ∈ asc V ↔ v ∈ V := by simp [asc]
theorem vv_min_le_mem (x : Finset (Fin n)) (hx : 2 * x.card < n) (hnu : 0 < nuV x)
    (v : ℕ) (hv : v ∈ Vl (MMN.word x)) : vv x 1 ≤ v := by
  have he := asc_vv x hx 0 hnu
  have hm := (asc_mem _ _).mpr hv
  have hp : (asc (Vl (MMN.word x))).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  cases hh : asc (Vl (MMN.word x)) with
  | nil => simp [hh] at hm
  | cons a as =>
    rw [hh] at he hp hm
    simp only [List.getD_cons_zero, Nat.zero_add] at he
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have hh := (List.pairwise_cons.mp hp).1 v hm
      omega
theorem gap_below_min (x : Finset (Fin n)) (hx : 2 * x.card < n) (hnu : 0 < nuV x)
    (s : ℕ) (hs : s < vv x 1) : gap (MMN.word x) s = nuV x := by
  rw [← Vl_count_gt _ (gap_antitone x hx)]
  have hh : (Vl (MMN.word x)).countP (fun v => decide (s < v)) = (Vl (MMN.word x)).length := by
    apply List.countP_eq_length.mpr
    intro v hv
    simp only [decide_eq_true_eq]
    have := vv_min_le_mem x hx hnu v hv
    omega
  simpa only [Vl_length, nuV] using hh
theorem gap_before_third (x : Finset (Fin n)) (hx : 2 * x.card < n) (hv : V23 x) :
    gap (MMN.word x) (vv x 3 - 1) + 2 = nuV x := by
  have hn := hv.1
  have hlen : (asc (Vl (MMN.word x))).length = nuV x := by simp [asc, nuV]
  have h2 := asc_vv x hx 1 (by omega)
  have h3 := asc_vv x hx 2 (by omega)
  have hp : (asc (Vl (MMN.word x))).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have hc := List.Perm.countP_eq (fun v => decide (vv x 3 - 1 < v))
    (List.mergeSort_perm (Vl (MMN.word x)) (fun a b => decide (a ≤ b)))
  change (asc (Vl (MMN.word x))).countP _ = _ at hc
  cases he : asc (Vl (MMN.word x)) with
  | nil => simp [he] at hlen; omega
  | cons a as =>
    cases as with
    | nil => simp [he] at hlen; omega
    | cons b bs =>
      cases bs with
      | nil => simp [he] at hlen; omega
      | cons c cs =>
        simp only [he, List.getD_cons_succ, List.getD_cons_zero] at h2 h3
        change b = vv x 2 at h2
        change c = vv x 3 at h3
        rw [he] at hp hlen hc
        have hab : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
        have hct : ∀ d ∈ cs, c ≤ d := (List.pairwise_cons.mp
          (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1
        have hbc : b < c := by simpa [← h2, ← h3] using hv.2
        have hfilter : cs.countP (fun v => decide (vv x 3 - 1 < v)) = cs.length := by
          apply List.countP_eq_length.mpr
          intro v hm
          have := hct v hm
          simp only [decide_eq_true_eq]
          omega
        have ha0 : ¬ (vv x 3 - 1 < a) := by omega
        have hb0 : ¬ (vv x 3 - 1 < b) := by omega
        have hc1 : vv x 3 - 1 < c := by omega
        simp only [List.countP_cons, ha0, hb0, hc1, decide_false, decide_true,
          Bool.false_eq_true, Bool.true_eq, ↓reduceIte, hfilter] at hc
        rw [Vl_count_gt _ (gap_antitone x hx)] at hc
        simp only [List.length_cons] at hlen
        omega
theorem gap_add_formula (x : Finset (Fin n)) (A B : List Sym)
    (hQ : ∀ s, Q s (MMN.word x) = SQ s A + SQ s B) (s : ℕ) :
    gap (MMN.word x) s = SG s A + SG s B := by
  have ha := SQ_step_le s A
  have hb := SQ_step_le s B
  simp only [gap, hQ, SG]
  omega
theorem height_at_least_min (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (w : List Bool) (hw : Dp w) (R : List Sym) (hR : Good R)
    (hQ : ∀ s, Q s (MMN.word x) = MMN.bq s w + SQ s R) : vv x 1 ≤ hgt w := by
  have hg (s : ℕ) : gap (MMN.word x) s = SG s (dk w) + SG s R :=
    gap_add_formula x (dk w) R (by simpa only [SQ_dk] using hQ) s
  have hp : 0 < SG 0 (dk w) := by simpa only [SG, SQ_dk] using bq_first_drop w hw
  have hnu : 0 < nuV x := by have := hg 0; change 0 < gap (MMN.word x) 0; omega
  by_contra hh
  have hsmall := gap_below_min x hx hnu (hgt w) (by omega)
  have hz : SG (hgt w) (dk w) = 0 := by
    simp only [SG, SQ_dk, bq_zero_of_height_le w hw.1 (hgt w) le_rfl, Nat.zero_sub]
  have hm := SG_antitone R hR (show 0 ≤ hgt w by omega)
  change SG (hgt w) R ≤ SG 0 R at hm
  have h0 := hg 0
  have h1 := hg (hgt w)
  change gap (MMN.word x) (hgt w) = gap (MMN.word x) 0 at hsmall
  omega
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem part3 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r a c : ℕ)
    (w : List Bool) (t : List Sym) (hx : pat3 p x r a c w t) (hy : (sym y).rotate r = img3 a c w t) :
    PLT (psiX x) (psiX y) := by
  have hc := rule_card 3 false p x y hn ⟨r, a, c, w, t, hx, hy⟩
  have hQ := Q_rule3 p x y hn r a c w t hx hy
  obtain ⟨ht, hsrc⟩ := source3 p x hn r a c w t hx
  obtain ⟨hr, ha, hs, hp, hav, heven, hct, hw⟩ := hx
  have hheight := height_at_least_min x (by omega) w hw (dk (bb a) ++ t)
    (good_append _ _ (good_dk _ (dyck_bb a)) ht)
    (by intro s; rw [SQ_append _ _ _ (good_dk _ (dyck_bb a)), SQ_dk];
        simpa only [Nat.add_assoc] using hsrc s)
  apply increase_of_counts x y (by omega) (by omega) (a - 1) (hgt w) (by omega) hQ
theorem part5_increase (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym)
    (hx : pat5 p x r u a c w t) (hy : (sym y).rotate r = img5 u a c w t) :
    PLT (psiX x) (psiX y) := by
  have hc := rule_card 5 false p x y hn ⟨r, u, a, c, w, t, hx, hy⟩
  have hQ := Q_rule5 p x y hn r u a c w t hx hy
  obtain ⟨ht, hsrc⟩ := source5 p x hn r u a c w t hx
  obtain ⟨hr, hu, ha, hs, hp, hw, htf, hav, rest⟩ := hx
  have hR := good_append _ _ (good_dk _ hu) (good_dk _ (dyck_bb a))
  have hheight := height_at_least_min x (by omega) w hw (dk u ++ dk (bb a) ++ t)
    (good_append _ _ hR ht)
    (by intro s; rw [SQ_append _ _ _ hR, SQ_append _ _ _ (good_dk _ hu), SQ_dk, SQ_dk];
        simpa only [Nat.add_assoc] using hsrc s)
  exact increase_of_counts x y (by omega) (by omega) (a - 1) (hgt w) (by omega) hQ
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
@[simp] theorem SG_bb (s a : ℕ) : SG s (dk (bb a)) = if s < a then 1 else 0 := by
  simp only [SG, SQ_dk, bq_bb]
  split_ifs <;> omega
theorem vv2_pos (x : Finset (Fin n)) (hx : 2 * x.card < n) (hv : V23 x) : 0 < vv x 2 := by
  have hn := hv.1
  have he := asc_vv x hx 1 (by omega)
  have hl : 1 < (asc (Vl (MMN.word x))).length := by simp [asc, nuV] at *; omega
  have hm : (asc (Vl (MMN.word x))).getD 1 0 ∈ Vl (MMN.word x) := by
    apply (asc_mem _ _).mp
    rw [List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  rw [he] at hm
  exact Vl_positive x hx _ hm
theorem height_at_least_third (x : Finset (Fin n)) (hx : 2 * x.card < n) (hv : V23 x)
    (b : ℕ) (hb : b = vv x 2) (w : List Bool) (hw : Dp w) (R : List Sym) (hR : Good R)
    (hQ : ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb b) + MMN.bq s (bb 1) + SQ s R) :
    vv x 3 ≤ hgt w := by
  have hp : 0 < b := by rw [hb]; exact vv2_pos x hx hv
  have hB := good_append _ _ (good_dk _ (dyck_bb b)) (good_dk _ (dyck_bb 1))
  have hg (s : ℕ) : gap (MMN.word x) s =
      SG s (dk w) + SG s (dk (bb b)) + SG s (dk (bb 1)) + SG s R := by
    have hh := gap_add_formula x (dk w) (dk (bb b) ++ dk (bb 1) ++ R)
      (by intro s; rw [SQ_append _ _ _ hB, SQ_append _ _ _ (good_dk _ (dyck_bb b))];
          simpa only [SQ_dk, Nat.add_assoc] using hQ s) s
    rw [SG_append _ _ _ hB, SG_append _ _ _ (good_dk _ (dyck_bb b))] at hh
    simpa only [Nat.add_assoc] using hh
  by_contra hlt
  let s := vv x 3 - 1
  have hs : hgt w ≤ s := by dsimp [s]; omega
  have hsb : b ≤ s := by have := hv.2; dsimp [s]; omega
  have hs1 : 1 ≤ s := by omega
  have hwz : SG s (dk w) = 0 := by
    simp only [SG, SQ_dk, bq_zero_of_height_le w hw.1 s hs, Nat.zero_sub]
  have hwpos : 0 < SG 0 (dk w) := by simpa only [SG, SQ_dk] using bq_first_drop w hw
  have hm := SG_antitone R hR (Nat.zero_le s)
  change SG s R ≤ SG 0 R at hm
  have hg0 := hg 0
  have hgs := hg s
  simp only [SG_bb, Nat.zero_lt_one, hp, ↓reduceIte] at hg0
  simp only [hwz, SG_bb, show ¬ s < b by omega, show ¬ s < 1 by omega, ↓reduceIte] at hgs
  have ht := gap_before_third x hx hv
  change gap (MMN.word x) s + 2 = gap (MMN.word x) 0 at ht
  omega
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem height_append (u w : List Bool) (hu : IsDyck u) (hw : IsDyck w) :
    hgt (u ++ w) = max (hgt u) (hgt w) := by
  have hh (s : ℕ) : MMN.hillOn (u ++ w) s ↔ MMN.hillOn u s ∨ MMN.hillOn w s := by
    simp only [MMN.hillOn, MMN.iterate_r10_append hu hw, ne_eq, List.append_eq_nil_iff,
      not_and_or]
    tauto
  have he (s : ℕ) : s ≤ hgt (u ++ w) ↔ s ≤ hgt u ∨ s ≤ hgt w := by
    simpa only [hillOn_iff (u ++ w) (MMN.dyck_append hu hw), hillOn_iff u hu, hillOn_iff w hw] using hh s
  have h0 := (he (hgt (u ++ w))).mp le_rfl
  have h1 := (he (hgt u)).mpr (Or.inl le_rfl)
  have h2 := (he (hgt w)).mpr (Or.inr le_rfl)
  omega
theorem source8 (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (c b e : ℕ) (hx : pat8 p x r u c b e) :
    ∀ s, Q s (MMN.word x) = MMN.bq s u + MMN.bq s (bb b) + MMN.bq s (bb 1) + SQ s [] := by
  obtain ⟨hr, hu, hb, hs, hp, rest⟩ := hx
  let S := dk u ++ dk (bb 1) ++ [.free] ++ F c ++ dk (bb b) ++ F e ++ [.free]
  have hS : (sym x).rotate r = S := by
    simpa only [S, dk_bb_pos b hb, show dk (bb 1) = [.one, .zero] by simp [dk, bb],
      List.append_assoc, List.cons_append, List.nil_append] using hs
  have g1 := good_dk u hu.1
  have g2 := good_append _ _ g1 (good_dk _ (dyck_bb 1))
  have g3 := good_append _ _ g2 good_free
  have g4 := good_append _ _ g3 (good_F c)
  have g5 := good_append _ _ g4 (good_dk _ (dyck_bb b))
  have g6 := good_append _ _ g5 (good_F e)
  have g7 : Good S := good_append _ _ g6 good_free
  intro s
  rw [Q_of_symbols x r S hS g7 (by simp [S]) s]
  dsimp only [S]
  rw [SQ_append _ _ _ g6, SQ_append _ _ _ g5, SQ_append _ _ _ g4,
    SQ_append _ _ _ g3, SQ_append _ _ _ g2, SQ_append _ _ _ g1]
  simp only [SQ_dk, SQ_F, SQ_free_cons, SQ_nil]
  omega
theorem Q_rule8 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (r : ℕ) (u : List Bool) (c b e : ℕ) (hx : pat8 p x r u c b e)
    (hy : (sym y).rotate r = img8 u c b e) :
    ∀ s, Q s (MMN.word y) + (if s ≤ b - 1 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt u then 1 else 0) := by
  have hsrc := source8 p x hn r u c b e hx
  obtain ⟨hr, hu, hb, hs, hp, rest⟩ := hx
  let A := dk u ++ [.one, .zero, .zero] ++ F c ++ [.free] ++ dk (bb (b - 1)) ++ [.free] ++ F e
  let T := dk (true :: ((u ++ bb 1) ++ [false])) ++ F c ++ [.free] ++ dk (bb (b - 1)) ++ [.free] ++ F e
  have hi : img8 u c b e = A ++ [.one] := by simp [img8, A, dk_bb, List.append_assoc]
  have ht : [.one] ++ A = T := by simp [A, T, dk_append, dk_cons, dk, bb, List.append_assoc]
  have hty : (sym y).rotate (r + A.length) = T := by
    rw [← List.rotate_rotate, hy, hi, List.rotate_append_length_eq, ht]
  have hu1 := MMN.dyck_append hu.1 (dyck_bb 1)
  have g1 := good_dk _ (dyck_hill _ hu1)
  have g2 := good_append _ _ g1 (good_F c)
  have g3 := good_append _ _ g2 good_free
  have g4 := good_append _ _ g3 (good_dk _ (dyck_bb (b - 1)))
  have g5 := good_append _ _ g4 good_free
  have g6 : Good T := good_append _ _ g5 (good_F e)
  have hh : hgt (u ++ bb 1) = hgt u := by
    rw [height_append u (bb 1) hu.1 (dyck_bb 1), height_bb]
    have := height_pos u hu
    omega
  intro s
  rw [Q_of_symbols y _ T hty g6 (by simp [T]) s, hsrc s]
  dsimp only [T]
  rw [SQ_append _ _ _ g5, SQ_append _ _ _ g4, SQ_append _ _ _ g3,
    SQ_append _ _ _ g2, SQ_append _ _ _ g1]
  simp only [SQ_dk, SQ_F, SQ_free_cons, SQ_nil]
  rw [MMN.bq_hill hu1 s, MMN.bq_append hu.1 (dyck_bb 1) s]
  simp only [hillOn_iff _ hu1 s, hh, bq_bb]
  split_ifs <;> omega
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem part678 (i : ℕ) (hi : i = 6 ∨ i = 7 ∨ i = 8) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : Rel i false p x y) :
    Gap2 x.card (psiX x) (psiX y) := by
  have hc := rule_card i false p x y hn h
  rcases hi with rfl | rfl | rfl
  · obtain ⟨r, b, w, t, hx, hy⟩ := h
    have hQ := Q_rule6 p x y hn r b w t hx hy
    obtain ⟨ht, hsrc⟩ := source6 p x hn r b w t hx
    obtain ⟨hr, hb, hs, hp, hw, htf, hv, hbv⟩ := hx
    have hh := height_at_least_third x (by omega) hv b hbv w hw t ht hsrc
    exact gap_of_counts x y (by omega) (by omega) hv (b - 1) (hgt w) (by omega) hh hQ
  · obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
    have hQ := Q_rule7 p x y hn r c b e w t hx hy
    obtain ⟨ht, hsrc⟩ := source7 p x hn r c b e w t hx
    obtain ⟨hr, hs, hp, hw, hv, hbv, hbc⟩ := hx
    have hh := height_at_least_third x (by omega) hv b hbv w hw t ht hsrc
    have hb := vv2_pos x (by omega) hv
    exact gap_of_counts x y (by omega) (by omega) hv 0 (hgt w) (by omega) hh hQ
  · obtain ⟨r, u, c, b, e, hx, hy⟩ := h
    have hQ := Q_rule8 p x y hn r u c b e hx hy
    have hsrc := source8 p x hn r u c b e hx
    obtain ⟨hr, hu, hb, hs, hp, hv, hbv, hbc⟩ := hx
    have hh := height_at_least_third x (by omega) hv b hbv u hu [] good_nil hsrc
    exact gap_of_counts x y (by omega) (by omega) hv (b - 1) (hgt u) (by omega) hh hQ
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
theorem zero_loss_count : ∀ L : List Bool, L.getLast? ≠ some true →
    (r10 L).count true = L.count true → L.count true = 0
  | [], _, _ => by simp
  | [true], hl, _ => by simp at hl
  | false :: L, hl, he => by
    have ht : L.getLast? ≠ some true := by cases L <;> simpa using hl
    have hc : (r10 L).count true = L.count true := by simpa using he
    simpa using zero_loss_count L ht hc
  | true :: false :: L, _, he => by
    have hh := count_r10_le L
    simp only [r10_tf, List.count_cons] at he
    simp at he
    omega
  | true :: true :: L, hl, he => by
    have ht : (true :: L).getLast? ≠ some true := by simpa using hl
    have hc : (r10 (true :: L)).count true = (true :: L).count true := by
      simpa only [r10_tt, List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.add_right_cancel_iff] using he
    have hh := zero_loss_count (true :: L) ht hc
    simp at hh
theorem eq_falses_of_count_zero (L : List Bool) (h : L.count true = 0) :
    L = List.replicate L.length false := by
  induction L with
  | nil => simp
  | cons b L ih =>
    cases b with
    | false =>
      have hz : L.count true = 0 := by simpa using h
      rw [List.length_cons, List.replicate_succ, ← ih hz]
    | true => simp at h
theorem initial_true_run : ∀ L : List Bool,
    ∃ a, L = List.replicate a true ∨ ∃ t, L = List.replicate a true ++ false :: t
  | [] => ⟨0, Or.inl (by simp)⟩
  | false :: L => ⟨0, Or.inr ⟨L, by simp⟩⟩
  | true :: L => by
    obtain ⟨a, ha | ⟨t, ht⟩⟩ := initial_true_run L
    · exact ⟨a + 1, Or.inl (by simp [List.replicate_succ, ha])⟩
    · exact ⟨a + 1, Or.inr ⟨t, by simp [List.replicate_succ, ht]⟩⟩
theorem r10_true_run (a : ℕ) (t : List Bool) :
    r10 (List.replicate (a + 1) true ++ false :: t) = List.replicate a true ++ r10 t := by
  induction a with
  | zero => simp
  | succ a ih =>
    simpa only [List.replicate_succ, List.cons_append, r10_tt] using congrArg (true :: ·) ih
theorem one_peak_mountain (w : List Bool) (hw : Dp w)
    (hp : MMN.bq 0 w - MMN.bq 1 w = 1) : w = bb (hgt w) := by
  obtain ⟨a, ha | ⟨t, he⟩⟩ := initial_true_run w
  · have hh := hw.1.1
    rw [ha, ht_count] at hh
    simp [List.count_replicate] at hh
    have hz : a = 0 := by omega
    have : w = [] := by simpa [hz] using ha
    exact False.elim (hw.2 this)
  · have hapos : 0 < a := by
      by_contra hh
      have hz : a = 0 := by omega
      have ht := hw.1.2 1
      rw [he, hz] at ht
      simp at ht
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have hlw : w.getLast? ≠ some true := by
      obtain ⟨m, hm⟩ := hw.1.shape hw.2
      rw [hm]
      change ((true :: m) ++ [false]).getLast? ≠ some true
      rw [List.getLast?_append]
      simp
    have hlt : t.getLast? ≠ some true := by
      intro hh
      apply hlw
      rw [he, List.getLast?_append]
      cases t with
      | nil => simp at hh
      | cons b t => simpa using hh
    have hsame : (r10 t).count true = t.count true := by
      have hmono := count_r10_le t
      change w.count true - (r10 w).count true = 1 at hp
      rw [he, hk, r10_true_run] at hp
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
        List.count_cons, show (false == true) = false from rfl, Bool.false_eq_true, Nat.add_zero] at hp
      omega
    have ht := eq_falses_of_count_zero t (zero_loss_count t hlt hsame)
    have hlen : t.length + 1 = a := by
      have hh := hw.1.1
      rw [he, ht_count] at hh
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
        List.count_cons, show (false == true) = false from rfl, Bool.false_eq_true, Nat.add_zero, List.length_append,
        List.length_replicate, List.length_cons] at hh
      rw [zero_loss_count t hlt hsame] at hh
      omega
    have hmount : w = bb a := by
      rw [he, ht, bb]
      congr 1
      rw [← List.replicate_succ, hlen]
    rw [hmount, height_bb]
end MMN.Rules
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
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem part5 (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r : ℕ) (u : List Bool)
    (a c : ℕ) (w : List Bool) (t : List Sym) (hx : pat5 p x r u a c w t)
    (hy : (sym y).rotate r = img5 u a c w t) :
    PLT (psiX x) (psiX y) ∧
      (a = 1 ∧ V23 x ∧ w ≠ [true, false] → Gap2 x.card (psiX x) (psiX y)) := by
  refine ⟨part5_increase p x y hn r u a c w t hx hy, ?_⟩
  rintro ⟨ha1, hv, hwten⟩
  have hc := rule_card 5 false p x y hn ⟨r, u, a, c, w, t, hx, hy⟩
  have hQ := Q_rule5 p x y hn r u a c w t hx hy
  obtain ⟨ht, hsrc⟩ := source5 p x hn r u a c w t hx
  obtain ⟨hr, hu, ha, hs, hp, hw, htf, hav, hodd, hac, hex1, hex2⟩ := hx
  have hQ0 : ∀ s, Q s (MMN.word y) + (if s ≤ 0 then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ hgt w then 1 else 0) := by
    simpa only [ha1, Nat.sub_self] using hQ
  have hnonzero := height_pos w hw
  have hmember : hgt w ∈ Vl (MMN.word x) := by
    obtain ⟨_, hb, _⟩ := Vl_move (MMN.word x) (MMN.word y) 0 (hgt w) (by omega)
      (by simp [MMN.word]) (gap_antitone x (by omega)) (gap_antitone y (by omega)) hQ0
    rcases hb with hb | hb
    · omega
    · exact List.mem_of_mem_erase hb
  have hnotbb : w ≠ bb (vv x 2) := by
    intro he
    rcases hex2 with hexc | hexc
    · exact hexc ⟨ha1, hv, he⟩
    · exact hwten hexc.2
  have hheight : vv x 3 ≤ hgt w := by
    by_contra hh
    have hpeak := low_receiver_one_peak x (by omega) hv w hw (dk u ++ t)
      (good_append _ _ (good_dk _ hu) ht)
      (by intro s; rw [SQ_append _ _ _ (good_dk _ hu), SQ_dk];
          have hh := hsrc s; rw [ha1] at hh; omega) (by omega)
    have hmount := one_peak_mountain w hw hpeak
    have hne1 : hgt w ≠ vv x 1 := by
      intro he
      have hv1 : vv x 1 = 1 := hav.symm.trans ha1
      apply hwten
      rw [hmount, he, hv1]
      simp [bb]
    have he := mem_below_third x (by omega) hv (hgt w) hmember hne1 (by omega)
    exact hnotbb (by rw [hmount, he])
  have hb := vv2_pos x (by omega) hv
  exact gap_of_counts x y (by omega) (by omega) hv 0 (hgt w) (by omega) hheight hQ0
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem delimiter_unique (A B X Y : List Sym) (hA : Sym.free ∉ A) (hB : Sym.free ∉ B)
    (h : A ++ .free :: X = B ++ .free :: Y) : A = B ∧ X = Y := by
  have hab : A = B := by
    rcases List.append_eq_append_iff.mp h with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · cases C with
      | nil => simpa using h1.symm
      | cons c C =>
        have hc : c = .free := by simpa using (congrArg List.head? h2).symm
        subst c
        exact False.elim (hB (by rw [h1]; simp))
    · cases C with
      | nil => simpa using h1
      | cons c C =>
        have hc : c = .free := by simpa using (congrArg List.head? h2).symm
        subst c
        exact False.elim (hA (by rw [h1]; simp))
  refine ⟨hab, ?_⟩
  rw [hab] at h
  simpa using List.append_cancel_left h
theorem symbol_get (x : Finset (Fin n)) (r : ℕ) (L : List Sym)
    (he : (sym x).rotate r = L) (j : ℕ) (hj : j < L.length) :
    symAt x ((r + j : ℕ) : Fin n) = L[j] := by
  have hl : L.length = n := by rw [← he]; simp
  have hjn : j < n := by omega
  have hr : (sym x).rotate (r : Fin n).val = (sym x).rotate r := by
    simpa only [Fin.val_natCast, sym_length] using List.rotate_mod (sym x) r
  have hh := congrArg (fun l => l[j]?) (hr.trans he)
  rw [sym_rotate] at hh
  have hh' : symAt x ((r : Fin n) + ⟨j, hjn⟩) = L[j] := by
    simpa [List.getElem?_ofFn, List.getElem?_eq_getElem hj, hjn] using hh
  rw [Nat.cast_add]
  have hjc : (j : Fin n) = ⟨j, hjn⟩ := by ext; simp [Nat.mod_eq_of_lt hjn]
  rw [hjc]
  exact hh'
def NextFree (x : Finset (Fin n)) (p : Fin n) (d : ℕ) : Prop :=
  symAt x (p + (d : Fin n)) = .free ∧ ∀ e < d, symAt x (p + (e : Fin n)) ≠ .free
def PrevFree (x : Finset (Fin n)) (p : Fin n) (d : ℕ) : Prop :=
  symAt x (p - (d : Fin n)) = .free ∧ ∀ e < d, symAt x (p - (e : Fin n)) ≠ .free
theorem nextFree_unique (x : Finset (Fin n)) (p : Fin n) (d e : ℕ)
    (hd : NextFree x p d) (he : NextFree x p e) : d = e := by
  by_contra hh
  rcases lt_or_gt_of_ne hh with h | h
  · exact he.2 d h hd.1
  · exact hd.2 e h he.1
theorem prevFree_unique (x : Finset (Fin n)) (p : Fin n) (d e : ℕ)
    (hd : PrevFree x p d) (he : PrevFree x p e) : d = e := by
  by_contra hh
  rcases lt_or_gt_of_ne hh with h | h
  · exact he.2 d h hd.1
  · exact hd.2 e h he.1
theorem nextFree_prefix (x : Finset (Fin n)) (p : Fin n) (r j : ℕ) (A B : List Sym)
    (he : (sym x).rotate r = A ++ .free :: B) (ha : Sym.free ∉ A)
    (hj : j < A.length) (hp : ((r + j : ℕ) : Fin n) = p) : NextFree x p (A.length - j) := by
  have hpos : p + ((A.length - j : ℕ) : Fin n) = ((r + A.length : ℕ) : Fin n) := by
    rw [← hp, ← Nat.cast_add]
    congr 1
    omega
  constructor
  · rw [hpos]
    have hh := symbol_get x r _ he A.length (by simp)
    simpa using hh
  · intro e he' hf
    have hje : j + e < A.length := by omega
    have hpos' : p + (e : Fin n) = ((r + (j + e) : ℕ) : Fin n) := by rw [← hp]; push_cast; ring
    rw [hpos'] at hf
    have hh := symbol_get x r _ he (j + e) (by simp; omega)
    rw [List.getElem_append_left hje] at hh
    exact ha (by rw [← hf, hh]; exact List.getElem_mem hje)
theorem anchor_fixed_length (x : Finset (Fin n)) (p : Fin n) (r r' : ℕ)
    (A A' B B' : List Sym) (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = A ++ .free :: B) (he' : (sym x).rotate r' = A' ++ .free :: B')
    (ha : Sym.free ∉ A) (ha' : Sym.free ∉ A') (hl : A.length = A'.length)
    (j j' : ℕ) (hj : j < A.length) (hj' : j' < A'.length)
    (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  have hh := nextFree_unique x p _ _ (nextFree_prefix x p r j A B he ha hj hp)
    (nextFree_prefix x p r' j' A' B' he' ha' hj' hp')
  have hje : j = j' := by omega
  have hfin : (r : Fin n) = (r' : Fin n) := by
    apply add_right_cancel (b := (j : Fin n))
    simpa only [← hje, Nat.cast_add] using hp.trans hp'.symm
  have hv := congrArg Fin.val hfin
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using hv
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem prevFree_prefix (x : Finset (Fin n)) (p : Fin n) (r j : ℕ) (A B : List Sym)
    (he : (sym x).rotate r = A ++ .free :: B) (ha : Sym.free ∉ A)
    (hlast : (A ++ .free :: B).getLast? = some .free)
    (hj : j < A.length) (hp : ((r + j : ℕ) : Fin n) = p) : PrevFree x p (j + 1) := by
  have hl : (A ++ .free :: B).length = n := by rw [← he]; simp
  have hn0 : 0 < n := Nat.pos_of_neZero n
  have hpos : p - ((j + 1 : ℕ) : Fin n) = ((r + (n - 1) : ℕ) : Fin n) := by
    calc
      p - ((j + 1 : ℕ) : Fin n) = (r : Fin n) - 1 := by rw [← hp]; push_cast; ring
      _ = (r : Fin n) + ((n - 1 : ℕ) : Fin n) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        simp [sub_eq_add_neg]
      _ = ((r + (n - 1) : ℕ) : Fin n) := by push_cast; rfl
  constructor
  · rw [hpos, symbol_get x r _ he (n - 1) (by omega)]
    rw [List.getLast?_eq_getElem?, hl, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  · intro e he' hf
    have hje : j - e < A.length := by omega
    have hpos' : p - (e : Fin n) = ((r + (j - e) : ℕ) : Fin n) := by
      rw [← hp, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : e ≤ j)]
      ring
    rw [hpos'] at hf
    have hh := symbol_get x r _ he (j - e) (by simp; omega)
    rw [List.getElem_append_left hje] at hh
    exact ha (by rw [← hf, hh]; exact List.getElem_mem hje)
theorem anchor_last_free (x : Finset (Fin n)) (p : Fin n) (r r' : ℕ)
    (A A' B B' : List Sym) (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = A ++ .free :: B) (he' : (sym x).rotate r' = A' ++ .free :: B')
    (ha : Sym.free ∉ A) (ha' : Sym.free ∉ A')
    (hlast : (A ++ .free :: B).getLast? = some .free)
    (hlast' : (A' ++ .free :: B').getLast? = some .free)
    (j j' : ℕ) (hj : j < A.length) (hj' : j' < A'.length)
    (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  have hh := prevFree_unique x p _ _ (prevFree_prefix x p r j A B he ha hlast hj hp)
    (prevFree_prefix x p r' j' A' B' he' ha' hlast' hj' hp')
  have hje : j = j' := by omega
  have hfin : (r : Fin n) = (r' : Fin n) := by
    apply add_right_cancel (b := (j : Fin n))
    simpa only [← hje, Nat.cast_add] using hp.trans hp'.symm
  have hv := congrArg Fin.val hfin
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using hv
theorem last_free_of_EndsF (A t : List Sym) (ht : EndsF t) :
    (A ++ [Sym.free] ++ t).getLast? = some Sym.free := by
  rcases ht with rfl | ht
  · rw [List.append_nil, List.getLast?_append]; simp
  · rw [List.getLast?_append, ht]; simp
theorem F_snoc (m : ℕ) : F m ++ [.free] = .free :: F m := by
  change List.replicate m Sym.free ++ [Sym.free] = Sym.free :: List.replicate m Sym.free
  rw [← List.replicate_succ', List.replicate_succ]
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem free_run_unique (m m' : ℕ) (X Y : List Sym)
    (hX : X.head? = some .one) (hY : Y.head? = some .one)
    (he : F m ++ X = F m' ++ Y) : m = m' ∧ X = Y := by
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero => simpa [F] using he
    | succ m' =>
      have hh := congrArg List.head? he
      simp [F, List.replicate_succ, hX] at hh
  | succ m ih =>
    cases m' with
    | zero =>
      have hh := congrArg List.head? he
      simp [F, List.replicate_succ, hY] at hh
    | succ m' =>
      have hh : F m ++ X = F m' ++ Y := by simpa [F, List.replicate_succ] using he
      obtain ⟨hm, hxy⟩ := ih m' hh
      exact ⟨by omega, hxy⟩
theorem dk_head_one (w : List Bool) (hw : Dp w) : (dk w).head? = some .one := by
  obtain ⟨m, he⟩ := hw.1.shape hw.2
  simp [he, dk]
theorem dk_injective : Function.Injective dk := by
  intro u v he
  simpa only [readBits_dk] using congrArg readBits he
theorem free_dyck_tail_unique (c c' : ℕ) (w w' : List Bool) (t t' : List Sym)
    (hw : Dp w) (hw' : Dp w')
    (he : F c ++ [.free] ++ dk w ++ [.free] ++ t = F c' ++ [.free] ++ dk w' ++ [.free] ++ t') :
    c = c' ∧ w = w' ∧ t = t' := by
  have hhead (D : List Bool) (hD : Dp D) (R : List Sym) :
      (dk D ++ .free :: R).head? = some .one := by
    rw [List.head?_append, dk_head_one D hD]; rfl
  have hh : F (c + 1) ++ (dk w ++ .free :: t) = F (c' + 1) ++ (dk w' ++ .free :: t') := by
    simpa only [F, List.replicate_succ', List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using he
  obtain ⟨hc, hr⟩ := free_run_unique (c + 1) (c' + 1) _ _ (hhead w hw t) (hhead w' hw' t') hh
  obtain ⟨hd, ht⟩ := delimiter_unique (dk w) (dk w') t t' (free_not_mem_dk w) (free_not_mem_dk w') hr
  exact ⟨by omega, dk_injective hd, ht⟩
theorem mountain_anchor (x : Finset (Fin n)) (p : Fin n) (r r' a : ℕ) (B B' : List Sym)
    (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = dk (bb a) ++ .free :: B)
    (he' : (sym x).rotate r' = dk (bb a) ++ .free :: B')
    (j j' : ℕ) (hj : j < 2 * a) (hj' : j' < 2 * a)
    (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  apply anchor_fixed_length x p r r' (dk (bb a)) (dk (bb a)) B B' hr hr' he he'
    (free_not_mem_dk _) (free_not_mem_dk _) rfl j j' _ _ hp hp'
  · simpa [dk, bb, two_mul] using hj
  · simpa [dk, bb, two_mul] using hj'
theorem dk_anchor (x : Finset (Fin n)) (p : Fin n) (r r' : ℕ)
    (D D' : List Bool) (B B' : List Sym) (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = dk D ++ .free :: B)
    (he' : (sym x).rotate r' = dk D' ++ .free :: B')
    (hlast : (dk D ++ .free :: B).getLast? = some .free)
    (hlast' : (dk D' ++ .free :: B').getLast? = some .free)
    (j j' : ℕ) (hj : j < D.length) (hj' : j' < D'.length)
    (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) : r = r' := by
  exact anchor_last_free x p r r' (dk D) (dk D') B B' hr hr' he he'
    (free_not_mem_dk _) (free_not_mem_dk _) hlast hlast' j j'
    (by simpa [dk] using hj) (by simpa [dk] using hj') hp hp'
theorem equal_images_of_rotation (y y' : Finset (Fin n)) (r : ℕ)
    (L : List Sym) (hy : (sym y).rotate r = L) (hy' : (sym y').rotate r = L) : y = y' := by
  apply sym_injective
  exact List.rotate_injective r (hy.trans hy'.symm)
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem F_cons_append (c : ℕ) (L : List Sym) : F c ++ .free :: L = .free :: (F c ++ L) := by
  simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
    congrArg (fun a => a ++ L) (F_snoc c)
theorem rule_unique_two (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 2 v p x y) (h' : Rel 2 v p x y') : y = y' := by
  obtain ⟨r, a, t, hx, hy⟩ := h
  obtain ⟨r', a', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hv, hav, hev⟩ := hx
  obtain ⟨hr', ha', hs', hp', hv', hav', hev'⟩ := hx'
  have haa : a' = a := hav'.trans hav.symm
  clear hav'
  subst a'
  have hS : (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: t := by
    simpa [dk_bb_pos a ha, F, List.append_assoc] using hs
  have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: .free :: .free :: t' := by
    simpa [dk_bb_pos a ha, F, List.append_assoc] using hs'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := mountain_anchor x p r r' a _ _ hr hr' hS hS' j j' hj hj' hp hp'
  subst r'
  have htt : t = t' := by simpa using List.append_cancel_left (hS.symm.trans hS')
  subst t'
  exact equal_images_of_rotation y y' r _ hy hy'
theorem rule_unique_four (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 4 v p x y) (h' : Rel 4 v p x y') : y = y' := by
  obtain ⟨r, a, c, t, hx, hy⟩ := h
  obtain ⟨r', a', c', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hv, hav, rest⟩ := hx
  obtain ⟨hr', ha', hs', hp', hv', hav', rest'⟩ := hx'
  have haa : a' = a := hav'.trans hav.symm
  clear hav'
  subst a'
  have hS : (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: (F c ++ t) := by
    simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
      List.append_assoc, List.cons_append, List.nil_append] using hs
  have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: .free :: .free :: (F c' ++ t') := by
    simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
      List.append_assoc, List.cons_append, List.nil_append] using hs'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := mountain_anchor x p r r' a _ _ hr hr' hS hS' j j' (by omega) (by omega) hp hp'
  subst r'
  have htt : F c ++ t = F c' ++ t' := by simpa using List.append_cancel_left (hS.symm.trans hS')
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hy, hy']
  simp only [img4, List.append_assoc]
  rw [htt]
theorem rule_unique_three (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 3 v p x y) (h' : Rel 3 v p x y') : y = y' := by
  obtain ⟨r, a, c, w, t, hx, hy⟩ := h
  obtain ⟨r', a', c', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx
  obtain ⟨hr', ha', hs', hp', hav', heven', hc', hw'⟩ := hx'
  have haa : a' = a := hav'.trans hav.symm
  clear hav'
  subst a'
  have hS0 : (sym x).rotate r = dk (bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t := by
    simpa only [dk_bb_pos a ha, List.append_assoc] using hs
  have hS0' : (sym x).rotate r' = dk (bb a) ++ F c' ++ [.free] ++ dk w' ++ [.free] ++ t' := by
    simpa only [dk_bb_pos a ha, List.append_assoc] using hs'
  have hS : (sym x).rotate r = dk (bb a) ++ .free :: (F c ++ dk w ++ .free :: t) := by
    simpa [List.append_assoc, F_cons_append] using hS0
  have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: (F c' ++ dk w' ++ .free :: t') := by
    simpa [List.append_assoc, F_cons_append] using hS0'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := mountain_anchor x p r r' a _ _ hr hr' hS hS' j j' hj hj' hp hp'
  subst r'
  have he : dk (bb a) ++ (F c ++ [.free] ++ dk w ++ [.free] ++ t) =
      dk (bb a) ++ (F c' ++ [.free] ++ dk w' ++ [.free] ++ t') := by
    simpa only [List.append_assoc] using hS0.symm.trans hS0'
  obtain ⟨hcc, hww, htt⟩ := free_dyck_tail_unique c c' w w' t t' hw hw' (List.append_cancel_left he)
  subst c'; subst w'; subst t'
  exact equal_images_of_rotation y y' r _ hy hy'
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rule_unique_five (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 5 v p x y) (h' : Rel 5 v p x y') : y = y' := by
  obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
  obtain ⟨r', u', a', c', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hu, ha, hs, hp, hw, htf, hav, rest⟩ := hx
  obtain ⟨hr', hu', ha', hs', hp', hw', htf', hav', rest'⟩ := hx'
  have haa : a' = a := hav'.trans hav.symm
  clear hav'
  subst a'
  have hS0 : (sym x).rotate r = dk (u ++ bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t := by
    simpa only [dk_append, dk_bb_pos a ha, List.append_assoc] using hs
  have hS0' : (sym x).rotate r' = dk (u' ++ bb a) ++ F c' ++ [.free] ++ dk w' ++ [.free] ++ t' := by
    simpa only [dk_append, dk_bb_pos a ha, List.append_assoc] using hs'
  have hS : (sym x).rotate r = dk (u ++ bb a) ++ .free :: (F c ++ dk w ++ .free :: t) := by
    simpa [List.append_assoc, F_cons_append] using hS0
  have hS' : (sym x).rotate r' = dk (u' ++ bb a) ++ .free :: (F c' ++ dk w' ++ .free :: t') := by
    simpa [List.append_assoc, F_cons_append] using hS0'
  have hlast : (dk (u ++ bb a) ++ .free :: (F c ++ dk w ++ .free :: t)).getLast? = some .free := by
    rw [← hS, hS0]
    exact last_free_of_EndsF (dk (u ++ bb a) ++ F c ++ [.free] ++ dk w) t htf
  have hlast' : (dk (u' ++ bb a) ++ .free :: (F c' ++ dk w' ++ .free :: t')).getLast? = some .free := by
    rw [← hS', hS0']
    exact last_free_of_EndsF (dk (u' ++ bb a) ++ F c' ++ [.free] ++ dk w') t' htf'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := dk_anchor x p r r' (u ++ bb a) (u' ++ bb a) _ _ hr hr' hS hS'
    hlast hlast' j j' (by simp [bb]; omega) (by simp [bb]; omega) hp hp'
  subst r'
  obtain ⟨hD, _⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (hS.symm.trans hS')
  have huu : u = u' := List.append_cancel_right (dk_injective hD)
  subst u'
  have he : dk (u ++ bb a) ++ (F c ++ [.free] ++ dk w ++ [.free] ++ t) =
      dk (u ++ bb a) ++ (F c' ++ [.free] ++ dk w' ++ [.free] ++ t') := by
    simpa only [List.append_assoc] using hS0.symm.trans hS0'
  obtain ⟨hcc, hww, htt⟩ := free_dyck_tail_unique c c' w w' t t' hw hw' (List.append_cancel_left he)
  subst c'; subst w'; subst t'
  exact equal_images_of_rotation y y' r _ hy hy'
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rotation_of_single_hit (p : Fin n) (r r' j : ℕ) (hr : r < n) (hr' : r' < n)
    (hp : hits p r j (j + 1)) (hp' : hits p r' j (j + 1)) : r = r' := by
  obtain ⟨s, hs0, hs1, hs⟩ := hp
  obtain ⟨s', hs0', hs1', hs'⟩ := hp'
  have hsj : s = j := by omega
  have hsj' : s' = j := by omega
  have hh : (r : Fin n) = (r' : Fin n) := by
    apply add_right_cancel (b := (j : Fin n))
    simpa only [hsj, hsj', Nat.cast_add] using hs.trans hs'.symm
  have hv := congrArg Fin.val hh
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using hv
theorem rule_unique_six (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 6 v p x y) (h' : Rel 6 v p x y') : y = y' := by
  obtain ⟨r, b, w, t, hx, hy⟩ := h
  obtain ⟨r', b', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hb, hs, hp, hw, htf, hv, hbv⟩ := hx
  obtain ⟨hr', hb', hs', hp', hw', htf', hv', hbv'⟩ := hx'
  have hbb : b' = b := hbv'.trans hbv.symm
  clear hbv'
  subst b'
  have hrr := rotation_of_single_hit p r r' (2 * b) hr hr' hp hp'
  subst r'
  have he : dk w ++ .free :: t = dk w' ++ .free :: t' := by
    have hh := hs.symm.trans hs'
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hh
    simpa only [List.cons.injEq, true_and, List.append_cancel_left_eq] using hh
  obtain ⟨hww, htt⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) he
  have hwwe := dk_injective hww
  subst w'; subst t'
  exact equal_images_of_rotation y y' r _ hy hy'
theorem rule_unique_seven (v : Bool) (p : Fin n) (x y y' : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : Rel 7 v p x y) (h' : Rel 7 v p x y') : y = y' := by
  obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
  obtain ⟨r', c', b', e', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hs, hp, hw, hv, hbv, rest⟩ := hx
  obtain ⟨hr', hs', hp', hw', hv', hbv', rest'⟩ := hx'
  have hbb : b' = b := hbv'.trans hbv.symm
  clear hbv'
  subst b'
  have hrr := rotation_of_single_hit p r r' 0 hr hr' hp hp'
  subst r'
  have hbpos : 0 < b := by rw [hbv]; exact vv2_pos x (by omega) hv
  have hbd : Dp (bb b) := ⟨dyck_bb b, by simpa only [ne_eq, bb_eq_nil] using Nat.ne_of_gt hbpos⟩
  have hhead (D : List Bool) (hD : Dp D) (T : List Sym) : (dk D ++ T).head? = some .one := by
    rw [List.head?_append, dk_head_one D hD]; rfl
  have he : F (c + 1) ++ (dk (bb b) ++ F (e + 1) ++ dk w ++ .free :: t) =
      F (c' + 1) ++ (dk (bb b) ++ F (e' + 1) ++ dk w' ++ .free :: t') := by
    have hh := hs.symm.trans hs'
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hh
    simpa only [F, List.replicate_succ', dk_bb, List.append_assoc, List.cons_append, List.nil_append] using hh
  obtain ⟨hcc, hh⟩ := free_run_unique (c + 1) (c' + 1) _ _
    (by simpa only [List.append_assoc] using hhead (bb b) hbd (F (e + 1) ++ dk w ++ .free :: t))
    (by simpa only [List.append_assoc] using hhead (bb b) hbd (F (e' + 1) ++ dk w' ++ .free :: t')) he
  have hc : c = c' := by omega
  have he2 : F (e + 1) ++ (dk w ++ .free :: t) = F (e' + 1) ++ (dk w' ++ .free :: t') := by
    apply List.append_cancel_left (as := dk (bb b))
    simpa only [List.append_assoc] using hh
  obtain ⟨hee, hh2⟩ := free_run_unique (e + 1) (e' + 1) _ _ (hhead w hw _) (hhead w' hw' _) he2
  have hee' : e = e' := by omega
  obtain ⟨hww, htt⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) hh2
  have hwwe := dk_injective hww
  subst c'; subst e'; subst w'; subst t'
  exact equal_images_of_rotation y y' r _ hy hy'
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem anchor_u_ten (x : Finset (Fin n)) (p : Fin n) (r r' : ℕ) (u u' : List Bool) (B B' : List Sym)
    (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = dk (u ++ [true, false]) ++ Sym.free :: B)
    (he' : (sym x).rotate r' = dk (u' ++ [true, false]) ++ Sym.free :: B')
    (hlast : (dk (u ++ [true, false]) ++ Sym.free :: B).getLast? = some Sym.free)
    (hlast' : (dk (u' ++ [true, false]) ++ Sym.free :: B').getLast? = some Sym.free)
    (hp : hits p r u.length (u.length + 1)) (hp' : hits p r' u'.length (u'.length + 1)) :
    r = r' ∧ u = u' ∧ B = B' := by
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := dk_anchor x p r r' _ _ B B' hr hr' he he' hlast hlast' j j'
    (by simp; omega) (by simp; omega) hp hp'
  subst r'
  obtain ⟨hD, hB⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (he.symm.trans he')
  exact ⟨rfl, List.append_cancel_right (dk_injective hD), hB⟩
theorem rule_unique_eight (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 8 v p x y) (h' : Rel 8 v p x y') : y = y' := by
  obtain ⟨r, u, c, b, e, hx, hy⟩ := h
  obtain ⟨r', u', c', b', e', hx', hy'⟩ := h'
  obtain ⟨hr, hu, hb, hs, hp, hv, hbv, rest⟩ := hx
  obtain ⟨hr', hu', hb', hs', hp', hv', hbv', rest'⟩ := hx'
  have hbb : b' = b := hbv'.trans hbv.symm
  clear hbv'
  subst b'
  have hS : (sym x).rotate r = dk (u ++ [true, false]) ++ Sym.free :: (F c ++ dk (bb b) ++ F e ++ [Sym.free]) := by
    simpa [dk_append, dk_cons, dk_bb_pos b hb, List.append_assoc] using hs
  have hS' : (sym x).rotate r' = dk (u' ++ [true, false]) ++ Sym.free :: (F c' ++ dk (bb b) ++ F e' ++ [Sym.free]) := by
    simpa [dk_append, dk_cons, dk_bb_pos b hb, List.append_assoc] using hs'
  have hlast : (dk (u ++ [true, false]) ++ Sym.free :: (F c ++ dk (bb b) ++ F e ++ [Sym.free])).getLast? = some Sym.free := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
      last_free_of_EndsF (dk (u ++ [true, false]) ++ [Sym.free] ++ F c ++ dk (bb b) ++ F e) [] (Or.inl rfl)
  have hlast' : (dk (u' ++ [true, false]) ++ Sym.free :: (F c' ++ dk (bb b) ++ F e' ++ [Sym.free])).getLast? = some Sym.free := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
      last_free_of_EndsF (dk (u' ++ [true, false]) ++ [Sym.free] ++ F c' ++ dk (bb b) ++ F e') [] (Or.inl rfl)
  obtain ⟨hrr, huu, he⟩ := anchor_u_ten x p r r' u u' _ _ hr hr' hS hS' hlast hlast' hp hp'
  subst r'; subst u'
  have hbd : Dp (bb b) := ⟨dyck_bb b, by simp only [ne_eq, bb_eq_nil]; omega⟩
  have hhead (e : ℕ) : (dk (bb b) ++ (F e ++ [Sym.free])).head? = some Sym.one := by
    rw [List.head?_append, dk_head_one (bb b) hbd]; rfl
  have he' : F c ++ (dk (bb b) ++ (F e ++ [Sym.free])) = F c' ++ (dk (bb b) ++ (F e' ++ [Sym.free])) := by
    simpa only [List.append_assoc] using he
  obtain ⟨hcc, het⟩ := free_run_unique c c' _ _ (hhead e) (hhead e') he'
  have hee : e = e' := by
    have hh := congrArg List.length het
    simp only [List.length_append, F, List.length_replicate, List.length_cons, List.length_nil] at hh
    omega
  subst c'; subst e'
  exact equal_images_of_rotation y y' r _ hy hy'
theorem free_three (c : ℕ) : F c ++ F 3 = Sym.free :: F (c + 2) := by
  change List.replicate c Sym.free ++ List.replicate 3 Sym.free = Sym.free :: List.replicate (c + 2) Sym.free
  rw [← List.replicate_add, show c + 3 = (c + 2) + 1 by omega, List.replicate_succ]
theorem rule_unique_nine (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (h : Rel 9 v p x y) (h' : Rel 9 v p x y') : y = y' := by
  obtain ⟨r, u, c, e, hx, hy⟩ := h
  obtain ⟨r', u', c', e', hx', hy'⟩ := h'
  obtain ⟨hr, hu, hs, hp, rest⟩ := hx
  obtain ⟨hr', hu', hs', hp', rest'⟩ := hx'
  have hS0 : (sym x).rotate r = dk (u ++ [true, false]) ++ (F c ++ F 3) ++ [Sym.one, Sym.zero] ++ F e ++ [Sym.free] := by
    simpa [dk_append, dk_cons, List.append_assoc] using hs
  have hS0' : (sym x).rotate r' = dk (u' ++ [true, false]) ++ (F c' ++ F 3) ++ [Sym.one, Sym.zero] ++ F e' ++ [Sym.free] := by
    simpa [dk_append, dk_cons, List.append_assoc] using hs'
  have hS : (sym x).rotate r = dk (u ++ [true, false]) ++ Sym.free :: (F (c + 2) ++ [Sym.one, Sym.zero] ++ F e ++ [Sym.free]) := by
    simpa only [free_three, List.append_assoc, List.cons_append] using hS0
  have hS' : (sym x).rotate r' = dk (u' ++ [true, false]) ++ Sym.free :: (F (c' + 2) ++ [Sym.one, Sym.zero] ++ F e' ++ [Sym.free]) := by
    simpa only [free_three, List.append_assoc, List.cons_append] using hS0'
  have hlast : (dk (u ++ [true, false]) ++ Sym.free :: (F (c + 2) ++ [Sym.one, Sym.zero] ++ F e ++ [Sym.free])).getLast? = some Sym.free := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
      last_free_of_EndsF (dk (u ++ [true, false]) ++ [Sym.free] ++ F (c + 2) ++ [Sym.one, Sym.zero] ++ F e) [] (Or.inl rfl)
  have hlast' : (dk (u' ++ [true, false]) ++ Sym.free :: (F (c' + 2) ++ [Sym.one, Sym.zero] ++ F e' ++ [Sym.free])).getLast? = some Sym.free := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
      last_free_of_EndsF (dk (u' ++ [true, false]) ++ [Sym.free] ++ F (c' + 2) ++ [Sym.one, Sym.zero] ++ F e') [] (Or.inl rfl)
  obtain ⟨hrr, huu, he⟩ := anchor_u_ten x p r r' u u' _ _ hr hr' hS hS' hlast hlast' hp hp'
  subst r'; subst u'
  have he' : F (c + 2) ++ (Sym.one :: Sym.zero :: (F e ++ [Sym.free])) =
      F (c' + 2) ++ (Sym.one :: Sym.zero :: (F e' ++ [Sym.free])) := by
    simpa [List.append_assoc] using he
  obtain ⟨hcc, het⟩ := free_run_unique (c + 2) (c' + 2) _ _ rfl rfl he'
  have hcc' : c = c' := by omega
  have hee : e = e' := by
    have hh := congrArg List.length het
    simp only [List.length_append, F, List.length_replicate, List.length_cons, List.length_nil] at hh
    omega
  subst c'; subst e'
  exact equal_images_of_rotation y y' r _ hy hy'
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rule_unique (i : ℕ) (v : Bool) (p : Fin n) (x y y' : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : Rel i v p x y) (h' : Rel i v p x y') : y = y' := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp only [Rel] at h h'
  · exact rule_unique_one v p x y y' hn h h'
  · exact rule_unique_two v p x y y' h h'
  · exact rule_unique_three v p x y y' h h'
  · exact rule_unique_four v p x y y' h h'
  · exact rule_unique_five v p x y y' h h'
  · exact rule_unique_six v p x y y' h h'
  · exact rule_unique_seven v p x y y' hn h h'
  · exact rule_unique_eight v p x y y' h h'
  · exact rule_unique_nine v p x y y' h h'
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem prevFree_leading (x : Finset (Fin n)) (p : Fin n) (r j : ℕ) (A B : List Sym)
    (he : (sym x).rotate r = Sym.free :: (A ++ Sym.free :: B)) (ha : Sym.free ∉ A)
    (hj : j ≤ A.length) (hp : ((r + j : ℕ) : Fin n) = p) : PrevFree x p j := by
  constructor
  · have hpos : p - (j : Fin n) = (r : Fin n) := by rw [← hp, Nat.cast_add]; simp
    rw [hpos]
    have hh := symbol_get x r _ he 0 (by simp)
    simpa using hh
  · intro e hei hf
    have hpos : p - (e : Fin n) = ((r + (j - e) : ℕ) : Fin n) := by
      rw [← hp, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : e ≤ j)]
      ring
    rw [hpos] at hf
    have hk : j - e - 1 < A.length := by omega
    have hh := symbol_get x r _ he ((j - e - 1) + 1) (by simp; omega)
    simp only [List.getElem_cons_succ, List.getElem_append_left hk] at hh
    have hi : r + (j - e - 1 + 1) = r + (j - e) := by omega
    rw [hi] at hh
    have hm : (A[j - e - 1]'hk) ∈ A := List.getElem_mem hk
    have heq := hh
    exact ha (by rw [← heq, hf] at hm; exact hm)
theorem leading_free_anchor (x : Finset (Fin n)) (p : Fin n) (r r' : ℕ)
    (A A' B B' : List Sym) (hr : r < n) (hr' : r' < n)
    (he : (sym x).rotate r = Sym.free :: (A ++ Sym.free :: B))
    (he' : (sym x).rotate r' = Sym.free :: (A' ++ Sym.free :: B'))
    (ha : Sym.free ∉ A) (ha' : Sym.free ∉ A')
    (j j' : ℕ) (hj : j ≤ A.length) (hj' : j' ≤ A'.length)
    (hp : ((r + j : ℕ) : Fin n) = p) (hp' : ((r' + j' : ℕ) : Fin n) = p) :
    r = r' ∧ A = A' ∧ B = B' := by
  have hje := prevFree_unique x p j j' (prevFree_leading x p r j A B he ha hj hp)
    (prevFree_leading x p r' j' A' B' he' ha' hj' hp')
  have hrfin : (r : Fin n) = (r' : Fin n) := by
    apply add_right_cancel (b := (j : Fin n))
    simpa only [← hje, Nat.cast_add] using hp.trans hp'.symm
  have hrr : r = r' := by
    have hh := congrArg Fin.val hrfin
    simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using hh
  subst r'
  refine ⟨rfl, ?_⟩
  apply delimiter_unique A A' B B' ha ha'
  simpa using he.symm.trans he'
theorem hill_prefix_unique (u u' : List Bool) (t t' : List Sym) (hu : IsDyck u) (hu' : IsDyck u')
    (he : Sym.one :: (dk u ++ Sym.zero :: t) = Sym.one :: (dk u' ++ Sym.zero :: t')) :
    u = u' ∧ t = t' := by
  have hh := congrArg readBits he
  simp only [readBits_cons, readBits_append, readBits_dk] at hh
  have hb : u ++ false :: readBits t = u' ++ false :: readBits t' := by simpa using hh
  have hl1 := dyck_boundary_length u u' (readBits t) (false :: readBits t') hu.1 hu' hb
  have hl2 := dyck_boundary_length u' u (readBits t') (false :: readBits t) hu'.1 hu hb.symm
  have hl : u.length = u'.length := by omega
  have huu : u = u' := by
    have hh := congrArg (List.take u.length) hb
    simpa [hl] using hh
  subst u'
  exact ⟨rfl, by simpa using he⟩
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem donor_anchor (y : Finset (Fin n)) (p : Fin n) (r r' a a' : ℕ) (B B' : List Sym)
    (hr : r < n) (hr' : r' < n) (ha : 1 ≤ a) (ha' : 1 ≤ a')
    (he : (sym y).rotate r = Sym.free :: (dk (bb (a-1)) ++ Sym.free :: B))
    (he' : (sym y).rotate r' = Sym.free :: (dk (bb (a'-1)) ++ Sym.free :: B'))
    (j j' : ℕ) (hj : j ≤ 2 * (a-1)) (hj' : j' ≤ 2 * (a'-1))
    (hp : ((r+j : ℕ) : Fin n) = p) (hp' : ((r'+j' : ℕ) : Fin n) = p) :
    r = r' ∧ a = a' ∧ B = B' := by
  obtain ⟨hrr, hA, hB⟩ := leading_free_anchor y p r r' _ _ B B' hr hr' he he'
    (free_not_mem_dk _) (free_not_mem_dk _) j j'
    (by simpa [dk, bb, two_mul] using hj) (by simpa [dk, bb, two_mul] using hj') hp hp'
  have hh := congrArg List.length hA
  simp only [dk, bb, List.length_map, List.length_append, List.length_replicate] at hh
  exact ⟨hrr, by omega, hB⟩
theorem hit_sub (p : Fin n) (r j d : ℕ) (hd : d ≤ j) (hp : ((r+j : ℕ) : Fin n) = p) :
    ((r+(j-d) : ℕ) : Fin n) = p - (d : Fin n) := by
  rw [← hp, Nat.cast_add, Nat.cast_add, Nat.cast_sub hd]
  ring
theorem var3_tail_unique (v v' : Bool) (t t' : List Sym)
    (he : var3 v ++ t = var3 v' ++ t') : t = t' := by
  cases v <;> cases v' <;> simpa [var3] using he
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rule_inj_two (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 2 v p x y) (h' : Rel 2 v' p x' y) : x = x' := by
  obtain ⟨r, a, t, hx, hy⟩ := h
  obtain ⟨r', a', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hv, hav, hev⟩ := hx
  obtain ⟨hr', ha', hs', hp', hv', hav', hev'⟩ := hx'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hS : (sym y).rotate r = Sym.free :: (dk (bb (a-1)) ++ Sym.free :: (var3 v ++ t)) := by
    simpa [img2, dk_bb, List.append_assoc] using hy
  have hS' : (sym y).rotate r' = Sym.free :: (dk (bb (a'-1)) ++ Sym.free :: (var3 v' ++ t')) := by
    simpa [img2, dk_bb, List.append_assoc] using hy'
  obtain ⟨hrr, haa, ht⟩ := donor_anchor y (p-1) r r' a a' _ _ hr hr' ha ha' hS hS'
    (j-1) (j'-1) (by omega) (by omega) (hit_sub p r j 1 (by omega) hp) (hit_sub p r' j' 1 (by omega) hp')
  have htt := var3_tail_unique v v' t t' ht
  clear hav'; subst a'; subst r'; subst t'
  exact equal_images_of_rotation x x' r _ hs hs'
theorem rule_inj_three (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 3 v p x y) (h' : Rel 3 v' p x' y) : x = x' := by
  obtain ⟨r, a, c, w, t, hx, hy⟩ := h
  obtain ⟨r', a', c', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hav, hev, hc, hw⟩ := hx
  obtain ⟨hr', ha', hs', hp', hav', hev', hc', hw'⟩ := hx'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hS : (sym y).rotate r = Sym.free :: (dk (bb (a-1)) ++ Sym.free :: (F c ++ Sym.one :: (dk w ++ Sym.zero :: t))) := by
    simpa [img3, dk_bb, List.append_assoc] using hy
  have hS' : (sym y).rotate r' = Sym.free :: (dk (bb (a'-1)) ++ Sym.free :: (F c' ++ Sym.one :: (dk w' ++ Sym.zero :: t'))) := by
    simpa [img3, dk_bb, List.append_assoc] using hy'
  obtain ⟨hrr, haa, ht⟩ := donor_anchor y (p-1) r r' a a' _ _ hr hr' ha ha' hS hS'
    (j-1) (j'-1) (by omega) (by omega) (hit_sub p r j 1 (by omega) hp) (hit_sub p r' j' 1 (by omega) hp')
  obtain ⟨hcc, hwt⟩ := free_run_unique c c' _ _ rfl rfl ht
  obtain ⟨hww, htt⟩ := hill_prefix_unique w w' t t' hw.1 hw'.1 hwt
  clear hav'; subst a'; subst r'; subst c'; subst w'; subst t'
  exact equal_images_of_rotation x x' r _ hs hs'
theorem rule_inj_four (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 4 v p x y) (h' : Rel 4 v' p x' y) : x = x' := by
  obtain ⟨r, a, c, t, hx, hy⟩ := h
  obtain ⟨r', a', c', t', hx', hy'⟩ := h'
  obtain ⟨hr, ha, hs, hp, hv, hav, rest⟩ := hx
  obtain ⟨hr', ha', hs', hp', hv', hav', rest'⟩ := hx'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hS : (sym y).rotate r = Sym.free :: (dk (bb (a-1)) ++ Sym.free :: (var3 v ++ (F c ++ t))) := by
    simpa [img4, dk_bb, List.append_assoc] using hy
  have hS' : (sym y).rotate r' = Sym.free :: (dk (bb (a'-1)) ++ Sym.free :: (var3 v' ++ (F c' ++ t'))) := by
    simpa [img4, dk_bb, List.append_assoc] using hy'
  obtain ⟨hrr, haa, ht⟩ := donor_anchor y p r r' a a' _ _ hr hr' ha ha' hS hS'
    j j' (by omega) (by omega) hp hp'
  have htt := var3_tail_unique v v' _ _ ht
  clear hav'; subst a'; subst r'
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hs, hs']
  simp only [List.append_assoc]
  rw [htt]
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rotate_after_prefix (x : Finset (Fin n)) (r : ℕ) (A B : List Sym)
    (he : (sym x).rotate r = A ++ B) :
    (sym x).rotate ((r + A.length) % n) = B ++ A := by
  have hm := List.rotate_mod (sym x) (r + A.length)
  simp only [sym_length] at hm
  rw [hm, ← List.rotate_rotate, he, List.rotate_append_length_eq]
theorem fin_cast_mod (z : ℕ) : ((z % n : ℕ) : Fin n) = (z : Fin n) := by
  ext
  simp
theorem dk_length (u : List Bool) : (dk u).length = u.length := by simp [dk]
theorem rule_inj_five (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 5 v p x y) (h' : Rel 5 v' p x' y) : x = x' := by
  obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
  obtain ⟨r', u', a', c', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hu, ha, hs, hp, hw, ht, hav, rest⟩ := hx
  obtain ⟨hr', hu', ha', hs', hp', hw', ht', hav', rest'⟩ := hx'
  let q := (r + u.length) % n
  let q' := (r' + u'.length) % n
  let T := t ++ dk u
  let T' := t' ++ dk u'
  have hq : q < n := Nat.mod_lt _ (Nat.pos_of_neZero n)
  have hq' : q' < n := Nat.mod_lt _ (Nat.pos_of_neZero n)
  have hS : (sym y).rotate q = Sym.free :: (dk (bb (a-1)) ++ Sym.free :: (F c ++ Sym.one :: (dk w ++ Sym.zero :: T))) := by
    have hh := rotate_after_prefix y r (dk u) _ (by simpa only [img5, List.append_assoc] using hy)
    simpa [q, T, dk_bb, dk_length, List.append_assoc] using hh
  have hS' : (sym y).rotate q' = Sym.free :: (dk (bb (a'-1)) ++ Sym.free :: (F c' ++ Sym.one :: (dk w' ++ Sym.zero :: T'))) := by
    have hh := rotate_after_prefix y r' (dk u') _ (by simpa only [img5, List.append_assoc] using hy')
    simpa [q', T', dk_bb, dk_length, List.append_assoc] using hh
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hpq : ((q + (j-u.length) : ℕ) : Fin n) = p := by
    rw [← hp]
    simp only [q, Nat.cast_add, fin_cast_mod]
    rw [Nat.cast_sub hj0]
    ring
  have hpq' : ((q' + (j'-u'.length) : ℕ) : Fin n) = p := by
    rw [← hp']
    simp only [q', Nat.cast_add, fin_cast_mod]
    rw [Nat.cast_sub hj0']
    ring
  obtain ⟨hqq, haa, hB⟩ := donor_anchor y p q q' a a' _ _ hq hq' ha ha' hS hS'
    (j-u.length) (j'-u'.length) (by omega) (by omega) hpq hpq'
  obtain ⟨hcc, hwt⟩ := free_run_unique c c' _ _ rfl rfl hB
  obtain ⟨hww, hTT⟩ := hill_prefix_unique w w' T T' hw.1 hw'.1 hwt
  have hX : (sym x).rotate q = dk (bb a) ++ F c ++ Sym.free :: (dk w ++ Sym.free :: T) := by
    have hh := rotate_after_prefix x r (dk u) _ (by simpa only [List.append_assoc] using hs)
    simpa [q, T, dk_bb_pos a ha, dk_length, List.append_assoc] using hh
  have hX' : (sym x').rotate q' = dk (bb a') ++ F c' ++ Sym.free :: (dk w' ++ Sym.free :: T') := by
    have hh := rotate_after_prefix x' r' (dk u') _ (by simpa only [List.append_assoc] using hs')
    simpa [q', T', dk_bb_pos a' ha', dk_length, List.append_assoc] using hh
  apply sym_injective
  apply List.rotate_injective q
  dsimp only
  rw [hX, hqq, hX', haa, hcc, hww, hTT]
theorem rule_inj_six (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 6 v p x y) (h' : Rel 6 v' p x' y) : x = x' := by
  obtain ⟨r, b, w, t, hx, hy⟩ := h
  obtain ⟨r', b', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hb, hs, hp, hw, rest⟩ := hx
  obtain ⟨hr', hb', hs', hp', hw', rest'⟩ := hx'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hS : (sym y).rotate r = Sym.free :: (dk (bb (b-1)) ++ Sym.free :: (Sym.one :: Sym.zero :: Sym.one :: (dk w ++ Sym.zero :: t))) := by
    simpa [img6, dk_bb, List.append_assoc] using hy
  have hS' : (sym y).rotate r' = Sym.free :: (dk (bb (b'-1)) ++ Sym.free :: (Sym.one :: Sym.zero :: Sym.one :: (dk w' ++ Sym.zero :: t'))) := by
    simpa [img6, dk_bb, List.append_assoc] using hy'
  obtain ⟨hrr, hbb, hB⟩ := donor_anchor y (p-2) r r' b b' _ _ hr hr' hb hb' hS hS'
    (j-2) (j'-2) (by omega) (by omega) (hit_sub p r j 2 (by omega) hp) (hit_sub p r' j' 2 (by omega) hp')
  have hwt : Sym.one :: (dk w ++ Sym.zero :: t) = Sym.one :: (dk w' ++ Sym.zero :: t') := by simpa using hB
  obtain ⟨hww, htt⟩ := hill_prefix_unique w w' t t' hw.1 hw'.1 hwt
  subst r'; subst b'; subst w'; subst t'
  exact equal_images_of_rotation x x' r _ hs hs'
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem one_run_unique (m m' : ℕ) (X Y : List Sym)
    (he : O m ++ Sym.zero :: X = O m' ++ Sym.zero :: Y) : m = m' ∧ X = Y := by
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero => simpa [O] using he
    | succ m' => simp [O, List.replicate_succ] at he
  | succ m ih =>
    cases m' with
    | zero => simp [O, List.replicate_succ] at he
    | succ m' =>
      have hh : O m ++ Sym.zero :: X = O m' ++ Sym.zero :: Y := by simpa [O, List.replicate_succ] using he
      obtain ⟨hm, hxy⟩ := ih m' hh
      exact ⟨by omega, hxy⟩
theorem mountain_run_unique (b b' : ℕ) (T T' : List Sym) (hb : 0 < b) (hb' : 0 < b')
    (he : dk (bb b) ++ T = dk (bb b') ++ T') : b = b' ∧ T = T' := by
  have hz : Z b = Sym.zero :: Z (b-1) := by
    have hh : b = (b-1)+1 := by omega
    conv_lhs => rw [hh]
    simp only [Z, List.replicate_succ]
  have hz' : Z b' = Sym.zero :: Z (b'-1) := by
    have hh : b' = (b'-1)+1 := by omega
    conv_lhs => rw [hh]
    simp only [Z, List.replicate_succ]
  have hh : O b ++ Sym.zero :: (Z (b-1) ++ T) = O b' ++ Sym.zero :: (Z (b'-1) ++ T') := by
    simpa only [dk_bb, hz, hz', List.append_assoc, List.cons_append] using he
  obtain ⟨hbb, htt⟩ := one_run_unique b b' _ _ hh
  subst b'
  exact ⟨rfl, List.append_cancel_left htt⟩
theorem rule_inj_seven (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (h : Rel 7 v p x y) (h' : Rel 7 v' p x' y) : x = x' := by
  obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
  obtain ⟨r', c', b', e', w', t', hx', hy'⟩ := h'
  obtain ⟨hr, hs, hp, hw, hv, hbv, rest⟩ := hx
  obtain ⟨hr', hs', hp', hw', hv', hbv', rest'⟩ := hx'
  have hrr := rotation_of_single_hit p r r' 0 hr hr' hp hp'
  subst r'
  have hb : 0 < b := by rw [hbv]; exact vv2_pos x (by omega) hv
  have hb' : 0 < b' := by rw [hbv']; exact vv2_pos x' (by omega) hv'
  have hhead (a : ℕ) (ha : 0 < a) (T : List Sym) : (dk (bb a) ++ T).head? = some Sym.one := by
    rw [List.head?_append, dk_head_one _ ⟨dyck_bb a, by simpa only [ne_eq, bb_eq_nil] using Nat.ne_of_gt ha⟩]
    rfl
  have he : F (c+1) ++ (dk (bb b) ++ F e ++ Sym.one :: (dk w ++ Sym.zero :: t)) =
      F (c'+1) ++ (dk (bb b') ++ F e' ++ Sym.one :: (dk w' ++ Sym.zero :: t')) := by
    have hh := hy.symm.trans hy'
    simp only [img7, List.cons_append, List.nil_append, List.cons.injEq, true_and] at hh
    simpa only [F, List.replicate_succ', dk_bb, List.append_assoc, List.cons_append, List.nil_append] using hh
  obtain ⟨hcc, hM⟩ := free_run_unique (c+1) (c'+1) _ _
    (by simpa only [List.append_assoc] using hhead b hb (F e ++ Sym.one :: (dk w ++ Sym.zero :: t)))
    (by simpa only [List.append_assoc] using hhead b' hb' (F e' ++ Sym.one :: (dk w' ++ Sym.zero :: t'))) he
  have hcc' : c = c' := by omega
  obtain ⟨hbb, hE⟩ := mountain_run_unique b b' _ _ hb hb' (by simpa only [List.append_assoc] using hM)
  obtain ⟨hee, hW⟩ := free_run_unique e e' _ _ rfl rfl hE
  obtain ⟨hww, htt⟩ := hill_prefix_unique w w' t t' hw.1 hw'.1 hW
  clear hbv'; subst b'; subst c'; subst e'; subst w'; subst t'
  exact equal_images_of_rotation x x' r _ hs hs'
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem EndsF_F (e : ℕ) : EndsF (F e) := by
  cases e with
  | zero => exact Or.inl rfl
  | succ e =>
    right
    simp [F, List.getLast?_replicate]
theorem eight_image_cut (y : Finset (Fin n)) (p : Fin n) (r : ℕ) (u : List Bool) (c b e : ℕ)
    (hy : (sym y).rotate r = img8 u c b e) (hp : hits p r u.length (u.length+1)) :
    ∃ q, q < n ∧
      (sym y).rotate q = dk ((true :: (u ++ [true, false, false]))) ++ Sym.free :: (F c ++ dk (bb (b-1)) ++ Sym.free :: F e) ∧
      ((q + (u.length+1) : ℕ) : Fin n) = p := by
  let A := dk u ++ [Sym.one, Sym.zero, Sym.zero] ++ F c ++ [Sym.free] ++ O (b-1) ++ Z (b-1) ++ [Sym.free] ++ F e
  have hA : (sym y).rotate r = A ++ [Sym.one] := hy
  have hlen : A.length + 1 = n := by
    have hh := congrArg List.length hA
    simpa using hh.symm
  let q := (r + A.length) % n
  refine ⟨q, Nat.mod_lt _ (Nat.pos_of_neZero n), ?_, ?_⟩
  · have hh := rotate_after_prefix y r A [Sym.one] hA
    simpa only [q, A, dk_cons, dk_append, dk_nil, dk_bb, ite_true, Bool.false_eq_true, ite_false, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append, F_cons_append] using hh
  · obtain ⟨j, hj0, hj1, hj⟩ := hp
    have hju : j = u.length := by omega
    rw [← hj, hju]
    have hc : (q : Fin n) + (u.length + 1 : ℕ) = (r : Fin n) + (u.length : Fin n) := by
      have hz : ((A.length+1 : ℕ) : Fin n) = 0 := by rw [hlen]; simp
      simp only [Nat.cast_add, Nat.cast_one] at hz
      simp only [q, fin_cast_mod, Nat.cast_add, Nat.cast_one]
      calc
        (r : Fin n) + (A.length : Fin n) + ((u.length : Fin n) + 1) =
            (r : Fin n) + (u.length : Fin n) + ((A.length : Fin n) + 1) := by ring
        _ = _ := by rw [hz]; simp
    simpa only [Nat.cast_add] using hc
theorem rule_inj_eight (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 8 v p x y) (h' : Rel 8 v' p x' y) : x = x' := by
  obtain ⟨r, u, c, b, e, hx, hy⟩ := h
  obtain ⟨r', u', c', b', e', hx', hy'⟩ := h'
  obtain ⟨hr, hu, hb, hs, hp, hv, hbv, hbc⟩ := hx
  obtain ⟨hr', hu', hb', hs', hp', hv', hbv', hbc'⟩ := hx'
  obtain ⟨q, hq, hS, hpq⟩ := eight_image_cut y p r u c b e hy hp
  obtain ⟨q', hq', hS', hpq'⟩ := eight_image_cut y p r' u' c' b' e' hy' hp'
  let D := (true :: (u ++ [true, false, false]))
  let D' := (true :: (u' ++ [true, false, false]))
  let B := F c ++ dk (bb (b-1)) ++ Sym.free :: F e
  let B' := F c' ++ dk (bb (b'-1)) ++ Sym.free :: F e'
  have hlast : (dk D ++ Sym.free :: B).getLast? = some Sym.free := by
    simpa only [B, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      last_free_of_EndsF (dk D ++ [Sym.free] ++ F c ++ dk (bb (b-1))) (F e) (EndsF_F e)
  have hlast' : (dk D' ++ Sym.free :: B').getLast? = some Sym.free := by
    simpa only [B', List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      last_free_of_EndsF (dk D' ++ [Sym.free] ++ F c' ++ dk (bb (b'-1))) (F e') (EndsF_F e')
  have hqq := dk_anchor y p q q' D D' B B' hq hq' hS hS' hlast hlast'
    (u.length+1) (u'.length+1) (by simp [D]) (by simp [D']) hpq hpq'
  subst q'
  obtain ⟨hD, hB⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (hS.symm.trans hS')
  have huu : u = u' := by
    have hh := dk_injective hD
    simpa using hh
  have hrr := rotation_of_single_hit p r r' u.length hr hr' hp (by simpa only [huu] using hp')
  have hbb : b = b' := by
    have hh := congrArg (List.count Sym.one) hB
    simp only [List.count_append, dk_bb, O, Z, F, List.count_cons, List.count_replicate] at hh
    simp at hh
    omega
  clear hbv'; subst b'; subst r'; subst u'
  have he : F c ++ (dk (bb (b-1)) ++ Sym.free :: F e) =
      F c' ++ (dk (bb (b-1)) ++ Sym.free :: F e') := by simpa only [List.append_assoc] using hB
  have hcc : c = c' := by
    by_cases hb2 : 2 ≤ b
    · have hdp : Dp (bb (b-1)) := ⟨dyck_bb _, by simp only [ne_eq, bb_eq_nil]; omega⟩
      have hh (t : List Sym) : (dk (bb (b-1)) ++ t).head? = some Sym.one := by
        rw [List.head?_append, dk_head_one _ hdp]; rfl
      exact (free_run_unique c c' _ _ (hh _) (hh _) he).1
    · rcases hbc with hb2' | hc
      · omega
      rcases hbc' with hb2' | hc'
      · omega
      omega
  have hee : e = e' := by
    have hh := congrArg List.length he
    simp only [List.length_append, List.length_cons, F, List.length_replicate] at hh
    omega
  subst c'; subst e'
  exact equal_images_of_rotation x x' r _ hs hs'
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rule_inj_nine (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (h : Rel 9 v p x y) (h' : Rel 9 v' p x' y) : x = x' := by
  obtain ⟨r, u, c, e, hx, hy⟩ := h
  obtain ⟨r', u', c', e', hx', hy'⟩ := h'
  obtain ⟨hr, hu, hs, hp, rest⟩ := hx
  obtain ⟨hr', hu', hs', hp', rest'⟩ := hx'
  let B := Sym.free :: (F c ++ [Sym.one, Sym.zero, Sym.free, Sym.one, Sym.zero] ++ F e ++ [Sym.free])
  let B' := Sym.free :: (F c' ++ [Sym.one, Sym.zero, Sym.free, Sym.one, Sym.zero] ++ F e' ++ [Sym.free])
  have hS : (sym y).rotate r = dk u ++ Sym.free :: B := by simp [B, img9, List.append_assoc] at hy ⊢; exact hy
  have hS' : (sym y).rotate r' = dk u' ++ Sym.free :: B' := by simp [B', img9, List.append_assoc] at hy' ⊢; exact hy'
  have hlast : (dk u ++ Sym.free :: B).getLast? = some Sym.free := by
    rw [← hS, hy]
    unfold img9
    rw [List.getLast?_append]; simp
  have hlast' : (dk u' ++ Sym.free :: B').getLast? = some Sym.free := by
    rw [← hS', hy']
    unfold img9
    rw [List.getLast?_append]; simp
  have hlu : 0 < u.length := List.length_pos_iff.mpr hu.2
  have hlu' : 0 < u'.length := List.length_pos_iff.mpr hu'.2
  obtain ⟨j, hj0, hj1, hj⟩ := hp
  obtain ⟨j', hj0', hj1', hj'⟩ := hp'
  have hje : j = u.length := by omega
  have hje' : j' = u'.length := by omega
  have hp0 : ((r + (u.length - 1) : ℕ) : Fin n) = p - 1 := by
    rw [← hj, hje, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ u.length)]
    push_cast
    ring
  have hp0' : ((r' + (u'.length - 1) : ℕ) : Fin n) = p - 1 := by
    rw [← hj', hje', Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ u'.length)]
    push_cast
    ring
  have hrr := dk_anchor y (p - 1) r r' u u' B B' hr hr' hS hS' hlast hlast'
    (u.length - 1) (u'.length - 1) (by omega) (by omega) hp0 hp0'
  subst r'
  obtain ⟨hU, hB⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) (hS.symm.trans hS')
  have huu := dk_injective hU
  subst u'
  have he : F c ++ (Sym.one :: Sym.zero :: Sym.free :: Sym.one :: Sym.zero :: (F e ++ [Sym.free])) =
      F c' ++ (Sym.one :: Sym.zero :: Sym.free :: Sym.one :: Sym.zero :: (F e' ++ [Sym.free])) := by
    simpa [B, B', List.append_assoc] using hB
  obtain ⟨hcc, het⟩ := free_run_unique c c' _ _ rfl rfl he
  have hee : e = e' := by
    have hh := congrArg List.length het
    simp only [List.length_append, F, List.length_replicate, List.length_cons, List.length_nil] at hh
    omega
  subst c'; subst e'
  exact equal_images_of_rotation x x' r _ hs hs'
end MMN.Rules
namespace MMN.Rules
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rule_inj (i : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n) (h : Rel i v p x y) (h' : Rel i v' p x' y) :
    x = x' := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp only [Rel] at h h'
  · exact rule_inj_one v v' p x x' y hn hn' h h'
  · exact rule_inj_two v v' p x x' y h h'
  · exact rule_inj_three v v' p x x' y h h'
  · exact rule_inj_four v v' p x x' y h h'
  · exact rule_inj_five v v' p x x' y h h'
  · exact rule_inj_six v v' p x x' y h h'
  · exact rule_inj_seven v v' p x x' y hn hn' h h'
  · exact rule_inj_eight v v' p x x' y h h'
  · exact rule_inj_nine v v' p x x' y h h'
end MMN.Rules
namespace KneserDev
def kneser (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1
open SimpleGraph
theorem isHamiltonian_of_list {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (u : α) (l : List α) (hnd : (u :: l).Nodup) (hall : ∀ x, x ∈ u :: l)
    (hchain : (u :: l).IsChain G.Adj) (hlen : 2 ≤ l.length)
    (hclose : G.Adj ((u :: l).getLast (List.cons_ne_nil u l)) u) : G.IsHamiltonian := by
  intro _
  let q : G.Walk u ((u :: l).getLast (List.cons_ne_nil u l)) :=
    Walk.ofSupport (u :: l) (List.cons_ne_nil u l) hchain
  have hqs : q.support = u :: l := Walk.support_ofSupport _ _
  have hql : q.length = l.length := by
    rw [show q.length = (u :: l).length - 1 from Walk.length_ofSupport _ _]; simp
  have hqp : q.IsPath := Walk.isPath_def _ |>.mpr (by rw [hqs]; exact hnd)
  have hcard : Fintype.card α = l.length + 1 := by
    have h1 : (u :: l).toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr (by simpa using hall)
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1, Finset.card_univ] at h2
    simpa using h2
  refine ⟨_, Walk.cons hclose q, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by simp [hql, hcard]⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [hql]; omega⟩
  rw [Walk.tail_cons]
  simpa using hqp
theorem isHamiltonian_of_fin {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (N : ℕ) (g : Fin (N + 3) → α) (hinj : Function.Injective g)
    (hcard : Fintype.card α = N + 3) (hadj : ∀ i : Fin (N + 3), G.Adj (g i) (g (i + 1))) :
    G.IsHamiltonian := by
  have hsurj : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [hcard]⟩).2
  have hL : List.ofFn g = g 0 :: List.ofFn (fun i : Fin (N + 2) => g i.succ) := List.ofFn_succ
  refine isHamiltonian_of_list G (g 0) (List.ofFn fun i : Fin (N + 2) => g i.succ) ?_ ?_ ?_
    (by simp) ?_
  · rw [← hL]; exact List.nodup_ofFn.mpr hinj
  · intro x; rw [← hL, List.mem_ofFn]; exact hsurj x
  · rw [← hL, List.isChain_ofFn]
    intro i hi
    have := hadj ⟨i, by omega⟩
    convert this using 2
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt hi]
  · have := hadj (Fin.last (N + 2))
    convert this using 1
    · rw [List.getLast_cons (by simp), List.getLast_ofFn]; rfl
    · congr 1; ext; simp [Fin.val_add]
open Equiv
theorem isHamiltonian_of_perm {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (σ : Perm α) (hσ : ∀ x y, σ.SameCycle x y) (hadj : ∀ x, G.Adj x (σ x))
    (h3 : 3 ≤ Fintype.card α) : G.IsHamiltonian := by
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card α = N + 3 := ⟨Fintype.card α - 3, by omega⟩
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x0⟩ := hne
  have hsupp : ∀ y, y ∈ σ.support := fun y => Perm.mem_support.mpr (hadj y).ne.symm
  have hcyc : (σ.cycleOf x0).support = Finset.univ := by
    ext y; simp only [Finset.mem_univ, iff_true]
    exact Perm.mem_support_cycleOf_iff.mpr ⟨hσ x0 y, hsupp x0⟩
  have hcard : (σ.cycleOf x0).support.card = N + 3 := by rw [hcyc, Finset.card_univ, hN]
  let g : Fin (N + 3) → α := fun i => (σ ^ i.1) x0
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨i, hi, hiy⟩ := (hσ x0 y).exists_pow_eq_of_mem_support (hsupp x0)
    exact ⟨⟨i, hcard ▸ hi⟩, hiy⟩
  have hinj : Function.Injective g :=
    ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, by simp [hN]⟩).1
  refine isHamiltonian_of_fin G N g hinj hN fun i => ?_
  have key : g (i + 1) = σ (g i) := by
    simp only [g]
    rw [← Perm.mul_apply, ← pow_succ',
      ← Perm.pow_mod_card_support_cycleOf_self_apply σ (i.1 + 1) x0, hcard, Fin.val_add]
    simp
  rw [key]; exact hadj _
theorem sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (x y : α)
    (h : ¬ σ.SameCycle x y) (z : α) (hz : σ.SameCycle x z ∨ σ.SameCycle y z) :
    (σ * swap x y).SameCycle x z := by
  set τ := σ * swap x y with hτdef
  have hxy : x ≠ y := fun e => h (e ▸ Perm.SameCycle.refl σ x)
  have hτx : τ x = σ y := by simp [τ, swap_apply_left]
  have hτy : τ y = σ x := by simp [τ, swap_apply_right]
  have hτz : ∀ z, z ≠ x → z ≠ y → τ z = σ z := fun z h1 h2 => by
    simp [τ, swap_apply_of_ne_of_ne h1 h2]
  have step : ∀ z, τ.SameCycle x z → τ.SameCycle x (τ z) := fun z hz =>
    Perm.sameCycle_apply_right.mpr hz
  have hσy : τ.SameCycle x (σ y) := hτx ▸ step x (Perm.SameCycle.refl τ x)
  have orbY : ∀ i, τ.SameCycle x ((σ ^ (i + 1)) y) := by
    intro i
    induction i with
    | zero => simpa using hσy
    | succ i ih =>
      set z := (σ ^ (i + 1)) y with hzdef
      have hzx : z ≠ x := fun e =>
        h (Perm.SameCycle.symm ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩)
      rw [pow_succ', Perm.mul_apply, ← hzdef]
      by_cases hzy : z = y
      · rw [hzy]; exact hσy
      · rw [← hτz z hzx hzy]; exact step z ih
  have hyS : τ.SameCycle x y := by
    obtain ⟨i, hi, -, hiy⟩ := Perm.SameCycle.exists_pow_eq σ (Perm.SameCycle.refl σ y)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← hiy]; exact orbY j
  have hσx : τ.SameCycle x (σ x) := hτy ▸ step y hyS
  have orbX : ∀ i, τ.SameCycle x ((σ ^ (i + 1)) x) := by
    intro i
    induction i with
    | zero => simpa using hσx
    | succ i ih =>
      set z := (σ ^ (i + 1)) x with hzdef
      have hzy : z ≠ y := fun e => h ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩
      rw [pow_succ', Perm.mul_apply, ← hzdef]
      by_cases hzx : z = x
      · rw [hzx]; exact hσx
      · rw [← hτz z hzx hzy]; exact step z ih
  rcases hz with hz | hz
  · obtain ⟨i, hi, -, hiz⟩ := Perm.SameCycle.exists_pow_eq σ hz
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← hiz]; exact orbX j
  · obtain ⟨i, hi, -, hiz⟩ := Perm.SameCycle.exists_pow_eq σ hz
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← hiz]; exact orbY j
theorem sameCycle_mul_swap_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α)
    (x y : α) (h : ¬ σ.SameCycle x y) (a b : α) (hab : σ.SameCycle a b) :
    (σ * swap x y).SameCycle a b := by
  by_cases ha : σ.SameCycle x a ∨ σ.SameCycle y a
  · have h1 := sameCycle_mul_swap σ x y h a ha
    have h2 := sameCycle_mul_swap σ x y h b (ha.imp (·.trans hab) (·.trans hab))
    exact h1.symm.trans h2
  · simp only [not_or] at ha
    have hj : ∀ j : ℕ, ((σ * swap x y) ^ j) a = (σ ^ j) a := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hx : (σ ^ j) a ≠ x := fun e =>
          ha.1 (Perm.SameCycle.symm ⟨((j : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩)
        have hy : (σ ^ j) a ≠ y := fun e =>
          ha.2 (Perm.SameCycle.symm ⟨((j : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩)
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply, Perm.mul_apply,
          swap_apply_of_ne_of_ne hx hy]
    obtain ⟨i, -, -, hi⟩ := Perm.SameCycle.exists_pow_eq σ hab
    exact ⟨((i : ℕ) : ℤ), by rw [zpow_natCast, hj, hi]⟩
theorem reverseOn {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (σ : Perm α)
    (hσ : ∀ z, G.Adj z (σ z)) (S : Finset α) (hS : ∀ z, z ∈ S ↔ σ z ∈ S) :
    ∃ τ : Perm α, (∀ z, z ∉ S → τ z = σ z) ∧ (∀ z, z ∈ S → τ (σ z) = z) ∧
      (∀ z, G.Adj z (τ z)) ∧ ∀ a b, τ.SameCycle a b ↔ σ.SameCycle a b := by
  have hS' : ∀ z, z ∈ S ↔ σ.symm z ∈ S := fun z => by
    rw [hS (σ.symm z), Equiv.apply_symm_apply]
  let τ : Perm α :=
    { toFun := fun z => if z ∈ S then σ.symm z else σ z
      invFun := fun z => if z ∈ S then σ z else σ.symm z
      left_inv := fun z => by
        by_cases hz : z ∈ S
        · simp [hz, (hS' z).mp hz]
        · have : σ z ∉ S := fun h => hz ((hS z).mpr h)
          simp [hz, this]
      right_inv := fun z => by
        by_cases hz : z ∈ S
        · simp [hz, (hS z).mp hz]
        · have : σ.symm z ∉ S := fun h => hz ((hS' z).mpr h)
          simp [hz, this] }
  have hτ : ∀ z, τ z = if z ∈ S then σ.symm z else σ z := fun z => rfl
  have hin : ∀ j : ℕ, ∀ a ∈ S, (τ ^ j) a = (σ⁻¹ ^ j) a ∧ (σ⁻¹ ^ j) a ∈ S := by
    intro j; induction j with
    | zero => intro a ha; simp [ha]
    | succ j ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a ha
      rw [pow_succ', Perm.mul_apply, h1, hτ, if_pos h2, pow_succ', Perm.mul_apply]
      exact ⟨rfl, (hS' _).mp h2⟩
  have hout : ∀ j : ℕ, ∀ a ∉ S, (τ ^ j) a = (σ ^ j) a ∧ (σ ^ j) a ∉ S := by
    intro j; induction j with
    | zero => intro a ha; simp [ha]
    | succ j ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a ha
      rw [pow_succ', Perm.mul_apply, h1, hτ, if_neg h2, pow_succ', Perm.mul_apply]
      exact ⟨rfl, fun h => h2 ((hS _).mpr h)⟩
  refine ⟨τ, fun z hz => by rw [hτ, if_neg hz], fun z hz => ?_, fun z => ?_, fun a b => ?_⟩
  · rw [hτ, if_pos ((hS z).mp hz)]; simp
  · rw [hτ]; split_ifs
    · have := hσ (σ.symm z); rw [Equiv.apply_symm_apply] at this; exact this.symm
    · exact hσ z
  · constructor
    · intro h
      obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
      by_cases ha : a ∈ S
      · rw [(hin j a ha).1] at hj
        exact (Perm.sameCycle_inv.mp ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, hj]⟩)
      · rw [(hout j a ha).1] at hj
        exact ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, hj]⟩
    · intro h
      by_cases ha : a ∈ S
      · obtain ⟨j, hj⟩ := (Perm.sameCycle_inv.mpr h).exists_nat_pow_eq
        exact ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, (hin j a ha).1, hj]⟩
      · obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
        exact ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, (hout j a ha).1, hj]⟩
def PEdge {α : Type*} (τ : Perm α) (a b : α) : Prop := τ a = b ∨ τ b = a
def IsArc {α : Type*} (σ : Perm α) (t a b : α) : Prop := (a = t ∧ b = σ t) ∨ (a = σ t ∧ b = t)
inductive SpanTree {α ι : Type*} [DecidableEq ι] (r : α → ι) : Finset ι → List (List α) → Prop
  | single (x : ι) : SpanTree r {x} []
  | join (ts : List α) (parts : List (Finset ι × List (List α))) :
      (∀ p ∈ parts, SpanTree r p.1 p.2) →
      parts.Pairwise (fun p q => Disjoint p.1 q.1) →
      List.Forall₂ (fun t p => r t ∈ p.1) ts parts →
      SpanTree r (parts.foldr (fun p X => p.1 ∪ X) ∅) (ts :: parts.flatMap Prod.snd)
theorem IsArc.symm {α : Type*} {σ : Perm α} {t a b : α} (h : IsArc σ t a b) : IsArc σ t b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩
theorem PEdge.symm {α : Type*} {τ : Perm α} {a b : α} (h : PEdge τ a b) : PEdge τ b a :=
  Or.symm h
section Lemma3
variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
end Lemma3
end KneserDev
namespace MMN
open Equiv KneserDev
section Quads
variable {α : Type*} [Fintype α] [DecidableEq α]
theorem quad_step (G : SimpleGraph α) (τ : Perm α) (hτ : ∀ z, G.Adj z (τ z)) (a b c d : α)
    (hab : τ a = b) (hcd : τ c = d) (hns : ¬ τ.SameCycle a c)
    (hQ : (G.Adj a d ∧ G.Adj c b) ∨ (G.Adj a c ∧ G.Adj b d)) :
    ∃ τ' : Perm α, (∀ z, G.Adj z (τ' z)) ∧ (∀ u, u ≠ a → u ≠ c → PEdge τ' u (τ u)) ∧
      (∀ u v, τ.SameCycle u v → τ'.SameCycle u v) ∧ τ'.SameCycle a c := by
  have hac : a ≠ c := fun e => hns (e ▸ Perm.SameCycle.refl τ a)
  rcases hQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨τ * swap a c, fun z => ?_, fun u hu1 hu2 => ?_, fun u v h => ?_, ?_⟩
    · by_cases hz1 : z = a
      · subst hz1; simp [swap_apply_left, hcd, h1]
      by_cases hz2 : z = c
      · subst hz2; simp [swap_apply_right, hab, h2]
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hz1 hz2]; exact hτ z
    · left; simp [swap_apply_of_ne_of_ne hu1 hu2]
    · exact sameCycle_mul_swap_of_sameCycle τ a c hns u v h
    · exact sameCycle_mul_swap τ a c hns c (Or.inr (Perm.SameCycle.refl τ c))
  · classical
    let S := Finset.univ.filter fun z => τ.SameCycle c z
    have hS : ∀ z, z ∈ S ↔ τ z ∈ S := fun z => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Perm.sameCycle_apply_right.symm
    obtain ⟨ρ, hρout, hρin, hρadj, hρcyc⟩ := reverseOn G τ hτ S hS
    have hcS : c ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact Perm.SameCycle.refl τ c
    have haS : a ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => hns h.symm
    have hdS : d ∈ S := hcd ▸ (hS c).mp hcS
    have hρa : ρ a = b := by rw [hρout a haS, hab]
    have hρd : ρ d = c := by rw [← hcd]; exact hρin c hcS
    have had : a ≠ d := fun e => haS (e ▸ hdS)
    have hns' : ¬ ρ.SameCycle a d := by
      rw [hρcyc, ← hcd]; exact fun h => hns (Perm.sameCycle_apply_right.mp h)
    refine ⟨ρ * swap a d, fun z => ?_, fun u hu1 hu2 => ?_, fun u v h => ?_, ?_⟩
    · by_cases hz1 : z = a
      · subst hz1; simp [swap_apply_left, hρd, h1]
      by_cases hz2 : z = d
      · subst hz2; simp only [Perm.mul_apply, swap_apply_right, hρa]; exact h2.symm
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hz1 hz2]; exact hρadj z
    · by_cases huS : u ∈ S
      · right
        have hτu : τ u ∈ S := (hS u).mp huS
        have h1' : τ u ≠ a := fun e => haS (e ▸ hτu)
        have h2' : τ u ≠ d := fun e => hu2 (τ.injective (e.trans hcd.symm))
        simp only [Perm.mul_apply, swap_apply_of_ne_of_ne h1' h2']
        exact hρin u huS
      · left
        have h2' : u ≠ d := fun e => huS (e ▸ hdS)
        simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hu1 h2']
        exact hρout u huS
    · exact sameCycle_mul_swap_of_sameCycle ρ a d hns' u v ((hρcyc u v).mpr h)
    · refine sameCycle_mul_swap ρ a d hns' c (Or.inr ?_)
      rw [hρcyc, ← hcd]; exact Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl τ c)
def Q4 (G : SimpleGraph α) (x x' y y' : α) : Prop :=
  (G.Adj x y' ∧ G.Adj y x') ∨ (G.Adj x y ∧ G.Adj x' y')
theorem Q4.swap1 {G : SimpleGraph α} {x x' y y' : α} (h : Q4 G x x' y y') : Q4 G x' x y y' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2.symm, h1⟩
  · exact Or.inl ⟨h2, h1.symm⟩
theorem Q4.swap2 {G : SimpleGraph α} {x x' y y' : α} (h : Q4 G x x' y y') : Q4 G x x' y' y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2.symm⟩
  · exact Or.inl ⟨h1, h2.symm⟩
theorem Q4.step {G : SimpleGraph α} {a b c d : α} (h : Q4 G a b c d) :
    (G.Adj a d ∧ G.Adj c b) ∨ (G.Adj a c ∧ G.Adj b d) := h
def EdgeNe (σ : Perm α) (t a b : α) : Prop := ¬ ((t = a ∧ σ t = b) ∨ (t = b ∧ σ t = a))
theorem quads_claim (G : SimpleGraph α) (σ : Perm α) (hσ2 : ∀ z, σ (σ z) ≠ z) :
    ∀ (qs : List (α × α)) (τ : Perm α), (∀ z, G.Adj z (τ z)) →
      (qs.flatMap fun q => [q.1, q.2]).Nodup →
      (∀ q ∈ qs, Q4 G q.1 (σ q.1) q.2 (σ q.2)) →
      (∀ q ∈ qs, PEdge τ q.1 (σ q.1) ∧ PEdge τ q.2 (σ q.2)) →
      (∀ a b, Relation.EqvGen (fun u v => τ.SameCycle u v ∨ (u, v) ∈ qs) a b) →
      ∃ τ' : Perm α, (∀ a b, τ'.SameCycle a b) ∧ ∀ z, G.Adj z (τ' z) := by
  intro qs
  induction qs with
  | nil =>
    intro τ hτ _ _ _ hconn
    refine ⟨τ, fun a b => ?_, hτ⟩
    induction hconn a b with
    | rel u v h => simpa using h
    | refl u => exact Perm.SameCycle.refl τ u
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  | cons p rest ih =>
    obtain ⟨x, y⟩ := p
    intro τ hτ hnd hq hpe hconn
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.mem_flatMap] at hnd
    obtain ⟨hx, hy, hnd⟩ := hnd
    have hxr : ∀ q ∈ rest, q.1 ≠ x ∧ q.2 ≠ x := fun q hq =>
      ⟨fun e => hx (Or.inr ⟨q, hq, by simp [e]⟩), fun e => hx (Or.inr ⟨q, hq, by simp [e]⟩)⟩
    have hyr : ∀ q ∈ rest, q.1 ≠ y ∧ q.2 ≠ y := fun q hq =>
      ⟨fun e => hy ⟨q, hq, by simp [e]⟩, fun e => hy ⟨q, hq, by simp [e]⟩⟩
    have hq' : ∀ q ∈ rest, Q4 G q.1 (σ q.1) q.2 (σ q.2) := fun q h => hq q (List.mem_cons_of_mem _ h)
    have hne : ∀ t z : α, t ≠ z → ∀ a b, ((a = z ∧ b = σ z) ∨ (a = σ z ∧ b = z)) → EdgeNe σ t a b := by
      intro t z htz a b hab h
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact htz (h1.trans ha)
      · exact hσ2 z (by rw [← hb, ← h1, h2, ha])
      · exact hσ2 z (by rw [← ha, ← h1, h2, hb])
      · exact htz (h1.trans hb)
    by_cases hs : τ.SameCycle x y
    · refine ih τ hτ hnd hq' (fun q h => hpe q (List.mem_cons_of_mem _ h)) fun a b => ?_
      induction hconn a b with
      | rel u v h =>
        rcases h with h | h
        · exact Relation.EqvGen.rel _ _ (Or.inl h)
        · rcases List.mem_cons.mp h with h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact Relation.EqvGen.rel _ _ (Or.inl hs)
          · exact Relation.EqvGen.rel _ _ (Or.inr h)
      | refl u => exact Relation.EqvGen.refl u
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
    ·
      have hQ := hq (x, y) (List.mem_cons_self ..)
      obtain ⟨hpx, hpy⟩ := hpe (x, y) (List.mem_cons_self ..)
      have orient : ∀ z : α, PEdge τ z (σ z) →
          ∃ a b, τ a = b ∧ ((a = z ∧ b = σ z) ∨ (a = σ z ∧ b = z)) := by
        intro z h
        rcases h with h | h
        · exact ⟨z, σ z, h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨σ z, z, h, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨a, b, hab, habx⟩ := orient x hpx
      obtain ⟨c, d, hcd, hcdy⟩ := orient y hpy
      have hQ' : Q4 G a b c d := by
        rcases habx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcdy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hQ
        · exact hQ.swap2
        · exact hQ.swap1
        · exact hQ.swap1.swap2
      have hxa : τ.SameCycle x a := by
        rcases habx with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simpa [ha] using Perm.SameCycle.refl τ x
        · have h' : τ (σ x) = x := by rw [← ha, hab, hb]
          rw [ha]; exact Perm.SameCycle.symm (⟨1, by simpa using h'⟩ : τ.SameCycle (σ x) x)
      have hyc : τ.SameCycle y c := by
        rcases hcdy with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simpa [ha] using Perm.SameCycle.refl τ y
        · have h' : τ (σ y) = y := by rw [← ha, hcd, hb]
          rw [ha]; exact Perm.SameCycle.symm (⟨1, by simpa using h'⟩ : τ.SameCycle (σ y) y)
      have hns : ¬ τ.SameCycle a c := fun h => hs ((hxa.trans h).trans hyc.symm)
      obtain ⟨τ', hτ', hedge, hcyc, hac⟩ := quad_step G τ hτ a b c d hab hcd hns hQ'.step
      have keep : ∀ t, EdgeNe σ t a b → EdgeNe σ t c d → PEdge τ t (σ t) → PEdge τ' t (σ t) := by
        intro t h1 h2 h
        rcases h with h | h
        · have := hedge t (fun e => h1 (Or.inl ⟨e, by rw [← h, e, hab]⟩))
            (fun e => h2 (Or.inl ⟨e, by rw [← h, e, hcd]⟩))
          rwa [h] at this
        · have := hedge (σ t) (fun e => h1 (Or.inr ⟨by rw [← h, e, hab], e⟩))
            (fun e => h2 (Or.inr ⟨by rw [← h, e, hcd], e⟩))
          rw [h] at this; exact this.symm
      refine ih τ' hτ' hnd hq' (fun q h => ?_) fun u v => ?_
      · obtain ⟨h1, h2⟩ := hpe q (List.mem_cons_of_mem _ h)
        refine ⟨keep _ (hne _ x (hxr q h).1 a b habx) (hne _ y (hyr q h).1 c d hcdy) h1,
          keep _ (hne _ x (hxr q h).2 a b habx) (hne _ y (hyr q h).2 c d hcdy) h2⟩
      · induction hconn u v with
        | rel u v h =>
          rcases h with h | h
          · exact Relation.EqvGen.rel _ _ (Or.inl (hcyc u v h))
          · rcases List.mem_cons.mp h with h | h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact Relation.EqvGen.rel _ _
                (Or.inl (((hcyc _ _ hxa).trans hac).trans (hcyc _ _ hyc.symm)))
            · exact Relation.EqvGen.rel _ _ (Or.inr h)
        | refl u => exact Relation.EqvGen.refl u
        | symm u v _ ih => exact ih.symm
        | trans u v w _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
theorem isHamiltonian_of_quads (G : SimpleGraph α) (h3 : 3 ≤ Fintype.card α) (σ : Perm α)
    (hσ : ∀ z, G.Adj z (σ z)) (hσ2 : ∀ z, σ (σ z) ≠ z) (qs : List (α × α))
    (hnd : (qs.flatMap fun q => [q.1, q.2]).Nodup)
    (hq : ∀ q ∈ qs, Q4 G q.1 (σ q.1) q.2 (σ q.2))
    (hconn : ∀ a b, Relation.EqvGen (fun u v => σ.SameCycle u v ∨ (u, v) ∈ qs) a b) :
    G.IsHamiltonian := by
  obtain ⟨τ, hτ, hadj⟩ := quads_claim G σ hσ2 qs σ hσ hnd hq
    (fun q _ => ⟨Or.inl rfl, Or.inl rfl⟩) hconn
  exact isHamiltonian_of_perm G τ hτ hadj h3
end Quads
section Join
theorem join_conn {α : Type*} (σ : Perm α) (s : ℕ → α) (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (hper : ∀ i, s (i + n) = s i) (hσ : ∀ i, σ (s i) = s (i + k)) (r : ℕ) (R : α → α → Prop)
    (hR : ∀ u v, σ.SameCycle u v → R u v)
    (hpair : ∀ j, j + 1 < Nat.gcd n k → R (s (r + j)) (s (r + j + k + 1))) :
    ∀ i, Relation.EqvGen R (s i) (s r) := by
  set g := Nat.gcd n k with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgk : g ∣ k := Nat.gcd_dvd_right n k
  have hper' : ∀ i q, s (i + n * q) = s i := by
    intro i q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  have hmk : ∀ i m, Relation.EqvGen R (s i) (s (i + m * k)) := by
    intro i m; induction m with
    | zero => simpa using Relation.EqvGen.refl _
    | succ m ih =>
      refine ih.trans _ _ _ (Relation.EqvGen.rel _ _ (hR _ _ ⟨1, ?_⟩))
      rw [zpow_one, hσ, Nat.succ_mul, add_assoc]
  have hstep : ∀ i, Relation.EqvGen R (s i) (s (i + g)) := by
    intro i
    have hlt : Nat.gcd k n < n := by
      rw [Nat.gcd_comm]; exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hgk) hkn
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hlt
    have := hmk i m
    rw [show i + m * k = i + g + n * (k * m / n) by
      have := Nat.div_add_mod (k * m) n
      rw [Nat.gcd_comm] at hm; rw [← hg] at hm
      rw [mul_comm m k]; omega, hper'] at this
    exact this
  have hmg : ∀ i t, Relation.EqvGen R (s i) (s (i + t * g)) := by
    intro i t; induction t with
    | zero => simpa using Relation.EqvGen.refl _
    | succ t ih => exact ih.trans _ _ _ (by rw [Nat.succ_mul, ← add_assoc]; exact hstep _)
  have hcls : ∀ c, c < g → Relation.EqvGen R (s (r + c)) (s r) := by
    intro c; induction c with
    | zero => intro; simpa using Relation.EqvGen.refl _
    | succ c ih =>
      intro hc
      obtain ⟨k', hk'⟩ := hgk
      have h1 : Relation.EqvGen R (s (r + c)) (s (r + c + k + 1)) := Relation.EqvGen.rel _ _ (hpair c hc)
      have h2 : Relation.EqvGen R (s (r + (c + 1))) (s (r + c + k + 1)) := by
        have := hmg (r + (c + 1)) k'
        rwa [show r + (c + 1) + k' * g = r + c + k + 1 by rw [hk']; ring] at this
      exact h2.trans _ _ _ (h1.symm.trans _ _ _ (ih (by omega)))
  intro i
  have hD : i + g * r = r + (i + g * r - r) % g + (i + g * r - r) / g * g := by
    have := Nat.mod_add_div (i + g * r - r) g
    have hr : r ≤ i + g * r := le_trans (Nat.le_mul_of_pos_left r hg0) (Nat.le_add_left _ _)
    rw [mul_comm ((i + g * r - r) / g) g]; omega
  have e1 : Relation.EqvGen R (s i) (s (i + g * r)) := by
    have := hmg i r; rwa [mul_comm r g] at this
  rw [hD] at e1
  exact e1.trans _ _ _ ((hmg _ _).symm.trans _ _ _ (hcls _ (Nat.mod_lt _ hg0)))
open KneserFactor Fin.CommRing
def sBlock (n k i : ℕ) [NeZero n] : Finset (Fin n) :=
  (Finset.range k).image fun t => ((i + t : ℕ) : Fin n)
variable {n : ℕ} [NeZero n]
theorem natCast_add_eq_iff {i t m : ℕ} (ht : t < n) (hm : m < n) :
    ((i + t : ℕ) : Fin n) = ((i + m : ℕ) : Fin n) ↔ t = m := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natCast] at h'
    have : t % n = m % n := Nat.ModEq.add_left_cancel' i h'
    rwa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hm] at this
  · rintro rfl; rfl
theorem mem_sBlock {k i m : ℕ} (hk : k ≤ n) (hm : m < n) :
    ((i + m : ℕ) : Fin n) ∈ sBlock n k i ↔ m < k := by
  simp only [sBlock, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, h⟩
    rwa [← (natCast_add_eq_iff (by omega) hm).mp h]
  · intro h; exact ⟨m, h, rfl⟩
theorem card_sBlock {k : ℕ} (i : ℕ) (hk : k ≤ n) : (sBlock n k i).card = k := by
  rw [sBlock, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  exact (natCast_add_eq_iff (by omega) (by omega)).mp h
theorem sBlock_add_n (k i : ℕ) : sBlock n k (i + n) = sBlock n k i := by
  simp only [sBlock]
  congr 1; funext t
  rw [show i + n + t = i + t + n by ring, Nat.cast_add (R := Fin n), Fin.natCast_self, add_zero]
theorem disjoint_sBlock {k : ℕ} (a : ℕ) (hn : 2 * k + 1 ≤ n) :
    Disjoint (sBlock n k a) (sBlock n k (a + k + 1)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨t', ht', h⟩ := Finset.mem_image.mp hz'
  simp only [Finset.mem_range] at ht ht'
  rw [show a + k + 1 + t' = a + (k + 1 + t') by ring] at h
  have := (natCast_add_eq_iff (by omega) (by omega)).mp h
  omega
theorem cast_shift (i t e : ℕ) : ((i + t : ℕ) : Fin n) + ((e : ℕ) : Fin n) = ((i + (t + e) : ℕ) : Fin n) := by
  push_cast; ring
theorem fac_sBlock {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) (i : ℕ) :
    fac (sBlock n k i) = sBlock n k (i + k) := by
  classical
  set x := sBlock n k i with hx
  have hxc : x.card = k := card_sBlock i (by omega)
  have hsgn : ∀ t e, t + e < n → sgn x ((i + t : ℕ) + (e : Fin n)) = if t + e < k then 1 else -1 := by
    intro t e hte
    have hm := mem_sBlock (n := n) (k := k) (i := i) (by omega) hte
    rw [cast_shift]; unfold sgn
    by_cases h : t + e < k
    · rw [if_pos (hm.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hm.mp h')), if_neg h]
  have hw : ∀ t, t < k → ∀ d, d ≤ 2 * (k - t) →
      wsum x ((i + t : ℕ) : Fin n) d = if d ≤ k - t then (d : ℤ) else 2 * (k - t : ℕ) - d := by
    intro t ht d
    induction d with
    | zero => intro; simp [wsum_zero]
    | succ d ih =>
      intro hd
      rw [wsum_succ, ih (by omega), hsgn t d (by omega)]
      split_ifs <;> push_cast <;> omega
  have hret : ∀ t, t < k → ret x ((i + t : ℕ) : Fin n) = 2 * (k - t) := by
    intro t ht
    apply ret_eq_of x _ _ (by omega)
    · rw [hw t ht _ le_rfl]; split_ifs <;> push_cast <;> omega
    · intro d hd1 hd2
      rw [hw t ht d (by omega)]; split_ifs <;> push_cast <;> omega
  have hsub : fac x ⊆ sBlock n k (i + k) := by
    intro z hz
    simp only [fac, Finset.mem_image] at hz
    obtain ⟨j, hj, rfl⟩ := hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_range] at ht
    rw [mate, hret t ht, cast_shift, show i + (t + (2 * (k - t) - 1)) = i + k + (k - 1 - t) by omega,
      mem_sBlock (by omega) (by omega)]
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [card_fac x (by omega), hxc, card_sBlock _ (by omega)])
theorem fac_fac_ne (x : Finset (Fin n)) (hk : 1 ≤ x.card) (hn : 2 * x.card < n) : fac (fac x) ≠ x := by
  classical
  set A := x ∪ fac x with hA
  have hfc : (fac x).card = x.card := card_fac x hn
  have hAc : A.card < n := by
    have := Finset.card_union_le x (fac x); rw [← hA] at this; omega
  obtain ⟨j, hj⟩ : ∃ j, j ∈ A := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < x.card)
    exact ⟨j, Finset.mem_union_left _ hj⟩
  have hex : ∃ m, j + ((m : ℕ) : Fin n) ∉ A := by
    by_contra h
    push_neg at h
    have : (Finset.univ : Finset (Fin n)) ⊆ A := by
      intro z _
      have := h ((z - j).val)
      simpa using this
    have := Finset.card_le_card this
    simp at this; omega
  let m := Nat.find hex
  have hm : j + ((m : ℕ) : Fin n) ∉ A := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h; apply hm; rw [h]; simpa using hj
  have hprev : j + ((m - 1 : ℕ) : Fin n) ∈ A := by
    by_contra h; exact Nat.find_min hex (by omega : m - 1 < m) h
  set p := j + ((m - 1 : ℕ) : Fin n)
  have hp1 : j + ((m : ℕ) : Fin n) = p + 1 := by
    simp only [p]; rw [show m = (m - 1) + 1 by omega]; push_cast; ring
  rw [hp1] at hm
  have hq : p + 1 ∉ x := fun h => hm (Finset.mem_union_left _ h)
  have hq' : p + 1 ∉ fac x := fun h => hm (Finset.mem_union_right _ h)
  have hpf : p ∈ fac x := by
    rcases Finset.mem_union.mp hprev with h | h
    · exfalso; apply hq'
      have : ret x p = 2 := by
        apply ret_eq_of x _ _ (by omega)
        · rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, wsum_succ, wsum_succ, wsum_zero]
          simp [sgn, h, hq]
        · intro t h1 h2
          rw [show t = 0 + 1 by omega, wsum_succ, wsum_zero]; simp [sgn, h]
      exact Finset.mem_image.mpr ⟨p, h, by rw [mate, this]; simp⟩
    · exact h
  have hfx : 2 * (fac x).card < n := by rw [hfc]; exact hn
  have hret : ret (fac x) p = 2 := by
    apply ret_eq_of (fac x) _ _ (by omega)
    · rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, wsum_succ, wsum_succ, wsum_zero]
      simp [sgn, hpf, hq']
    · intro t h1 h2
      rw [show t = 0 + 1 by omega, wsum_succ, wsum_zero]; simp [sgn, hpf]
  intro heq
  apply hq
  rw [← heq]
  exact Finset.mem_image.mpr ⟨p, hpf, by rw [mate, hret]; simp⟩
end Join
section Interface
open KneserFactor
abbrev V (n k : ℕ) := {s : Finset (Fin n) // s.card = k}
def sv (n k : ℕ) [NeZero n] (hk : k ≤ n) (i : ℕ) : V n k := ⟨sBlock n k i, card_sBlock i hk⟩
variable {n : ℕ} [NeZero n]
theorem kneser_adj_of_disjoint {k : ℕ} (hk : 1 ≤ k) {a b : V n k} (h : Disjoint a.1 b.1) :
    (KneserFactor.kneser n k).Adj a b := by
  simp only [KneserFactor.kneser, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, Or.inl h⟩
  rw [e] at h
  have := disjoint_self.mp h
  have h2 := b.2; rw [this] at h2; simp at h2; omega
theorem kneser_ham_of_connectors {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    (σ : Perm (V n k)) (hσf : ∀ s, (σ s).1 = fac s.1) (U : List (V n k × V n k))
    (hU : ∀ q ∈ U, Disjoint q.1.1 (fac q.2.1) ∧ Disjoint q.2.1 (fac q.1.1)) (r : ℕ)
    (hnd : ((U ++ (List.range (Nat.gcd n k - 1)).map fun j =>
        (sv n k (by omega) (r + j), sv n k (by omega) (r + j + k + 1))).flatMap
        fun q => [q.1, q.2]).Nodup)
    (hconn : ∀ v, ∃ i, Relation.EqvGen (fun a b => σ.SameCycle a b ∨ (a, b) ∈ U) v (sv n k (by omega) i)) :
    (KneserFactor.kneser n k).IsHamiltonian := by
  classical
  have hkn : k ≤ n := by omega
  set S := (List.range (Nat.gcd n k - 1)).map fun j =>
    (sv n k hkn (r + j), sv n k hkn (r + j + k + 1)) with hS
  have hσs : ∀ i, σ (sv n k hkn i) = sv n k hkn (i + k) :=
    fun i => Subtype.ext (by rw [hσf]; exact fac_sBlock hk (by omega) i)
  have hadj : ∀ z, (KneserFactor.kneser n k).Adj z (σ z) := fun z =>
    kneser_adj_of_disjoint hk (by rw [hσf]; exact disjoint_fac z.1 (by rw [z.2]; omega))
  have hσ2 : ∀ z, σ (σ z) ≠ z := fun z e => by
    have := congrArg Subtype.val e
    rw [hσf, hσf] at this
    exact fac_fac_ne z.1 (by rw [z.2]; exact hk) (by rw [z.2]; omega) this
  have h3 : 3 ≤ Fintype.card (V n k) := by
    have hd := hσ2 (sv n k hkn 0)
    by_contra hlt
    push_neg at hlt
    set z := sv n k hkn 0
    have h1 : z ≠ σ z := (hadj z).ne
    have h2 : σ z ≠ σ (σ z) := (hadj (σ z)).ne
    have : ({z, σ z, σ (σ z)} : Finset (V n k)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h2]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1, fun e => hd e.symm⟩
    have := Finset.card_le_univ ({z, σ z, σ (σ z)} : Finset (V n k)); omega
  refine MMN.isHamiltonian_of_quads _ h3 σ hadj hσ2 (U ++ S) hnd (fun q hq => ?_) ?_
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨h1, h2⟩ := hU q hq
      exact Or.inl ⟨kneser_adj_of_disjoint hk (by rw [hσf]; exact h1),
        kneser_adj_of_disjoint hk (by rw [hσf]; exact h2)⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      refine Or.inr ⟨kneser_adj_of_disjoint hk (disjoint_sBlock _ hn), ?_⟩
      rw [hσs, hσs]
      apply kneser_adj_of_disjoint hk
      have := disjoint_sBlock (n := n) (k := k) (r + j + k) hn
      simpa [sv, show r + j + k + 1 + k = r + j + k + k + 1 by ring] using this
  ·
    have hjoin := join_conn σ (sv n k hkn) n k hk (by omega)
      (fun i => Subtype.ext (sBlock_add_n k i)) hσs r
      (fun u v => σ.SameCycle u v ∨ (u, v) ∈ U ++ S) (fun u v h => Or.inl h)
      (fun j hj => Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨j, by simp; omega, rfl⟩)))
    have hto : ∀ v, Relation.EqvGen (fun u v => σ.SameCycle u v ∨ (u, v) ∈ U ++ S) v (sv n k hkn r) := by
      intro v
      obtain ⟨i, hi⟩ := hconn v
      refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.mono (fun u w h => ?_) _ _ hi) (hjoin i)
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append_left _ h)
    intro a b
    exact (hto a).trans _ _ _ (hto b).symm
end Interface
end MMN
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem pat_index (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (h : Pat i p x) :
    1 ≤ i ∧ i ≤ 9 := by
  unfold Pat at h
  split at h <;> simp_all
theorem rel_pat (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel i v p x y) : Pat i p x := by
  unfold MMN.Rules.Rel at h
  split at h <;> simp_all only [Pat] <;> aesop
theorem marked_replicate (x : Finset (Fin n)) (p : Fin n) (r m : ℕ)
    (A B : List Sym) (s : Sym)
    (he : (sym x).rotate r = A ++ List.replicate m s ++ B)
    (hp : hits p r A.length (A.length + m)) : symAt x p = s := by
  obtain ⟨j, hj0, hj, hp⟩ := hp
  have hget := symbol_get x r _ he j (by simp; omega)
  rw [hp] at hget
  rw [List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by omega)] at hget
  simpa using hget
theorem pat1_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 1 p x) :
    symAt x p = .free := by
  obtain ⟨r, u, hr, hu, hs, hp⟩ := h
  apply marked_replicate x p r 1 (dk u) (.one :: .zero :: F (ell x - 1)) .free
  · simpa [List.append_assoc] using hs
  · simpa [dk] using hp
theorem pat2_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 2 p x) :
    symAt x p = .zero := by
  obtain ⟨r, a, t, hr, ha, hs, hp, _⟩ := h
  have hs' : (sym x).rotate r = O a ++ Z a ++ (F 3 ++ t) := by
    rw [← dk_bb] ; simpa only [dk_bb_pos a ha, List.append_assoc] using hs
  apply marked_replicate x p r a (O a) (F 3 ++ t) .zero hs'
  simpa [O, two_mul] using hp
theorem pat3_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 3 p x) :
    symAt x p = .zero := by
  obtain ⟨r, a, c, w, t, hr, ha, hs, hp, _⟩ := h
  have hs' : (sym x).rotate r = O a ++ Z a ++ (F c ++ [.free] ++ dk w ++ [.free] ++ t) := by
    rw [← dk_bb] ; simpa only [dk_bb_pos a ha, List.append_assoc] using hs
  apply marked_replicate x p r a (O a) _ .zero hs'
  simpa [O, two_mul] using hp
theorem pat4_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 4 p x) :
    symAt x p = .one := by
  obtain ⟨r, a, c, t, hr, ha, hs, hp, _⟩ := h
  have hs' : (sym x).rotate r = [] ++ O a ++ (Z a ++ F 3 ++ F c ++ t) := by
    simp only [List.nil_append, List.append_assoc]
    rw [← List.append_assoc (O a) (Z a), ← dk_bb]
    simpa only [dk_bb_pos a ha, List.append_assoc] using hs
  exact marked_replicate x p r a [] _ .one hs' (by simpa using hp)
theorem pat5_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 5 p x) :
    symAt x p = .one := by
  obtain ⟨r, u, a, c, w, t, hr, hu, ha, hs, hp, _⟩ := h
  have hs' : (sym x).rotate r = dk u ++ O a ++ (Z a ++ F c ++ [.free] ++ dk w ++ [.free] ++ t) := by
    have hh : dk u ++ O a ++ (Z a ++ F c ++ [.free] ++ dk w ++ [.free] ++ t) =
        dk u ++ dk (bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t := by
      simp only [dk_bb, List.append_assoc]
    rw [hh]
    simpa only [dk_bb_pos a ha, List.append_assoc] using hs
  apply marked_replicate x p r a (dk u) _ .one hs'
  simpa [dk] using hp
theorem pat6_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 6 p x) :
    symAt x p = .one := by
  obtain ⟨r, b, w, t, hr, hb, hs, hp, _⟩ := h
  have hs' : (sym x).rotate r = dk (bb b) ++ List.replicate 1 Sym.one ++
      (.zero :: .free :: (dk w ++ .free :: t)) := by
    simpa [dk_bb_pos b hb, List.append_assoc] using hs
  apply marked_replicate x p r 1 (dk (bb b)) _ .one hs'
  simpa [dk, bb, two_mul] using hp
theorem pat7_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 7 p x) :
    symAt x p = .one := by
  obtain ⟨r, c, b, e, w, t, hr, hs, hp, _⟩ := h
  apply marked_replicate x p r 1 []
    (.zero :: (F c ++ [.free] ++ O b ++ Z b ++ F e ++ [.free] ++ dk w ++ [.free] ++ t)) .one
  · simpa [List.append_assoc] using hs
  · exact hp
theorem pat8_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 8 p x) :
    symAt x p = .one := by
  obtain ⟨r, u, c, b, e, hr, hu, hb, hs, hp, _⟩ := h
  apply marked_replicate x p r 1 (dk u)
    (.zero :: .free :: (F c ++ [.one] ++ O (b-1) ++ Z (b-1) ++ [.zero] ++ F e ++ [.free])) .one
  · simpa [List.append_assoc] using hs
  · simpa [dk] using hp
theorem pat9_symbol (p : Fin n) (x : Finset (Fin n)) (h : Pat 9 p x) :
    symAt x p = .one := by
  obtain ⟨r, u, c, e, hr, hu, hs, hp, _⟩ := h
  apply marked_replicate x p r 1 (dk u)
    (.zero :: (F c ++ F 3 ++ [.one, .zero] ++ F e ++ [.free])) .one
  · simpa [List.append_assoc] using hs
  · simpa [dk] using hp
theorem pat_symbol (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (h : Pat i p x) :
    symAt x p = if i = 1 then .free else if i ≤ 3 then .zero else .one := by
  obtain ⟨hil, hiu⟩ := pat_index i p x h
  interval_cases i
  · simpa using pat1_symbol p x h
  · simpa using pat2_symbol p x h
  · simpa using pat3_symbol p x h
  · simpa using pat4_symbol p x h
  · simpa using pat5_symbol p x h
  · simpa using pat6_symbol p x h
  · simpa using pat7_symbol p x h
  · simpa using pat8_symbol p x h
  · simpa using pat9_symbol p x h
theorem not_pat2_pat3 (p : Fin n) (x : Finset (Fin n))
    (h2 : Pat 2 p x) (h3 : Pat 3 p x) : False := by
  obtain ⟨r, a, t, hr, ha, hs, hp, hv, hav, heven⟩ := h2
  obtain ⟨r', a', c, w, t', hr', ha', hs', hp', hav', heven', hc, hw⟩ := h3
  have haa : a' = a := hav'.trans hav.symm
  clear hav'
  subst a'
  have hS : (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: t := by
    simpa [dk_bb_pos a ha, F, List.append_assoc] using hs
  have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: (F c ++ dk w ++ .free :: t') := by
    simpa [dk_bb_pos a ha, List.append_assoc, F_cons_append] using hs'
  obtain ⟨j, hj0, hj, hp⟩ := hp
  obtain ⟨j', hj0', hj', hp'⟩ := hp'
  have hrr := mountain_anchor x p r r' a _ _ hr hr' hS hS' j j' hj hj' hp hp'
  subst r'
  have ht : .free :: .free :: t = F c ++ dk w ++ .free :: t' := by
    simpa using List.append_cancel_left (hS.symm.trans hS')
  have hhead : (dk w ++ .free :: t').head? = some .one := by
    rw [List.head?_append, dk_head_one w hw]; rfl
  interval_cases c
  · have hh := congrArg List.head? ht
    simp [F, hhead] at hh
  · have hh := congrArg (fun L : List Sym => L.tail.head?) ht
    simp [F, hhead] at hh
theorem dom_disjoint_reduction (i j : ℕ) (p : Fin n) (x : Finset (Fin n))
    (hi : Pat i p x) (hj : Pat j p x) : i = j ∨ (4 ≤ i ∧ 4 ≤ j) := by
  obtain ⟨hil, hiu⟩ := pat_index i p x hi
  obtain ⟨hjl, hju⟩ := pat_index j p x hj
  have he := (pat_symbol i p x hi).symm.trans (pat_symbol j p x hj)
  by_cases h : i = j
  · exact Or.inl h
  right
  by_contra hh
  have hb : i ≤ 3 ∨ j ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> simp_all
  all_goals first | exact not_pat2_pat3 p x hi hj | exact not_pat2_pat3 p x hj hi
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem zero_run_unique (a b : ℕ) (X Y : List Sym)
    (h : Z a ++ .free :: X = Z b ++ .free :: Y) : a = b ∧ X = Y := by
  induction a generalizing b with
  | zero => cases b <;> simp_all [Z, List.replicate_succ]
  | succ a ih =>
    cases b with
    | zero => simp [Z, List.replicate_succ] at h
    | succ b =>
      have hh : Z a ++ .free :: X = Z b ++ .free :: Y := by
        simpa [Z, List.replicate_succ] using h
      obtain ⟨hab, hxy⟩ := ih b hh
      exact ⟨by omega, hxy⟩
theorem rotate_marked_hill (x : Finset (Fin n)) (p : Fin n) (r a j : ℕ)
    (U B : List Sym) (hj : j < a)
    (hs : (sym x).rotate r = U ++ dk (bb a) ++ .free :: B)
    (hp : ((r + U.length + j : ℕ) : Fin n) = p) :
    (sym x).rotate p.val = O (a-j) ++ Z a ++ .free :: (B ++ U ++ O j) := by
  have ho : O a = O j ++ O (a-j) := by
    simp only [O, ← List.replicate_add]; congr 1; omega
  have hs' : (sym x).rotate r = (U ++ O j) ++
      (O (a-j) ++ Z a ++ .free :: B) := by
    simpa only [dk_bb, ho, List.append_assoc] using hs
  have hh := rotate_after_prefix x r (U ++ O j) _ hs'
  have hi : (r + (U ++ O j).length) % n = p.val := by
    have := congrArg Fin.val hp
    simpa only [Fin.val_natCast, List.length_append, O, List.length_replicate, Nat.add_assoc] using this
  rw [hi] at hh
  simpa [List.append_assoc] using hh
theorem marked_hill_unique (x : Finset (Fin n)) (p : Fin n)
    (r r' a a' j j' : ℕ) (U U' B B' : List Sym)
    (hj : j < a) (hj' : j' < a')
    (hs : (sym x).rotate r = U ++ dk (bb a) ++ .free :: B)
    (hs' : (sym x).rotate r' = U' ++ dk (bb a') ++ .free :: B')
    (hp : ((r + U.length + j : ℕ) : Fin n) = p)
    (hp' : ((r' + U'.length + j' : ℕ) : Fin n) = p) :
    a = a' ∧ j = j' ∧ B ++ U = B' ++ U' := by
  have hh := (rotate_marked_hill x p r a j U B hj hs hp).symm.trans
    (rotate_marked_hill x p r' a' j' U' B' hj' hs' hp')
  have hz : Z a = .zero :: Z (a-1) := by
    conv_lhs => rw [show a = (a-1)+1 by omega]
    simp [Z, List.replicate_succ]
  have hz' : Z a' = .zero :: Z (a'-1) := by
    conv_lhs => rw [show a' = (a'-1)+1 by omega]
    simp [Z, List.replicate_succ]
  rw [hz, hz'] at hh
  obtain ⟨hd, ht⟩ := one_run_unique (a-j) (a'-j') _ _
    (by simpa [List.append_assoc] using hh)
  obtain ⟨ha, hb⟩ := zero_run_unique (a-1) (a'-1) _ _
    (by simpa [List.append_assoc] using ht)
  have haa : a = a' := by omega
  have hjj : j = j' := by omega
  subst a'; subst j'
  exact ⟨rfl, rfl, List.append_cancel_right (by simpa only [List.append_assoc] using hb)⟩
def Hill (x : Finset (Fin n)) (p : Fin n) (u : List Bool) (a : ℕ) (B : List Sym) : Prop :=
  ∃ r j, j < a ∧ (sym x).rotate r = dk u ++ dk (bb a) ++ .free :: B ∧
    ((r + u.length + j : ℕ) : Fin n) = p
theorem Hill.unique {x : Finset (Fin n)} {p : Fin n} {u u' : List Bool}
    {a a' : ℕ} {B B' : List Sym} (h : Hill x p u a B) (h' : Hill x p u' a' B') :
    a = a' ∧ B ++ dk u = B' ++ dk u' := by
  obtain ⟨r,j,hj,hs,hp⟩ := h
  obtain ⟨r',j',hj',hs',hp'⟩ := h'
  obtain ⟨ha,_,ht⟩ := marked_hill_unique x p r r' a a' j j' (dk u) (dk u') B B'
    hj hj' hs hs' (by simpa [dk_length] using hp) (by simpa [dk_length] using hp')
  exact ⟨ha,ht⟩
theorem hill_of_hits (x : Finset (Fin n)) (p : Fin n) (r a : ℕ)
    (u : List Bool) (B : List Sym)
    (hs : (sym x).rotate r = dk u ++ dk (bb a) ++ .free :: B)
    (hp : hits p r u.length (u.length+a)) : Hill x p u a B := by
  obtain ⟨j,hj0,hj,hp⟩ := hp
  exact ⟨r,j-u.length,by omega,hs,by convert hp using 2 <;> omega⟩
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
def Tail (c : ℕ) (w : List Bool) (t : List Sym) := F c ++ dk w ++ .free :: t
theorem tail_unique (c c' : ℕ) (w w' : List Bool) (t t' : List Sym)
    (hw : Dp w) (hw' : Dp w') (he : Tail c w t = Tail c' w' t') :
    c = c' ∧ w = w' ∧ t = t' := by
  have head (D : List Bool) (hD : Dp D) (T : List Sym) :
      (dk D ++ .free :: T).head? = some .one := by
    rw [List.head?_append, dk_head_one D hD]; rfl
  obtain ⟨hc,he⟩ := free_run_unique c c' _ _ (head w hw t) (head w' hw' t')
    (by simpa only [Tail, List.append_assoc] using he)
  obtain ⟨hw,ht⟩ := delimiter_unique _ _ _ _ (free_not_mem_dk _) (free_not_mem_dk _) he
  exact ⟨hc,dk_injective hw,ht⟩
theorem tail_append (c : ℕ) (w : List Bool) (t U : List Sym) :
    Tail c w t ++ U = Tail c w (t ++ U) := by simp [Tail, List.append_assoc]
theorem hill4 {p : Fin n} {x : Finset (Fin n)} {r a c : ℕ} {t : List Sym}
    (h : pat4 p x r a c t) : Hill x p [] a (F 2 ++ F c ++ t) := by
  apply hill_of_hits x p r a []
  · simpa [dk_bb_pos a h.2.1, F, List.append_assoc] using h.2.2.1
  · simpa using h.2.2.2.1
theorem hill5 {p : Fin n} {x : Finset (Fin n)} {r a c : ℕ} {u w : List Bool} {t : List Sym}
    (h : pat5 p x r u a c w t) : Hill x p u a (Tail c w t) := by
  apply hill_of_hits x p r a u
  · simpa [Tail, dk_bb_pos a h.2.2.1, List.append_assoc, F_cons_append] using h.2.2.2.1
  · exact h.2.2.2.2.1
theorem hill6 {p : Fin n} {x : Finset (Fin n)} {r b : ℕ} {w : List Bool} {t : List Sym}
    (h : pat6 p x r b w t) : Hill x p (bb b) 1 (Tail 0 w t) := by
  apply hill_of_hits x p r 1 (bb b)
  · simpa only [Tail, dk_bb_pos b h.2.1, show dk (bb 1) = [.one,.zero] by rfl, F, List.replicate_zero, List.nil_append, List.append_assoc, List.cons_append] using h.2.2.1
  · simpa [bb, two_mul] using h.2.2.2.1
theorem hill7 {p : Fin n} {x : Finset (Fin n)} {r c b e : ℕ} {w : List Bool} {t : List Sym}
    (h : pat7 p x r c b e w t) : Hill x p [] 1 (Tail c (bb b) (Tail e w t)) := by
  apply hill_of_hits x p r 1 []
  · simpa [Tail, dk_bb, O, Z, List.append_assoc, F_cons_append] using h.2.1
  · simpa using h.2.2.1
theorem hill8 {p : Fin n} {x : Finset (Fin n)} {r c b e : ℕ} {u : List Bool}
    (h : pat8 p x r u c b e) : Hill x p u 1 (Tail c (bb b) (F e)) := by
  apply hill_of_hits x p r 1 u
  · simpa only [Tail, dk_bb_pos b h.2.2.1, show dk (bb 1) = [.one,.zero] by rfl, List.append_assoc, List.cons_append, List.nil_append, F_snoc] using h.2.2.2.1
  · exact h.2.2.2.2.1
theorem hill9 {p : Fin n} {x : Finset (Fin n)} {r c e : ℕ} {u : List Bool}
    (h : pat9 p x r u c e) : Hill x p u 1 (Tail (c+2) (bb 1) (F e)) := by
  apply hill_of_hits x p r 1 u
  · simpa [Tail, dk, bb, List.append_assoc, free_three, F_snoc] using h.2.2.1
  · exact h.2.2.2.1
theorem terminal_dk_unique (u v : List Bool) (A B : List Sym)
    (hA : A.getLast? = some .free) (hB : B.getLast? = some .free)
    (h : A ++ dk u = B ++ dk v) : u = v := by
  obtain ⟨A', ha⟩ := List.getLast?_eq_some_iff.mp hA
  obtain ⟨B', hb⟩ := List.getLast?_eq_some_iff.mp hB
  have hh := congrArg List.reverse h
  rw [ha,hb] at hh
  have he : (dk u).reverse ++ .free :: A'.reverse = (dk v).reverse ++ .free :: B'.reverse := by
    simpa using hh
  have hd := (delimiter_unique _ _ _ _ (by simpa using free_not_mem_dk u)
    (by simpa using free_not_mem_dk v) he).1
  apply dk_injective
  simpa using congrArg List.reverse hd
theorem tail_last (c : ℕ) (w : List Bool) (t : List Sym) (ht : EndsF t) :
    (Tail c w t).getLast? = some .free := by
  simpa [Tail, List.append_assoc] using last_free_of_EndsF (F c ++ dk w) t ht
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem free_length_identity (L : List Sym) :
    (L.count .free : ℤ) + 2 * ones L = L.length + sh L := by
  induction L with
  | nil => simp
  | cons a L ih => cases a <;> simp [List.count_cons, sh_cons] <;> omega
theorem free_count_of_hill {x : Finset (Fin n)} {p : Fin n} {u : List Bool}
    {a : ℕ} {B : List Sym} (hn : 2*x.card < n) (hu : IsDyck u)
    (h : Hill x p u a B) : (sym x).count .free = ell x := by
  obtain ⟨r,j,hj,hs,hp⟩ := h
  have hP := good_append _ _ (good_dk u hu) (good_dk (bb a) (dyck_bb a))
  have hB := good_tail x hn r _ B hP hs
  have hg := good_append _ _ hP ((good_free_cons _).mpr hB)
  have hi := free_length_identity (dk u ++ dk (bb a) ++ .free :: B)
  rw [hg.tot, add_zero, ← hs] at hi
  have hc := (List.rotate_perm (sym x) r).count_eq Sym.free
  simp only [List.length_rotate, sym_length, ones_rotate, ones_sym, hc] at hi
  unfold ell
  omega
theorem vv2_eq_one_of_drop (x : Finset (Fin n)) (hn : 2*x.card < n)
    (h2 : 2 ≤ nuV x) (hdrop : gap (MMN.word x) 1 + 2 ≤ nuV x) : vv x 2 = 1 := by
  have hi : nuV x - 2 < gap (MMN.word x) 0 := by change nuV x - 2 < nuV x; omega
  have hf : ((List.range n).filter fun s => decide (nuV x - 2 < gap (MMN.word x) s)) = [0] := by
    have he : ((List.range n).filter fun s => decide (nuV x - 2 < gap (MMN.word x) s)) =
        ((List.range n).filter fun s => decide (s = 0)) := by
      apply List.filter_congr
      intro s hs
      apply decide_eq_decide.mpr
      by_cases h : s = 0
      · subst s; simp [hi]
      · have hm := (antitone_nat_of_succ_le (gap_antitone x hn)) (show 1 ≤ s by omega)
        have hh : ¬ nuV x - 2 < gap (MMN.word x) s := by omega
        simp [h,hh]
    rw [he]
    have hn0 := Nat.pos_of_neZero n
    rw [show n = 1 + (n-1) by omega, List.range_add]
    simp
  simp only [vv, Vl, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]
  simpa only [MMN.word, List.length_ofFn, List.length_cons, List.length_nil] using congrArg List.length hf
theorem pat9_vv2 {p : Fin n} {x : Finset (Fin n)} {r c e : ℕ} {u : List Bool}
    (hn : 2*x.card+3 ≤ n) (h : pat9 p x r u c e) : vv x 2 = 1 := by
  obtain ⟨hr,hu,hs,hp,hnu,hv3⟩ := h
  let A := dk u ++ dk (bb 1) ++ F c ++ F 3 ++ dk (bb 1) ++ F e ++ [.free]
  have hs' : (sym x).rotate r = A := by
    simpa [A,dk,bb,List.append_assoc] using hs
  have h1 := good_dk u hu.1
  have h2 := good_append _ _ h1 (good_dk (bb 1) (dyck_bb 1))
  have h3 := good_append _ _ h2 (good_F c)
  have h4 := good_append _ _ h3 (good_F 3)
  have h5 := good_append _ _ h4 (good_dk (bb 1) (dyck_bb 1))
  have h6 := good_append _ _ h5 (good_F e)
  have h7 := good_append _ _ h6 good_free
  have hQ (s : ℕ) : Q s (MMN.word x) = MMN.bq s u + 2 * (1-s) := by
    rw [Q_of_symbols x r A hs' h7 (by simp [A])]
    dsimp only [A]
    rw [SQ_append _ _ _ h6, SQ_append _ _ _ h5, SQ_append _ _ _ h4,
      SQ_append _ _ _ h3, SQ_append _ _ _ h2, SQ_append _ _ _ h1]
    simp only [SQ_dk, SQ_F, SQ_free_cons, SQ_nil, bq_bb]
    omega
  apply vv2_eq_one_of_drop x (by omega) (by omega)
  have hm := SG_dk_antitone u hu.1 0
  simp only [SG,SQ_dk,Nat.zero_add] at hm
  change Q 1 (MMN.word x) - Q 2 (MMN.word x) + 2 ≤
    Q 0 (MMN.word x) - Q 1 (MMN.word x)
  rw [hQ 0,hQ 1,hQ 2]
  have h01 := bq_step_le 0 u
  simp only [Nat.zero_add] at h01
  norm_num at hm ⊢
  omega
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem bb_dp (b : ℕ) (hb : 0 < b) : Dp (bb b) :=
  ⟨dyck_bb b, by simp only [ne_eq,bb_eq_nil]; omega⟩
theorem not_pat5_pat6 (p : Fin n) (x : Finset (Fin n))
    (h5 : Pat 5 p x) (h6 : Pat 6 p x) : False := by
  obtain ⟨r,u,a,c,w,t,h5⟩ := h5
  obtain ⟨s,b,v,T,h6⟩ := h6
  obtain ⟨ha,he⟩ := (hill5 h5).unique (hill6 h6)
  have hlast := terminal_dk_unique u (bb b) _ _
    (tail_last c w t h5.2.2.2.2.2.2.1)
    (tail_last 0 v T h6.2.2.2.2.2.1) he
  obtain ⟨hc,_,_⟩ := tail_unique c 0 w v (t ++ dk u) (T ++ dk (bb b))
    h5.2.2.2.2.2.1 h6.2.2.2.2.1 (by simpa only [tail_append] using he)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hex,_⟩ := h5
  obtain ⟨_,_,_,_,_,_,hv,hb⟩ := h6
  exact hex ⟨ha,hc,hv,hlast.trans (congrArg bb hb)⟩
theorem five_excludes_tail {p : Fin n} {x : Finset (Fin n)}
    {r a c d b : ℕ} {u w U : List Bool} {t T : List Sym}
    (h5 : pat5 p x r u a c w t) (hH : Hill x p U 1 (Tail d (bb b) T))
    (hb : 0 < b) (hv : V23 x) (hbv : b = vv x 2) (hbc : 2 ≤ b ∨ 1 ≤ d) : False := by
  obtain ⟨ha,he⟩ := (hill5 h5).unique hH
  obtain ⟨hc,hw,_⟩ := tail_unique c d w (bb b) (t ++ dk u) (T ++ dk U)
    h5.2.2.2.2.2.1 (bb_dp b hb) (by simpa only [tail_append] using he)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hex⟩ := h5
  rcases hex with hex | ⟨hc0,hw1⟩
  · exact hex ⟨ha,hv,hw.trans (congrArg bb hbv)⟩
  · have hl := congrArg List.length (hw.symm.trans hw1)
    simp only [bb,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at hl
    omega
theorem not_pat5_pat7 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h5 : Pat 5 p x) (h7 : Pat 7 p x) : False := by
  obtain ⟨r,u,a,c,w,t,h5⟩ := h5
  obtain ⟨s,d,b,e,v,T,h7⟩ := h7
  have hh := hill7 h7
  obtain ⟨_,_,_,_,hv,hb,hbc⟩ := h7
  exact five_excludes_tail h5 hh (by rw [hb]; exact vv2_pos x (by omega) hv) hv hb hbc
theorem not_pat5_pat8 (p : Fin n) (x : Finset (Fin n))
    (h5 : Pat 5 p x) (h8 : Pat 8 p x) : False := by
  obtain ⟨r,u,a,c,w,t,h5⟩ := h5
  obtain ⟨s,U,d,b,e,h8⟩ := h8
  have hh := hill8 h8
  obtain ⟨_,_,hb,_,_,hv,hbv,hbc⟩ := h8
  exact five_excludes_tail h5 hh (by omega) hv hbv (by omega)
theorem not_pat5_pat9 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h5 : Pat 5 p x) (h9 : Pat 9 p x) : False := by
  obtain ⟨r,u,a,c,w,t,h5⟩ := h5
  obtain ⟨s,U,d,e,h9⟩ := h9
  have hb := pat9_vv2 hn h9
  have hh := hill9 h9
  obtain ⟨_,_,_,_,hnu,hv3⟩ := h9
  exact five_excludes_tail h5 hh (by omega) ⟨hnu,by omega⟩ hb.symm (by omega)
theorem six_excludes_tail {p : Fin n} {x : Finset (Fin n)}
    {r b d b' : ℕ} {w U : List Bool} {t T : List Sym}
    (hn : 2*x.card+3 ≤ n) (h6 : pat6 p x r b w t)
    (hH : Hill x p U 1 (Tail d (bb b') T)) (hb' : 0 < b') (hbb : b' ≤ b) : False := by
  obtain ⟨_,he⟩ := (hill6 h6).unique hH
  obtain ⟨_,hw,_⟩ := tail_unique 0 d w (bb b') (t ++ dk (bb b)) (T ++ dk U)
    h6.2.2.2.2.1 (bb_dp b' hb') (by simpa only [tail_append] using he)
  obtain ⟨ht,hQ⟩ := source6 p x hn r b w t h6
  obtain ⟨_,_,_,_,hwd,_,hv,hbv⟩ := h6
  have hh := height_at_least_third x (by omega) hv b hbv w hwd t ht hQ
  rw [hw,height_bb] at hh
  have := hv.2
  omega
theorem not_pat6_pat7 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h6 : Pat 6 p x) (h7 : Pat 7 p x) : False := by
  obtain ⟨r,b,w,t,h6⟩ := h6
  obtain ⟨s,d,b',e,v,T,h7⟩ := h7
  have hh := hill7 h7
  obtain ⟨_,_,_,_,hv,hb',_⟩ := h7
  exact six_excludes_tail hn h6 hh (by rw [hb']; exact vv2_pos x (by omega) hv)
    (by have hb := h6.2.2.2.2.2.2.2; omega)
theorem not_pat6_pat8 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h6 : Pat 6 p x) (h8 : Pat 8 p x) : False := by
  obtain ⟨r,b,w,t,h6⟩ := h6
  obtain ⟨s,U,d,b',e,h8⟩ := h8
  have hh := hill8 h8
  obtain ⟨_,_,hb',_,_,_,hbv',_⟩ := h8
  exact six_excludes_tail hn h6 hh (by omega)
    (by have hb := h6.2.2.2.2.2.2.2; omega)
theorem not_pat6_pat9 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h6 : Pat 6 p x) (h9 : Pat 9 p x) : False := by
  obtain ⟨r,b,w,t,h6⟩ := h6
  obtain ⟨s,U,d,e,h9⟩ := h9
  exact six_excludes_tail hn h6 (hill9 h9) (by omega) h6.2.1
theorem tail_ne_free_dk (e e' : ℕ) (w U : List Bool) (t : List Sym)
    (hw : Dp w) (hU : Dp U) : Tail e w t ≠ F e' ++ dk U := by
  intro he
  have head (D : List Bool) (hD : Dp D) (T : List Sym) :
      (dk D ++ T).head? = some .one := by rw [List.head?_append, dk_head_one D hD]; rfl
  obtain ⟨_,he⟩ := free_run_unique e e' (dk w ++ .free :: t) (dk U)
    (head w hw _) (dk_head_one U hU) (by simpa [Tail,List.append_assoc] using he)
  exact free_not_mem_dk U (by rw [← he]; simp)
theorem seven_excludes_terminal {p : Fin n} {x : Finset (Fin n)}
    {r c b e d b' e' : ℕ} {w U : List Bool} {t : List Sym}
    (hn : 2*x.card+3 ≤ n) (h7 : pat7 p x r c b e w t)
    (hH : Hill x p U 1 (Tail d (bb b') (F e')))
    (hb' : 0 < b') (hU : Dp U) : False := by
  obtain ⟨_,he⟩ := (hill7 h7).unique hH
  have hb : 0 < b := by
    rw [h7.2.2.2.2.2.1]; exact vv2_pos x (by omega) h7.2.2.2.2.1
  obtain ⟨_,_,ht⟩ := tail_unique c d (bb b) (bb b') (Tail e w t) (F e' ++ dk U)
    (bb_dp b hb) (bb_dp b' hb') (by simpa only [dk_nil,List.append_nil,tail_append] using he)
  exact tail_ne_free_dk e e' w U t h7.2.2.2.1 hU ht
theorem not_pat7_pat8 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h7 : Pat 7 p x) (h8 : Pat 8 p x) : False := by
  obtain ⟨r,c,b,e,w,t,h7⟩ := h7
  obtain ⟨s,U,d,b',e',h8⟩ := h8
  exact seven_excludes_terminal hn h7 (hill8 h8) (by have := h8.2.2.1; omega) h8.2.1
theorem not_pat7_pat9 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h7 : Pat 7 p x) (h9 : Pat 9 p x) : False := by
  obtain ⟨r,c,b,e,w,t,h7⟩ := h7
  obtain ⟨s,U,d,e',h9⟩ := h9
  exact seven_excludes_terminal hn h7 (hill9 h9) (by omega) h9.2.1
theorem not_pat8_pat9 (p : Fin n) (x : Finset (Fin n))
    (h8 : Pat 8 p x) (h9 : Pat 9 p x) : False := by
  obtain ⟨r,u,c,b,e,h8⟩ := h8
  obtain ⟨s,U,d,e',h9⟩ := h9
  obtain ⟨_,he⟩ := (hill8 h8).unique (hill9 h9)
  have hb := h8.2.2.1
  obtain ⟨hc,hw,_⟩ := tail_unique c (d+2) (bb b) (bb 1) (F e ++ dk u) (F e' ++ dk U)
    (bb_dp b (by omega)) (bb_dp 1 (by omega)) (by simpa only [tail_append] using he)
  have hl := congrArg List.length hw
  simp only [bb,List.length_append,List.length_replicate] at hl
  have hbc := h8.2.2.2.2.2.2.2
  omega
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem free_prefix_le (m d : ℕ) (X Y : List Sym) (hy : Y.head? = some .one)
    (he : F m ++ X = F d ++ Y) : m ≤ d := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    cases d with
    | zero =>
      have hh := congrArg List.head? he
      simp [F,List.replicate_succ,hy] at hh
    | succ d =>
      have hh : F m ++ X = F d ++ Y := by simpa [F,List.replicate_succ] using he
      have := ih d hh
      omega
theorem four_excludes_tail {p : Fin n} {x : Finset (Fin n)}
    {r a c a' d : ℕ} {u w : List Bool} {t T : List Sym}
    (hn : 2*x.card+3 ≤ n) (h4 : pat4 p x r a c t)
    (hH : Hill x p u a' (Tail d w T)) (hw : Dp w)
    (hac : a' = 1 ∨ d ≤ 1) : False := by
  obtain ⟨ha,he⟩ := (hill4 h4).unique hH
  have hm : c+2 ≤ d := by
    apply free_prefix_le (c+2) d t (dk w ++ .free :: (T ++ dk u))
      (by rw [List.head?_append,dk_head_one w hw]; rfl)
    simpa only [dk_nil,List.append_nil,tail_append,Tail,F,← List.replicate_add,
      Nat.add_comm 2 c,List.append_assoc,List.cons_append] using he
  have ha1 : a = 1 := by omega
  have hc := h4.2.2.2.2.2.2.2
  have hce : c = ell x - 3 := by omega
  have hf := free_count_of_hill (by omega : 2*x.card < n) dyck_nil (hill4 h4)
  obtain ⟨s,j,hj,hs,hp⟩ := hH
  have hc := congrArg (List.count Sym.free) hs
  have hcrot := (List.rotate_perm (sym x) s).count_eq Sym.free
  have cz (v : List Bool) : (dk v).count .free = 0 := List.count_eq_zero.mpr (free_not_mem_dk v)
  rw [hcrot,hf] at hc
  simp only [Tail,List.count_append,List.count_cons,cz,F,List.count_replicate_self,
    beq_self_eq_true,ite_true,Nat.zero_add,Nat.add_zero] at hc
  have hell : 3 ≤ ell x := by unfold ell; omega
  omega
theorem not_pat4_pat5 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h4 : Pat 4 p x) (h5 : Pat 5 p x) : False := by
  obtain ⟨r,a,c,t,h4⟩ := h4
  obtain ⟨s,u,a',d,w,T,h5⟩ := h5
  exact four_excludes_tail hn h4 (hill5 h5) h5.2.2.2.2.2.1 h5.2.2.2.2.2.2.2.2.2.1
theorem not_pat4_pat6 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h4 : Pat 4 p x) (h6 : Pat 6 p x) : False := by
  obtain ⟨r,a,c,t,h4⟩ := h4
  obtain ⟨s,b,w,T,h6⟩ := h6
  exact four_excludes_tail hn h4 (hill6 h6) h6.2.2.2.2.1 (Or.inl rfl)
theorem not_pat4_pat7 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h4 : Pat 4 p x) (h7 : Pat 7 p x) : False := by
  obtain ⟨r,a,c,t,h4⟩ := h4
  obtain ⟨s,d,b,e,w,T,h7⟩ := h7
  have hb : 0 < b := by
    rw [h7.2.2.2.2.2.1]; exact vv2_pos x (by omega) h7.2.2.2.2.1
  exact four_excludes_tail hn h4 (hill7 h7) (bb_dp b hb) (Or.inl rfl)
theorem not_pat4_pat8 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h4 : Pat 4 p x) (h8 : Pat 8 p x) : False := by
  obtain ⟨r,a,c,t,h4⟩ := h4
  obtain ⟨s,u,d,b,e,h8⟩ := h8
  exact four_excludes_tail hn h4 (hill8 h8) (bb_dp b h8.2.2.1) (Or.inl rfl)
theorem not_pat4_pat9 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h4 : Pat 4 p x) (h9 : Pat 9 p x) : False := by
  obtain ⟨r,a,c,t,h4⟩ := h4
  obtain ⟨s,u,d,e,h9⟩ := h9
  exact four_excludes_tail hn h4 (hill9 h9) (bb_dp 1 (by omega)) (Or.inl rfl)
theorem dom_odd_proved (i j : ℕ) (p : Fin n) (x : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (hi4 : 4 ≤ i) (hj4 : 4 ≤ j)
    (hi : Pat i p x) (hj : Pat j p x) : i = j := by
  have hi9 := (pat_index i p x hi).2
  have hj9 := (pat_index j p x hj).2
  wlog hij : i < j
  · by_cases he : i = j
    · exact he
    · exact (this j i p x hn hj4 hi4 hj hi hj9 hi9 (by omega)).symm
  exfalso
  interval_cases i <;> interval_cases j <;> try omega
  all_goals first
    | exact not_pat4_pat5 p x hn hi hj
    | exact not_pat4_pat6 p x hn hi hj
    | exact not_pat4_pat7 p x hn hi hj
    | exact not_pat4_pat8 p x hn hi hj
    | exact not_pat4_pat9 p x hn hi hj
    | exact not_pat5_pat6 p x hi hj
    | exact not_pat5_pat7 p x hn hi hj
    | exact not_pat5_pat8 p x hi hj
    | exact not_pat5_pat9 p x hn hi hj
    | exact not_pat6_pat7 p x hn hi hj
    | exact not_pat6_pat8 p x hn hi hj
    | exact not_pat6_pat9 p x hn hi hj
    | exact not_pat7_pat8 p x hn hi hj
    | exact not_pat7_pat9 p x hn hi hj
    | exact not_pat8_pat9 p x hi hj
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem mountain_wsum (x : Finset (Fin n)) (st : Fin n) (a : ℕ)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x) :
    ∀ d ≤ 2*a, wsum x st d = if d ≤ a then (d : ℤ) else 2*a-d := by
  intro d hd
  induction d with
  | zero => simp [wsum_zero]
  | succ d ih =>
    rw [wsum_succ, ih (by omega)]
    by_cases h : d < a
    · have hs : sgn x (st + (d : Fin n)) = 1 := by simp [sgn,ho d h]
      rw [hs]
      split_ifs <;> push_cast <;> omega
    · have hs : sgn x (st + (d : Fin n)) = -1 := by
        have hh := hz (d-a) (by omega)
        rw [show a+(d-a)=d by omega] at hh
        simp [sgn,hh]
      rw [hs]
      split_ifs <;> push_cast <;> omega
theorem mountain_last_matched (x : Finset (Fin n)) (st : Fin n) (a : ℕ) (ha : 1 ≤ a)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x) :
    st + ((2*a-1 : ℕ) : Fin n) ∈ fac x := by
  have hw := mountain_wsum x st a ho hz
  have hr : ret x st = 2*a := by
    apply ret_eq_of x st (2*a) (by omega)
    · rw [hw _ (by omega)]; split_ifs <;> push_cast <;> omega
    · intro d hd hd'
      rw [hw _ (by omega)]; split_ifs <;> push_cast <;> omega
  have hs : st ∈ x := by simpa using ho 0 (by omega)
  apply Finset.mem_image.mpr
  refine ⟨st,hs,?_⟩
  simp only [mate,hr]
theorem mountain_zeros_matched (x : Finset (Fin n)) (st : Fin n) (a : ℕ)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x) :
    ∀ j < a, st + ((a+j : ℕ) : Fin n) ∈ fac x := by
  intro j hj
  have hh := mountain_last_matched x (st + ((a-1-j : ℕ) : Fin n)) (j+1) (by omega)
    (fun k hk => by
      have ho' := ho (a-1-j+k) (by omega)
      simpa only [Nat.cast_add,add_assoc] using ho')
    (fun k hk => by
      have hz' := hz k (by omega)
      have he : (st + ((a-1-j : ℕ) : Fin n)) + ((j+1+k : ℕ) : Fin n) =
          st + ((a+k : ℕ) : Fin n) := by
        rw [add_assoc,← Nat.cast_add]
        congr 2
        omega
      rwa [he])
  convert hh using 1
  rw [add_assoc,← Nat.cast_add]
  congr 2
  omega
theorem mountain_size_bound (x : Finset (Fin n)) (st : Fin n) (a : ℕ)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hf : st + ((2*a : ℕ) : Fin n) ∉ x) : a ≤ x.card := by
  have ha : a < n := by
    by_contra hh
    have hj : 2*a % n < a := lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_neZero n)) (by omega)
    have hm := ho (2*a % n) hj
    rw [fin_cast_mod] at hm
    exact hf hm
  let A := (Finset.range a).image (fun j : ℕ => st + (j : Fin n))
  have hA : A ⊆ x := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact ho j (Finset.mem_range.mp hj)
  have hcard : A.card = a := by
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj he
    have hfin := add_left_cancel he
    have hv := congrArg Fin.val hfin
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : i<n),
      Nat.mod_eq_of_lt (by omega : j<n)] using hv
  rw [← hcard]
  exact Finset.card_le_card hA
theorem mountain_symbol_prefix (x : Finset (Fin n)) (st : Fin n) (a : ℕ)
    (hn : 2*x.card+3 ≤ n)
    (ho : ∀ j < a, st + (j : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x)
    (hf : st + ((2*a : ℕ) : Fin n) ∉ x)
    (hff : st + ((2*a : ℕ) : Fin n) ∉ fac x) :
    ∃ T, (sym x).rotate st.val = dk (bb a) ++ .free :: T ∧ Good T := by
  have ha := mountain_size_bound x st a ho hf
  have hlen : 2*a+1 ≤ n := by omega
  have hzero := mountain_zeros_matched x st a ho hz
  let S := (sym x).rotate st.val
  have hSl : S.length = n := by simp [S]
  have htake : S.take (2*a+1) = dk (bb a) ++ [.free] := by
    apply List.ext_getElem
    · simp [hSl,dk,bb]; omega
    · intro j hj hj'
      have hjn : j < n := by simp only [List.length_take,hSl] at hj; omega
      have hj2 : j < 2*a+1 := by simp only [List.length_take,hSl] at hj; omega
      rw [List.getElem_take]
      have hh := symbol_get x st.val S rfl j (by omega)
      have hcast : ((st.val+j : ℕ) : Fin n) = st + (j : Fin n) := by simp only [Nat.cast_add,Fin.cast_val_eq_self]
      rw [hcast] at hh
      rw [← hh]
      simp only [dk_bb] at hj' ⊢
      by_cases hja : j < a
      · rw [(symAt_one x _).mpr (ho j hja)]
        simp [O,Z,List.getElem_append_left,hja]
      · by_cases hjb : j < 2*a
        · have hj' : j-a < a := by omega
          have he : a+(j-a)=j := by omega
          have hsym := (symAt_zero x _).mpr ⟨hz (j-a) hj',hzero (j-a) hj'⟩
          rw [he] at hsym
          rw [hsym]
          rw [List.getElem_append_left (by simp [O,Z]; omega),
            List.getElem_append_right (by simp [O]; omega)]
          simp [Z]
        · have he : j = 2*a := by omega
          subst j
          rw [(symAt_free x _).mpr ⟨hf,hff⟩]
          rw [List.getElem_append_right (by simp [O,Z]; omega)]
          simp [O,Z,two_mul]
  have hs : (sym x).rotate st.val = dk (bb a) ++ .free :: S.drop (2*a+1) := by
    have hh := List.take_append_drop (2*a+1) S
    rw [htake] at hh
    simpa using hh.symm
  exact ⟨_,hs,good_tail x (by omega) st.val (dk (bb a)) _ (good_dk _ (dyck_bb a)) hs⟩
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem good_leading (L : List Sym) (h : Good L) :
    (∃ c u, IsDyck u ∧ L = F c ++ dk u) ∨
    (∃ c w T, Dp w ∧ Good T ∧ L = Tail c w T) := by
  obtain ⟨D,Ds,hD,hDs,he⟩ := good_blocks L h
  cases Ds with
  | nil => exact Or.inl ⟨0,D,hD,by simpa [F] using he⟩
  | cons E Es =>
    have he' : L = dk D ++ .free :: (dk E ++ symU Es) := by simpa using he
    have hT := (good_split (dk D) (.free :: (dk E ++ symU Es)) (he' ▸ h)
      (by simpa using hD.1)).2
    have hT' := (good_free_cons _).mp hT
    by_cases hd : D = []
    · subst D
      have he'' : L = .free :: (dk E ++ symU Es) := by simpa using he'
      have hlen : (dk E ++ symU Es).length < L.length := by rw [he'']; simp
      rcases good_leading (dk E ++ symU Es) hT' with ⟨c,u,hu,ht⟩ | ⟨c,w,T,hw,hT,ht⟩
      · exact Or.inl ⟨c+1,u,hu,by rw [he'',ht]; simp [F,List.replicate_succ]⟩
      · exact Or.inr ⟨c+1,w,T,hw,hT,by rw [he'',ht]; simp [Tail,F,List.replicate_succ,List.append_assoc]⟩
    · exact Or.inr ⟨0,D,dk E ++ symU Es,⟨hD,hd⟩,hT',by simpa [Tail,F] using he'⟩
termination_by L.length
theorem good_trailing (L : List Sym) (h : Good L) :
    ∃ T u, Good T ∧ EndsF T ∧ IsDyck u ∧ L = T ++ dk u := by
  obtain ⟨D,Ds,hD,hDs,he⟩ := good_blocks L h
  by_cases hd : Ds = []
  · subst Ds
    exact ⟨[],D,good_nil,Or.inl rfl,hD,by simpa using he⟩
  · obtain ⟨P,hP⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hd)
    let u := Ds.getLast hd
    have hu : IsDyck u := hDs u (List.getLast_mem hd)
    have he' : L = (dk D ++ symU P ++ [.free]) ++ dk u := by
      rw [he,hP]
      simp [u,List.append_assoc]
    refine ⟨_,u,?_,?_,hu,he'⟩
    · exact good_prefix _ _ (he' ▸ h) (by simpa using hu.1)
    · right; simp
theorem mountain_free_count {x : Finset (Fin n)} {r a : ℕ} {T : List Sym}
    (hn : 2*x.card < n) (hs : (sym x).rotate r = dk (bb a) ++ .free :: T) :
    T.count .free + 1 = ell x := by
  have hT := good_tail x hn r (dk (bb a)) T (good_dk _ (dyck_bb a)) hs
  have hgood := good_append _ _ (good_dk _ (dyck_bb a)) ((good_free_cons _).mpr hT)
  have hid := free_length_identity (dk (bb a) ++ .free :: T)
  rw [hgood.tot,add_zero,← hs] at hid
  have hcount := congrArg (List.count Sym.free) hs
  have hr := (List.rotate_perm (sym x) r).count_eq Sym.free
  have hdk : (dk (bb a)).count .free = 0 := List.count_eq_zero.mpr (free_not_mem_dk _)
  simp only [List.count_append,List.count_cons,hdk,beq_self_eq_true,ite_true,Nat.zero_add] at hcount
  simp only [List.length_rotate,sym_length,ones_rotate,ones_sym,hr] at hid
  rw [hr] at hcount
  unfold ell
  omega
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem F_add (c d : ℕ) : F (c+d) = F c ++ F d := by simp only [F,List.replicate_add]
theorem F_three (c : ℕ) (hc : 2 ≤ c) : .free :: F c = F 3 ++ F (c-2) := by
  rw [← F_add]
  simp only [F,show 3+(c-2)=c+1 by omega,List.replicate_succ]
theorem cover_long_free (p : Fin n) (x : Finset (Fin n)) (r a c j : ℕ) (T : List Sym)
    (hr : r < n) (ha : 1 ≤ a) (hc : 2 ≤ c) (hj : j < a)
    (hs : (sym x).rotate r = dk (bb a) ++ .free :: (F c ++ T))
    (hp : ((r + (if a%2=0 then a else 0) + j : ℕ) : Fin n) = p)
    (hnu : 2 ≤ nuV x) (hav : a = vv x 1)
    (hside : a%2 ≠ 0 → 3 ≤ a ∨ c-2 = ell x-3) : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  have hs' : (sym x).rotate r = dk (bb a) ++ F 3 ++ (F (c-2) ++ T) := by
    simpa only [← List.cons_append,F_three c hc,List.append_assoc] using hs
  by_cases heven : a%2=0
  · refine ⟨2,by omega,by omega,r,a,F (c-2) ++ T,hr,ha,?_,?_,hnu,hav,heven⟩
    · simpa [dk_bb_pos a ha,List.append_assoc] using hs'
    · exact ⟨a+j,by omega,by omega,by simpa [heven,Nat.add_assoc] using hp⟩
  · refine ⟨4,by omega,by omega,r,a,c-2,T,hr,ha,?_,?_,hnu,hav,by omega,hside heven⟩
    · simpa [dk_bb_pos a ha,List.append_assoc] using hs'
    · exact ⟨j,by omega,hj,by simpa [heven] using hp⟩
theorem present_suffix (x : Finset (Fin n)) (p : Fin n) (r a j : ℕ)
    (u : List Bool) (T : List Sym) (hj : j<a)
    (hs : (sym x).rotate r = dk (bb a) ++ .free :: (T ++ dk u))
    (hp : ((r+j : ℕ) : Fin n) = p) :
    ∃ s, s<n ∧ (sym x).rotate s = dk u ++ dk (bb a) ++ .free :: T ∧
      hits p s u.length (u.length+a) := by
  let A := dk (bb a) ++ .free :: T
  have hs' : (sym x).rotate r = A ++ dk u := by simpa [A,List.append_assoc] using hs
  have hr := rotate_after_prefix x r A (dk u) hs'
  have hl : A.length + u.length = n := by
    have := congrArg List.length hs'
    simpa only [List.length_rotate,sym_length,List.length_append,dk_length] using this.symm
  refine ⟨(r+A.length)%n,Nat.mod_lt _ (Nat.pos_of_neZero n),?_,u.length+j,by omega,by omega,?_⟩
  · simpa [A,List.append_assoc] using hr
  · rw [Nat.cast_add,fin_cast_mod,Nat.cast_add,Nat.cast_add]
    have hz : (A.length : Fin n) + (u.length : Fin n) = 0 := by rw [← Nat.cast_add,hl]; simp
    calc
      (r : Fin n) + (A.length : Fin n) + ((u.length : Fin n) + (j : Fin n)) =
          (r : Fin n) + ((A.length : Fin n) + (u.length : Fin n)) + (j : Fin n) := by ring
      _ = p := by rw [hz,add_zero,← Nat.cast_add]; exact hp
theorem two_hills_nu (x : Finset (Fin n)) (r a b c e : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : (sym x).rotate r = dk (bb a) ++ .free :: (F c ++ dk (bb b) ++ F e)) : nuV x = 2 := by
  have h1 := good_dk (bb a) (dyck_bb a)
  have h2 := good_append _ _ h1 good_free
  have h3 := good_append _ _ h2 (good_F c)
  have h4 := good_append _ _ h3 (good_dk (bb b) (dyck_bb b))
  have h5 := good_append _ _ h4 (good_F e)
  have hs' : (sym x).rotate r = dk (bb a) ++ [.free] ++ F c ++ dk (bb b) ++ F e := by
    simpa [List.append_assoc] using hs
  have hQ (s : ℕ) : Q s (MMN.word x) = (a-s)+(b-s) := by
    rw [Q_of_symbols x r _ hs' h5 (by simp)]
    rw [SQ_append _ _ _ h4,SQ_append _ _ _ h3,SQ_append _ _ _ h2,SQ_append _ _ _ h1]
    simp
  change Q 0 (MMN.word x) - Q 1 (MMN.word x) = 2
  rw [hQ,hQ]; omega
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem dk_last_zero (u : List Bool) (hu : Dp u) : (dk u).getLast? = some .zero := by
  obtain ⟨v,hv⟩ := hu.1.shape hu.2
  rw [hv,dk_cons,dk_append]
  change ((Sym.one :: dk v) ++ [Sym.zero]).getLast? = some Sym.zero
  exact List.getLast?_concat
theorem endsF_terminal (e : ℕ) (u : List Bool) (hu : IsDyck u)
    (he : EndsF (F e ++ dk u)) : u = [] := by
  by_contra hne
  have hl : (F e ++ dk u).getLast? = some .zero := by
    rw [List.getLast?_append,dk_last_zero u ⟨hu,hne⟩]; rfl
  rcases he with he | he
  · simp [he] at hl
  · rw [he] at hl; cases hl
theorem cover_five_shape (p : Fin n) (x : Finset (Fin n)) (r a c : ℕ)
    (u w : List Bool) (t : List Sym) (hn : 2*x.card+3  ≤  n)
    (hr : r<n) (hu : IsDyck u) (ha : 1 ≤ a) (hw : Dp w) (ht : Good t) (htf : EndsF t)
    (hs : (sym x).rotate r = dk u ++ dk (bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t)
    (hp : hits p r u.length (u.length+a)) (hav : a=vv x 1) (hodd : a%2=1)
    (hac : a=1 ∨ c ≤ 1) : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  by_cases hE1 : ¬ (a=1 ∧ c=0 ∧ V23 x ∧ u=bb (vv x 2))
  · by_cases hE2 : ¬ (a=1 ∧ V23 x ∧ w=bb (vv x 2)) ∨ (c=0 ∧ w=[true,false])
    · exact ⟨5,by omega,by omega,r,u,a,c,w,t,hr,hu,ha,
        by simpa [dk_bb_pos a ha,List.append_assoc] using hs,hp,hw,htf,hav,hodd,hac,hE1,hE2⟩
    · have hex : a=1 ∧ V23 x ∧ w=bb (vv x 2) := by tauto
      have hnot : ¬ (c=0 ∧ w=[true,false]) := by tauto
      obtain ⟨rfl,hv,rfl⟩ := hex
      let b := vv x 2
      have hb : 1 ≤ b := vv2_pos x (by omega) hv
      have hbc : 2 ≤ b ∨ 1 ≤ c := by
        by_contra hh
        have hb1 : b=1 := by omega
        have hc0 : c=0 := by omega
        exact hnot ⟨hc0,by change bb b = _; rw [hb1]; rfl⟩
      rcases good_leading t ht with ⟨e,v,hvD,htv⟩ | ⟨e,v,T,hvD,hT,htv⟩
      · have hvnil : v=[] := endsF_terminal e v hvD (htv ▸ htf)
        subst v
        simp only [dk_nil,List.append_nil] at htv
        subst t
        have hune : u≠[] := by
          intro hu0
          have hs' : (sym x).rotate r = dk (bb 1) ++ .free :: (F c ++ dk (bb b) ++ F (e+1)) := by
            have heF : F (e+1) = .free :: F e := by simp only [F,List.replicate_succ]
            simpa only [hu0,dk_nil,List.nil_append,b,List.append_assoc,List.cons_append,
              F_cons_append,heF] using hs
          have hn2 := two_hills_nu x r 1 b c (e+1) (by omega) hb hs'
          have := hv.1
          omega
        by_cases h8 : 2 ≤ b ∨ c=1
        · refine ⟨8,by omega,by omega,r,u,c,b,e,hr,⟨hu,hune⟩,hb,?_,hp,hv,rfl,h8⟩
          simpa only [b,show dk (bb 1) = [.one,.zero] by rfl,dk_bb_pos _ hb,
            List.append_assoc,List.cons_append,List.nil_append,List.append_nil,F_cons_append,F_snoc] using hs
        · have hb1 : b=1 := by omega
          have hc : 2 ≤ c := by omega
          have hv3 : 1<vv x 3 := by have := hv.2; change b < vv x 3 at this; omega
          refine ⟨9,by omega,by omega,r,u,c-2,e,hr,⟨hu,hune⟩,?_,hp,hv.1,hv3⟩
          have hcF : F c ++ [.free] = F (c-2) ++ F 3 := by
            rw [← F_add]; simp only [F,← List.replicate_succ']; congr 1; omega
          have hs' := hs
          change (sym x).rotate r = dk u ++ dk (bb 1) ++ F c ++ [.free] ++ dk (bb b) ++ [.free] ++ F e at hs'
          rw [hb1] at hs'
          have heF : [.free] ++ F e = F e ++ [.free] := by simpa using (F_snoc e).symm
          have hs'' : (sym x).rotate r = dk u ++ [.one,.zero] ++
              (F c ++ [.free]) ++ [.one,.zero] ++ ([.free] ++ F e) := by
            simpa only [show dk (bb 1) = [.one,.zero] by rfl,List.append_assoc] using hs'
          rw [hcF,heF] at hs''
          simpa only [List.append_assoc] using hs''
      · obtain ⟨j,hj0,hj,hpj⟩ := hp
        have hj : j=u.length := by omega
        subst j
        let s := (r+u.length)%n
        have hs' : (sym x).rotate s = [.one,.zero] ++ F c ++ [.free] ++ O b ++ Z b ++
            F e ++ [.free] ++ dk v ++ [.free] ++ (T ++ dk u) := by
          have hrot := rotate_after_prefix x r (dk u) _
            (by simpa only [List.append_assoc] using hs)
          simpa [s,dk_length,htv,Tail,dk_bb,b,O,Z,List.append_assoc,F_cons_append] using hrot
        refine ⟨7,by omega,by omega,s,c,b,e,v,T++dk u,Nat.mod_lt _ (Nat.pos_of_neZero n),hs',?_,hvD,hv,rfl,hbc⟩
        exact ⟨0,le_rfl,by omega,by simpa [s,Nat.add_zero,fin_cast_mod] using hpj⟩
  · have hex : a=1 ∧ c=0 ∧ V23 x ∧ u=bb (vv x 2) := by tauto
    obtain ⟨rfl,rfl,hv,rfl⟩ := hex
    have hb : 1 ≤ vv x 2 := vv2_pos x (by omega) hv
    refine ⟨6,by omega,by omega,r,vv x 2,w,t,hr,hb,?_,?_,hw,htf,hv,rfl⟩
    · simpa only [show dk (bb 1) = [.one,.zero] by rfl,dk_bb_pos _ hb,F,List.replicate_zero,
        List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using hs
    · simpa [bb,two_mul] using hp
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
def chiPat (p : Fin n) (a : ℕ) (z : Finset (Fin n)) : Prop :=
  ∃ st : Fin n, (∀ j < a, st + (j : Fin n) ∈ z) ∧ (∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ z) ∧
    st + ((2 * a : ℕ) : Fin n) ∉ z ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac z ∧
    ∃ j < a, p = st + (((if a % 2 = 0 then a else 0) + j : ℕ) : Fin n)
theorem coverage_proved (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3  ≤  n)
    (hnu : 2  ≤  nuV x) (hchi : chiPat p (vv x 1) x) :
    ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  obtain ⟨st,ho,hz,hf,hff,j,hj,hp⟩ := hchi
  let a := vv x 1
  have ha : 1 ≤ a := by dsimp [a]; omega
  obtain ⟨T,hs,hT⟩ := mountain_symbol_prefix x st a hn ho hz hf hff
  have hp' : ((st.val+(if a%2=0 then a else 0)+j : ℕ) : Fin n) = p := by
    simpa only [Nat.cast_add,Fin.cast_val_eq_self,add_assoc] using hp.symm
  rcases good_leading T hT with ⟨c,u,hu,ht⟩ | ⟨c,w,R,hw,hR,ht⟩
  · have hc := mountain_free_count (by omega : 2*x.card<n) hs
    have hdu : (dk u).count .free = 0 := List.count_eq_zero.mpr (free_not_mem_dk u)
    rw [ht,List.count_append,hdu,Nat.add_zero] at hc
    simp only [F,List.count_replicate_self] at hc
    have hell : 3 ≤ ell x := by unfold ell; omega
    exact cover_long_free p x st.val a c j (dk u) st.isLt ha (by omega) hj
      (by simpa [ht] using hs) hp' hnu rfl (by intro _; right; omega)
  · by_cases hlong : 2 ≤ c ∧ (a%2=0 ∨ a≠1)
    · apply cover_long_free p x st.val a c j (dk w ++ .free :: R) st.isLt ha hlong.1 hj
        (by simpa [ht,Tail,List.append_assoc] using hs) hp' hnu rfl
      intro hodd
      left
      have := hlong.2
      omega
    · by_cases heven : a%2=0
      · have hc : c ≤ 1 := by omega
        refine ⟨3,by omega,by omega,st.val,a,c,w,R,st.isLt,ha,?_,?_,rfl,heven,hc,hw⟩
        · simpa [ht,Tail,dk_bb_pos a ha,List.append_assoc,F_cons_append] using hs
        · exact ⟨a+j,by omega,by omega,by simpa [heven,Nat.add_assoc] using hp'⟩
      · obtain ⟨t,u,htgood,htf,hu,hRu⟩ := good_trailing R hR
        have hs' : (sym x).rotate st.val = dk (bb a) ++ .free :: (Tail c w t ++ dk u) := by
          simpa [ht,hRu,tail_append,Tail,List.append_assoc] using hs
        have hp0 : ((st.val+j : ℕ) : Fin n) = p := by simpa [heven] using hp'
        obtain ⟨r,hr,hsr,hpr⟩ := present_suffix x p st.val a j u (Tail c w t) hj hs' hp0
        apply cover_five_shape p x r a c u w t hn hr hu ha hw htgood htf
          (by simpa [Tail,List.append_assoc,F_cons_append] using hsr) hpr rfl
          (by omega) (by omega)
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rotate_at_hit (x : Finset (Fin n)) (p : Fin n) (r : ℕ) (A B : List Sym)
    (hs : (sym x).rotate r = A ++ B) (hp : hits p r A.length (A.length+1)) :
    (sym x).rotate p.val = B ++ A := by
  obtain ⟨j,hj0,hj,hp⟩ := hp
  have he : j=A.length := by omega
  subst j
  have hh := rotate_after_prefix x r A B hs
  have hpv := congrArg Fin.val hp
  simp only [Fin.val_natCast] at hpv
  rwa [hpv] at hh
theorem symbol_at_rotation_head (x : Finset (Fin n)) (p : Fin n) (s : Sym) (T : List Sym)
    (hs : (sym x).rotate p.val = s::T) : symAt x p = s := by
  have hh := symbol_get x p.val _ hs 0 (by simp)
  simpa using hh
theorem domain_one_hill (i : ℕ) (p : Fin n) (x : Finset (Fin n))
    (h : Pat i p x) (hs : symAt x p = .one) :
    ∃ u a B, a%2=1 ∧ Hill x p u a B := by
  obtain ⟨hi,hi9⟩ := pat_index i p x h
  have hsym := pat_symbol i p x h
  interval_cases i
  · simp [hs] at hsym
  · simp [hs] at hsym
  · simp [hs] at hsym
  · obtain ⟨r,a,c,t,h⟩ := h
    exact ⟨[],a,_,h.2.2.2.2.2.2.1,hill4 h⟩
  · obtain ⟨r,u,a,c,w,t,h⟩ := h
    exact ⟨u,a,_,h.2.2.2.2.2.2.2.2.1,hill5 h⟩
  · obtain ⟨r,b,w,t,h⟩ := h
    exact ⟨bb b,1,_,rfl,hill6 h⟩
  · obtain ⟨r,c,b,e,w,t,h⟩ := h
    exact ⟨[],1,_,rfl,hill7 h⟩
  · obtain ⟨r,u,c,b,e,h⟩ := h
    exact ⟨u,1,_,rfl,hill8 h⟩
  · obtain ⟨r,u,c,e,h⟩ := h
    exact ⟨u,1,_,rfl,hill9 h⟩
theorem no_pat_free_free (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (B : List Sym)
    (hs : (sym x).rotate p.val = .free :: .free :: B) : ¬ Pat i p x := by
  intro h
  have hfree := symbol_at_rotation_head x p .free _ hs
  have hsym := pat_symbol i p x h
  have hi : i=1 := by
    by_contra hi
    simp only [hi,ite_false] at hsym
    split_ifs at hsym <;> rw [hfree] at hsym <;> cases hsym
  subst i
  obtain ⟨r,u,hr,hu,hs1,hp⟩ := h
  have hh := rotate_at_hit x p r (dk u) (.free :: .one :: .zero :: F (ell x-1))
    (by simpa [List.append_assoc] using hs1) (by simpa [dk_length] using hp)
  have he := congrArg (fun L : List Sym => L.tail.head?) (hh.symm.trans hs)
  simp at he
theorem no_pat_one_zero_one (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (B : List Sym)
    (hs : (sym x).rotate p.val = .one :: .zero :: .one :: B) : ¬ Pat i p x := by
  intro h
  obtain ⟨u,a,T,ha,hH⟩ := domain_one_hill i p x h (symbol_at_rotation_head x p .one _ hs)
  obtain ⟨r,j,hj,hr,hp⟩ := hH
  have hh := rotate_marked_hill x p r a j (dk u) T hj hr (by simpa [dk_length] using hp)
  have hz : Z a = .zero :: Z (a-1) := by
    conv_lhs => rw [show a=(a-1)+1 by omega]
    simp [Z,List.replicate_succ]
  have he : O (a-j) ++ .zero :: (Z (a-1) ++ .free :: (T ++ dk u ++ O j)) =
      O 1 ++ .zero :: .one :: B := by
    simpa [hz,O,List.append_assoc] using hh.symm.trans hs
  obtain ⟨_,he⟩ := one_run_unique (a-j) 1 _ _ he
  have hhead := congrArg List.head? he
  cases hd : a-1 with
  | zero => simp [hd,Z] at hhead
  | succ d => simp [hd,Z,List.replicate_succ] at hhead
theorem no_pat_one_zero_zero_free (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (B : List Sym)
    (hs : (sym x).rotate p.val = .one :: .zero :: .zero :: .free :: B) : ¬ Pat i p x := by
  intro h
  obtain ⟨u,a,T,ha,hH⟩ := domain_one_hill i p x h (symbol_at_rotation_head x p .one _ hs)
  obtain ⟨r,j,hj,hr,hp⟩ := hH
  have hh := rotate_marked_hill x p r a j (dk u) T hj hr (by simpa [dk_length] using hp)
  have hz : Z a = .zero :: Z (a-1) := by
    conv_lhs => rw [show a=(a-1)+1 by omega]
    simp [Z,List.replicate_succ]
  have he : O (a-j) ++ .zero :: (Z (a-1) ++ .free :: (T ++ dk u ++ O j)) =
      O 1 ++ .zero :: (Z 1 ++ .free :: B) := by
    simpa only [hz,show O 1 = [Sym.one] by rfl,show Z 1 = [Sym.zero] by rfl,
      List.append_assoc,List.cons_append,List.nil_append] using hh.symm.trans hs
  obtain ⟨_,he⟩ := one_run_unique (a-j) 1 _ _ he
  have he' := (zero_run_unique (a-1) 1 _ _ he).1
  omega
theorem image6_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 6 v p x y) : ∃ T, (sym y).rotate p.val = .one :: .zero :: .one :: T := by
  obtain ⟨r,b,w,t,hx,hy⟩ := h
  let A := [.free] ++ O (b-1) ++ Z (b-1) ++ [.free]
  have hA : A.length=2*b := by simp [A,O,Z]; have := hx.2.1; omega
  have hh := rotate_at_hit y p r A (.one :: .zero :: .one :: (dk w ++ .zero :: t))
    (by simpa [A,img6,List.append_assoc] using hy) (by rw [hA]; exact hx.2.2.2.1)
  exact ⟨_,by simpa using hh⟩
theorem image7_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 7 v p x y) : ∃ T, (sym y).rotate p.val = .free :: .free :: T := by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ := h
  have hh := rotate_at_hit y p r [] (img7 c b e w t) (by simpa using hy) hx.2.2.1
  exact ⟨_,by simpa [img7,List.append_assoc] using hh⟩
theorem image8_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 8 v p x y) : ∃ T, (sym y).rotate p.val = .one :: .zero :: .zero :: .free :: T := by
  obtain ⟨r,u,c,b,e,hx,hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.one :: .zero :: .zero :: .free :: (F c ++ O (b-1) ++ Z (b-1) ++ [.free] ++ F e ++ [.one]))
    (by simpa [img8,List.append_assoc,F_cons_append] using hy)
    (by simpa [dk_length] using hx.2.2.2.2.1)
  exact ⟨_,by simpa [List.append_assoc] using hh⟩
theorem image9_display (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 9 v p x y) : ∃ T, (sym y).rotate p.val = .free :: .free :: T := by
  obtain ⟨r,u,c,e,hx,hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.free :: .free :: (F c ++ [.one,.zero,.free] ++ [.one,.zero] ++ F e ++ [.free]))
    (by simpa [img9,List.append_assoc] using hy)
    (by simpa [dk_length] using hx.2.2.2.1)
  exact ⟨_,by simpa [List.append_assoc] using hh⟩
theorem image6_not_dom (j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 6 v p x y) : ¬ Pat j p y := by
  obtain ⟨r,b,w,t,hx,hy⟩ := h
  let A := [.free] ++ O (b-1) ++ Z (b-1) ++ [.free]
  have hA : A.length=2*b := by simp [A,O,Z]; have := hx.2.1; omega
  have hh := rotate_at_hit y p r A (.one :: .zero :: .one :: (dk w ++ .zero :: t))
    (by simpa [A,img6,List.append_assoc] using hy) (by rw [hA]; exact hx.2.2.2.1)
  exact no_pat_one_zero_one j p y _ (by simpa using hh)
theorem image7_not_dom (j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 7 v p x y) : ¬ Pat j p y := by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ := h
  have hh := rotate_at_hit y p r [] (img7 c b e w t) (by simpa using hy) hx.2.2.1
  exact no_pat_free_free j p y _ (by simpa [img7,List.append_assoc] using hh)
theorem image8_not_dom (j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 8 v p x y) : ¬ Pat j p y := by
  obtain ⟨r,u,c,b,e,hx,hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.one :: .zero :: .zero :: .free :: (F c ++ O (b-1) ++ Z (b-1) ++ [.free] ++ F e ++ [.one]))
    (by simpa [img8,List.append_assoc,F_cons_append] using hy)
    (by simpa [dk_length] using hx.2.2.2.2.1)
  exact no_pat_one_zero_zero_free j p y _ (by simpa [List.append_assoc] using hh)
theorem image9_not_dom (j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (h : MMN.Rules.Rel 9 v p x y) : ¬ Pat j p y := by
  obtain ⟨r,u,c,e,hx,hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.free :: .free :: (F c ++ [.one,.zero,.free] ++ [.one,.zero] ++ F e ++ [.free]))
    (by simpa [img9,List.append_assoc] using hy)
    (by simpa [dk_length] using hx.2.2.2.1)
  exact no_pat_free_free j p y _ (by simpa [List.append_assoc] using hh)
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem not_image7_image9 (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2*x.card+3  ≤  n) (h : MMN.Rules.Rel 7 v p x y)
    (h' : MMN.Rules.Rel 9 v' p x' y) : False := by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ := h
  obtain ⟨r',u,c',e',hx',hy'⟩ := h'
  have hh := rotate_at_hit y p r [] (img7 c b e w t) (by simpa using hy) hx.2.2.1
  have hh' := rotate_at_hit y p r' (dk u)
    (.free :: .free :: (F c' ++ [.one,.zero,.free] ++ [.one,.zero] ++ F e' ++ [.free]))
    (by simpa [img9,List.append_assoc] using hy') (by simpa [dk_length] using hx'.2.2.2.1)
  have hs : (sym y).rotate p.val = F (c+3) ++ (dk (bb b) ++ F e ++ .one :: (dk w ++ .zero :: t)) := by
    simp only [img7,List.append_nil,List.append_assoc,List.cons_append,List.nil_append,F_cons_append] at hh
    simpa only [dk_bb,F,List.replicate_succ,List.append_assoc,List.cons_append] using hh
  have hs' : (sym y).rotate p.val = F (c'+2) ++
      (dk (bb 1) ++ .free :: (dk (bb 1) ++ F e' ++ .free :: dk u)) := by
    simpa only [show dk (bb 1) = [.one,.zero] by rfl,F,List.replicate_succ,
      List.append_assoc,List.cons_append,List.nil_append] using hh'
  have hb : 0<b := by rw [hx.2.2.2.2.2.1]; exact vv2_pos x (by omega) hx.2.2.2.2.1
  have head (D : List Bool) (hD : Dp D) (T : List Sym) :
      (dk D ++ T).head? = some .one := by rw [List.head?_append,dk_head_one D hD]; rfl
  obtain ⟨_,hM⟩ := free_run_unique (c+3) (c'+2) _ _
    (by simpa only [List.append_assoc] using head (bb b) (bb_dp b hb) _)
    (head (bb 1) (bb_dp 1 (by omega)) _) (hs.symm.trans hs')
  obtain ⟨_,hT⟩ := mountain_run_unique b 1 _ _ hb (by omega)
    (by simpa only [List.append_assoc] using hM)
  have hT' : F e ++ (.one :: (dk w ++ .zero :: t)) =
      F 1 ++ (.one :: .zero :: .free :: (F e' ++ dk u)) := by
    simpa only [show dk (bb 1) = [.one,.zero] by rfl,show F 1 = [.free] by rfl,
      List.append_assoc,List.cons_append,List.nil_append,F_cons_append] using hT
  obtain ⟨_,hW⟩ := free_run_unique e 1 _ _ rfl rfl hT'
  have hhead := congrArg (fun L : List Sym => L.tail.head?) hW
  have hw := dk_head_one w hx.2.2.2.1
  simp [List.head?_append,hw] at hhead
theorem image_high_disjoint (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2*x.card+3  ≤  n) (hn' : 2*x'.card+3  ≤  n) (hi : 6 ≤ i) (hj : 6 ≤ j)
    (h : MMN.Rules.Rel i v p x y) (h' : MMN.Rules.Rel j v' p x' y) : i=j := by
  have hi9 := (pat_index i p x (rel_pat i v p x y h)).2
  have hj9 := (pat_index j p x' (rel_pat j v' p x' y h')).2
  wlog hij : i<j
  · by_cases he : i=j
    · exact he
    · exact (this j i v' v p x' x y hn' hn hj hi h' h hj9 hi9 (by omega)).symm
  exfalso
  interval_cases i <;> interval_cases j <;> try omega
  · obtain ⟨T,ht⟩ := image6_display v p x y h
    obtain ⟨T',ht'⟩ := image7_display v' p x' y h'
    have := ht.symm.trans ht'; simp at this
  · obtain ⟨T,ht⟩ := image6_display v p x y h
    obtain ⟨T',ht'⟩ := image8_display v' p x' y h'
    have := ht.symm.trans ht'; simp at this
  · obtain ⟨T,ht⟩ := image6_display v p x y h
    obtain ⟨T',ht'⟩ := image9_display v' p x' y h'
    have := ht.symm.trans ht'; simp at this
  · obtain ⟨T,ht⟩ := image7_display v p x y h
    obtain ⟨T',ht'⟩ := image8_display v' p x' y h'
    have := ht.symm.trans ht'; simp at this
  · exact not_image7_image9 v v' p x x' y hn h h'
  · obtain ⟨T,ht⟩ := image8_display v p x y h
    obtain ⟨T',ht'⟩ := image9_display v' p x' y h'
    have := ht.symm.trans ht'; simp at this
end MMN.Disj
namespace MMN.Top
open KneserW KneserFactor MMN.Glider Fin.CommRing
theorem r10_replicate_false (m : ℕ) : r10 (List.replicate m false) = List.replicate m false := by
  induction m with
  | zero => simp
  | succ m ih => simpa [List.replicate_succ] using congrArg (List.cons false) ih
theorem r10_single_run (k m : ℕ) :
    r10 (List.replicate (k + 1) true ++ List.replicate (m + 1) false) =
      List.replicate k true ++ List.replicate m false := by
  induction k with
  | zero => simp [List.replicate_succ, r10_replicate_false]
  | succ k ih =>
      simpa only [List.replicate_succ, List.cons_append, r10_tt] using
        congrArg (List.cons true) ih
theorem first_gap_single_run (k m : ℕ) :
    Q 0 (List.replicate (k + 1) true ++ List.replicate (m + 1) false) -
      Q 1 (List.replicate (k + 1) true ++ List.replicate (m + 1) false) = 1 := by
  have hhead : (List.replicate (k + 1) true ++ List.replicate (m + 1) false).head? ≠
      some false := by simp [List.replicate_succ]
  simp [Q, rc_of_head _ hhead, r10_single_run, List.count_replicate]
theorem word_sBlock_rotate {n k : ℕ} [NeZero n] (hk : k ≤ n) (i : Fin n) :
    (word (MMN.sBlock n k i.val)).rotate i.val =
      List.replicate k true ++ List.replicate (n - k) false := by
  rw [MMN.word_rotate]
  apply List.ext_getElem (by simp; omega)
  intro j hj hj'
  have hjn : j < n := by simpa using hj
  have hm : i + ((j : ℕ) : Fin n) ∈ MMN.sBlock n k i.val ↔ j < k := by
    simpa only [Nat.cast_add, Fin.cast_val_eq_self] using
      (MMN.mem_sBlock (i := i.val) hk hjn)
  have hjcast : ((j : ℕ) : Fin n) = ⟨j, hjn⟩ := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt hjn]
  rw [hjcast] at hm
  by_cases hjk : j < k
  · simpa [hjk] using hm.mpr hjk
  · simpa [List.getElem_append, hjk] using (mt hm.mp hjk)
theorem first_gap_sBlock {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : k < n)
    (i : Fin n) :
    Q 0 (word (MMN.sBlock n k i.val)) - Q 1 (word (MMN.sBlock n k i.val)) = 1 := by
  have hr : (word (MMN.sBlock n k i.val)) ~r
      (List.replicate k true ++ List.replicate (n - k) false) :=
    ⟨i.val, word_sBlock_rotate hkn.le i⟩
  rw [Q_isRotated 0 hr, Q_isRotated 1 hr]
  have h1 : k - 1 + 1 = k := by omega
  have h2 : n - k - 1 + 1 = n - k := by omega
  simpa only [h1, h2] using first_gap_single_run (k - 1) (n - k - 1)
end MMN.Top
namespace MMN.Top
open KneserW KneserFactor MMN.Glider MMN.Part Fin.CommRing
theorem last_ne_true_tail {a : Bool} {l : List Bool}
    (h : (a :: l).getLast? ≠ some true) : l.getLast? ≠ some true := by
  intro he
  apply h
  simp [List.getLast?_cons, he]
theorem zero_gap_all_false : ∀ l : List Bool, l.getLast? ≠ some true →
    l.count true = (r10 l).count true → l = List.replicate l.length false
  | [], _, _ => by simp
  | [true], h, _ => by simp at h
  | false :: t, h, he => by
      have ht := zero_gap_all_false t (last_ne_true_tail h) (by simpa using he)
      simpa [List.replicate_succ] using congrArg (List.cons false) ht
  | true :: false :: t, _, he => by
      have hl := count_r10_le t
      simp only [List.count_cons, r10_tf] at he
      simp at he
      omega
  | true :: true :: t, h, he => by
      have ht := zero_gap_all_false (true :: t) (last_ne_true_tail h) (by simpa using he)
      have hc := congrArg (List.count true) ht
      simp [List.count_replicate] at hc
termination_by l => l.length
theorem one_gap_shape : ∀ l : List Bool, l.getLast? ≠ some true →
    l.count true = (r10 l).count true + 1 →
    ∃ a b c, l = List.replicate a false ++ List.replicate (b + 1) true ++
      List.replicate (c + 1) false
  | [], _, he => by simp at he
  | [true], h, _ => by simp at h
  | false :: t, h, he => by
      obtain ⟨a, b, c, ht⟩ := one_gap_shape t (last_ne_true_tail h) (by simpa using he)
      exact ⟨a + 1, b, c, by simpa [List.replicate_succ] using congrArg (List.cons false) ht⟩
  | true :: false :: t, h, he => by
      have hz : t.count true = (r10 t).count true := by simpa using he
      have ht := zero_gap_all_false t (last_ne_true_tail (last_ne_true_tail h)) hz
      refine ⟨0, 0, t.length, ?_⟩
      simpa [List.replicate_succ] using congrArg (fun u => true :: false :: u) ht
  | true :: true :: t, h, he => by
      obtain ⟨a, b, c, ht⟩ := one_gap_shape (true :: t) (last_ne_true_tail h) (by simpa using he)
      cases a with
      | zero =>
          refine ⟨0, b + 1, c, ?_⟩
          simpa [List.replicate_succ] using congrArg (List.cons true) ht
      | succ a => simp [List.replicate_succ] at ht
termination_by l => l.length
theorem word_injective {n : ℕ} [NeZero n] :
    Function.Injective (MMN.word : Finset (Fin n) → List Bool) := by
  intro x y he
  have hf := List.ofFn_inj.mp he
  ext j
  have hj := congrFun hf j
  simpa using hj
theorem sBlock_of_first_gap_one {n : ℕ} [NeZero n]
    (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hgap : Q 0 (MMN.word x) - Q 1 (MMN.word x) = 1) :
    ∃ i < n, x = MMN.sBlock n x.card i := by
  obtain ⟨cut, hcx, hcf⟩ := MMN.exists_unmatched x hx
  obtain ⟨Ds, hne, hD, hw, _⟩ := MMN.cut_exists x hx cut hcx hcf
  have hr : MMN.word x ~r xU Ds := ⟨cut.val, hw⟩
  have hlast : (xU Ds).getLast? ≠ some true := by
    have hh : (xU Ds).getLast? = some false := by
      apply getLast_flatten _ (by simpa using hne)
      intro U hU
      obtain ⟨D, hmem, rfl⟩ := List.mem_map.mp hU
      exact (hD D hmem).getLast
    simp [hh]
  rw [Q_isRotated 0 hr, Q_isRotated 1 hr] at hgap
  have hdel : (xU Ds).count true = (r10 (xU Ds)).count true + 1 := by
    have hg : (xU Ds).count true - (r10 (xU Ds)).count true = 1 := by
      simpa [Q, rc_of_not _ hlast] using hgap
    omega
  obtain ⟨a, b, c, hshape⟩ := one_gap_shape (xU Ds) hlast hdel
  have hc : (xU Ds).count true = x.card := by
    have hq := Q_isRotated 0 hr
    simpa [Q, count_word] using hq.symm
  have hb : b + 1 = x.card := by
    simpa [hshape, List.count_replicate] using hc
  have hlen : a + (b + 1) + (c + 1) = n := by
    have hl := congrArg List.length hw
    simpa [MMN.word, hshape, Nat.add_assoc] using hl.symm
  let i : Fin n := cut + (a : Fin n)
  have hrot : (MMN.word x).rotate i.val =
      List.replicate x.card true ++ List.replicate (n - x.card) false := by
    rw [← word_rotate_offset x cut a, hw, hshape, List.append_assoc]
    have ha : a = (List.replicate a false).length := by simp
    conv_lhs => arg 2; rw [ha]
    rw [List.rotate_append_length_eq]
    rw [List.append_assoc, ← List.replicate_add, hb]
    congr 2
    omega
  refine ⟨i.val, i.isLt, word_injective (List.rotate_injective i.val ?_)⟩
  exact hrot.trans (word_sBlock_rotate (by omega) i).symm
end MMN.Top
namespace MMN.Top
theorem finite_positive_lists (k : ℕ) :
    {p : List ℕ | (∀ j ∈ p, 0 < j) ∧ p.sum ≤ k}.Finite := by
  induction k with
  | zero =>
      apply (Set.finite_singleton ([] : List ℕ)).subset
      intro p hp
      have hlen := List.length_le_sum_of_one_le p (fun j hj => hp.1 j hj)
      have hsum := hp.2
      have : p.length = 0 := by omega
      simpa using List.length_eq_zero_iff.mp this
  | succ k ih =>
      apply ((Set.Finite.image2 List.cons (Set.finite_Iic (k + 1)) ih).insert []).subset
      intro p hp
      cases p with
      | nil => exact Set.mem_insert _ _
      | cons j p =>
          apply Set.mem_insert_of_mem
          refine ⟨j, ?_, p, ?_, rfl⟩
          · have := hp.2
            simp only [List.sum_cons] at this
            exact Nat.le_of_add_right_le this
          · refine ⟨fun a ha => hp.1 a (by simp [ha]), ?_⟩
            have hj := hp.1 j (by simp)
            have hs := hp.2
            simp only [List.sum_cons] at hs
            omega
theorem reach_of_finite_range {α β : Type*} [LinearOrder β]
    (ψ : α → β) (top : β) (hfin : (Set.range ψ).Finite)
    (R : α → α → Prop)
    (hstep : ∀ a, ψ a ≠ top → ∃ b, Relation.EqvGen R a b ∧ ψ a < ψ b) :
    ∀ a, ∃ b, Relation.EqvGen R a b ∧ ψ b = top := by
  classical
  intro a
  let S : Set β := {p | ∃ b, Relation.EqvGen R a b ∧ ψ b = p}
  have hS : S.Finite := hfin.subset (by
    rintro p ⟨b, _, rfl⟩
    exact ⟨b, rfl⟩)
  have hne : S.Nonempty := ⟨ψ a, a, Relation.EqvGen.refl a, rfl⟩
  obtain ⟨p, hp, hmax⟩ := hS.exists_maximal hne
  obtain ⟨b, hab, rfl⟩ := hp
  refine ⟨b, hab, ?_⟩
  by_contra h
  obtain ⟨c, hbc, hlt⟩ := hstep b h
  have hc : ψ c ∈ S := ⟨c, hab.trans _ _ _ hbc, rfl⟩
  exact (not_le_of_gt hlt) (hmax hc (le_of_lt hlt))
theorem lex_reach_of_positive_sum {α : Type*} (k : ℕ) (ψ : α → List ℕ)
    (hpos : ∀ a j, j ∈ ψ a → 0 < j) (hsum : ∀ a, (ψ a).sum = k)
    (R : α → α → Prop)
    (hstep : ∀ a, ψ a ≠ [k] →
      ∃ b, Relation.EqvGen R a b ∧ List.Lex (· < ·) (ψ a) (ψ b)) :
    ∀ a, ∃ b, Relation.EqvGen R a b ∧ ψ b = [k] := by
  have hfin : (Set.range ψ).Finite := (finite_positive_lists k).subset (by
    rintro p ⟨a, rfl⟩
    exact ⟨hpos a, (hsum a).le⟩)
  exact reach_of_finite_range ψ [k] hfin R hstep
theorem singleton_iff_length_one_of_sum (p : List ℕ) (k : ℕ) (hsum : p.sum = k) :
    p = [k] ↔ p.length = 1 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp h
    simpa using hsum
open KneserW KneserFactor MMN.Part Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem nu_one_iff (x : Finset (Fin n)) (hk : 1 ≤ x.card) (hx : 2 * x.card < n) :
    nuV x = 1 ↔ ∃ i < n, x = MMN.sBlock n x.card i := by
  constructor
  · exact sBlock_of_first_gap_one x hx
  · rintro ⟨i, hi, he⟩
    change Q 0 (MMN.word x) - Q 1 (MMN.word x) = 1
    calc
      _ = Q 0 (MMN.word (MMN.sBlock n x.card i)) -
          Q 1 (MMN.word (MMN.sBlock n x.card i)) := by rw [← he]
      _ = 1 := first_gap_sBlock hk (by omega) ⟨i, hi⟩
theorem psiX_top (x : Finset (Fin n)) (hk : 1 ≤ x.card) (hx : 2 * x.card < n) :
    psiX x = [x.card] ↔ nuV x = 1 := by
  have hsum := (isPart_psiX x hx).2.2.2
  have hlen : (psiX x).length = nuV x := by simp [psiX, psi, Vl, nuV]
  rw [singleton_iff_length_one_of_sum (psiX x) x.card hsum, hlen]
theorem lex_reach {α : Type*} (k : ℕ) (ψ : α → List ℕ) (hP : ∀ a, IsPart k (ψ a))
    (R : α → α → Prop) (hstep : ∀ a, ψ a ≠ [k] → ∃ b, Relation.EqvGen R a b ∧ PLT (ψ a) (ψ b)) :
    ∀ a, ∃ b, Relation.EqvGen R a b ∧ ψ b = [k] := by
  exact lex_reach_of_positive_sum k ψ (fun a => (hP a).2.1)
    (fun a => (hP a).2.2) R hstep
theorem reach_sv {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) (R : MMN.V n k → MMN.V n k → Prop)
    (hstep : ∀ v : MMN.V n k, psiX v.1 ≠ [k] → ∃ w, Relation.EqvGen R v w ∧ PLT (psiX v.1) (psiX w.1)) :
    ∀ v : MMN.V n k, ∃ i, Relation.EqvGen R v (MMN.sv n k (by omega) i) := by
  intro v
  have hP : ∀ w : MMN.V n k, IsPart k (psiX w.1) := by
    intro w
    simpa only [w.2] using (isPart_psiX w.1 (by simpa only [w.2] using hn)).2
  obtain ⟨w, hvw, hw⟩ := lex_reach k (fun w : MMN.V n k => psiX w.1) hP R hstep v
  have hwk : 1 ≤ w.1.card := by simpa only [w.2] using hk
  have hwn : 2 * w.1.card < n := by simpa only [w.2] using hn
  have hnu : nuV w.1 = 1 := (psiX_top w.1 hwk hwn).mp (by simpa only [w.2] using hw)
  obtain ⟨i, _, hi⟩ := (nu_one_iff w.1 hwk hwn).mp hnu
  have he : w = MMN.sv n k (by omega) i := Subtype.ext (by simpa only [MMN.sv, w.2] using hi)
  exact ⟨i, he ▸ hvw⟩
end MMN.Top
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem nu_two_summands (x : Finset (Fin n)) (w : List Bool) (hw : Dp w)
    (a : ℕ) (ha : 1 ≤ a) (R : List Sym)
    (hQ : ∀ s, Q s (MMN.word x) = MMN.bq s w + MMN.bq s (bb a) + SQ s R) :
    2 ≤ nuV x := by
  have h0 := hQ 0
  have h1 := hQ 1
  have hw' := bq_first_drop w hw
  have hm := SQ_step_le 0 R
  simp only [Nat.zero_add] at hm
  simp only [bq_bb, Nat.sub_zero] at h0 h1
  change 2 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x)
  omega
theorem nu_pat3 (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (r a c : ℕ) (w : List Bool) (t : List Sym) (h : pat3 p x r a c w t) : 2 ≤ nuV x := by
  have hs := (source3 p x hn r a c w t h).2
  obtain ⟨_,ha,_,_,_,_,_,hw⟩ := h
  exact nu_two_summands x w hw a ha t hs
theorem nu_pat5_bounds (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym)
    (h : pat5 p x r u a c w t) : 2 ≤ nuV x ∧ (u ≠ [] → 3 ≤ nuV x) := by
  have hs := (source5 p x hn r u a c w t h).2
  obtain ⟨_,hu,ha,_,_,hw,_⟩ := h
  have h0 := hs 0
  have h1 := hs 1
  have hw' := bq_first_drop w hw
  have hm := SQ_step_le 0 t
  have hu' := bq_step_le 0 u
  simp only [Nat.zero_add] at hu'
  simp only [Nat.zero_add] at hm
  simp only [bq_bb, Nat.sub_zero] at h0 h1
  change 2 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x) ∧
    (u ≠ [] → 3 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x))
  constructor
  · omega
  · intro hne
    have := bq_first_drop u ⟨hu,hne⟩
    omega
theorem domain_nu (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (h : Pat i p x) : 2 ≤ nuV x := by
  obtain ⟨hil,hiu⟩ := pat_index i p x h
  interval_cases i
  · obtain ⟨r,u,h⟩ := h
    have h0 := Q_pat1 p x hn r u h 0
    have h1 := Q_pat1 p x hn r u h 1
    have hu := bq_first_drop u h.2.1
    simp only [ite_true, ite_false, Nat.one_ne_zero] at h0 h1
    change 2 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x)
    omega
  · obtain ⟨r,a,t,_,_,_,_,h,_⟩ := h; exact h
  · obtain ⟨r,a,c,w,t,h⟩ := h; exact nu_pat3 p x hn r a c w t h
  · obtain ⟨r,a,c,t,_,_,_,_,h,_⟩ := h; exact h
  · obtain ⟨r,u,a,c,w,t,h⟩ := h; exact (nu_pat5_bounds p x hn r u a c w t h).1
  · obtain ⟨r,b,w,t,_,_,_,_,_,_,hv,_⟩ := h; have := hv.1; omega
  · obtain ⟨r,c,b,e,w,t,_,_,_,_,hv,_⟩ := h; have := hv.1; omega
  · obtain ⟨r,u,c,b,e,_,_,_,_,_,hv,_⟩ := h; have := hv.1; omega
  · obtain ⟨r,u,c,e,_,_,_,_,hv,_⟩ := h; omega
theorem nu_edit_bound (x y : Finset (Fin n)) (A B : ℕ)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ A then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ B then 1 else 0)) : nuV x ≤ nuV y + 1 := by
  have h0 := hQ 0
  have h1 := hQ 1
  simp only [Nat.zero_le, ite_true] at h0
  change Q 0 (MMN.word x) - Q 1 (MMN.word x) ≤
    Q 0 (MMN.word y) - Q 1 (MMN.word y) + 1
  split_ifs at h1 <;> omega
theorem nu_edit_eq (x y : Finset (Fin n)) (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ A then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ B then 1 else 0)) : nuV y = nuV x := by
  have h0 := hQ 0
  have h1 := hQ 1
  simp only [Nat.zero_le, hA, hB, ite_true] at h0 h1
  change Q 0 (MMN.word y) - Q 1 (MMN.word y) = Q 0 (MMN.word x) - Q 1 (MMN.word x)
  omega
theorem single_image_rule (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (h : MMN.Rules.Rel i v p x y) (hy1 : nuV y = 1) :
    i = 1 ∨ i = 5 := by
  have hp := rel_pat i v p x y h
  obtain ⟨hil,hiu⟩ := pat_index i p x hp
  have hnx := domain_nu i p x hn hp
  have hc := rule_card i v p x y hn h
  have hlen (z : Finset (Fin n)) : (psiX z).length = nuV z := by simp [psiX,psi,Vl,nuV]
  interval_cases i
  · exact Or.inl rfl
  · obtain ⟨r,a,t,hx,hy⟩ := h
    have hs := Q_mountain_split x y (by omega) r a t v hx.2.1
      (by simpa [dk_bb_pos a hx.2.1, F, List.append_assoc] using hx.2.2.1)
      (by simpa [img2, dk_bb, List.append_assoc] using hy)
    have h0 := hs 0
    have h1 := hs 1
    have ha := hx.2.1
    have heven := hx.2.2.2.2.2.2
    simp only [Nat.zero_le, ite_true, show ¬ (1:ℕ) ≤ 0 by omega, ite_false] at h0 h1
    change Q 0 (MMN.word y) - Q 1 (MMN.word y) = 1 at hy1
    change 2 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x) at hnx
    split_ifs at h1 <;> omega
  · obtain ⟨r,a,c,w,t,hx,hy⟩ := h
    have hs := Q_rule3 p x y hn r a c w t hx hy
    obtain ⟨_,ha,_,_,_,heven,_,hw⟩ := hx
    have he := nu_edit_eq x y (a-1) (hgt w) (by omega) (height_pos w hw) hs
    omega
  · obtain ⟨r,a,c,t,hx,hy⟩ := h
    have hs := Q_mountain_split x y (by omega) r a (F c ++ t) v hx.2.1
      (by simpa [dk_bb_pos a hx.2.1, F, List.append_assoc] using hx.2.2.1)
      (by simpa [img4, dk_bb, List.append_assoc] using hy)
    have h0 := hs 0
    have h1 := hs 1
    simp only [Nat.zero_le, ite_true, show ¬ (1:ℕ) ≤ 0 by omega, ite_false] at h0 h1
    change Q 0 (MMN.word y) - Q 1 (MMN.word y) = 1 at hy1
    change 2 ≤ Q 0 (MMN.word x) - Q 1 (MMN.word x) at hnx
    split_ifs at h1 <;> omega
  · exact Or.inr rfl
  · obtain ⟨r,b,w,t,hx,hy⟩ := h
    have hh := nu_edit_bound x y _ _ (Q_rule6 p x y hn r b w t hx hy)
    obtain ⟨_,_,_,_,_,_,hv,_⟩ := hx
    have := hv.1
    omega
  · obtain ⟨r,c,b,e,w,t,hx,hy⟩ := h
    have hh := nu_edit_bound x y _ _ (Q_rule7 p x y hn r c b e w t hx hy)
    obtain ⟨_,_,_,_,hv,_⟩ := hx
    have := hv.1
    omega
  · obtain ⟨r,u,c,b,e,hx,hy⟩ := h
    have hh := nu_edit_bound x y _ _ (Q_rule8 p x y hn r u c b e hx hy)
    obtain ⟨_,_,_,_,_,hv,_⟩ := hx
    have := hv.1
    omega
  · have h' : MMN.Rules.Rel 9 false p x y := h
    have he := congrArg List.length (part9 p x y hn h')
    rw [hlen,hlen] at he
    omega
theorem single_image5 (p : Fin n) (x y : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (r : ℕ) (u : List Bool) (a c : ℕ) (w : List Bool) (t : List Sym)
    (hx : pat5 p x r u a c w t) (hy : (sym y).rotate r = img5 u a c w t)
    (hy1 : nuV y = 1) : a = 1 ∧ u = [] := by
  have hs := Q_rule5 p x y hn r u a c w t hx hy
  have hb := nu_pat5_bounds p x hn r u a c w t hx
  have hh := nu_edit_bound x y _ _ hs
  obtain ⟨_,_,ha,_,_,hw,_⟩ := hx
  have ha1 : a = 1 := by
    by_contra h
    have he := nu_edit_eq x y (a-1) (hgt w) (by omega) (height_pos w hw) hs
    omega
  refine ⟨ha1, ?_⟩
  by_contra hu
  have := hb.2 hu
  omega
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rep_run_unique (s t : Sym) (hts : t ≠ s) (a b : ℕ) (X Y : List Sym)
    (h : List.replicate a s ++ t :: X = List.replicate b s ++ t :: Y) : a = b ∧ X = Y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b =>
      have hh := congrArg List.head? h
      simp [List.replicate_succ] at hh
      exact absurd hh hts
  | succ a ih =>
    cases b with
    | zero =>
      have hh := congrArg List.head? h
      simp [List.replicate_succ] at hh
      exact absurd hh.symm hts
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih b h
      exact ⟨by omega, h2⟩
theorem zero_tail_unique (j j' : ℕ) (X Y : List Sym)
    (h : X ++ .one :: Z j = Y ++ .one :: Z j') : j = j' := by
  have h' : List.replicate j Sym.zero ++ Sym.one :: X.reverse =
      List.replicate j' Sym.zero ++ Sym.one :: Y.reverse := by
    have hr := congrArg List.reverse h
    simpa [Z, List.reverse_append, List.append_assoc] using hr
  exact (rep_run_unique .zero .one (by decide) j j' _ _ h').1
theorem O_snoc (a : ℕ) (ha : 1 ≤ a) : O a = O (a - 1) ++ [.one] := by
  conv_lhs => rw [show a = (a - 1) + 1 by omega]
  simp [O, List.replicate_succ']
theorem free_not_mem_dk (u : List Bool) : Sym.free ∉ dk u := by
  simp only [dk, List.mem_map, not_exists, not_and]
  intro b _; cases b <;> simp
theorem dk_inj {u v : List Bool} (h : dk u = dk v) : u = v := by
  have hi : Function.Injective (fun b : Bool => if b then Sym.one else Sym.zero) := by
    intro a b hab; cases a <;> cases b <;> simp_all
  exact (List.map_injective_iff.mpr hi) h
theorem dk_replicate_true (m : ℕ) : dk (List.replicate m true) = O m := by simp [dk, O]
theorem dk_replicate_false (m : ℕ) : dk (List.replicate m false) = Z m := by simp [dk, Z]
theorem free_dk_split (P H : List Sym) (m : ℕ) (q : List Bool) (hH : H.head? = some .one)
    (h : P ++ H = F m ++ dk q) : ∃ c d, q = c ++ d ∧ dk d = H := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · cases as with
    | nil => exact ⟨[], q, rfl, by simpa using h2.symm⟩
    | cons s as =>
      have hs : s ∈ F m := by rw [h1]; simp
      have hs' : s = .free := List.eq_of_mem_replicate hs
      rw [h2, hs'] at hH
      simp at hH
  · obtain ⟨l1, l2, hq, -, hl2⟩ := List.map_eq_append_iff.mp h2
    exact ⟨l1, l2, hq, hl2⟩
theorem all_free_of_eq (A B T : List Sym) (m : ℕ) (hT : Sym.free ∉ T)
    (h : A ++ .free :: B = F m ++ T) : A = F A.length := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun b hb => ?_⟩
    have : b ∈ F m := by rw [h1]; simp [hb]
    exact List.eq_of_mem_replicate this
  · exact absurd (by rw [h2]; simp : Sym.free ∈ T) hT
theorem ht_all_true (E : List Bool) (h : ∀ b ∈ E, b = true) : ht E = E.length := by
  induction E with
  | nil => simp
  | cons b E ih =>
    have hb := h b (by simp)
    subst hb
    rw [ht_cons, ih (fun c hc => h c (by simp [hc]))]
    simp; ring
theorem ht_all_false (E : List Bool) (h : ∀ b ∈ E, b = false) : ht E = -(E.length : ℤ) := by
  induction E with
  | nil => simp
  | cons b E ih =>
    have hb := h b (by simp)
    subst hb
    rw [ht_cons, ih (fun c hc => h c (by simp [hc]))]
    simp
theorem dyck_hill_tail (u c : List Bool) (hu : IsDyck u) (a : ℕ) (ha : 1 ≤ a)
    (h : true :: u = c ++ (List.replicate a true ++ List.replicate (a - 1) false)) :
    u = bb (a - 1) := by
  cases c with
  | nil =>
    rw [show a = (a - 1) + 1 by omega, List.replicate_succ] at h
    simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at h
    simpa [bb] using h
  | cons b c =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨-, h⟩ := h
    have h0 := hu.1
    have hp := hu.2 c.length
    rw [h] at h0 hp
    rw [List.take_left' rfl] at hp
    rw [ht_append, ht_append, ht_all_true _ (fun b hb => List.eq_of_mem_replicate hb),
      ht_all_false _ (fun b hb => List.eq_of_mem_replicate hb)] at h0
    simp at h0
    omega
theorem dyck_zero_unique (w w' : List Bool) (hw : IsDyck w) (hw' : IsDyck w')
    (X Y : List Sym) (h : dk w ++ .zero :: X = dk w' ++ .zero :: Y) : w = w' ∧ X = Y := by
  have key (w w' : List Bool) (hw : IsDyck w) (hw' : IsDyck w') (X Y : List Sym) (as : List Sym)
      (h1 : dk w' = dk w ++ as) (h2 : Sym.zero :: X = as ++ Sym.zero :: Y) : as = [] := by
    obtain ⟨l1, l2, he, hl1, hl2⟩ := List.map_eq_append_iff.mp h1
    have hl1' : l1 = w := dk_inj hl1
    subst hl1'
    cases l2 with
    | nil => simpa using hl2.symm
    | cons e E =>
      exfalso
      have he0 : e = false := by
        have hh := congrArg List.head? h2
        rw [← hl2] at hh
        cases e <;> simp [dk] at hh ⊢
      subst he0
      have hp := hw'.2 (l1 ++ [false]).length
      rw [he, show l1 ++ false :: E = (l1 ++ [false]) ++ E by simp, List.take_left' rfl] at hp
      rw [ht_append, hw.1] at hp
      simp at hp
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · have ha := key w w' hw hw' X Y as h1 h2
    subst ha
    have := dk_inj (by simpa using h1)
    exact ⟨this.symm, by simpa using h2⟩
  · have hb := key w' w hw' hw Y X bs h1 h2
    subst hb
    have := dk_inj (by simpa using h1)
    exact ⟨this, by simpa using h2.symm⟩
theorem bb_dyck_suffix (E u : List Bool) (m : ℕ) (hu : IsDyck u) (h : E ++ u = bb m) :
    u = [] ∨ u = bb m := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  ·
    have hE : ∀ b ∈ E, b = true := fun b hb =>
      List.eq_of_mem_replicate (by rw [h1]; simp [hb] : b ∈ List.replicate m true)
    have h0 := hu.1
    have hb := congrArg ht h
    rw [ht_append, h0, ht_all_true E hE] at hb
    have hbb : ht (bb m) = 0 := (dyck_bb m).1
    rw [hbb] at hb
    have hE0 : E = [] := List.length_eq_zero_iff.mp (by omega)
    subst hE0
    right; simpa using h
  · have hU : ∀ b ∈ u, b = false := fun b hb =>
      List.eq_of_mem_replicate (by rw [h2]; simp [hb] : b ∈ List.replicate m false)
    have h0 := hu.1
    rw [ht_all_false u hU] at h0
    left; exact List.length_eq_zero_iff.mp (by omega)
theorem good_of_free_rot (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (L : List Sym)
    (h : (sym x).rotate r = .free :: L) : Good (.free :: L) := by
  obtain ⟨Ds, -, hD, he⟩ := sym_cut_exists_nat x hx r L h
  rw [he]; exact good_symU Ds hD
theorem nu_single (x : Finset (Fin n)) (hx : 2 * x.card < n) (r a m : ℕ) (ha : 1 ≤ a)
    (hs : (sym x).rotate r = .free :: (F m ++ dk (bb a))) : nuV x = 1 := by
  have hg := good_of_free_rot x hx r _ hs
  have hQ (s : ℕ) : Q s (MMN.word x) = a - s := by
    rw [Q_of_symbols x r _ hs hg (by simp), SQ_free_cons, SQ_append _ _ _ (good_F m), SQ_F,
      SQ_dk, bq_bb]
    simp
  change Q 0 (MMN.word x) - Q 1 (MMN.word x) = 1
  rw [hQ, hQ]; omega
theorem v1_le_block (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (w : List Bool)
    (hw : Dp w) (R : List Sym) (hs : (sym x).rotate r = .free :: (dk w ++ R)) :
    vv x 1 ≤ hgt w := by
  have hg := good_of_free_rot x hx r _ hs
  have hg' : Good (dk w ++ R) := (good_free_cons _).mp hg
  have hR : Good R := (good_split (dk w) R hg' (by rw [sh_dk]; exact hw.1.1)).2
  apply height_at_least_min x hx w hw R hR
  intro s
  rw [Q_of_symbols x r _ hs hg (by simp), SQ_free_cons, SQ_append _ _ _ (good_dk w hw.1), SQ_dk]
theorem v1_free10 (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (R : List Sym)
    (hs : (sym x).rotate r = .free :: .one :: .zero :: R) : vv x 1 ≤ 1 := by
  have h := v1_le_block x hx r (bb 1) (bb_dp 1 (by omega)) R (by simpa [bb, dk] using hs)
  simpa using h
theorem asc_count (x : Finset (Fin n)) (hx : 2 * x.card < n) (s : ℕ) :
    (asc (Vl (MMN.word x))).countP (fun v => decide (s < v)) = gap (MMN.word x) s := by
  have hc := List.Perm.countP_eq (fun v => decide (s < v))
    (List.mergeSort_perm (Vl (MMN.word x)) (fun a b => decide (a ≤ b)))
  change (asc (Vl (MMN.word x))).countP _ = _ at hc
  rw [hc]
  exact Vl_count_gt _ (gap_antitone x hx) s
theorem v23_of_gaps (x : Finset (Fin n)) (hx : 2 * x.card < n) (m : ℕ) (hm : 1 ≤ m)
    (hN : 3 ≤ nuV x) (h1 : nuV x ≤ gap (MMN.word x) (m - 1) + 1)
    (h2 : gap (MMN.word x) m + 2 = nuV x) : V23 x ∧ vv x 2 = m := by
  have hlen : (asc (Vl (MMN.word x))).length = nuV x := by simp [asc, nuV]
  have e2 := asc_vv x hx 1 (by omega)
  have e3 := asc_vv x hx 2 (by omega)
  have hp : (asc (Vl (MMN.word x))).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have c1 := asc_count x hx (m - 1)
  have c2 := asc_count x hx m
  cases he : asc (Vl (MMN.word x)) with
  | nil => simp [he] at hlen; omega
  | cons a as =>
    cases as with
    | nil => simp [he] at hlen; omega
    | cons b bs =>
      cases bs with
      | nil => simp [he] at hlen; omega
      | cons c cs =>
        rw [he] at hp hlen c1 c2 e2 e3
        simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd] at e2 e3
        have hab : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
        have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
        have hcd : ∀ d ∈ cs, c ≤ d := (List.pairwise_cons.mp
          (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1
        simp only [List.length_cons] at hlen
        simp only [List.countP_cons, decide_eq_true_eq] at c1 c2
        have k1 := List.countP_le_length (p := fun v => decide (m - 1 < v)) (l := cs)
        have k2 := List.countP_le_length (p := fun v => decide (m < v)) (l := cs)
        have hbm : b ≤ m := by
          by_contra hh
          have hall : cs.countP (fun v => decide (m < v)) = cs.length :=
            List.countP_eq_length.mpr (fun d hd => by have := hcd d hd; simp; omega)
          split_ifs at c2 <;> omega
        have hcm : m < c := by
          by_contra hh
          split_ifs at c2 <;> omega
        have hmb : m ≤ b := by
          by_contra hh
          split_ifs at c1 <;> omega
        refine ⟨⟨hN, ?_⟩, ?_⟩
        · rw [← e2, ← e3]; omega
        · rw [← e2]; omega
theorem gap_below_second (x : Finset (Fin n)) (hx : 2 * x.card < n) (h2 : 2 ≤ nuV x)
    (s : ℕ) (hs : s < vv x 2) : nuV x ≤ gap (MMN.word x) s + 1 := by
  have hlen : (asc (Vl (MMN.word x))).length = nuV x := by simp [asc, nuV]
  have e2 := asc_vv x hx 1 (by omega)
  have hp : (asc (Vl (MMN.word x))).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have c := asc_count x hx s
  cases he : asc (Vl (MMN.word x)) with
  | nil => simp [he] at hlen; omega
  | cons a as =>
    cases as with
    | nil => simp [he] at hlen; omega
    | cons b bs =>
      rw [he] at hp hlen c e2
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd] at e2
      have hbd : ∀ d ∈ bs, b ≤ d := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1
      have hall : bs.countP (fun v => decide (s < v)) = bs.length :=
        List.countP_eq_length.mpr (fun d hd => by have := hbd d hd; simp; omega)
      simp only [List.length_cons] at hlen
      simp only [List.countP_cons, decide_eq_true_eq] at c
      split_ifs at c <;> omega
theorem gap_from_first (x : Finset (Fin n)) (hx : 2 * x.card < n) (h1 : 1 ≤ nuV x)
    (s : ℕ) (hs : vv x 1 ≤ s) : gap (MMN.word x) s + 1 ≤ nuV x := by
  have hlen : (asc (Vl (MMN.word x))).length = nuV x := by simp [asc, nuV]
  have e1 := asc_vv x hx 0 (by omega)
  have c := asc_count x hx s
  cases he : asc (Vl (MMN.word x)) with
  | nil => simp [he] at hlen; omega
  | cons a as =>
    rw [he] at hlen c e1
    simp only [List.getD_cons_zero, Nat.reduceAdd] at e1
    have k := List.countP_le_length (p := fun v => decide (s < v)) (l := as)
    simp only [List.length_cons] at hlen
    simp only [List.countP_cons, decide_eq_true_eq] at c
    split_ifs at c <;> omega
theorem gap_of_Q (x y : Finset (Fin n)) (A B : ℕ)
    (hQ : ∀ s, Q s (MMN.word y) + (if s ≤ A then 1 else 0) =
      Q s (MMN.word x) + (if s ≤ B then 1 else 0)) (s : ℕ) :
    gap (MMN.word y) s + (if s = A then 1 else 0) =
      gap (MMN.word x) s + (if s = B then 1 else 0) := by
  have h0 := hQ s
  have h1 := hQ (s + 1)
  have my := Q_step_le (MMN.word y) s
  have mx := Q_step_le (MMN.word x) s
  simp only [gap]
  split_ifs at h0 h1 ⊢ <;> omega
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rot_at (x : Finset (Fin n)) (p : Fin n) (r : ℕ) (A B : List Sym)
    (hs : (sym x).rotate r = A ++ B) (hp : ((r + A.length : ℕ) : Fin n) = p) :
    (sym x).rotate p.val = B ++ A := by
  have hh := rotate_after_prefix x r A B hs
  have hpv := congrArg Fin.val hp
  simp only [Fin.val_natCast] at hpv
  rwa [hpv] at hh
theorem Z_split (a j : ℕ) (hj : j ≤ a) : Z a = Z j ++ Z (a - j) := by
  simp only [Z, ← List.replicate_add]; congr 1; omega
theorem hill_syms (a : ℕ) (ha : 1 ≤ a) :
    [Sym.one] ++ O (a - 1) ++ Z (a - 1) ++ [Sym.zero] = O a ++ Z a := by
  rw [← dk_bb, dk_bb_pos a ha]
theorem F_pred (m : ℕ) (hm : 1 ≤ m) : F m = .free :: F (m - 1) := by
  conv_lhs => rw [show m = (m - 1) + 1 by omega]
  simp [F, List.replicate_succ]
theorem disp1 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel 1 v p x y) :
    ∃ u, Dp u ∧ (sym y).rotate p.val = .zero :: (F (ell x) ++ .one :: dk u) := by
  obtain ⟨r, u, ⟨hr, hu, hs, hp⟩, hy⟩ := h
  have hh := rotate_at_hit y p r (dk u) (.zero :: .free :: .free :: (F (ell x - 2) ++ [.one]))
    (by simpa [img1, List.append_assoc] using hy) (by simpa [dk_length] using hp)
  have hl : 3 ≤ ell x := by unfold ell; omega
  have hF : F (ell x) = .free :: .free :: F (ell x - 2) := by
    conv_lhs => rw [show ell x = (ell x - 2) + 1 + 1 by omega]
    simp [F, List.replicate_succ]
  refine ⟨u, hu, ?_⟩
  rw [hh, hF]; simp [List.append_assoc]
theorem disp_even (y : Finset (Fin n)) (p : Fin n) (r a : ℕ) (R : List Sym) (ha : 1 ≤ a)
    (hy : (sym y).rotate r = [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ R)
    (hp : hits p r a (2 * a)) :
    (∃ m j, 1 ≤ m ∧ m + j = a - 1 ∧
        (sym y).rotate p.val = Z m ++ .free :: (R ++ .free :: (O (a - 1) ++ Z j))) ∨
      (sym y).rotate p.val = .free :: (R ++ .free :: (O (a - 1) ++ Z (a - 1))) := by
  obtain ⟨j, hj0, hj1, hp⟩ := hp
  by_cases hj : j + 1 < 2 * a
  · left
    refine ⟨a - 1 - (j - a), j - a, by omega, by omega, ?_⟩
    have hh := rot_at y p r ([.free] ++ O (a - 1) ++ Z (j - a))
      (Z (a - 1 - (j - a)) ++ .free :: R)
      (by rw [hy, Z_split (a - 1) (j - a) (by omega)]; simp [List.append_assoc])
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [List.append_assoc]
  · right
    have hh := rot_at y p r ([.free] ++ O (a - 1) ++ Z (a - 1)) (.free :: R)
      (by rw [hy]; simp [List.append_assoc])
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [List.append_assoc]
theorem disp2 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 2 v p x y) :
    ∃ r a t, pat2 p x r a t ∧
      ((∃ m j, 1 ≤ m ∧ m + j = a - 1 ∧
        (sym y).rotate p.val = Z m ++ .free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z j))) ∨
       (sym y).rotate p.val = .free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z (a - 1)))) := by
  obtain ⟨r, a, t, hx, hy⟩ := h
  exact ⟨r, a, t, hx, disp_even y p r a (var3 v ++ t) hx.2.1
    (by rw [hy]; simp [img2, List.append_assoc]) hx.2.2.2.1⟩
theorem disp3 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 3 v p x y) :
    ∃ r a c w t, pat3 p x r a c w t ∧
      ((∃ m j, 1 ≤ m ∧ m + j = a - 1 ∧
        (sym y).rotate p.val = Z m ++ .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z j))) ∨
       (sym y).rotate p.val = .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z (a - 1)))) := by
  obtain ⟨r, a, c, w, t, hx, hy⟩ := h
  exact ⟨r, a, c, w, t, hx, disp_even y p r a _ hx.2.1
    (by rw [hy]; simp [img3, List.append_assoc]) hx.2.2.2.1⟩
theorem disp_odd (y : Finset (Fin n)) (p : Fin n) (r a : ℕ) (U R : List Sym) (ha : 1 ≤ a)
    (hy : (sym y).rotate r = U ++ [.free] ++ O (a - 1) ++ Z (a - 1) ++ [.free] ++ R)
    (hp : hits p r U.length (U.length + a)) :
    (sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free :: (R ++ U)) ∨
      ∃ j, j < a - 1 ∧ (sym y).rotate r = (U ++ [.free]) ++ dk (bb (a - 1)) ++ .free :: R ∧
        ((r + (U ++ [Sym.free]).length + j : ℕ) : Fin n) = p := by
  obtain ⟨j, hj0, hj1, hp⟩ := hp
  by_cases hj : j = U.length
  · left
    subst hj
    have hh := rot_at y p r U (.free :: (O (a - 1) ++ Z (a - 1) ++ .free :: R))
      (by rw [hy]; simp [List.append_assoc]) hp
    rw [hh]; simp [List.append_assoc]
  · right
    refine ⟨j - U.length - 1, by omega, by rw [hy, dk_bb]; simp [List.append_assoc], ?_⟩
    convert hp using 2; simp; omega
theorem disp4 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 4 v p x y) :
    ∃ r a c t, pat4 p x r a c t ∧
      ((sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free :: (var3 v ++ F c ++ t)) ∨
      ∃ j, j < a - 1 ∧ (sym y).rotate r = [.free] ++ dk (bb (a - 1)) ++ .free :: (var3 v ++ F c ++ t) ∧
        ((r + [Sym.free].length + j : ℕ) : Fin n) = p) := by
  obtain ⟨r, a, c, t, hx, hy⟩ := h
  refine ⟨r, a, c, t, hx, ?_⟩
  have hd := disp_odd y p r a [] (var3 v ++ F c ++ t) hx.2.1
    (by rw [hy]; simp [img4, List.append_assoc]) (by simpa using hx.2.2.2.1)
  simpa [List.append_assoc] using hd
theorem disp5 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 5 v p x y) :
    ∃ r u a c w t, pat5 p x r u a c w t ∧
      ((sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ dk u)) ∨
      ∃ j, j < a - 1 ∧ (sym y).rotate r = (dk u ++ [.free]) ++ dk (bb (a - 1)) ++ .free ::
          (F c ++ .one :: (dk w ++ .zero :: t)) ∧
        ((r + (dk u ++ [Sym.free]).length + j : ℕ) : Fin n) = p) := by
  obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
  refine ⟨r, u, a, c, w, t, hx, ?_⟩
  exact disp_odd y p r a (dk u) _ hx.2.2.1
    (by rw [hy]; simp [img5, List.append_assoc]) (by simpa [dk_length] using hx.2.2.2.2.1)
theorem pat1_disp {p : Fin n} {y : Finset (Fin n)} (h : Pat 1 p y) :
    ∃ u, Dp u ∧ (sym y).rotate p.val = .free :: .one :: .zero :: (F (ell y - 1) ++ dk u) := by
  obtain ⟨r, u, hr, hu, hs, hp⟩ := h
  have hh := rotate_at_hit y p r (dk u) (.free :: .one :: .zero :: F (ell y - 1))
    (by simpa [List.append_assoc] using hs) (by simpa [dk_length] using hp)
  exact ⟨u, hu, by rw [hh]; simp⟩
theorem pat23_disp {p : Fin n} {y : Finset (Fin n)} (hn : 2 * y.card + 3 ≤ n)
    (h : Pat 2 p y ∨ Pat 3 p y) :
    ∃ a j P, 1 ≤ a ∧ j < a ∧ a % 2 = 0 ∧ 2 ≤ nuV y ∧
      (sym y).rotate p.val = Z (a - j) ++ .free :: (P ++ O a ++ Z j) := by
  rcases h with h | h
  · have hnu := domain_nu 2 p y hn h
    obtain ⟨r, a, t, hr, ha, hs, ⟨j, hj0, hj1, hp⟩, _, _, heven⟩ := h
    refine ⟨a, j - a, F 2 ++ t, ha, by omega, heven, hnu, ?_⟩
    have hh := rot_at y p r (O a ++ Z (j - a)) (Z (a - (j - a)) ++ F 3 ++ t)
      (by rw [← List.append_assoc, ← List.append_assoc, List.append_assoc (O a),
            ← Z_split a (j - a) (by omega), ← hill_syms a ha]
          simpa [List.append_assoc] using hs)
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [F, List.append_assoc, List.replicate_succ]
  · have hnu := domain_nu 3 p y hn h
    obtain ⟨r, a, c, w, t, hr, ha, hs, ⟨j, hj0, hj1, hp⟩, _, heven, _, _⟩ := h
    refine ⟨a, j - a, F c ++ dk w ++ .free :: t, ha, by omega, heven, hnu, ?_⟩
    have hh := rot_at y p r (O a ++ Z (j - a))
      (Z (a - (j - a)) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t)
      (by rw [show O a ++ Z (j - a) ++ (Z (a - (j - a)) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t)
            = O a ++ (Z (j - a) ++ Z (a - (j - a))) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t by
              simp [List.append_assoc],
            ← Z_split a (j - a) (by omega), ← hill_syms a ha]
          simpa [List.append_assoc] using hs)
      (by convert hp using 3; simp [O, Z]; omega)
    rw [hh]; simp [List.append_assoc, F_cons_append]
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem pat_of_zero (j : ℕ) (p : Fin n) (y : Finset (Fin n)) (hj : Pat j p y)
    (hs : symAt y p = .zero) : Pat 2 p y ∨ Pat 3 p y := by
  have hsym := pat_symbol j p y hj
  obtain ⟨h1, h9⟩ := pat_index j p y hj
  rw [hs] at hsym
  by_cases j1 : j = 1
  · subst j1; simp at hsym
  by_cases j3 : j ≤ 3
  · rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl
    · exact Or.inl hj
    · exact Or.inr hj
  · simp [j1, j3] at hsym
theorem pat_of_free (j : ℕ) (p : Fin n) (y : Finset (Fin n)) (hj : Pat j p y)
    (hs : symAt y p = .free) : Pat 1 p y := by
  have hsym := pat_symbol j p y hj
  rw [hs] at hsym
  by_cases j1 : j = 1
  · subst j1; exact hj
  · by_cases j3 : j ≤ 3 <;> simp [j1, j3] at hsym
theorem Z_head (m : ℕ) (hm : 1 ≤ m) (L : List Sym) : ∃ T, Z m ++ L = .zero :: T := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨List.replicate k .zero ++ L, by simp [Z, List.replicate_succ]⟩
theorem O_head (m : ℕ) (hm : 1 ≤ m) (L : List Sym) : ∃ T, O m ++ L = .one :: T := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨List.replicate k .one ++ L, by simp [O, List.replicate_succ]⟩
theorem dk_cons_one (w : List Bool) (hw : Dp w) : ∃ T, dk w = .one :: T := by
  have hh := dk_head_one w hw
  cases hdk : dk w with
  | nil => simp [hdk] at hh
  | cons s T => simp [hdk] at hh; exact ⟨T, by rw [hh]⟩
theorem zero_hill_contra (y : Finset (Fin n)) (p : Fin n) (hny : 2 * y.card + 3 ≤ n)
    (m j a : ℕ) (R : List Sym) (ha : 2 ≤ a) (heven : a % 2 = 0)
    (hd : (sym y).rotate p.val = Z m ++ .free :: (R ++ .free :: (O (a - 1) ++ Z j)))
    (hmj : m + j = a - 1) (hpat : Pat 2 p y ∨ Pat 3 p y) : False := by
  obtain ⟨a', jj, P, ha', hjj, heven', -, hd'⟩ := pat23_disp hny hpat
  obtain ⟨hm, et⟩ := zero_run_unique m (a' - jj) _ _ (hd.symm.trans hd')
  have e2 : (R ++ .free :: O (a - 1 - 1)) ++ .one :: Z j = (P ++ O (a' - 1)) ++ .one :: Z jj := by
    rw [O_snoc (a - 1) (by omega), O_snoc a' ha'] at et
    simpa [List.append_assoc] using et
  have := zero_tail_unique j jj _ _ e2
  omega
theorem odd_free_contra (y : Finset (Fin n)) (p : Fin n) (a : ℕ) (ha : 1 ≤ a) (hodd : a % 2 = 1)
    (R : List Sym) (hd : (sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free :: R))
    (h1 : Pat 1 p y) : False := by
  by_cases ha1 : a = 1
  · subst ha1
    exact no_pat_free_free 1 p y R (by simpa [O, Z] using hd) h1
  · obtain ⟨u, -, hd'⟩ := pat1_disp h1
    obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 2 := ⟨a - 3, by omega⟩
    rw [hk] at hd
    have e := hd.symm.trans hd'
    simp [O, List.replicate_succ] at e
theorem odd_one_contra (y : Finset (Fin n)) (p : Fin n) (r a j : ℕ) (U R : List Sym)
    (hodd : a % 2 = 1) (hj : j < a - 1)
    (hs : (sym y).rotate r = U ++ dk (bb (a - 1)) ++ .free :: R)
    (hp : ((r + U.length + j : ℕ) : Fin n) = p) (i : ℕ) (hi : Pat i p y) : False := by
  have hh := rotate_marked_hill y p r (a - 1) j U R hj hs hp
  obtain ⟨T, hT⟩ := O_head (a - 1 - j) (by omega) (Z (a - 1) ++ .free :: (R ++ U ++ O j))
  have hone := symbol_at_rotation_head y p .one T (by rw [hh, List.append_assoc, hT])
  obtain ⟨u', a', B', hodd', r', j', hj', hs', hp'⟩ := domain_one_hill i p y hi hone
  obtain ⟨he, -, -⟩ := marked_hill_unique y p r r' (a - 1) a' j j' U (dk u') R B' hj hj' hs hs' hp
    (by simpa [dk_length] using hp')
  omega
theorem low_not_dom (i j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi : i ≤ 5) (h : MMN.Rules.Rel i v p x y) : ¬ Pat j p y := by
  intro hj
  have hny : 2 * y.card + 3 ≤ n := by rw [rule_card i v p x y hn h]; exact hn
  have hy : 2 * y.card < n := by omega
  have hx : 2 * x.card < n := by omega
  obtain ⟨hi1, -⟩ := pat_index i p x (rel_pat i v p x y h)
  interval_cases i
  ·
    obtain ⟨u, hu, hd⟩ := disp1 hn h
    have hz := pat_of_zero j p y hj (symbol_at_rotation_head y p _ _ hd)
    obtain ⟨a, jj, P, ha, hjj, -, hnu, hd'⟩ := pat23_disp hny hz
    have hl : 3 ≤ ell x := by unfold ell; omega
    have e : Z 1 ++ .free :: (F (ell x - 1) ++ .one :: dk u) =
        Z (a - jj) ++ .free :: (P ++ O a ++ Z jj) := by
      rw [← hd', hd, F_pred (ell x) (by omega)]; rfl
    obtain ⟨h1, et⟩ := zero_run_unique 1 (a - jj) _ _ e
    obtain ⟨c, d, hcd, hdd⟩ := free_dk_split P (O a ++ Z jj) (ell x - 1) (true :: u)
      (by obtain ⟨T, hT⟩ := O_head a ha (Z jj); rw [hT]; rfl)
      (by rw [← List.append_assoc, ← et]; rfl)
    have hd2 : d = List.replicate a true ++ List.replicate (a - 1) false := by
      apply dk_inj
      rw [hdd, dk_append, dk_replicate_true, dk_replicate_false, show jj = a - 1 by omega]
    rw [hd2] at hcd
    have hub := dyck_hill_tail u c hu.1 a ha hcd
    have hrot := rotate_after_prefix y p.val [.zero] (F (ell x) ++ .one :: dk u)
      (by rw [hd]; rfl)
    have h1 := nu_single y hy _ a (ell x - 1) ha
      (by rw [hrot, hub, F_pred (ell x) (by omega), dk_bb_pos a ha, dk_bb]
          simp [List.append_assoc])
    omega
  ·
    obtain ⟨r, a, t, hx2, hC | hD⟩ := disp2 h
    · obtain ⟨hr, ha, hs, hp, hnu, hav, heven⟩ := hx2
      obtain ⟨m, jj, hm, hmj, hd⟩ := hC
      obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
      have hz := pat_of_zero j p y hj (symbol_at_rotation_head y p .zero T (by rw [hd, hT]))
      exact zero_hill_contra y p hny m jj a _ (by omega) heven hd hmj hz
    · obtain ⟨hr, ha, hs, hp, hnu, hav, heven⟩ := hx2
      have h1 := pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hD)
      cases v
      · obtain ⟨u', hu', hd'⟩ := pat1_disp h1
        have e : Sym.free :: t ++ Sym.free :: (O (a - 1) ++ Z (a - 1)) =
            F (ell y - 1) ++ dk u' := by
          have := hD.symm.trans hd'
          simpa [var3, List.append_assoc] using this
        have ht := all_free_of_eq (Sym.free :: t) _ (dk u') (ell y - 1) (free_not_mem_dk u') e
        obtain ⟨k, hk⟩ : ∃ k, t = F k := ⟨t.length, by
          simp only [F, List.length_cons, List.replicate_succ, List.cons.injEq, true_and] at ht
          exact ht⟩
        subst hk
        have hsx : (sym x).rotate r = dk (bb a) ++ (F 3 ++ F k) := by
          rw [hs, dk_bb_pos a ha]; simp [List.append_assoc]
        have hrot := rotate_after_prefix x r _ _ hsx
        have h1' := nu_single x hx _ a (2 + k) ha
          (by rw [hrot]; simp only [F, ← List.replicate_add]
              rw [show 3 + k = (2 + k) + 1 by omega, List.replicate_succ]; rfl)
        omega
      · exact no_pat_free_free 1 p y (.one :: .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1))))
          (by rw [hD]; simp [var3]) h1
  ·
    obtain ⟨r, a, c, w, t, hx3, hC | hD⟩ := disp3 h
    · obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx3
      obtain ⟨m, jj, hm, hmj, hd⟩ := hC
      obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
        .free :: (O (a - 1) ++ Z jj)))
      have hz := pat_of_zero j p y hj (symbol_at_rotation_head y p .zero T (by rw [hd, hT]))
      exact zero_hill_contra y p hny m jj a _ (by omega) heven hd hmj hz
    · obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx3
      have h1 := pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hD)
      by_cases hc0 : c = 0
      · subst hc0
        obtain ⟨u', -, hd'⟩ := pat1_disp h1
        obtain ⟨T, hT⟩ := dk_cons_one w hw
        have e := hD.symm.trans hd'
        rw [hT] at e
        simp [F] at e
      · exact no_pat_free_free 1 p y _ (by rw [hD, F_pred c (by omega)]; rfl) h1
  ·
    obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp4 h
    · obtain ⟨hr, ha, -, -, -, -, hodd, -⟩ := hx4
      exact odd_free_contra y p a ha hodd _ hA
        (pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hA))
    · obtain ⟨hr, ha, -, -, -, -, hodd, -⟩ := hx4
      exact odd_one_contra y p r a jj _ _ hodd hjj hs hp j hj
  ·
    obtain ⟨r, u, a, c, w, t, hx5, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp5 h
    · obtain ⟨hr, hu, ha, -, -, -, -, -, hodd, -⟩ := hx5
      exact odd_free_contra y p a ha hodd _ hA
        (pat_of_free j p y hj (symbol_at_rotation_head y p .free _ hA))
    · obtain ⟨hr, hu, ha, -, -, -, -, -, hodd, -⟩ := hx5
      exact odd_one_contra y p r a jj _ _ hodd hjj hs hp j hj
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem head_ne {y : Finset (Fin n)} {p : Fin n} {s s' : Sym} {T T' : List Sym}
    (h1 : (sym y).rotate p.val = s :: T) (h2 : (sym y).rotate p.val = s' :: T')
    (hne : s ≠ s') : False :=
  hne (List.cons.inj (h1.symm.trans h2)).1
theorem F3_split (m : ℕ) (hm : 3 ≤ m) : F m = .free :: .free :: .free :: F (m - 3) := by
  conv_lhs => rw [show m = (m - 3) + 1 + 1 + 1 by omega]
  simp [F, List.replicate_succ]
theorem x_free10 (x : Finset (Fin n)) (hx : 2 * x.card < n) (r : ℕ) (A T : List Sym)
    (hs : (sym x).rotate r = A ++ .free :: .one :: .zero :: T) : vv x 1 ≤ 1 := by
  have hh := rotate_after_prefix x r A _ hs
  exact v1_free10 x hx _ (T ++ A) (by rw [hh]; simp)
theorem pat2_flat {p : Fin n} {x : Finset (Fin n)} {r a : ℕ} (hx : 2 * x.card < n)
    (h : pat2 p x r a (F k)) : False := by
  obtain ⟨hr, ha, hs, hp, hnu, hav, heven⟩ := h
  have hsx : (sym x).rotate r = dk (bb a) ++ (F 3 ++ F k) := by
    rw [hs, dk_bb_pos a ha]; simp [List.append_assoc]
  have hrot := rotate_after_prefix x r _ _ hsx
  have h1 := nu_single x hx _ a (2 + k) ha
    (by rw [hrot]; simp only [F, ← List.replicate_add]
        rw [show 3 + k = (2 + k) + 1 by omega, List.replicate_succ]; rfl)
  omega
theorem disp7 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 7 v p x y) :
    ∃ r c b e w t, pat7 p x r c b e w t ∧ (sym y).rotate p.val =
      .free :: .free :: (F c ++ .free :: (O b ++ Z b ++ F e ++ .one :: (dk w ++ .zero :: t))) := by
  obtain ⟨r, c, b, e, w, t, hx, hy⟩ := h
  have hh := rotate_at_hit y p r [] (img7 c b e w t) (by simpa using hy) hx.2.2.1
  exact ⟨r, c, b, e, w, t, hx, by rw [hh]; simp [img7, List.append_assoc]⟩
theorem disp8 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 8 v p x y) :
    ∃ u T, Dp u ∧ (sym y).rotate p.val = .one :: .zero :: .zero :: .free :: (T ++ dk u) := by
  obtain ⟨r, u, c, b, e, hx, hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.one :: .zero :: .zero :: .free :: (F c ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ F e ++ [.one]))
    (by simpa [img8, List.append_assoc, F_cons_append] using hy)
    (by simpa [dk_length] using hx.2.2.2.2.1)
  exact ⟨u, F c ++ O (b - 1) ++ Z (b - 1) ++ [.free] ++ F e ++ [.one], hx.2.1, by rw [hh]; rfl⟩
theorem disp9 {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 9 v p x y) :
    ∃ u c e, Dp u ∧ (sym y).rotate p.val = .free :: .free ::
      (F c ++ .one :: .zero :: .free :: .one :: .zero :: (F e ++ .free :: dk u)) := by
  obtain ⟨r, u, c, e, hx, hy⟩ := h
  have hh := rotate_at_hit y p r (dk u)
    (.free :: .free :: (F c ++ [.one, .zero, .free] ++ [.one, .zero] ++ F e ++ [.free]))
    (by simpa [img9, List.append_assoc] using hy)
    (by simpa [dk_length] using hx.2.2.2.1)
  exact ⟨u, c, e, hx.2.1, by rw [hh]; simp [List.append_assoc]⟩
theorem img_sym (i : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel i v p x y) :
    (symAt y p = .zero → i ≤ 3) ∧ (symAt y p = .one → 4 ≤ i ∧ i ≠ 7 ∧ i ≠ 9) ∧
      (symAt y p = .free → 2 ≤ i ∧ i ≠ 6 ∧ i ≠ 8) := by
  obtain ⟨hi1, hi9⟩ := pat_index i p x (rel_pat i v p x y h)
  interval_cases i
  · obtain ⟨u, hu, hd⟩ := disp1 hn h
    rw [symbol_at_rotation_head y p _ _ hd]; simp
  · obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hd⟩ | hd⟩ := disp2 h
    · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
      rw [symbol_at_rotation_head y p .zero T (by rw [hd, hT])]; simp
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
  · obtain ⟨r, a, c, w, t, hx3, ⟨m, jj, hm, hmj, hd⟩ | hd⟩ := disp3 h
    · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
        .free :: (O (a - 1) ++ Z jj)))
      rw [symbol_at_rotation_head y p .zero T (by rw [hd, hT])]; simp
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
  · obtain ⟨r, a, c, t, hx4, hd | ⟨jj, hjj, hs, hp⟩⟩ := disp4 h
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
    · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs hp
      obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
        (Z (a - 1) ++ .free :: ((var3 v ++ F c ++ t) ++ [.free] ++ O jj))
      rw [symbol_at_rotation_head y p .one T (by rw [hh, List.append_assoc, hT])]; simp
  · obtain ⟨r, u, a, c, w, t, hx5, hd | ⟨jj, hjj, hs, hp⟩⟩ := disp5 h
    · rw [symbol_at_rotation_head y p _ _ hd]; simp
    · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs hp
      obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
        (Z (a - 1) ++ .free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ (dk u ++ [.free]) ++ O jj))
      rw [symbol_at_rotation_head y p .one T (by rw [hh, List.append_assoc, hT])]; simp
  · obtain ⟨T, hT⟩ := image6_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp
  · obtain ⟨T, hT⟩ := image7_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp
  · obtain ⟨T, hT⟩ := image8_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp
  · obtain ⟨T, hT⟩ := image9_display v p x y h
    rw [symbol_at_rotation_head y p _ _ hT]; simp
theorem img_compat (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel i v p x y) (h' : MMN.Rules.Rel j v' p x' y) :
    (i ≤ 3 ∧ j ≤ 3) ∨ (4 ≤ i ∧ i ≠ 7 ∧ i ≠ 9 ∧ 4 ≤ j ∧ j ≠ 7 ∧ j ≠ 9) ∨
      (2 ≤ i ∧ i ≠ 6 ∧ i ≠ 8 ∧ 2 ≤ j ∧ j ≠ 6 ∧ j ≠ 8) := by
  have A := img_sym i v p x y hn h
  have B := img_sym j v' p x' y hn' h'
  cases hs : symAt y p
  · have a := A.2.1 hs; have b := B.2.1 hs; omega
  · have a := A.1 hs; have b := B.1 hs; omega
  · have a := A.2.2 hs; have b := B.2.2 hs; omega
theorem dis12 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel 1 v p x y) (h' : MMN.Rules.Rel 2 v' p x' y) : False := by
  obtain ⟨u, hu, hd⟩ := disp1 hn h
  have hl : 3 ≤ ell x := by unfold ell; omega
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h'
  · have e : Z 1 ++ .free :: ((.free :: .free :: F (ell x - 3)) ++ .one :: dk u) =
        Z m ++ .free :: ((var3 v' ++ t) ++ .free :: (O (a - 1) ++ Z jj)) := by
      rw [← hC, hd, F3_split (ell x) hl]; rfl
    obtain ⟨-, et⟩ := zero_run_unique 1 m _ _ e
    cases v' <;> simp [var3] at et
  · exact head_ne hd hD (by decide)
theorem dis13 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel 1 v p x y) (h' : MMN.Rules.Rel 3 v' p x' y) : False := by
  obtain ⟨u, hu, hd⟩ := disp1 hn h
  have hl : 3 ≤ ell x := by unfold ell; omega
  obtain ⟨r, a, c, w, t, hx3, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h'
  · have e : Z 1 ++ .free :: (F (ell x - 1) ++ .one :: dk u) =
        Z m ++ .free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z jj)) := by
      rw [← hC, hd, F_pred (ell x) (by omega)]; rfl
    obtain ⟨-, et⟩ := zero_run_unique 1 m _ _ e
    have e2 : F (ell x - 1) ++ .one :: dk u =
        F c ++ .one :: (dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z jj))) := by
      simpa [List.append_assoc] using et
    have hc := (free_run_unique _ _ _ _ rfl rfl e2).1
    have := hx3.2.2.2.2.2.2.1
    omega
  · exact head_ne hd hD (by decide)
theorem var3_vs_three (v : Bool) (c : ℕ) (hc : c ≤ 1) (w : List Bool) (hw : Dp w) (X Y : List Sym)
    (h : var3 v ++ X = F c ++ .one :: (dk w ++ Y)) : False := by
  obtain ⟨T, hT⟩ := dk_cons_one w hw
  rw [hT] at h
  interval_cases c <;> cases v <;> simp [var3, F] at h
theorem dis23 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 2 v p x y) (h' : MMN.Rules.Rel 3 v' p x' y) : False := by
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
  · obtain ⟨r', a', c, w, t', hx3, ⟨m', jj', hm', hmj', hC'⟩ | hD'⟩ := disp3 h'
    · obtain ⟨-, et⟩ := zero_run_unique m m' _ _ (hC.symm.trans hC')
      exact var3_vs_three v c hx3.2.2.2.2.2.2.1 w hx3.2.2.2.2.2.2.2 _ _
        (by simpa [List.append_assoc] using et)
    · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
      exact head_ne (hC.trans hT) hD' (by decide)
  · obtain ⟨r', a', c, w, t', hx3, ⟨m', jj', hm', hmj', hC'⟩ | hD'⟩ := disp3 h'
    · obtain ⟨T, hT⟩ := Z_head m' hm' (.free :: ((F c ++ .one :: (dk w ++ .zero :: t')) ++
        .free :: (O (a' - 1) ++ Z jj')))
      exact head_ne hD (hC'.trans hT) (by decide)
    · have et := (List.cons.inj (hD.symm.trans hD')).2
      exact var3_vs_three v c hx3.2.2.2.2.2.2.1 w hx3.2.2.2.2.2.2.2 _ _
        (by simpa [List.append_assoc] using et)
theorem even_free_vs_odd (v : Bool) (a' : ℕ) (ha' : 1 ≤ a') (hodd : a' % 2 = 1) (ha1 : a' ≠ 1)
    (X R : List Sym) (h : var3 v ++ X = O (a' - 1) ++ Z (a' - 1) ++ .free :: R) : False := by
  obtain ⟨k, hk⟩ : ∃ k, a' - 1 = k + 2 := ⟨a' - 3, by omega⟩
  rw [hk] at h
  cases v <;> simp [var3, O, List.replicate_succ] at h
theorem dis24 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 2 v p x y) (h' : MMN.Rules.Rel 4 v' p x' y) : False := by
  have hx : 2 * x.card < n := by omega
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
    have hz := symbol_at_rotation_head y p .zero T (hC.trans hT)
    have := (img_sym 4 v' p x' y hn' h').1 hz
    omega
  · obtain ⟨r', a', c', t', hx4, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp4 h'
    · obtain ⟨hr', ha', hs', hp', hnu', hav', hodd', h3'⟩ := hx4
      have et := (List.cons.inj (hD.symm.trans hA)).2
      by_cases ha1 : a' = 1
      · subst ha1
        cases v
        · simp [var3, O, Z] at et
        · cases v'
          ·
            have et' : t ++ .free :: (O (a - 1) ++ Z (a - 1)) = F (c' + 1) ++ t' := by
              simpa [var3, O, Z, F, List.replicate_succ, List.append_assoc] using et
            have hc' : c' = ell x' - 3 := by omega
            have hcount := mountain_free_count (x := x') (r := r') (a := 1)
              (T := F 2 ++ F c' ++ t') (by omega)
              (by rw [hs']; simp [O, Z, bb, dk, F, List.replicate_succ, List.append_assoc])
            have hl : 3 ≤ ell x' := by unfold ell; omega
            simp [F, List.count_append, List.count_replicate] at hcount
            have hfree : Sym.free ∉ t' := by
              intro hm; have := List.count_pos_iff.mpr hm; omega
            have ht := all_free_of_eq t _ t' (c' + 1) hfree et'
            rw [ht] at hx2
            exact pat2_flat hx hx2
          · simp [var3, O, Z] at et
      · cases v <;> exact even_free_vs_odd _ a' ha' hodd' ha1 _ _
          (by simpa [List.append_assoc] using et)
    · have hh := rotate_marked_hill y p r' (a' - 1) jj _ _ hjj hs hp
      obtain ⟨T, hT⟩ := O_head (a' - 1 - jj) (by omega)
        (Z (a' - 1) ++ .free :: ((var3 v' ++ F c' ++ t') ++ [.free] ++ O jj))
      exact head_ne hD (hh.trans (by rw [List.append_assoc, hT])) (by decide)
theorem dis25 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 2 v p x y) (h' : MMN.Rules.Rel 5 v' p x' y) : False := by
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
    have hz := symbol_at_rotation_head y p .zero T (hC.trans hT)
    have := (img_sym 5 v' p x' y hn' h').1 hz
    omega
  · obtain ⟨r', u', a', c', w', t', hx5, hA | ⟨jj, hjj, hs, hp⟩⟩ := disp5 h'
    · obtain ⟨hr', hu', ha', hs', hp', hw', htf', hav', hodd', -⟩ := hx5
      have et := (List.cons.inj (hD.symm.trans hA)).2
      by_cases ha1 : a' = 1
      · subst ha1
        obtain ⟨T, hT⟩ := dk_cons_one w' hw'
        rw [hT] at et
        cases v <;> rcases c' with _ | _ | c' <;> simp [var3, O, Z, F, List.replicate_succ] at et
      · cases v <;> exact even_free_vs_odd _ a' ha' hodd' ha1 _ _
          (by simpa [List.append_assoc] using et)
    · have hh := rotate_marked_hill y p r' (a' - 1) jj _ _ hjj hs hp
      obtain ⟨T, hT⟩ := O_head (a' - 1 - jj) (by omega)
        (Z (a' - 1) ++ .free :: ((F c' ++ .one :: (dk w' ++ .zero :: t')) ++ (dk u' ++ [.free]) ++
          O jj))
      exact head_ne hD (hh.trans (by rw [List.append_assoc, hT])) (by decide)
theorem free_cons_head (c : ℕ) (X : List Sym) : ∃ T, F c ++ .free :: X = .free :: T := by
  cases c with
  | zero => exact ⟨X, rfl⟩
  | succ c => exact ⟨F c ++ .free :: X, by simp [F, List.replicate_succ]⟩
theorem dis27 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 2 v p x y) (h' : MMN.Rules.Rel 7 v' p x' y) : False := by
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
    have hz := symbol_at_rotation_head y p .zero T (hC.trans hT)
    have := (img_sym 7 v' p x' y hn' h').1 hz
    omega
  · obtain ⟨r', c, b, e, w, t', hx7, hd7⟩ := disp7 h'
    obtain ⟨T, hT⟩ := free_cons_head c (O b ++ Z b ++ F e ++ .one :: (dk w ++ .zero :: t'))
    rw [hT] at hd7
    have et := hD.symm.trans hd7
    cases v <;> simp [var3] at et
theorem dis29 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 2 v p x y) (h' : MMN.Rules.Rel 9 v' p x' y) : False := by
  have hx : 2 * x.card < n := by omega
  obtain ⟨r, a, t, hx2, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp2 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((var3 v ++ t) ++ .free :: (O (a - 1) ++ Z jj)))
    have hz := symbol_at_rotation_head y p .zero T (hC.trans hT)
    have := (img_sym 9 v' p x' y hn' h').1 hz
    omega
  · obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
    have et := hD.symm.trans hd9
    cases v
    · simp [var3] at et
    · rcases c9 with _ | c9
      · obtain ⟨hr, ha, hs, hp, hnu, hav, heven⟩ := hx2
        have et' : t ++ .free :: (O (a - 1) ++ Z (a - 1)) =
            .free :: .one :: .zero :: (F e9 ++ .free :: dk u9) := by
          simpa [var3, F, List.append_assoc] using et
        rcases t with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, t3⟩⟩⟩
        · simp only [List.nil_append, List.cons.injEq, true_and] at et'
          have hm : Sym.free ∈ O (a - 1) ++ Z (a - 1) := by rw [et']; simp
          simp [O, Z, List.mem_replicate] at hm
        · simp at et'
        · simp at et'
        · simp only [List.cons_append, List.cons.injEq] at et'
          obtain ⟨rfl, rfl, rfl, -⟩ := et'
          have hv := x_free10 x hx r ([.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 3) t3
            (by rw [hs]; try simp [List.append_assoc])
          omega
      · simp [var3, F, List.replicate_succ] at et
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem disp3' {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 3 v p x y) :
    ∃ r a c w t, pat3 p x r a c w t ∧ (sym y).rotate r = img3 a c w t ∧
      ((∃ m j, 1 ≤ m ∧ m + j = a - 1 ∧
        (sym y).rotate p.val = Z m ++ .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z j))) ∨
       (sym y).rotate p.val = .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ .free :: (O (a - 1) ++ Z (a - 1)))) := by
  obtain ⟨r, a, c, w, t, hx, hy⟩ := h
  exact ⟨r, a, c, w, t, hx, hy, disp_even y p r a _ hx.2.1
    (by rw [hy]; simp [img3, List.append_assoc]) hx.2.2.2.1⟩
theorem disp5' {v : Bool} {p : Fin n} {x y : Finset (Fin n)} (h : MMN.Rules.Rel 5 v p x y) :
    ∃ r u a c w t, pat5 p x r u a c w t ∧ (sym y).rotate r = img5 u a c w t ∧
      ((sym y).rotate p.val = .free :: (O (a - 1) ++ Z (a - 1) ++ .free ::
          ((F c ++ .one :: (dk w ++ .zero :: t)) ++ dk u)) ∨
      ∃ j, j < a - 1 ∧ (sym y).rotate r = (dk u ++ [.free]) ++ dk (bb (a - 1)) ++ .free ::
          (F c ++ .one :: (dk w ++ .zero :: t)) ∧
        ((r + (dk u ++ [Sym.free]).length + j : ℕ) : Fin n) = p) := by
  obtain ⟨r, u, a, c, w, t, hx, hy⟩ := h
  exact ⟨r, u, a, c, w, t, hx, hy, disp_odd y p r a (dk u) _ hx.2.2.1
    (by rw [hy]; simp [img5, List.append_assoc]) (by simpa [dk_length] using hx.2.2.2.2.1)⟩
theorem hill_cons (m : ℕ) (hm : 1 ≤ m) (R : List Sym) :
    O m ++ Z m ++ R = .one :: (dk (bb (m - 1)) ++ .zero :: R) := by
  rw [← dk_bb, bb_hill m hm]; simp [dk, List.append_assoc]
theorem tail_hill_eq (t t' : List Sym) (u' : List Bool) (hu' : IsDyck u') (m : ℕ) (hm : 1 ≤ m)
    (htf : EndsF t') (h : t ++ .free :: (O m ++ Z m) = t' ++ dk u') : u' = bb m := by
  have h' : (t ++ [.free]) ++ dk (bb m) = t' ++ dk u' := by
    rw [dk_bb]; simpa [List.append_assoc] using h
  rcases List.append_eq_append_iff.mp h' with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · obtain ⟨l1, l2, hb, hl1, hl2⟩ := List.map_eq_append_iff.mp h2
    have hl2' : l2 = u' := dk_inj hl2
    subst hl2'
    rcases bb_dyck_suffix l1 l2 m hu' hb.symm with h0 | h0
    · subst h0
      exfalso
      have hl1' : l1 = bb m := by simpa using hb.symm
      rcases htf with htf | htf
      · rw [h1] at htf; simp at htf
      · have hl : as = dk (bb m) := by rw [← hl1, hl1']; rfl
        rw [h1, hl, List.getLast?_append, dk_last_zero (bb m) (bb_dp m (by omega))] at htf
        simp at htf
    · exact h0
  · cases bs with
    | nil => exact (dk_inj (by simpa using h2)).trans rfl
    | cons s bs' =>
      exfalso
      have hlast : (s :: bs').getLast? = some .free := by
        have hh := congrArg List.getLast? h1
        simp [List.getLast?_append] at hh
        simpa [List.getLast?_cons] using hh.symm
      obtain ⟨A', hA'⟩ := List.getLast?_eq_some_iff.mp hlast
      have hm : Sym.free ∈ dk u' := by rw [h2, hA']; simp
      exact free_not_mem_dk u' hm
theorem dis34 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 3 v p x y) (h' : MMN.Rules.Rel 4 v' p x' y) : False := by
  have hx : 2 * x.card < n := by omega
  have hx' : 2 * x'.card < n := by omega
  obtain ⟨r, a, c, w, t, hx3, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
      .free :: (O (a - 1) ++ Z jj)))
    have := (img_sym 4 v' p x' y hn' h').1 (symbol_at_rotation_head y p .zero T (hC.trans hT))
    omega
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx3
  obtain ⟨r', a', c', t', hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h'
  swap
  · have hh := rotate_marked_hill y p r' (a' - 1) jj _ _ hjj hs4 hp4
    obtain ⟨T, hT⟩ := O_head (a' - 1 - jj) (by omega)
      (Z (a' - 1) ++ .free :: ((var3 v' ++ F c' ++ t') ++ [.free] ++ O jj))
    exact head_ne hD (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  obtain ⟨hr', ha', hs', hp', hnu', hav', hodd', h3'⟩ := hx4
  have et := (List.cons.inj (hD.symm.trans hA)).2
  obtain ⟨T, hT⟩ := dk_cons_one w hw
  have hv1 : ∀ A T, (sym x).rotate r = A ++ .free :: .one :: .zero :: T → False := by
    intro A T hA
    have := x_free10 x hx r A T hA
    omega
  interval_cases c
  · by_cases ha1 : a' = 1
    · subst ha1; rw [hT] at et; simp [F, O, Z] at et
    · have e1 : Sym.one :: (dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1)))) =
          Sym.one :: (dk (bb (a' - 1 - 1)) ++ .zero :: (.free :: (var3 v' ++ F c' ++ t'))) := by
        rw [← hill_cons (a' - 1) (by omega)]; simpa [F, List.append_assoc] using et
      obtain ⟨-, et2⟩ := dyck_zero_unique w _ hw.1 (dyck_bb _) _ _ (List.cons.inj e1).2
      rcases t with _ | ⟨s1, t2⟩
      · simp only [List.nil_append, List.cons.injEq, true_and] at et2
        cases v'
        · have hm : Sym.free ∈ O (a - 1) ++ Z (a - 1) := by rw [et2]; simp [var3]
          simp [O, Z, List.mem_replicate] at hm
        · obtain ⟨T2, hT2⟩ := O_head (a - 1) (by omega) (Z (a - 1))
          rw [hT2] at et2; simp [var3] at et2
      · simp only [List.cons_append, List.cons.injEq] at et2
        obtain ⟨rfl, et2⟩ := et2
        cases v'
        · rcases t2 with _ | ⟨s2, _ | ⟨s3, t4⟩⟩
          · simp [var3] at et2
          · simp [var3] at et2
          · simp only [var3, List.cons_append, List.cons.injEq, if_false, Bool.false_eq_true] at et2
            obtain ⟨rfl, rfl, -⟩ := et2
            exact hv1 ([.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 0 ++ [.free] ++ dk w ++
              [.free]) t4
              (by rw [hs]; try simp [List.append_assoc])
        · rcases t2 with _ | ⟨s2, t3⟩
          · simp only [var3, if_true, List.nil_append, List.cons_append, List.cons.injEq,
              true_and] at et2
            by_cases ha2 : a = 2
            · subst ha2
              simp [O, Z, F] at et2
              obtain ⟨hc0, ht0⟩ := et2
              subst hc0; subst ht0
              have hsx : (sym x').rotate r' = dk (bb a') ++ F 3 := by
                rw [hs', dk_bb_pos a' ha']; simp [F, List.append_assoc]
              have hrot := rotate_after_prefix x' r' _ _ hsx
              have h1 := nu_single x' hx' _ a' 2 ha'
                (by rw [hrot]; simp [F, List.replicate_succ])
              omega
            · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 2 := ⟨a - 3, by omega⟩
              rw [hk] at et2; simp [O, List.replicate_succ] at et2
          · simp only [var3, if_true, List.cons_append, List.cons.injEq] at et2
            obtain ⟨rfl, et3⟩ := et2
            rcases t3 with _ | ⟨s3, _ | ⟨s4, t5⟩⟩
            · simp at et3
            · simp at et3
            · simp only [List.cons_append, List.cons.injEq] at et3
              obtain ⟨rfl, rfl, -⟩ := et3
              exact hv1 ([.one] ++ O (a - 1) ++ Z (a - 1) ++ [.zero] ++ F 0 ++ [.free] ++ dk w ++
                [.free, .free]) t5 (by rw [hs]; simp [List.append_assoc])
  · rw [hT] at et
    by_cases ha1 : a' = 1
    · subst ha1; cases v' <;> simp [F, O, Z, var3] at et
    · obtain ⟨k, hk⟩ : ∃ k, a' - 1 = k + 2 := ⟨a' - 3, by omega⟩
      rw [hk] at et; simp [F, O, List.replicate_succ] at et
theorem dis35 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 3 v p x y) (h' : MMN.Rules.Rel 5 v' p x' y) : False := by
  have hx : 2 * x.card < n := by omega
  have hx' : 2 * x'.card < n := by omega
  obtain ⟨r, a, c, w, t, hx3, hy3, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3' h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
      .free :: (O (a - 1) ++ Z jj)))
    have := (img_sym 5 v' p x' y hn' h').1 (symbol_at_rotation_head y p .zero T (hC.trans hT))
    omega
  have hQ3 := Q_rule3 p x y hn r a c w t hx3 hy3
  have hnu := nu_pat3 p x hn r a c w t hx3
  obtain ⟨hr, ha, hs, hp, hav, heven, hc, hw⟩ := hx3
  obtain ⟨r', u', a', c', w', t', hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5' h'
  swap
  · have hh := rotate_marked_hill y p r' (a' - 1) jj _ _ hjj hs5 hp5
    obtain ⟨T, hT⟩ := O_head (a' - 1 - jj) (by omega)
      (Z (a' - 1) ++ .free :: ((F c' ++ .one :: (dk w' ++ .zero :: t')) ++ (dk u' ++ [.free]) ++
        O jj))
    exact head_ne hD (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  have hQ5 := Q_rule5 p x' y hn' r' u' a' c' w' t' hx5 hy5
  have hnu' := (nu_pat5_bounds p x' hn' r' u' a' c' w' t' hx5).1
  obtain ⟨hr', hu', ha', hs', hp', hw', htf', hav', hodd', hac', hex1, hex2⟩ := hx5
  have et := (List.cons.inj (hD.symm.trans hA)).2
  have hgx : ∀ s, s < a → gap (MMN.word x) s = nuV x := fun s hs =>
    gap_below_min x hx (by omega) s (by omega)
  obtain ⟨T, hT⟩ := dk_cons_one w hw
  interval_cases c
  ·
    by_cases ha1 : a' = 1
    · subst ha1; rw [hT] at et; simp [F, O, Z] at et
    have e1 : Sym.one :: (dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1)))) =
        Sym.one :: (dk (bb (a' - 1 - 1)) ++ .zero :: (.free ::
          ((F c' ++ .one :: (dk w' ++ .zero :: t')) ++ dk u'))) := by
      rw [← hill_cons (a' - 1) (by omega)]; simpa [F, List.append_assoc] using et
    obtain ⟨hwb, -⟩ := dyck_zero_unique w _ hw.1 (dyck_bb _) _ _ (List.cons.inj e1).2
    have hgw : hgt w = a' - 2 := by rw [hwb, height_bb]; omega
    have hsx : (sym x).rotate r = dk (bb a) ++ .free :: (dk w ++ .free :: t) := by
      rw [hs, dk_bb_pos a ha]; simp [F, List.append_assoc]
    have hrot := rotate_after_prefix x r _ _ hsx
    have hv := v1_le_block x hx _ w hw (.free :: t ++ dk (bb a)) (by rw [hrot]; simp)
    have hpos := height_pos w' hw'
    have ga := gap_of_Q x y (a - 1) (hgt w) hQ3
    have gb := gap_of_Q x' y (a' - 1) (hgt w') hQ5
    have gx' : ∀ s, s < a' → gap (MMN.word x') s = nuV x' := fun s hs =>
      gap_below_min x' hx' (by omega) s (by omega)
    have a0 := ga 0
    have b0 := gb 0
    have a1 := ga (a - 1)
    have b1 := gb (a - 1)
    have x0 := hgx 0 (by omega)
    have x1 := hgx (a - 1) (by omega)
    have y0 := gx' 0 (by omega)
    have y1 := gx' (a - 1) (by omega)
    change gap (MMN.word x) 0 = _ at x0
    rw [hgw] at a0 a1
    split_ifs at a0 b0 a1 b1 <;> omega
  ·
    by_cases ha1 : a' = 1
    swap
    · obtain ⟨k, hk⟩ : ∃ k, a' - 1 = k + 2 := ⟨a' - 3, by omega⟩
      rw [hk] at et; simp [F, O, List.replicate_succ] at et
    subst ha1
    rcases c' with _ | c'
    swap
    · simp [F, O, Z, List.replicate_succ] at et
    have e1 : dk w ++ .zero :: (t ++ .free :: (O (a - 1) ++ Z (a - 1))) =
        dk w' ++ .zero :: (t' ++ dk u') := by
      simpa [F, O, Z, List.append_assoc] using et
    obtain ⟨hww, et2⟩ := dyck_zero_unique w w' hw.1 hw'.1 _ _ e1
    subst hww
    have hu'eq := tail_hill_eq t t' u' hu' (a - 1) (by omega) htf' et2
    have hQ' : ∀ s, Q s (MMN.word x') + (if s ≤ a - 1 then 1 else 0) =
        Q s (MMN.word x) + (if s ≤ 0 then 1 else 0) := by
      intro s
      have h3 := hQ3 s
      have h5 := hQ5 s
      simp only [Nat.sub_self] at h5
      split_ifs at h3 h5 ⊢ <;> omega
    have hg := gap_of_Q x x' (a - 1) 0 hQ'
    have g0 := hg 0
    have g1 := hg (a - 1 - 1)
    have g2 := hg (a - 1)
    have x0 := hgx 0 (by omega)
    have x1 := hgx (a - 1 - 1) (by omega)
    have x2 := hgx (a - 1) (by omega)
    have hN' : nuV x' = nuV x + 1 := by
      change gap (MMN.word x') 0 = gap (MMN.word x) 0 + 1
      split_ifs at g0 <;> omega
    obtain ⟨hv23, hvv⟩ := v23_of_gaps x' hx' (a - 1) (by omega) (by omega)
      (by split_ifs at g1 <;> omega) (by split_ifs at g2 <;> omega)
    exact hex1 ⟨rfl, rfl, hv23, by rw [hvv, hu'eq]⟩
theorem dis37 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 3 v p x y) (h' : MMN.Rules.Rel 7 v' p x' y) : False := by
  obtain ⟨r, a, c, w, t, hx3, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
      .free :: (O (a - 1) ++ Z jj)))
    have := (img_sym 7 v' p x' y hn' h').1 (symbol_at_rotation_head y p .zero T (hC.trans hT))
    omega
  · obtain ⟨r', c7, b, e, w7, t7, hx7, hd7⟩ := disp7 h'
    obtain ⟨T, hT⟩ := free_cons_head c7 (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))
    rw [hT] at hd7
    have et := hD.symm.trans hd7
    obtain ⟨T2, hT2⟩ := dk_cons_one w hx3.2.2.2.2.2.2.2
    have hc := hx3.2.2.2.2.2.2.1
    rw [hT2] at et
    interval_cases c <;> simp [F] at et
theorem dis39 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 3 v p x y) (h' : MMN.Rules.Rel 9 v' p x' y) : False := by
  obtain ⟨r, a, c, w, t, hx3, ⟨m, jj, hm, hmj, hC⟩ | hD⟩ := disp3 h
  · obtain ⟨T, hT⟩ := Z_head m hm (.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++
      .free :: (O (a - 1) ++ Z jj)))
    have := (img_sym 9 v' p x' y hn' h').1 (symbol_at_rotation_head y p .zero T (hC.trans hT))
    omega
  · obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
    have et := hD.symm.trans hd9
    obtain ⟨T2, hT2⟩ := dk_cons_one w hx3.2.2.2.2.2.2.2
    have hc := hx3.2.2.2.2.2.2.1
    rw [hT2] at et
    interval_cases c <;> rcases c9 with _ | c9 <;> simp [F, List.replicate_succ] at et
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem var3_vs_any (v : Bool) (c : ℕ) (w : List Bool) (hw : Dp w) (X Y : List Sym)
    (h : var3 v ++ X = F c ++ .one :: (dk w ++ Y)) : False := by
  obtain ⟨T, hT⟩ := dk_cons_one w hw
  rw [hT] at h
  rcases c with _ | _ | c <;> cases v <;> simp [var3, F, List.replicate_succ] at h
theorem hill_free_unique (m m' : ℕ) (X Y : List Sym)
    (h : O m ++ Z m ++ .free :: X = O m' ++ Z m' ++ .free :: Y) : X = Y := by
  rcases m with _ | m <;> rcases m' with _ | m'
  · simpa [O, Z] using h
  · simp [O, Z, List.replicate_succ] at h
  · simp [O, Z, List.replicate_succ] at h
  · have h' : List.replicate (m + 1) Sym.one ++ Sym.zero :: (Z m ++ .free :: X) =
        List.replicate (m' + 1) Sym.one ++ Sym.zero :: (Z m' ++ .free :: Y) := by
      have e1 : O (m + 1) ++ Z (m + 1) ++ .free :: X =
          List.replicate (m + 1) Sym.one ++ Sym.zero :: (Z m ++ .free :: X) := by
        simp [O, Z, List.replicate_succ, List.append_assoc]
      have e2 : O (m' + 1) ++ Z (m' + 1) ++ .free :: Y =
          List.replicate (m' + 1) Sym.one ++ Sym.zero :: (Z m' ++ .free :: Y) := by
        simp [O, Z, List.replicate_succ, List.append_assoc]
      rw [← e1, ← e2]; exact h
    obtain ⟨hm, hXY⟩ := rep_run_unique .one .zero (by decide) _ _ _ _ h'
    have : m = m' := by omega
    subst this
    simpa using hXY
theorem hill_vs_101 (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) (X Y : List Sym)
    (h : O k ++ Z m ++ X = .one :: .zero :: .one :: Y) : False := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rcases k' with _ | k' <;> simp [O, Z, List.replicate_succ] at h
theorem last_vs_dk (k m j : ℕ) (B U : List Sym) (hU : U.getLast? = some .free) (u : List Bool)
    (hu : Dp u) (T : List Sym)
    (h : O k ++ Z m ++ .free :: (B ++ U ++ O j) = .one :: .zero :: .zero :: .free :: (T ++ dk u)) :
    False := by
  have h1 := congrArg List.getLast? h
  have r1 : (Sym.one :: .zero :: .zero :: .free :: (T ++ dk u)).getLast? = some .zero := by
    rw [show Sym.one :: Sym.zero :: Sym.zero :: Sym.free :: (T ++ dk u) =
      ([.one, .zero, .zero, .free] ++ T) ++ dk u by simp, List.getLast?_append, dk_last_zero u hu]
    simp
  have l1 : (O k ++ Z m ++ .free :: (B ++ U ++ O j)).getLast? ≠ some .zero := by
    rw [show O k ++ Z m ++ .free :: (B ++ U ++ O j) = (O k ++ Z m ++ .free :: B ++ U) ++ O j by
      simp [List.append_assoc]]
    rcases j with _ | j
    · rw [show O 0 = [] from rfl, List.append_nil, List.getLast?_append, hU]; simp
    · rw [List.getLast?_append]; simp [O, List.getLast?_replicate]
  exact l1 (h1.trans r1)
theorem pat4_one_nofree {p : Fin n} {x : Finset (Fin n)} {r c : ℕ} {t : List Sym}
    (hn : 2 * x.card + 3 ≤ n) (h : pat4 p x r 1 c t) : Sym.free ∉ t := by
  obtain ⟨hr', ha', hs', hp', hnu', hav', hodd', h3'⟩ := h
  have hc' : c = ell x - 3 := by omega
  have hcount := mountain_free_count (x := x) (r := r) (a := 1)
    (T := F 2 ++ F c ++ t) (by omega)
    (by rw [hs']; simp [O, Z, bb, dk, F, List.replicate_succ, List.append_assoc])
  have hl : 3 ≤ ell x := by unfold ell; omega
  simp [F, List.count_append, List.count_replicate] at hcount
  intro hm; have := List.count_pos_iff.mpr hm; omega
theorem F_free_append (c : ℕ) (X : List Sym) : F c ++ .free :: X = F (c + 1) ++ X := by
  simp [F, List.replicate_succ']
theorem dis45 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 4 v p x y) (h' : MMN.Rules.Rel 5 v' p x' y) : False := by
  obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h <;>
  obtain ⟨r', u', a', c', w', t', hx5, hy5, hA' | ⟨jj', hjj', hs5, hp5⟩⟩ := disp5' h'
  · have et := hill_free_unique _ _ _ _ (List.cons.inj (hA.symm.trans hA')).2
    exact var3_vs_any v c' w' hx5.2.2.2.2.2.1 (F c ++ t) (.zero :: (t' ++ dk u'))
      (by simpa [List.append_assoc] using et)
  · have hh := rotate_marked_hill y p r' (a' - 1) jj' _ _ hjj' hs5 hp5
    obtain ⟨T, hT⟩ := O_head (a' - 1 - jj') (by omega)
      (Z (a' - 1) ++ .free :: ((F c' ++ .one :: (dk w' ++ .zero :: t')) ++ (dk u' ++ [.free]) ++
        O jj'))
    exact head_ne hA (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
    obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
      (Z (a - 1) ++ .free :: ((var3 v ++ F c ++ t) ++ [.free] ++ O jj))
    exact head_ne hA' (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  · obtain ⟨-, -, e⟩ := marked_hill_unique y p r r' (a - 1) (a' - 1) jj jj' [.free]
      (dk u' ++ [.free]) _ _ hjj hjj' hs4 hs5 hp4 hp5
    exact var3_vs_any v c' w' hx5.2.2.2.2.2.1 (F c ++ (t ++ [.free]))
      (.zero :: (t' ++ (dk u' ++ [.free]))) (by simpa [List.append_assoc] using e)
theorem dis46 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 4 v p x y) (h' : MMN.Rules.Rel 6 v' p x' y) : False := by
  obtain ⟨T6, hT6⟩ := image6_display v' p x' y h'
  obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
  · exact head_ne hA hT6 (by decide)
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
    have hodd := hx4.2.2.2.2.2.2.1
    exact hill_vs_101 (a - 1 - jj) (a - 1) (by omega) (by omega) _ _ (hh.symm.trans hT6)
theorem dis47 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 4 v p x y) (h' : MMN.Rules.Rel 7 v' p x' y) : False := by
  obtain ⟨r7, c7, b, e, w7, t7, hx7, hd7⟩ := disp7 h'
  obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
  swap
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
    obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
      (Z (a - 1) ++ .free :: ((var3 v ++ F c ++ t) ++ [.free] ++ O jj))
    exact head_ne hd7 (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  have et := (List.cons.inj (hA.symm.trans hd7)).2
  by_cases ha1 : a = 1
  swap
  · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by have := hx4.2.1; omega⟩
    rw [hk] at et; simp [O, List.replicate_succ] at et
  subst ha1
  have et2 := (List.cons.inj (show Sym.free :: (var3 v ++ F c ++ t) = Sym.free ::
    (F c7 ++ .free :: (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))) from et)).2
  cases v
  · obtain ⟨T, hT⟩ := free_cons_head c7 (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))
    rw [hT] at et2; simp [var3] at et2
  · rcases c7 with _ | c7
    · have hb : 2 ≤ b := by have := hx7.2.2.2.2.2.2; omega
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
      simp [var3, F, O, List.replicate_succ] at et2
    · obtain ⟨T, hT⟩ := free_cons_head c7 (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))
      rw [show F (c7 + 1) = .free :: F c7 by simp [F, List.replicate_succ], List.cons_append, hT]
        at et2
      simp [var3] at et2
theorem dis48 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 4 v p x y) (h' : MMN.Rules.Rel 8 v' p x' y) : False := by
  obtain ⟨u8, T8, hu8, hd8⟩ := disp8 h'
  obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
  · exact head_ne hA hd8 (by decide)
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
    exact last_vs_dk _ _ jj _ [.free] rfl u8 hu8 T8 (hh.symm.trans hd8)
theorem dis49 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (h : MMN.Rules.Rel 4 v p x y) (h' : MMN.Rules.Rel 9 v' p x' y) : False := by
  obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
  obtain ⟨r, a, c, t, hx4, hA | ⟨jj, hjj, hs4, hp4⟩⟩ := disp4 h
  swap
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs4 hp4
    obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
      (Z (a - 1) ++ .free :: ((var3 v ++ F c ++ t) ++ [.free] ++ O jj))
    exact head_ne hd9 (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  have et := (List.cons.inj (hA.symm.trans hd9)).2
  by_cases ha1 : a = 1
  swap
  · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by have := hx4.2.1; omega⟩
    rw [hk] at et; simp [O, List.replicate_succ] at et
  subst ha1
  have hnf := pat4_one_nofree hn hx4
  have et2 := (List.cons.inj (show Sym.free :: (var3 v ++ F c ++ t) = Sym.free ::
    (F c9 ++ .one :: .zero :: .free :: .one :: .zero :: (F e9 ++ .free :: dk u9)) from et)).2
  cases v <;> rcases c9 with _ | _ | c9
  · have e3 : F c ++ t = Sym.one :: Sym.zero :: (F e9 ++ Sym.free :: dk u9) := by
      simpa [var3, F, List.append_assoc] using et2
    have h2 := all_free_of_eq (Sym.one :: Sym.zero :: F e9) (dk u9) t c hnf (by rw [e3]; rfl)
    simp [F, List.replicate_succ] at h2
  · simp [var3, F] at et2
  · simp [var3, F, List.replicate_succ] at et2
  · simp [var3, F] at et2
  · have e3 : F c ++ t = Sym.free :: Sym.one :: Sym.zero :: (F e9 ++ Sym.free :: dk u9) := by
      simpa [var3, F, List.append_assoc] using et2
    have h2 := all_free_of_eq (Sym.free :: Sym.one :: Sym.zero :: F e9) (dk u9) t c hnf
      (by rw [e3]; rfl)
    simp [F, List.replicate_succ] at h2
  · simp [var3, F, List.replicate_succ] at et2
theorem dis56 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 5 v p x y) (h' : MMN.Rules.Rel 6 v' p x' y) : False := by
  obtain ⟨T6, hT6⟩ := image6_display v' p x' y h'
  obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5' h
  · exact head_ne hA hT6 (by decide)
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs5 hp5
    have hodd := hx5.2.2.2.2.2.2.2.2.1
    exact hill_vs_101 (a - 1 - jj) (a - 1) (by omega) (by omega) _ _ (hh.symm.trans hT6)
theorem dis58 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 5 v p x y) (h' : MMN.Rules.Rel 8 v' p x' y) : False := by
  obtain ⟨u8, T8, hu8, hd8⟩ := disp8 h'
  obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5' h
  · exact head_ne hA hd8 (by decide)
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs5 hp5
    exact last_vs_dk _ _ jj _ (dk u ++ [.free]) (by simp) u8 hu8 T8 (hh.symm.trans hd8)
theorem dis59 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)}
    (h : MMN.Rules.Rel 5 v p x y) (h' : MMN.Rules.Rel 9 v' p x' y) : False := by
  obtain ⟨u9, c9, e9, hu9, hd9⟩ := disp9 h'
  obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5' h
  swap
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs5 hp5
    obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
      (Z (a - 1) ++ .free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ (dk u ++ [.free]) ++ O jj))
    exact head_ne hd9 (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  have et := (List.cons.inj (hA.symm.trans hd9)).2
  by_cases ha1 : a = 1
  swap
  · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by have := hx5.2.2.1; omega⟩
    rw [hk] at et; simp [O, List.replicate_succ] at et
  subst ha1
  have et2 := (List.cons.inj (show Sym.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ dk u) =
    Sym.free :: (F c9 ++ .one :: .zero :: .free :: .one :: .zero :: (F e9 ++ .free :: dk u9))
    from et)).2
  have e3 : F c ++ .one :: (dk w ++ .zero :: (t ++ dk u)) =
      F c9 ++ .one :: (.zero :: .free :: .one :: .zero :: (F e9 ++ .free :: dk u9)) := by
    simpa [List.append_assoc] using et2
  have e4 := (List.cons.inj (free_run_unique c c9 _ _ rfl rfl e3).2).2
  obtain ⟨T, hT⟩ := dk_cons_one w hx5.2.2.2.2.2.1
  rw [hT] at e4
  simp at e4
theorem dis57 {v v' : Bool} {p : Fin n} {x x' y : Finset (Fin n)} (hn : 2 * x.card + 3 ≤ n)
    (hn' : 2 * x'.card + 3 ≤ n)
    (h : MMN.Rules.Rel 5 v p x y) (h' : MMN.Rules.Rel 7 v' p x' y) : False := by
  have hx : 2 * x.card < n := by omega
  have hx' : 2 * x'.card < n := by omega
  obtain ⟨r7, c7, b, e, w7, t7, hx7, hy7⟩ := h'
  have hd7 : (sym y).rotate p.val = .free :: .free ::
      (F c7 ++ .free :: (O b ++ Z b ++ F e ++ .one :: (dk w7 ++ .zero :: t7))) := by
    have hh := rotate_at_hit y p r7 [] (img7 c7 b e w7 t7) (by simpa using hy7) hx7.2.2.1
    rw [hh]; simp [img7, List.append_assoc]
  obtain ⟨r, u, a, c, w, t, hx5, hy5, hA | ⟨jj, hjj, hs5, hp5⟩⟩ := disp5' h
  swap
  · have hh := rotate_marked_hill y p r (a - 1) jj _ _ hjj hs5 hp5
    obtain ⟨T, hT⟩ := O_head (a - 1 - jj) (by omega)
      (Z (a - 1) ++ .free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ (dk u ++ [.free]) ++ O jj))
    exact head_ne hd7 (hh.trans (by rw [List.append_assoc, hT])) (by decide)
  have hQ5 := Q_rule5 p x y hn r u a c w t hx5 hy5
  have hQ7 := Q_rule7 p x' y hn' r7 c7 b e w7 t7 hx7 hy7
  have hsrc := source7 p x' hn' r7 c7 b e w7 t7 hx7
  obtain ⟨hr, hu, ha, hs, hp, hw, htf, hav, hodd, hac, hex1, hex2⟩ := hx5
  obtain ⟨hr7, hs7, hp7, hw7, hv7, hb7, hcb⟩ := hx7
  have et := (List.cons.inj (hA.symm.trans hd7)).2
  by_cases ha1 : a = 1
  swap
  · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by omega⟩
    rw [hk] at et; simp [O, List.replicate_succ] at et
  subst ha1
  have hbpos : 0 < b := by rw [hb7]; exact vv2_pos x' hx' hv7
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have et2 := (List.cons.inj (show Sym.free :: ((F c ++ .one :: (dk w ++ .zero :: t)) ++ dk u) =
    Sym.free :: (F c7 ++ .free :: (O (b' + 1) ++ Z (b' + 1) ++ F e ++ .one ::
      (dk w7 ++ .zero :: t7))) from et)).2
  rw [F_free_append, show O (b' + 1) ++ Z (b' + 1) ++ F e ++ Sym.one :: (dk w7 ++ Sym.zero :: t7) =
    Sym.one :: (dk (bb b') ++ Sym.zero :: (F e ++ Sym.one :: (dk w7 ++ Sym.zero :: t7))) by
      rw [List.append_assoc, hill_cons (b' + 1) (by omega), Nat.add_sub_cancel]] at et2
  have e3 : F c ++ .one :: (dk w ++ .zero :: (t ++ dk u)) =
      F (c7 + 1) ++ .one :: (dk (bb b') ++ .zero :: (F e ++ .one :: (dk w7 ++ .zero :: t7))) := by
    simpa [List.append_assoc] using et2
  obtain ⟨hcc, et3⟩ := free_run_unique c (c7 + 1) _ _ rfl rfl e3
  obtain ⟨hwb, -⟩ := dyck_zero_unique w (bb b') hw.1 (dyck_bb b') _ _ (List.cons.inj et3).2
  have hb'1 : 1 ≤ b' := by
    rcases b' with _ | b'
    · obtain ⟨T, hT⟩ := dk_cons_one w hw
      rw [hwb] at hT; simp [bb, dk] at hT
    · omega
  have hgw : hgt w = b' := by rw [hwb, height_bb]
  have hR : Good (dk w7 ++ (dk (bb (b' + 1)) ++ t7)) :=
    good_append _ _ (good_dk _ hw7.1) (good_append _ _ (good_dk _ (dyck_bb _)) hsrc.1)
  have hv1 : vv x' 1 ≤ 1 := by
    have := height_at_least_min x' hx' (bb 1) (bb_dp 1 (by omega)) _ hR (by
      intro s
      rw [SQ_append _ _ _ (good_dk _ hw7.1), SQ_append _ _ _ (good_dk _ (dyck_bb _)), SQ_dk,
        SQ_dk, hsrc.2 s]
      ring)
    simpa using this
  have h3 := height_at_least_third x' hx' hv7 (b' + 1) hb7 w7 hw7 t7 hsrc.1 hsrc.2
  have h23 := hv7.2
  have hN3 := hv7.1
  have hQ' : ∀ s, Q s (MMN.word x) + (if s ≤ b' then 1 else 0) =
      Q s (MMN.word x') + (if s ≤ hgt w7 then 1 else 0) := by
    intro s
    have h5 := hQ5 s
    have h7 := hQ7 s
    rw [hgw] at h5
    split_ifs at h5 h7 ⊢ <;> omega
  have hg := gap_of_Q x' x b' (hgt w7) hQ'
  have g0 := hg 0
  have g1 := hg (b' - 1)
  have g2 := hg b'
  have nb1 := gap_below_second x' hx' (by omega) (b' - 1) (by omega)
  have nb2 := gap_below_second x' hx' (by omega) b' (by omega)
  have nf := gap_from_first x' hx' (by omega) b' (by omega)
  have hN : nuV x = nuV x' := by
    change gap (MMN.word x) 0 = gap (MMN.word x') 0
    split_ifs at g0 <;> omega
  obtain ⟨hv23, hvv⟩ := v23_of_gaps x hx b' hb'1 (by omega)
    (by split_ifs at g1 <;> omega) (by split_ifs at g2 <;> omega)
  rcases hex2 with h2 | h2
  · exact h2 ⟨rfl, hv23, by rw [hvv, hwb]⟩
  · omega
theorem low_disjoint (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (hi : i ≤ 5) (hij : i < j) (h : MMN.Rules.Rel i v p x y)
    (h' : MMN.Rules.Rel j v' p x' y) : False := by
  have hc := img_compat i j v v' p x x' y hn hn' h h'
  obtain ⟨hi1, -⟩ := pat_index i p x (rel_pat i v p x y h)
  obtain ⟨-, hj9⟩ := pat_index j p x' (rel_pat j v' p x' y h')
  interval_cases i <;> interval_cases j <;> first
    | omega
    | exact dis12 hn h h'
    | exact dis13 hn h h'
    | exact dis23 h h'
    | exact dis24 hn hn' h h'
    | exact dis25 hn hn' h h'
    | exact dis27 hn hn' h h'
    | exact dis29 hn hn' h h'
    | exact dis34 hn hn' h h'
    | exact dis35 hn hn' h h'
    | exact dis37 hn hn' h h'
    | exact dis39 hn hn' h h'
    | exact dis45 h h'
    | exact dis46 h h'
    | exact dis47 h h'
    | exact dis48 h h'
    | exact dis49 hn h h'
    | exact dis56 h h'
    | exact dis57 hn hn' h h'
    | exact dis58 h h'
    | exact dis59 h h'
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem pending_dom_odd (i j : ℕ) (p : Fin n) (x : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi4 : 4 ≤ i) (hj4 : 4 ≤ j)
    (hi : Pat i p x) (hj : Pat j p x) : i = j := by
  exact dom_odd_proved i j p x hn hi4 hj4 hi hj
theorem pending_img_not_dom_low (i j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi : i ≤ 5)
    (h : MMN.Rules.Rel i v p x y) : ¬ Pat j p y :=
  low_not_dom i j v p x y hn hi h
theorem pending_img_not_dom (i j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : MMN.Rules.Rel i v p x y) : ¬ Pat j p y := by
  by_cases hi : i ≤ 5
  · exact pending_img_not_dom_low i j v p x y hn hi h
  have hi9 := (pat_index i p x (rel_pat i v p x y h)).2
  interval_cases i
  · exact image6_not_dom j v p x y h
  · exact image7_not_dom j v p x y h
  · exact image8_not_dom j v p x y h
  · exact image9_not_dom j v p x y h
theorem pending_img_disjoint_low (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (hi : i ≤ 5) (hij : i < j) (h : MMN.Rules.Rel i v p x y)
    (h' : MMN.Rules.Rel j v' p x' y) : False :=
  low_disjoint i j v v' p x x' y hn hn' hi hij h h'
theorem pending_img_disjoint (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n) (h : MMN.Rules.Rel i v p x y)
    (h' : MMN.Rules.Rel j v' p x' y) : i = j := by
  wlog hij : i < j
  · by_cases he : i = j
    · exact he
    · exact (this j i v' v p x' x y hn' hn h' h (by omega)).symm
  by_cases hi : i ≤ 5
  · exact (pending_img_disjoint_low i j v v' p x x' y hn hn' hi hij h h').elim
  · exact image_high_disjoint i j v v' p x x' y hn hn' (by omega) (by omega) h h'
theorem pending_coverage (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (h2 : 2 ≤ nuV x)
    (hchi : chiPat p (vv x 1) x) : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  exact coverage_proved p x hn h2 hchi
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem nu_sBlock (k m : ℕ) (hk : 1 ≤ k) (hn : k < n) :
    nuV (MMN.sBlock n k m) = 1 := by
  have he : MMN.sBlock n k (m % n) = MMN.sBlock n k m := by
    unfold MMN.sBlock
    congr 1
    funext t
    rw [Nat.cast_add, Nat.cast_add, fin_cast_mod]
  have hh := MMN.Top.first_gap_sBlock hk hn (m : Fin n)
  simpa only [Fin.val_natCast, he, nuV, gap] using hh
theorem first_sBlock (k m : ℕ) (q : Fin n)
    (hq : q ∈ MMN.sBlock n k m) (hprev : q-1 ∉ MMN.sBlock n k m) : q = (m : Fin n) := by
  obtain ⟨t,ht,hq⟩ := Finset.mem_image.mp hq
  have ht' := Finset.mem_range.mp ht
  by_cases h0 : t = 0
  · simpa only [h0,Nat.add_zero] using hq.symm
  apply False.elim
  apply hprev
  apply Finset.mem_image.mpr
  refine ⟨t-1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [← hq, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ t)]
  ring
theorem rotation_start (k m r : ℕ) (A B : List Sym)
    (hs : (sym (MMN.sBlock n k m)).rotate r = A ++ [.free,.one] ++ B) :
    ((r+A.length+1 : ℕ) : Fin n) = (m : Fin n) := by
  apply first_sBlock
  · apply (symAt_one _ _).mp
    apply marked_replicate _ _ r 1 (A ++ [.free]) B .one
    · simpa [List.append_assoc] using hs
    · refine ⟨A.length+1, by simp, by simp, rfl⟩
  · have hpos : ((r+A.length+1 : ℕ) : Fin n) - 1 = ((r+A.length : ℕ) : Fin n) := by
      push_cast; ring
    rw [hpos]
    apply (symAt_free _ _).mp ?_ |>.1
    apply marked_replicate _ _ r 1 A (.one :: B) .free
    · simpa [List.append_assoc] using hs
    · exact ⟨A.length, le_rfl, by omega, rfl⟩
theorem ones_length_height (L : List Sym) :
    2 * (ones L : ℤ) ≤ (L.length : ℤ) + sh L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases a <;> simp [ones_cons, sh_cons] <;> push_cast <;> omega
theorem good_ones_length (L : List Sym) (h : Good L) : 2 * ones L ≤ L.length := by
  have hh := ones_length_height L
  rw [h.tot, add_zero] at hh
  exact_mod_cast hh
theorem five_free_bound (p : Fin n) (x : Finset (Fin n)) (hn : 2*x.card+3 ≤ n)
    (r c : ℕ) (w : List Bool) (t : List Sym) (hx : pat5 p x r [] 1 c w t) : c+2 ≤ ell x := by
  have ht := (source5 p x hn r [] 1 c w t hx).1
  obtain ⟨_,_,_,hs,_,hw,_⟩ := hx
  have hs' : (sym x).rotate r = [.one,.zero] ++ F c ++ [.free] ++ dk w ++ [.free] ++ t := by
    simpa [O,Z,dk] using hs
  have hl := congrArg List.length hs'
  have hc := congrArg ones hs'
  have hwlen := good_ones_length (dk w) (good_dk w hw.1)
  have htlen := good_ones_length t ht
  simp only [List.length_append, List.length_cons, List.length_nil, F, List.length_replicate,
    List.length_rotate, sym_length] at hl
  simp only [ones_rotate, ones_sym, ones_append, ones_cons, ones_F, ones_nil,
    ite_true, show Sym.zero ≠ Sym.one by decide, show Sym.free ≠ Sym.one by decide,
    ite_false, Nat.zero_add, Nat.add_zero] at hc
  unfold ell
  omega
theorem image1_range (k m : ℕ) (hn : 2*k+3 ≤ n) (p : Fin n) (x : Finset (Fin n))
    (hcard : x.card = k) (r : ℕ) (u : List Bool) (hx : pat1 p x r u)
    (hy : (sym (MMN.sBlock n k m)).rotate r = img1 x u) :
    ∃ j < n-2*k, ((p.val+2+j : ℕ) : Fin n) = (m : Fin n) := by
  have he : 3 ≤ ell x := by unfold ell; omega
  have hfree : F (ell x - 1) ++ [.free] = .free :: .free :: F (ell x - 2) := by
    rw [F_snoc]
    congr 1
    unfold F
    rw [show ell x-1 = (ell x-2)+1 by omega, List.replicate_succ]
  let A := dk u ++ [.zero] ++ F (ell x-1)
  have hi : img1 x u = A ++ [.free,.one] ++ [] := by
    dsimp only [A,img1]
    have hh := congrArg (fun L => dk u ++ [.zero] ++ L ++ [.one]) hfree
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using hh.symm
  have hs := rotation_start k m r A [] (hy.trans hi)
  have hl : A.length = u.length + ell x := by simp [A,dk,F]; omega
  rw [hl] at hs
  obtain ⟨j,hj0,hj,hp⟩ := hx.2.2.2
  have hj' : j = u.length := by omega
  subst j
  refine ⟨ell x-1, by unfold ell; omega, ?_⟩
  calc
    ((p.val+2+(ell x-1) : ℕ) : Fin n) = p + ((ell x+1 : ℕ) : Fin n) := by
      rw [show p.val+2+(ell x-1) = p.val+(ell x+1) by omega,
        Nat.cast_add,Fin.cast_val_eq_self]
    _ = ((r+u.length+ell x+1 : ℕ) : Fin n) := by rw [← hp]; push_cast; ring
    _ = (m : Fin n) := by simpa only [Nat.add_assoc] using hs
theorem image5_range (k m : ℕ) (hn : 2*k+3 ≤ n) (p : Fin n) (x : Finset (Fin n))
    (hcard : x.card = k) (r c : ℕ) (w : List Bool) (t : List Sym)
    (hx : pat5 p x r [] 1 c w t)
    (hy : (sym (MMN.sBlock n k m)).rotate r = img5 [] 1 c w t) :
    ∃ j < n-2*k, ((p.val+2+j : ℕ) : Fin n) = (m : Fin n) := by
  have hn' : 2*x.card+3 ≤ n := by omega
  have hc := five_free_bound p x hn' r c w t hx
  have hfree : F (c+1) ++ [.free] = .free :: .free :: F c := by
    rw [F_snoc]
    simp [F,List.replicate_succ]
  have hi : img5 [] 1 c w t = F (c+1) ++ [.free,.one] ++ (dk w ++ [.zero] ++ t) := by
    have hh := congrArg (fun L => L ++ [.one] ++ dk w ++ [.zero] ++ t) hfree
    simpa [img5,dk,O,Z,List.append_assoc] using hh.symm
  have hs := rotation_start k m r (F (c+1)) (dk w ++ [.zero] ++ t) (hy.trans hi)
  simp only [F,List.length_replicate] at hs
  obtain ⟨j,hj0,hj,hp⟩ := hx.2.2.2.2.1
  have hj' : j = 0 := by simp only [List.length_nil, Nat.zero_add] at hj; omega
  subst j
  simp only [Nat.add_zero] at hp
  refine ⟨c, by unfold ell at hc; omega, ?_⟩
  calc
    ((p.val+2+c : ℕ) : Fin n) = p + ((c+2 : ℕ) : Fin n) := by
      rw [Nat.cast_add,Nat.cast_add,Fin.cast_val_eq_self]; push_cast; ring
    _ = ((r+(c+1)+1 : ℕ) : Fin n) := by rw [← hp]; push_cast; ring
    _ = (m : Fin n) := hs
theorem sBlock_range_proved (k m : ℕ) (hk : 1 ≤ k) (hn : 2*k+3 ≤ n) (p : Fin n)
    (h : (∃ i, Pat i p (MMN.sBlock n k m)) ∨
      ∃ i v x, x.card = k ∧ MMN.Rules.Rel i v p x (MMN.sBlock n k m)) :
    ∃ j < n-2*k, ((p.val+2+j : ℕ) : Fin n) = (m : Fin n) := by
  have hs := nu_sBlock (n := n) k m hk (by omega)
  rcases h with ⟨i,hi⟩ | ⟨i,v,x,hcard,hrel⟩
  · have hh := domain_nu i p (MMN.sBlock n k m)
      (by rw [MMN.card_sBlock _ (by omega)]; exact hn) hi
    omega
  · have hn' : 2*x.card+3 ≤ n := by omega
    rcases single_image_rule i v p x _ hn' hrel hs with rfl | rfl
    · obtain ⟨r,u,hx,hy⟩ := hrel
      exact image1_range k m hn p x hcard r u hx hy
    · obtain ⟨r,u,a,c,w,t,hx,hy⟩ := hrel
      obtain ⟨rfl,rfl⟩ := single_image5 p x _ hn' r u a c w t hx hy hs
      exact image5_range k m hn p x hcard r c w t hx hy
end MMN.Disj
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem dom_disjoint (i j : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hi : Pat i p x) (hj : Pat j p x) : i = j := by
  rcases dom_disjoint_reduction i j p x hi hj with h | ⟨hi4, hj4⟩
  · exact h
  · exact pending_dom_odd i j p x hn hi4 hj4 hi hj
theorem img_not_dom (i j : ℕ) (v : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : MMN.Rules.Rel i v p x y) : ¬ Pat j p y := by
  exact pending_img_not_dom i j v p x y hn h
theorem img_disjoint (i j : ℕ) (v v' : Bool) (p : Fin n) (x x' y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n) (h : MMN.Rules.Rel i v p x y)
    (h' : MMN.Rules.Rel j v' p x' y) : i = j := by
  exact pending_img_disjoint i j v v' p x x' y hn hn' h h'
theorem sBlock_range (k m : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) (p : Fin n)
    (h : (∃ i, Pat i p (MMN.sBlock n k m)) ∨
      ∃ i v x, x.card = k ∧ MMN.Rules.Rel i v p x (MMN.sBlock n k m)) :
    ∃ j < n - 2 * k, ((p.val + 2 + j : ℕ) : Fin n) = (m : Fin n) := by
  exact sBlock_range_proved k m hk hn p h
theorem coverage (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (h2 : 2 ≤ nuV x)
    (hchi : chiPat p (vv x 1) x) : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  exact pending_coverage p x hn h2 hchi
end MMN.Disj
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
variable {n : ℕ} [NeZero n]
def nuF (x : Finset (Fin n)) : ℕ := Q 0 (MMN.word x) - Q 1 (MMN.word x)
def v1F (x : Finset (Fin n)) : ℕ :=
  ((List.range n).filter fun s => decide (Q s (MMN.word x) - Q (s + 1) (MMN.word x) = nuF x)).length
def FlipVertex : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : ℕ), 1 ≤ k → 2 * k + 3 ≤ n → ∀ x : Finset (Fin n), x.card = k →
    ∀ p : Fin n, 2 ≤ nuF x → ∃ t, chiPat p (v1F x) (fac^[t] x)
def Good0 (p : Fin n) (P0 : List ℕ) (z : Finset (Fin n)) : Prop :=
  ∃ i, (i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) ∧ ∃ w, MMN.Rules.Rel i false p z w ∧ PLT P0 (psiX w)
def Good (p : Fin n) (P0 : List ℕ) (z : Finset (Fin n)) : Prop :=
  Good0 p P0 z ∨ ∃ w, MMN.Rules.Rel 9 false p z w ∧ ∃ t, Good0 p P0 (fac^[t] w)
def O2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (i : ℕ) (x y y' : Finset (Fin n)), 2 * x.card + 3 ≤ n → (i = 2 ∨ i = 4) →
    MMN.Rules.Rel i false 0 x y → MMN.Rules.Rel i true 0 x y' →
      (∃ t, Good 0 (psiX x) (fac^[t] y)) ∨ ∃ t, Good 0 (psiX x) (fac^[t] y')
def O3 : Prop :=
  ∀ (n : ℕ) [NeZero n] (x y : Finset (Fin n)), 2 * x.card + 3 ≤ n → MMN.Rules.Rel 9 false 0 x y →
    ∃ t, Good0 0 (psiX x) (fac^[t] y)
noncomputable def ruleOf (p : Fin n) (x : Finset (Fin n)) : ℕ := by
  classical
  exact if h : ∃ i, Pat i p x then Nat.find h else 0
noncomputable def img (i : ℕ) (v : Bool) (p : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact if h : ∃ y, MMN.Rules.Rel i v p x y then Classical.choose h else x
noncomputable def alpha (p : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact if (ruleOf p x = 2 ∨ ruleOf p x = 4) ∧
      ¬ ∃ t, Good p (psiX x) (fac^[t] (img (ruleOf p x) false p x)) then
    img (ruleOf p x) true p x else img (ruleOf p x) false p x
noncomputable def U (k : ℕ) (p : Fin n) : List (MMN.V n k × MMN.V n k) := by
  classical
  exact ((Finset.univ : Finset (MMN.V n k × MMN.V n k)).filter
    fun q => (∃ i, Pat i p q.1.1) ∧ q.2.1 = alpha p q.1.1).toList
end MMN.Final
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem ruleOf_pat (p : Fin n) (x : Finset (Fin n)) (hx : ∃ i, Pat i p x) :
    Pat (ruleOf p x) p x := by
  classical
  simpa only [ruleOf, dif_pos hx] using Nat.find_spec hx
theorem img_rel (i : ℕ) (v : Bool) (p : Fin n) (x : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hx : Pat i p x) : MMN.Rules.Rel i v p x (img i v p x) := by
  classical
  have he := rule_exists i v p x hn hx
  simpa only [img, dif_pos he] using Classical.choose_spec he
theorem alpha_selected_rel (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) : ∃ v, MMN.Rules.Rel (ruleOf p x) v p x (alpha p x) := by
  classical
  unfold alpha
  split
  · exact ⟨true, img_rel _ true p x hn (ruleOf_pat p x hx)⟩
  · exact ⟨false, img_rel _ false p x hn (ruleOf_pat p x hx)⟩
theorem alpha_card (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) : (alpha p x).card = x.card := by
  obtain ⟨v, hv⟩ := alpha_selected_rel p x hn hx
  exact rule_card _ v p x (alpha p x) hn hv
@[simp] theorem mem_U {k : ℕ} (p : Fin n) (q : MMN.V n k × MMN.V n k) :
    q ∈ U k p ↔ (∃ i, Pat i p q.1.1) ∧ q.2.1 = alpha p q.1.1 := by
  classical
  simp [U]
theorem U_hU {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) (p : Fin n) :
    ∀ q ∈ U k p, Disjoint q.1.1 (fac q.2.1) ∧ Disjoint q.2.1 (fac q.1.1) := by
  intro q hq
  obtain ⟨hx, hy⟩ := (mem_U p q).mp hq
  have hn' : 2 * q.1.1.card + 3 ≤ n := by simpa only [q.1.2] using hn
  obtain ⟨v, hv⟩ := alpha_selected_rel p q.1.1 hn' hx
  rw [hy]
  exact rule_conn _ v p _ _ hn' hv
theorem ruleOf_eq (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : Pat i p x) : ruleOf p x = i :=
  dom_disjoint _ i p x hn (ruleOf_pat p x ⟨i, hx⟩) hx
theorem alpha_rel (i : ℕ) (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : Pat i p x) : ∃ v, MMN.Rules.Rel i v p x (alpha p x) := by
  simpa only [ruleOf_eq i p x hn hx] using alpha_selected_rel p x hn ⟨i, hx⟩
theorem rel_variant (i : ℕ) (v v' : Bool) (p : Fin n) (x y : Finset (Fin n))
    (hi2 : i ≠ 2) (hi4 : i ≠ 4) (h : MMN.Rules.Rel i v p x y) :
    MMN.Rules.Rel i v' p x y := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp_all only [MMN.Rules.Rel] <;> omega
theorem alpha_eq_single (i : ℕ) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi2 : i ≠ 2) (hi4 : i ≠ 4)
    (h : MMN.Rules.Rel i false p x y) : alpha p x = y := by
  obtain ⟨v, hv⟩ := alpha_rel i p x hn (rel_pat i false p x y h)
  exact rule_unique i false p x _ y hn (rel_variant i v false p x _ hi2 hi4 hv) h
end MMN.Final
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
variable {n : ℕ} [NeZero n]
abbrev Reach {k : ℕ} (σ : Equiv.Perm (MMN.V n k)) (p : Fin n) :=
  Relation.EqvGen (fun a b => σ.SameCycle a b ∨ (a, b) ∈ U k p)
theorem pow_val {k : ℕ} (σ : Equiv.Perm (MMN.V n k))
    (hσf : ∀ s, (σ s).1 = fac s.1) (t : ℕ) (v : MMN.V n k) :
    ((σ ^ t) v).1 = fac^[t] v.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hσf, ih, Function.iterate_succ_apply']
theorem Q_pow {k : ℕ} (hn : 2 * k < n) (σ : Equiv.Perm (MMN.V n k))
    (hσf : ∀ s, (σ s).1 = fac s.1) (t : ℕ) (v : MMN.V n k) (s : ℕ) :
    Q s (MMN.word ((σ ^ t) v).1) = Q s (MMN.word v.1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hσf,
      MMN.Q_word_fac _ (by simpa only [((σ ^ t) v).2] using hn), ih]
theorem orbit_data {k : ℕ} (hn : 2 * k < n) (σ : Equiv.Perm (MMN.V n k))
    (hσf : ∀ s, (σ s).1 = fac s.1) (t : ℕ) (v : MMN.V n k) :
    psiX ((σ ^ t) v).1 = psiX v.1 ∧ nuV ((σ ^ t) v).1 = nuV v.1 ∧
      vv ((σ ^ t) v).1 1 = vv v.1 1 := by
  have hq := Q_pow hn σ hσf t v
  have hl : (MMN.word ((σ ^ t) v).1).length = (MMN.word v.1).length := by simp [MMN.word]
  have hv : Vl (MMN.word ((σ ^ t) v).1) = Vl (MMN.word v.1) := by
    simp only [Vl, gap, hl, hq]
    rfl
  have hnu : nuV ((σ ^ t) v).1 = nuV v.1 := by simp only [nuV, gap, hq]
  exact ⟨congrArg psi hv, hnu, by simp only [vv, hv, hnu]⟩
theorem reach_pow {k : ℕ} (σ : Equiv.Perm (MMN.V n k)) (p : Fin n)
    (v : MMN.V n k) (t : ℕ) : Reach σ p v ((σ ^ t) v) := by
  apply Relation.EqvGen.rel
  exact Or.inl ((Equiv.Perm.SameCycle.refl σ v).pow_right)
theorem reach_alpha {k : ℕ} (hn : 2 * k + 3 ≤ n) (σ : Equiv.Perm (MMN.V n k))
    (p : Fin n) (v : MMN.V n k) (hv : ∃ i, Pat i p v.1) :
    ∃ w : MMN.V n k, w.1 = alpha p v.1 ∧ Reach σ p v w := by
  have hn' : 2 * v.1.card + 3 ≤ n := by simpa only [v.2] using hn
  let w : MMN.V n k := ⟨alpha p v.1, (alpha_card p v.1 hn' hv).trans v.2⟩
  exact ⟨w, rfl, Relation.EqvGen.rel _ _ ((mem_U p (v,w)).mpr ⟨hv,rfl⟩ |> Or.inr)⟩
theorem good0_reach {k : ℕ} (hn : 2 * k + 3 ≤ n) (σ : Equiv.Perm (MMN.V n k))
    (p : Fin n) (P0 : List ℕ) (z : MMN.V n k) (hz : Good0 p P0 z.1) :
    ∃ w : MMN.V n k, Reach σ p z w ∧ PLT P0 (psiX w.1) := by
  obtain ⟨i, hi, y, hy, hinc⟩ := hz
  have hn' : 2 * z.1.card + 3 ≤ n := by simpa only [z.2] using hn
  have hpat := rel_pat i false p z.1 y hy
  have h2 : i ≠ 2 := by rcases hi with h | h | h | h | h | h <;> omega
  have h4 : i ≠ 4 := by rcases hi with h | h | h | h | h | h <;> omega
  have he := alpha_eq_single i p z.1 y hn' h2 h4 hy
  obtain ⟨w, hw, hr⟩ := reach_alpha hn σ p z ⟨i,hpat⟩
  exact ⟨w, hr, by simpa only [hw, he] using hinc⟩
theorem good_reach {k : ℕ} (hn : 2 * k + 3 ≤ n) (σ : Equiv.Perm (MMN.V n k))
    (hσf : ∀ s, (σ s).1 = fac s.1) (p : Fin n) (P0 : List ℕ)
    (z : MMN.V n k) (hz : Good p P0 z.1) :
    ∃ w : MMN.V n k, Reach σ p z w ∧ PLT P0 (psiX w.1) := by
  rcases hz with hz | ⟨y, hy, t, ht⟩
  · exact good0_reach hn σ p P0 z hz
  have hn' : 2 * z.1.card + 3 ≤ n := by simpa only [z.2] using hn
  have he := alpha_eq_single 9 p z.1 y hn' (by decide) (by decide) hy
  obtain ⟨a, ha, hra⟩ := reach_alpha hn σ p z ⟨9, rel_pat 9 false p z.1 y hy⟩
  have hb : ((σ ^ t) a).1 = fac^[t] y := by rw [pow_val σ hσf, ha, he]
  obtain ⟨w, hrw, hinc⟩ := good0_reach hn σ p P0 ((σ ^ t) a) (hb.symm ▸ ht)
  exact ⟨w, hra.trans _ _ _ ((reach_pow σ p a t).trans _ _ _ hrw), hinc⟩
theorem alpha_orbit_good (hO2 : O2) (i : ℕ) (x : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi : i = 2 ∨ i = 4) (hx : Pat i 0 x) :
    ∃ t, Good 0 (psiX x) (fac^[t] (alpha 0 x)) := by
  classical
  have he := ruleOf_eq i 0 x hn hx
  have h0 := img_rel i false 0 x hn hx
  have h1 := img_rel i true 0 x hn hx
  have ho := hO2 n i x (img i false 0 x) (img i true 0 x) hn hi h0 h1
  unfold alpha
  rw [he]
  by_cases h : ∃ t, Good 0 (psiX x) (fac^[t] (img i false 0 x))
  · simpa only [h, not_true_eq_false, and_false, ite_false] using h
  · simpa only [h, not_false_eq_true, and_true, hi, ite_true] using ho.resolve_left h
theorem direct_increase (i : ℕ) (p : Fin n) (x y : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hi : i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8)
    (h : MMN.Rules.Rel i false p x y) : PLT (psiX x) (psiX y) := by
  rcases hi with rfl | rfl | h678
  · obtain ⟨r,a,c,w,t,hx,hy⟩ := h
    exact part3 p x y hn r a c w t hx hy
  · obtain ⟨r,u,a,c,w,t,hx,hy⟩ := h
    exact (part5 p x y hn r u a c w t hx hy).1
  · obtain ⟨P, _, h1, h2⟩ := part678 i h678 p x y hn h
    exact List.lex_trans Nat.lt_trans h1 h2
theorem covered_reach (hO2 : O2) (hO3 : O3) {k : ℕ} (hn : 2 * k + 3 ≤ n)
    (σ : Equiv.Perm (MMN.V n k)) (hσf : ∀ s, (σ s).1 = fac s.1)
    (z : MMN.V n k) (hz : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i 0 z.1) :
    ∃ w : MMN.V n k, Reach σ 0 z w ∧ PLT (psiX z.1) (psiX w.1) := by
  obtain ⟨i, hi2, hi9, hpat⟩ := hz
  have hn' : 2 * z.1.card + 3 ≤ n := by simpa only [z.2] using hn
  obtain ⟨a, ha, hra⟩ := reach_alpha hn σ 0 z ⟨i,hpat⟩
  by_cases hi : i = 2 ∨ i = 4
  · obtain ⟨t, ht⟩ := alpha_orbit_good hO2 i z.1 hn' hi hpat
    have hb : ((σ ^ t) a).1 = fac^[t] (alpha 0 z.1) := by rw [pow_val σ hσf, ha]
    obtain ⟨w, hrw, hinc⟩ := good_reach hn σ hσf 0 (psiX z.1) ((σ ^ t) a) (hb.symm ▸ ht)
    exact ⟨w, hra.trans _ _ _ ((reach_pow σ 0 a t).trans _ _ _ hrw), hinc⟩
  by_cases hi' : i = 9
  · subst i
    have hrel := img_rel 9 false 0 z.1 hn' hpat
    have he := alpha_eq_single 9 0 z.1 _ hn' (by decide) (by decide) hrel
    obtain ⟨t, ht⟩ := hO3 n z.1 _ hn' hrel
    have hb : ((σ ^ t) a).1 = fac^[t] (img 9 false 0 z.1) := by rw [pow_val σ hσf, ha, he]
    obtain ⟨w, hrw, hinc⟩ := good0_reach hn σ 0 (psiX z.1) ((σ ^ t) a) (hb.symm ▸ ht)
    exact ⟨w, hra.trans _ _ _ ((reach_pow σ 0 a t).trans _ _ _ hrw), hinc⟩
  · have his : i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    obtain ⟨v, hv⟩ := alpha_rel i 0 z.1 hn' hpat
    have hfalse := rel_variant i v false 0 z.1 _ (by omega) (by omega) hv
    refine ⟨a, hra, ?_⟩
    rw [ha]
    exact direct_increase i 0 z.1 _ hn' his hfalse
theorem step (hFV : FlipVertex) (hO2 : O2) (hO3 : O3) {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n)
    (σ : Equiv.Perm (MMN.V n k)) (hσf : ∀ s, (σ s).1 = fac s.1) :
    ∀ v : MMN.V n k, psiX v.1 ≠ [k] →
      ∃ w, Relation.EqvGen (fun a b => σ.SameCycle a b ∨ (a, b) ∈ U k 0) v w ∧
        PLT (psiX v.1) (psiX w.1) := by
  intro v htop
  have hnv : 2 * v.1.card < n := by rw [v.2]; omega
  have hpos : 0 < nuV v.1 := by
    have hs := (isPart_psiX v.1 hnv).2.2.2
    have hl : (psiX v.1).length = nuV v.1 := by simp [psiX, psi, Vl, nuV]
    by_contra h
    have hz : psiX v.1 = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hz, List.sum_nil, v.2] at hs
    omega
  have h2 : 2 ≤ nuV v.1 := by
    have hh : nuV v.1 ≠ 1 := by
      intro h
      have ht := (MMN.Top.psiX_top v.1 (by rw [v.2]; exact hk) hnv).mpr h
      exact htop (by simpa only [v.2] using ht)
    omega
  obtain ⟨t, ht⟩ := hFV n k hk hn v.1 v.2 0 h2
  have hv1 : v1F v.1 = vv v.1 1 := (vv_one_of_pos v.1 hnv hpos).symm
  obtain ⟨hpsi, hnu, hvv⟩ := orbit_data (by omega) σ hσf t v
  have hchi : chiPat 0 (vv ((σ ^ t) v).1 1) ((σ ^ t) v).1 := by
    rw [hvv, pow_val σ hσf]
    simpa only [hv1] using ht
  have hc := coverage 0 ((σ ^ t) v).1 (by rw [((σ ^ t) v).2]; exact hn)
    (by omega) hchi
  obtain ⟨w, hr, hinc⟩ := covered_reach hO2 hO3 hn σ hσf ((σ ^ t) v) hc
  exact ⟨w, (reach_pow σ 0 v t).trans _ _ _ hr, by simpa only [hpsi] using hinc⟩
end MMN.Final
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem alpha_not_pat (p : Fin n) (x : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) (j : ℕ) : ¬ Pat j p (alpha p x) := by
  obtain ⟨v, hv⟩ := alpha_selected_rel p x hn hx
  exact img_not_dom _ j v p x _ hn hv
theorem alpha_inj (p : Fin n) (x x' : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (hn' : 2 * x'.card + 3 ≤ n)
    (hx : ∃ i, Pat i p x) (hx' : ∃ i, Pat i p x')
    (he : alpha p x = alpha p x') : x = x' := by
  obtain ⟨v, hv⟩ := alpha_selected_rel p x hn hx
  obtain ⟨v', hv'⟩ := alpha_selected_rel p x' hn' hx'
  rw [← he] at hv'
  have hi := img_disjoint _ _ v v' p x x' _ hn hn' hv hv'
  rw [← hi] at hv'
  exact rule_inj _ v v' p x x' _ hn hn' hv hv'
theorem nodup_pairs {α : Type*} (L : List (α × α)) (hL : L.Nodup)
    (hself : ∀ q ∈ L, q.1 ≠ q.2)
    (hcross : ∀ q ∈ L, ∀ q' ∈ L, q ≠ q' → List.Disjoint [q.1,q.2] [q'.1,q'.2]) :
    (L.flatMap fun q => [q.1,q.2]).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro q hq
    simpa using hself q hq
  · exact hL.pairwise_of_forall_ne hcross
theorem U_endpoints_nodup {k : ℕ} (hn : 2 * k + 3 ≤ n) (p : Fin n) :
    ((U k p).flatMap fun q => [q.1,q.2]).Nodup := by
  classical
  apply nodup_pairs
  · exact Finset.nodup_toList _
  · intro q hq he
    obtain ⟨hx, hy⟩ := (mem_U p q).mp hq
    have hn' : 2 * q.1.1.card + 3 ≤ n := by simpa only [q.1.2] using hn
    obtain ⟨i,hi⟩ := hx
    have hval := congrArg Subtype.val he
    rw [hy] at hval
    exact alpha_not_pat p q.1.1 hn' ⟨i,hi⟩ i (hval ▸ hi)
  · intro q hq q' hq' hne z hz hz'
    obtain ⟨hx,hy⟩ := (mem_U p q).mp hq
    obtain ⟨hx',hy'⟩ := (mem_U p q').mp hq'
    have hn1 : 2 * q.1.1.card + 3 ≤ n := by simpa only [q.1.2] using hn
    have hn2 : 2 * q'.1.1.card + 3 ≤ n := by simpa only [q'.1.2] using hn
    have hsrc (he : q.1 = q'.1) : False := by
      apply hne
      apply Prod.ext he
      apply Subtype.ext
      rw [hy, hy', he]
    have hxy (he : q.1 = q'.2) : False := by
      obtain ⟨i,hi⟩ := hx
      apply alpha_not_pat p q'.1.1 hn2 hx' i
      rw [← hy', ← he]
      exact hi
    have hyx (he : q.2 = q'.1) : False := by
      obtain ⟨i,hi⟩ := hx'
      apply alpha_not_pat p q.1.1 hn1 hx i
      rw [← hy, he]
      exact hi
    have himg (he : q.2 = q'.2) : False := by
      apply hsrc
      apply Subtype.ext
      apply alpha_inj p q.1.1 q'.1.1 hn1 hn2 hx hx'
      rw [← hy, ← hy', he]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with he | he
    · exact hsrc he
    · exact hxy he
    · exact hyx he
    · exact himg he
theorem sBlock_start {k a b : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (he : MMN.sBlock n k a = MMN.sBlock n k b) : (a : Fin n) = (b : Fin n) := by
  have hmem : (a : Fin n) ∈ MMN.sBlock n k b := by
    rw [← he]
    simpa using (MMN.mem_sBlock (n := n) (k := k) (i := a) (m := 0) (by omega) (by omega)).mpr hk
  obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp hmem
  have htk : t < k := Finset.mem_range.mp ht
  by_cases ht0 : t = 0
  · simpa only [ht0, Nat.add_zero] using hta.symm
  have hprev : ((a + (n-1) : ℕ) : Fin n) ∈ MMN.sBlock n k a := by
    rw [he]
    apply Finset.mem_image.mpr
    refine ⟨t-1, Finset.mem_range.mpr (by omega), ?_⟩
    have hpa : ((a + (n-1) : ℕ) : Fin n) = (a : Fin n) - 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)]
      simp [sub_eq_add_neg]
    rw [hpa, ← hta, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ t)]
    ring
  have hh := (MMN.mem_sBlock (n := n) (k := k) (i := a) (m := n-1)
    (by omega) (by omega)).mp hprev
  omega
theorem outside_range {k : ℕ} (hn : 2 * k + 3 ≤ n) (p : Fin n) (e : ℕ) (he : e < 2*k) :
    ¬ ∃ j < n - 2*k, ((p.val + 2 + j : ℕ) : Fin n) =
      ((p.val + (n-2*k) + 2 + e : ℕ) : Fin n) := by
  rintro ⟨j,hj,hcast⟩
  have hc : ((p.val + 2 + j : ℕ) : Fin n) =
      ((p.val + 2 + ((n-2*k)+e) : ℕ) : Fin n) := by
    convert hcast using 1 <;> congr 1 <;> omega
  have hh := (MMN.natCast_add_eq_iff (n := n) (i := p.val+2)
    (t := j) (m := (n-2*k)+e) (by omega) (by omega)).mp hc
  omega
theorem sBlock_not_endpoint {k : ℕ} (hk : 1 ≤ k) (hn : 2*k+3 ≤ n)
    (p : Fin n) (e : ℕ) (he : e < 2*k) (q : MMN.V n k × MMN.V n k) (hq : q ∈ U k p) :
    q.1.1 ≠ MMN.sBlock n k (p.val+(n-2*k)+2+e) ∧
      q.2.1 ≠ MMN.sBlock n k (p.val+(n-2*k)+2+e) := by
  obtain ⟨hx,hy⟩ := (mem_U p q).mp hq
  have hn' : 2 * q.1.1.card + 3 ≤ n := by simpa only [q.1.2] using hn
  constructor
  · intro h
    apply outside_range hn p e he
    apply sBlock_range k _ hk hn p
    exact Or.inl (h ▸ hx)
  · intro h
    obtain ⟨v,hv⟩ := alpha_selected_rel p q.1.1 hn' hx
    apply outside_range hn p e he
    apply sBlock_range k _ hk hn p
    exact Or.inr ⟨ruleOf p q.1.1, v, q.1.1, q.1.2, (hy.symm.trans h) ▸ hv⟩
def offsets (n k : ℕ) : List ℕ :=
  (List.range (Nat.gcd n k - 1)).flatMap fun j => [j,j+k+1]
theorem offsets_bound {k : ℕ} (hk : 1 ≤ k) (e : ℕ) (he : e ∈ offsets n k) : e < 2*k := by
  have hg := Nat.gcd_le_right n (by omega : 0 < k)
  obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp he
  have hj' := List.mem_range.mp hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  omega
theorem offsets_nodup {k : ℕ} (hk : 1 ≤ k) : (offsets n k).Nodup := by
  have hg := Nat.gcd_le_right n (by omega : 0 < k)
  apply List.nodup_flatMap.mpr
  constructor
  · intro j hj
    simp; omega
  · apply List.nodup_range.pairwise_of_forall_ne
    intro a ha b hb hab z hz hz'
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    omega
theorem sv_offsets_nodup {k : ℕ} (hk : 1 ≤ k) (hn : 2*k+3 ≤ n) (r : ℕ) :
    ((offsets n k).map (MMN.sv n k (by omega) ∘ (r + ·))).Nodup := by
  apply (offsets_nodup (n := n) hk).map_on
  intro a ha b hb he
  have ha' := offsets_bound hk a ha
  have hb' := offsets_bound hk b hb
  have hc := sBlock_start hk (by omega : k < n) (congrArg Subtype.val he)
  exact (MMN.natCast_add_eq_iff (n := n) (i := r) (by omega) (by omega)).mp hc
theorem supplementary_endpoints {k : ℕ} (hkn : k ≤ n) (r : ℕ) :
    (((List.range (Nat.gcd n k - 1)).map fun j =>
      (MMN.sv n k hkn (r+j), MMN.sv n k hkn (r+j+k+1))).flatMap fun q => [q.1,q.2]) =
      (offsets n k).map (MMN.sv n k hkn ∘ (r + ·)) := by
  simp [offsets, List.flatMap_map, List.map_flatMap, Function.comp_def, Nat.add_assoc]
theorem U_nodup {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) (p : Fin n) :
    ((U k p ++ (List.range (Nat.gcd n k - 1)).map fun j =>
        (MMN.sv n k (by omega) (p.val + (n - 2 * k) + 2 + j),
          MMN.sv n k (by omega) (p.val + (n - 2 * k) + 2 + j + k + 1))).flatMap
        fun q => [q.1, q.2]).Nodup := by
  rw [List.flatMap_append, supplementary_endpoints]
  apply List.nodup_append'.mpr
  refine ⟨U_endpoints_nodup hn p, sv_offsets_nodup hk hn _, ?_⟩
  intro z hz hz'
  obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨e,he,hz'⟩ := List.mem_map.mp hz'
  have hb := offsets_bound hk e he
  obtain ⟨h1,h2⟩ := sBlock_not_endpoint hk hn p e hb q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  have heq : z.1 = MMN.sBlock n k (p.val+(n-2*k)+2+e) :=
    (congrArg Subtype.val hz').symm
  rcases hz with rfl | rfl
  · exact h1 heq
  · exact h2 heq
end MMN.Final
namespace MMN.Final
open KneserW KneserFactor MMN.Part MMN.Rules MMN.Disj Fin.CommRing
theorem kneser_ham (hFV : FlipVertex) (hO2 : O2) (hO3 : O3) :
    ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian := by
  intro n k hk hn
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨σ, hσf, _⟩ := exists_factor k hk (by omega : 2 * k < n)
  apply MMN.kneser_ham_of_connectors hk (by omega) σ hσf (U k 0)
    (U_hU hk hn 0) (n - 2*k + 2)
  · simpa only [Fin.val_zero, Nat.zero_add] using U_nodup hk hn (0 : Fin n)
  · exact MMN.Top.reach_sv hk (by omega) _ (step hFV hO2 hO3 hk hn σ hσf)
end MMN.Final
namespace MMN.N8Step
open KneserFactor KneserW MMN.Glider Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
def nu (x : Finset (Fin n)) : ℕ := Q 0 (word x) - Q 1 (word x)
def v1 (x : Finset (Fin n)) : ℕ :=
  ((List.range n).filter fun s => decide (Q s (word x) - Q (s + 1) (word x) = nu x)).length
def SlowBlock (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ∃ g ∈ gliders x, g.speed = a ∧
    g.A = (List.range a).map (fun j : ℕ => st + (j : Fin n)) ∧
    g.B = (List.range a).map (fun j => st + ((a + j : ℕ) : Fin n))
def OpenBlock (a : ℕ) (st : Fin n) (z : Finset (Fin n)) : Prop :=
  (∀ j < a, st + (j : Fin n) ∈ z) ∧
  (∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ z) ∧
  st + ((2 * a : ℕ) : Fin n) ∉ z ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac z
def MinimumForward (x : Finset (Fin n)) : Prop :=
  ∀ st, SlowBlock x (v1 x) st →
    SlowBlock (fac x) (v1 x) st ∨
      (SlowBlock (fac x) (v1 x) (st+(v1 x : Fin n)) ∧
        (¬ SlowBlock x (v1 x) (st+((2*v1 x : ℕ) : Fin n)) →
          OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x)))
def hZ (y : Finset (Fin n)) (i : Fin n) : ℤ :=
  (range (n + 1)).sup' ⟨0, by simp⟩ (fun (d : ℕ) => wsum y (i - (d : Fin n)) d)
def hY (y : Finset (Fin n)) (i : Fin n) : ℕ := (hZ y i).toNat
theorem wsum_le_hZ (y : Finset (Fin n)) (i : Fin n) (d : ℕ) (hd : d ≤ n) :
    wsum y (i - (d : Fin n)) d ≤ hZ y i :=
  le_sup' (fun (d : ℕ) => wsum y (i - (d : Fin n)) d) (mem_range.mpr (by omega : d < n + 1))
theorem hZ_nonneg (y : Finset (Fin n)) (i : Fin n) : 0 ≤ hZ y i := by
  have := wsum_le_hZ y i 0 (Nat.zero_le _)
  rwa [wsum_zero] at this
theorem hZ_attained (y : Finset (Fin n)) (i : Fin n) :
    ∃ d, d ≤ n ∧ wsum y (i - (d : Fin n)) d = hZ y i := by
  obtain ⟨d, hd, he⟩ := exists_mem_eq_sup' (s := range (n + 1)) ⟨0, by simp⟩
    (fun (d : ℕ) => wsum y (i - (d : Fin n)) d)
  exact ⟨d, by have := mem_range.mp hd; omega, he.symm⟩
theorem wsum_back_succ (y : Finset (Fin n)) (i : Fin n) (d : ℕ) :
    wsum y (i + 1 - ((d + 1 : ℕ) : Fin n)) (d + 1) = wsum y (i - (d : Fin n)) d + sgn y i := by
  have h1 : i + 1 - ((d + 1 : ℕ) : Fin n) = i - (d : Fin n) := by push_cast; ring
  rw [h1, wsum_succ]
  congr 2
  ring
theorem hZ_succ (y : Finset (Fin n)) (hy : 2 * y.card < n) (i : Fin n) :
    hZ y (i + 1) = max 0 (hZ y i + sgn y i) := by
  apply le_antisymm
  · apply sup'_le
    intro d hd
    rcases d with _ | d
    · simp [wsum_zero]
    · rw [wsum_back_succ]
      have := wsum_le_hZ y i d (by have := mem_range.mp hd; omega)
      exact le_max_of_le_right (by linarith)
  · apply max_le
    · exact hZ_nonneg y (i + 1)
    · obtain ⟨d, hd, he⟩ := hZ_attained y i
      rcases Nat.lt_or_ge d n with hlt | hge
      · have := wsum_le_hZ y (i + 1) (d + 1) (by omega)
        rw [wsum_back_succ, he] at this
        exact this
      · have hdn : d = n := by omega
        rw [hdn, show ((n : ℕ) : Fin n) = 0 by simp, sub_zero, wsum_full] at he
        have h0 := hZ_nonneg y i
        omega
theorem hY_succ (y : Finset (Fin n)) (hy : 2 * y.card < n) (p : Fin n) :
    hY y (p + 1) = if p ∈ y then hY y p + 1 else hY y p - 1 := by
  have h := hZ_succ y hy p
  have h0 := hZ_nonneg y p
  unfold hY
  rw [h]
  unfold sgn
  split_ifs <;> omega
theorem wsum_back_left (y : Finset (Fin n)) (p : Fin n) (e : ℕ) :
    wsum y (p - ((e + 1 : ℕ) : Fin n)) (e + 1) =
      sgn y (p - ((e + 1 : ℕ) : Fin n)) + wsum y (p - (e : Fin n)) e := by
  rw [show e + 1 = 1 + e by omega, wsum_add]
  simp only [wsum, range_one, sum_singleton, Nat.cast_zero, add_zero]
  congr 2
  push_cast; ring
theorem mem_fac_iff_hY_pos (y : Finset (Fin n)) (hy : 2 * y.card < n) (p : Fin n)
    (hp : p ∉ y) : p ∈ fac y ↔ 0 < hY y p := by
  classical
  constructor
  · intro hf
    simp only [fac, mem_image] at hf
    obtain ⟨i, hi, rfl⟩ := hf
    obtain ⟨r2, rlt, r0, -⟩ := ret_spec y hy i hi
    have hlast := wsum_succ y i (ret y i - 1)
    rw [show ret y i - 1 + 1 = ret y i by omega, r0] at hlast
    have hm : i + ((ret y i - 1 : ℕ) : Fin n) = mate y i := rfl
    have hnot := mate_not_mem y hy i hi
    rw [hm] at hlast
    simp only [sgn, hnot, if_false] at hlast
    have hstart : mate y i - ((ret y i - 1 : ℕ) : Fin n) = i := by
      rw [← hm]; ring
    have := wsum_le_hZ y (mate y i) (ret y i - 1) (by omega)
    rw [hstart] at this
    unfold hY
    omega
  · intro hpos
    obtain ⟨d, hd, he⟩ := hZ_attained y p
    have hex : ∃ e : ℕ, 1 ≤ wsum y (p - (e : Fin n)) e := ⟨d, by unfold hY at hpos; omega⟩
    obtain ⟨e, he1, hlt⟩ : ∃ e : ℕ, 1 ≤ wsum y (p - (e : Fin n)) e ∧
        ∀ t < e, wsum y (p - (t : Fin n)) t ≤ 0 :=
      ⟨Nat.find hex, Nat.find_spec hex, fun t ht => by have := Nat.find_min hex ht; omega⟩
    rcases e with _ | e'
    · simp [wsum_zero] at he1
    have hstep := wsum_back_left y p e'
    have hprev := hlt e' (by omega)
    have hsg := sgn_cases y (p - ((e' + 1 : ℕ) : Fin n))
    set i := p - ((e' + 1 : ℕ) : Fin n) with hidef
    have hval : wsum y (p - (e' : Fin n)) e' = 0 ∧ sgn y i = 1 := by
      rcases hsg with h | h <;> constructor <;> omega
    have hi : i ∈ y := by
      have := hval.2
      unfold sgn at this
      split_ifs at this with h
      exact h
    have hw : ∀ t, t ≤ e' + 1 → wsum y i t = 1 - wsum y (i + (t : Fin n)) (e' + 1 - t) := by
      intro t ht
      have := wsum_add y i t (e' + 1 - t)
      rw [show t + (e' + 1 - t) = e' + 1 by omega] at this
      have h1 : wsum y i (e' + 1) = 1 := by
        rw [hstep, hval.2, hval.1]; norm_num
      omega
    have hsuf : ∀ t, 1 ≤ t → t ≤ e' + 1 →
        wsum y (i + (t : Fin n)) (e' + 1 - t) = wsum y (p - ((e' + 1 - t : ℕ) : Fin n)) (e' + 1 - t) := by
      intro t _ ht
      congr 1
      rw [hidef]
      have : ((e' + 1 : ℕ) : Fin n) = ((e' + 1 - t : ℕ) : Fin n) + (t : Fin n) := by
        rw [← Nat.cast_add]; congr 1; omega
      rw [this]; ring
    have hret : ret y i = e' + 2 := by
      apply ret_eq_of y i (e' + 2) (by omega)
      · rw [wsum_succ, hw (e' + 1) le_rfl]
        simp only [Nat.sub_self, wsum_zero, sub_zero]
        have : i + ((e' + 1 : ℕ) : Fin n) = p := by rw [hidef]; ring
        rw [this]
        simp [sgn, hp]
      · intro t h1 h2
        have := hw t (by omega)
        rw [hsuf t h1 (by omega)] at this
        have := hlt (e' + 1 - t) (by omega)
        omega
    simp only [fac, mem_image]
    refine ⟨i, hi, ?_⟩
    simp only [mate, hret]
    rw [hidef]
    push_cast
    ring
end MMN.N8Step
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
def sw (j : Fin n) (w : Finset (Fin n)) : Finset (Fin n) :=
  w.map (Equiv.swap j (j + 1)).toEmbedding
theorem exists_clip (y : Finset (Fin n)) (hy : 2 * y.card < n) (K : Fin n → ℕ)
    (hK : ∀ p, K (p + 1) = if p ∈ y then K p + 1 else K p - 1) : ∃ p, p ∉ y ∧ K p = 0 := by
  by_contra hne
  push_neg at hne
  have step : ∀ p, (K (p + 1) : ℤ) = K p + sgn y p := by
    intro p
    rw [hK p]
    unfold sgn
    by_cases hp : p ∈ y
    · simp [hp]
    · have := hne p hp
      simp only [hp, if_false]
      omega
  have hd : ∀ d : ℕ, (K (0 + (d : Fin n)) : ℤ) = K 0 + wsum y 0 d := by
    intro d
    induction d with
    | zero => simp [wsum_zero]
    | succ d ih =>
      have he : (0 : Fin n) + ((d + 1 : ℕ) : Fin n) = (0 + (d : Fin n)) + 1 := by push_cast; ring
      rw [he, step, ih, wsum_succ]
      ring
  have h := hd n
  rw [wsum_full, Fin.natCast_self, add_zero] at h
  omega
theorem hY_unique (y : Finset (Fin n)) (hy : 2 * y.card < n) (H : Fin n → ℕ)
    (hH : ∀ p, H (p + 1) = if p ∈ y then H p + 1 else H p - 1) : ∀ i, H i = hY y i := by
  have hG := hY_succ y hy
  obtain ⟨p0, -, hp0⟩ := exists_clip y hy (fun p => max (H p) (hY y p)) (by
    intro p
    simp only [hH p, hG p]
    split_ifs <;> omega)
  have hm : ∀ m : ℕ, H (p0 + (m : Fin n)) = hY y (p0 + (m : Fin n)) := by
    intro m
    induction m with
    | zero => simp only [Nat.cast_zero, add_zero]; omega
    | succ m ih =>
      have he : p0 + ((m + 1 : ℕ) : Fin n) = (p0 + (m : Fin n)) + 1 := by push_cast; ring
      rw [he, hH, hG, ih]
  intro i
  have h := hm (i - p0).val
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at h
theorem mem_fac_iff (y : Finset (Fin n)) (hy : 2 * y.card < n) (p : Fin n) :
    p ∈ fac y ↔ p ∉ y ∧ 0 < hY y p := by
  constructor
  · intro h
    have hp : p ∉ y := fun hp => Finset.disjoint_left.mp (disjoint_fac y hy) hp h
    exact ⟨hp, (mem_fac_iff_hY_pos y hy p hp).mp h⟩
  · rintro ⟨hp, h⟩
    exact (mem_fac_iff_hY_pos y hy p hp).mpr h
theorem mem_sw (j i : Fin n) (w : Finset (Fin n)) : i ∈ sw j w ↔ Equiv.swap j (j + 1) i ∈ w := by
  simp [sw, Finset.mem_map_equiv, Equiv.symm_swap]
theorem card_sw (j : Fin n) (w : Finset (Fin n)) : (sw j w).card = w.card := by
  simp [sw]
theorem fac_char (w' : Finset (Fin n)) (hw' : 2 * w'.card < n) (H : Fin n → ℕ)
    (hH : ∀ p, H (p + 1) = if p ∈ w' then H p + 1 else H p - 1) (i : Fin n) :
    i ∈ fac w' ↔ i ∉ w' ∧ 0 < H i := by
  rw [mem_fac_iff w' hw', hY_unique w' hw' H hH i]
theorem shift_ne (hn : 5 ≤ n) (j : Fin n) (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) (hab : a ≠ b) :
    j + (a : Fin n) ≠ j + (b : Fin n) := by
  intro h
  have h' := congrArg Fin.val (add_left_cancel h)
  simp only [Fin.val_natCast] at h'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  exact hab h'
theorem shifts (hn : 5 ≤ n) (j : Fin n) :
    j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 1 ≠ j + 2 ∧ j + 1 ≠ j + 3 ∧ j + 2 ≠ j + 3 ∧ j + 1 + 1 = j + 2 ∧
      j + 2 + 1 = j + 3 := by
  refine ⟨by simpa using shift_ne hn j 0 1 (by omega) (by omega) (by omega),
    by simpa using shift_ne hn j 0 2 (by omega) (by omega) (by omega),
    by simpa using shift_ne hn j 1 2 (by omega) (by omega) (by omega),
    by simpa using shift_ne hn j 1 3 (by omega) (by omega) (by omega),
    by simpa using shift_ne hn j 2 3 (by omega) (by omega) (by omega), by ring, by ring⟩
theorem fac_sw_open (w : Finset (Fin n)) (hw : 2 * w.card < n) (hn : 5 ≤ n) (j : Fin n)
    (h0 : j ∈ w) (h1 : j + 1 ∉ w) (h2 : j + 2 ∉ w) (h2f : j + 2 ∉ fac w) :
    fac (sw j w) = sw (j + 1) (fac w) := by
  obtain ⟨d01, d02, d12, d13, d23, e11, e21⟩ := shifts hn j
  have hG := hY_succ w hw
  have hw' : 2 * (sw j w).card < n := by rw [card_sw]; exact hw
  have y2 : hY w (j + 2) = 0 := by
    by_contra h
    exact h2f ((mem_fac_iff w hw _).mpr ⟨h2, by omega⟩)
  have y1 : hY w (j + 2) = hY w (j + 1) - 1 := by rw [← e11, hG]; simp [h1]
  have y0 : hY w (j + 1) = hY w j + 1 := by rw [hG]; simp [h0]
  have y3 : hY w (j + 3) = 0 := by rw [← e21, hG]; simp [h2, y2]
  let H : Fin n → ℕ := fun i => if i = j + 1 then 0 else if i = j + 2 then 1 else hY w i
  have n01 := d01.symm; have n02 := d02.symm; have n12 := d12.symm
  have n13 := d13.symm; have n23 := d23.symm
  have hrec : ∀ p, H (p + 1) = if p ∈ sw j w then H p + 1 else H p - 1 := by
    intro p
    simp only [H, mem_sw]
    by_cases hp0 : p = j
    · subst hp0
      simp only [Equiv.swap_apply_left, h1, if_false, if_true, d01, d02, y0]
      omega
    by_cases hp1 : p = j + 1
    · subst hp1
      simp only [Equiv.swap_apply_right, h0, e11, n12, if_true, if_false]
    by_cases hp2 : p = j + 2
    · subst hp2
      rw [Equiv.swap_apply_of_ne_of_ne d02.symm d12.symm, e21]
      simp only [h2, n13, n23, n12, y3, if_true, if_false]
    · have hq1 : p + 1 ≠ j + 1 := fun h => hp0 (add_right_cancel h)
      have hq2 : p + 1 ≠ j + 2 := fun h => hp1 (add_right_cancel (h.trans e11.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hp0 hp1]
      simp only [hq1, hq2, hp1, hp2, if_false]
      exact hG p
  ext i
  rw [fac_char _ hw' H hrec, mem_sw, mem_sw, mem_fac_iff w hw]
  simp only [H]
  by_cases hi1 : i = j + 1
  · subst hi1
    rw [← e11, Equiv.swap_apply_left, e11]
    simp only [Equiv.swap_apply_right, h0, if_true, n12, if_false, y2]
    simp
  by_cases hi2 : i = j + 2
  · subst hi2
    rw [← e11, Equiv.swap_apply_right, e11, Equiv.swap_apply_of_ne_of_ne d02.symm d12.symm]
    simp only [h1, h2, n12, if_true, if_false, y0, not_false_eq_true, true_and]
    omega
  by_cases hi0 : i = j
  · subst hi0
    rw [← e11, Equiv.swap_apply_of_ne_of_ne d01 (e11 ▸ d02), Equiv.swap_apply_left, e11]
    have y00 : hY w i = 0 := by omega
    simp only [h0, h1, d01, d02, if_false, y00, not_true_eq_false, false_and, lt_irrefl, and_false]
  · rw [← e11, Equiv.swap_apply_of_ne_of_ne hi1 (e11 ▸ hi2), Equiv.swap_apply_of_ne_of_ne hi0 hi1, e11]
    simp only [hi1, hi2, if_false]
theorem fac_sw_high (w : Finset (Fin n)) (hw : 2 * w.card < n) (hn : 5 ≤ n) (j : Fin n)
    (h0 : j ∈ w) (h1 : j + 1 ∉ w) (hh : 0 < hY w j) :
    fac (sw j w) = sw j (fac w) := by
  obtain ⟨d01, d02, d12, -, -, e11, -⟩ := shifts hn j
  have n01 := d01.symm; have n12 := d12.symm
  have hG := hY_succ w hw
  have hw' : 2 * (sw j w).card < n := by rw [card_sw]; exact hw
  have y0 : hY w (j + 1) = hY w j + 1 := by rw [hG]; simp [h0]
  have y1 : hY w (j + 2) = hY w (j + 1) - 1 := by rw [← e11, hG]; simp [h1]
  let H : Fin n → ℕ := fun i => if i = j + 1 then hY w j - 1 else hY w i
  have hrec : ∀ p, H (p + 1) = if p ∈ sw j w then H p + 1 else H p - 1 := by
    intro p
    simp only [H, mem_sw]
    by_cases hp0 : p = j
    · subst hp0
      simp only [Equiv.swap_apply_left, h1, if_false, if_true, d01]
    by_cases hp1 : p = j + 1
    · subst hp1
      simp only [Equiv.swap_apply_right, h0, e11, n12, if_true, if_false]
      omega
    · have hq1 : p + 1 ≠ j + 1 := fun h => hp0 (add_right_cancel h)
      rw [Equiv.swap_apply_of_ne_of_ne hp0 hp1]
      simp only [hq1, hp1, if_false]
      exact hG p
  ext i
  rw [fac_char _ hw' H hrec, mem_sw, mem_sw, mem_fac_iff w hw]
  simp only [H]
  by_cases hi0 : i = j
  · subst hi0
    simp only [Equiv.swap_apply_left, h1, d01, if_false, y0, not_false_eq_true, true_and]
    omega
  by_cases hi1 : i = j + 1
  · subst hi1
    simp only [Equiv.swap_apply_right, h0, not_true_eq_false, false_and]
  · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
    simp only [hi1, if_false]
theorem fac_sw_valley (w : Finset (Fin n)) (hw : 2 * w.card < n) (hn : 5 ≤ n) (j : Fin n)
    (h0 : j ∈ fac w) (h1 : j + 1 ∈ w) :
    fac (sw j w) = sw j (fac w) := by
  obtain ⟨d01, d02, d12, -, -, e11, -⟩ := shifts hn j
  have n01 := d01.symm; have n12 := d12.symm
  obtain ⟨hj, hh⟩ := (mem_fac_iff w hw j).mp h0
  have hG := hY_succ w hw
  have hw' : 2 * (sw j w).card < n := by rw [card_sw]; exact hw
  have y0 : hY w (j + 1) = hY w j - 1 := by rw [hG]; simp [hj]
  have y1 : hY w (j + 2) = hY w (j + 1) + 1 := by rw [← e11, hG]; simp [h1]
  let H : Fin n → ℕ := fun i => if i = j + 1 then hY w j + 1 else hY w i
  have hrec : ∀ p, H (p + 1) = if p ∈ sw j w then H p + 1 else H p - 1 := by
    intro p
    simp only [H, mem_sw]
    by_cases hp0 : p = j
    · subst hp0
      simp only [Equiv.swap_apply_left, h1, if_false, if_true, d01]
    by_cases hp1 : p = j + 1
    · subst hp1
      simp only [Equiv.swap_apply_right, hj, e11, n12, if_true, if_false]
      omega
    · have hq1 : p + 1 ≠ j + 1 := fun h => hp0 (add_right_cancel h)
      rw [Equiv.swap_apply_of_ne_of_ne hp0 hp1]
      simp only [hq1, hp1, if_false]
      exact hG p
  ext i
  rw [fac_char _ hw' H hrec, mem_sw, mem_sw, mem_fac_iff w hw]
  simp only [H]
  by_cases hi0 : i = j
  · subst hi0
    simp only [Equiv.swap_apply_left, h1, not_true_eq_false, false_and]
  by_cases hi1 : i = j + 1
  · subst hi1
    simp only [Equiv.swap_apply_right, hj, if_true, not_false_eq_true, true_and]
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
    simp only [hi1, if_false]
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem card_iter (x : Finset (Fin n)) (hx : 2 * x.card < n) (t : ℕ) :
    (fac^[t] x).card = x.card := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', card_fac _ (by omega), ih]
theorem iter_fac_inj {a b : Finset (Fin n)} (ha : 2 * a.card < n) (hb : 2 * b.card < n) (t : ℕ)
    (h : fac^[t] a = fac^[t] b) : a = b := by
  induction t generalizing a b with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact fac_inj ha hb (ih (by rw [card_fac _ ha]; exact ha) (by rw [card_fac _ hb]; exact hb) h)
theorem exists_fac_period (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∃ T : ℕ, 0 < T ∧ fac^[T] x = x := by
  classical
  let S := {z : Finset (Fin n) // z.card = x.card}
  let f : S → S := fun z => ⟨fac z.val,
    (card_fac _ (by rw [z.property]; exact hx)).trans z.property⟩
  let y : S := ⟨x, rfl⟩
  have hi : Function.Injective f := by
    intro z w h
    apply Subtype.ext
    exact fac_inj (by rw [z.property]; exact hx) (by rw [w.property]; exact hx)
      (congrArg Subtype.val h)
  have hit : ∀ t, (f^[t] y).val = fac^[t] x := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Function.iterate_succ_apply']
      change fac ((f^[t] y).val) = fac (fac^[t] x)
      rw [ih]
  have hp := hi.mem_periodicPts y
  refine ⟨Function.minimalPeriod f y, Function.minimalPeriod_pos_of_mem_periodicPts hp, ?_⟩
  have he := congrArg Subtype.val (Function.iterate_minimalPeriod (f := f) (x := y))
  simpa only [hit] using he
theorem adjacent_ten (x : Finset (Fin n)) (p : Fin n)
    (hp : p ∈ x) (hq : p + 1 ∉ x) : p + 1 ∈ fac x := by
  have hr : ret x p = 2 := by
    apply ret_eq_of x p 2 (by omega)
    · rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, wsum_succ, wsum_succ, wsum_zero]
      simp [sgn, hp, hq]
    · intro t ht ht2
      have : t = 1 := by omega
      subst t
      simp [wsum_one x p hp]
  exact Finset.mem_image.mpr ⟨p, hp, by simp [mate, hr]⟩
theorem always_covered_successor (P : ℕ → Fin n → Prop) (T : ℕ) (hT : 0 < T)
    (hperiod : ∀ t p, P (t + T) p ↔ P t p)
    (hdis : ∀ t p, P t p → ¬ P (t + 1) p)
    (hten : ∀ t p, P t p → ¬ P t (p + 1) → P (t + 1) (p + 1))
    (p : Fin n) (hp : ∀ t, P t p ∨ P (t + 1) p) :
    ∀ t, P t (p + 1) ∨ P (t + 1) (p + 1) := by
  intro t
  by_contra h
  push_neg at h
  have hp0 : ¬ P t p := fun ht => h.2 (hten t p ht h.1)
  have hp1 : P (t + 1) p := (hp t).resolve_left hp0
  have pair_step : ∀ s, P s p → ¬ P s (p + 1) →
      P (s + 2) p ∧ ¬ P (s + 2) (p + 1) := by
    intro s hs hq
    have hn := hdis s p hs
    have hnext := (hp (s + 1)).resolve_left hn
    have hqn := hten s p hs hq
    exact ⟨by simpa [Nat.add_assoc] using hnext,
      by simpa [Nat.add_assoc] using hdis (s + 1) (p + 1) hqn⟩
  have hall : ∀ m, P (t + 1 + 2 * m) p ∧ ¬ P (t + 1 + 2 * m) (p + 1) := by
    intro m
    induction m with
    | zero => simpa using And.intro hp1 h.2
    | succ m ih =>
      have he : t + 1 + 2 * (m + 1) = (t + 1 + 2 * m) + 2 := by omega
      rw [he]
      exact pair_step _ ih.1 ih.2
  have hm := hall (T - 1)
  have hlast := hten (t + 1 + 2 * (T - 1)) p hm.1 hm.2
  have he : t + 1 + 2 * (T - 1) + 1 = (t + T) + T := by omega
  rw [he] at hlast
  exact h.1 ((hperiod t (p + 1)).mp ((hperiod (t + T) (p + 1)).mp hlast))
theorem exists_unmatched_iterate (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (p : Fin n) : ∃ t, p ∉ fac^[t] x ∧ p ∉ fac (fac^[t] x) := by
  classical
  obtain ⟨T, hT, hcycle⟩ := exists_fac_period x hx
  let P : ℕ → Fin n → Prop := fun t q => q ∈ fac^[t] x
  have hper : ∀ t q, P (t + T) q ↔ P t q := by
    intro t q
    dsimp [P]
    rw [Function.iterate_add_apply, hcycle]
  have hdis : ∀ t q, P t q → ¬ P (t + 1) q := by
    intro t q hq
    have hc : 2 * (fac^[t] x).card < n := by rw [card_iter x hx]; exact hx
    exact fun h => Finset.disjoint_left.mp (disjoint_fac _ hc) hq
      (by simpa only [P, Function.iterate_succ_apply'] using h)
  have hten : ∀ t q, P t q → ¬ P t (q + 1) → P (t + 1) (q + 1) := by
    intro t q hq hn
    simpa only [P, Function.iterate_succ_apply'] using adjacent_ten (fac^[t] x) q hq hn
  by_contra h
  have hp : ∀ t, P t p ∨ P (t + 1) p := by
    intro t
    by_cases ht : P t p
    · exact Or.inl ht
    · right
      by_contra ht1
      exact h ⟨t, ht, by simpa only [P, Function.iterate_succ_apply'] using ht1⟩
  have hall : ∀ (m t : ℕ), P t (p + (m : Fin n)) ∨ P (t + 1) (p + (m : Fin n)) := by
    intro m
    induction m with
    | zero => simpa using hp
    | succ m ih =>
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        always_covered_successor P T hT hper hdis hten (p + (m : Fin n)) ih
  obtain ⟨q, hq, hqf⟩ := MMN.exists_unmatched x hx
  have hf := hall (q - p).val 0
  have he : p + ((q - p).val : Fin n) = q := by simp
  rw [he] at hf
  exact hf.elim hq (by simpa [P] using hqf)
theorem exists_free_after (x : Finset (Fin n)) (hx : 2 * x.card < n) (p : Fin n) (s : ℕ) :
    ∃ t, s ≤ t ∧ p ∉ fac^[t] x ∧ p ∉ fac (fac^[t] x) := by
  have hc : 2 * (fac^[s] x).card < n := by rw [card_iter x hx]; exact hx
  obtain ⟨t, ht, htf⟩ := exists_unmatched_iterate (fac^[s] x) hc p
  exact ⟨t + s, by omega, by simpa only [Function.iterate_add_apply] using ht,
    by simpa only [Function.iterate_add_apply] using htf⟩
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step Finset Fin.CommRing
def HBase : Prop :=
  ∀ (n : ℕ) [NeZero n] (y : Finset (Fin n)), 2 * y.card < n → ∀ (a : ℕ), 0 < a → ∀ t : Fin n,
    hY y t = 0 → (∀ j < a, t + (j : Fin n) ∈ y) → (∀ j < a, t + ((a + j : ℕ) : Fin n) ∉ y) →
      SlowBlock y a t
def HMove : Prop :=
  ∀ (n : ℕ) [NeZero n] (x : Finset (Fin n)), 2 * x.card < n → 0 < x.card → ∀ st : Fin n,
    SlowBlock x (v1 x) st → st ∈ x → hY (fac x) (st + (v1 x : Fin n)) = 0 →
      SlowBlock (fac x) (v1 x) (st + (v1 x : Fin n)) ∧
        (¬ SlowBlock x (v1 x) (st + ((2 * v1 x : ℕ) : Fin n)) →
          OpenBlock (v1 x) (st + (v1 x : Fin n)) (fac x))
def HStay : Prop :=
  ∀ (n : ℕ) [NeZero n] (x : Finset (Fin n)), 2 * x.card < n → 0 < x.card → ∀ st : Fin n,
    SlowBlock x (v1 x) st → ¬ (st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0) →
      SlowBlock (fac x) (v1 x) st
def HPred : Prop :=
  ∀ (n : ℕ) [NeZero n] (x : Finset (Fin n)), 2 * x.card < n → 0 < x.card → ∀ t : Fin n,
    SlowBlock (fac x) (v1 x) t → ∃ s, SlowBlock x (v1 x) s ∧ (t = s ∨ t = s + (v1 x : Fin n))
def N8In : Prop := HBase ∧ HMove ∧ HStay ∧ HPred
variable {n : ℕ} [NeZero n]
def cnt1 (w : Finset (Fin n)) : ℕ :=
  (Q 0 (MMN.word w) - Q 1 (MMN.word w)) - (Q 1 (MMN.word w) - Q 2 (MMN.word w))
def S1 (w w' : Finset (Fin n)) (s : Fin n) : Prop :=
  s ∈ w ∧ s + 1 ∉ w ∧ s + 2 ∉ w ∧ s + 2 ∉ fac w ∧ w' = sw s w
def S2 (w w' : Finset (Fin n)) (s : Fin n) : Prop :=
  s ∉ w ∧ s + 1 ∈ w ∧ s + 2 ∉ w ∧ 0 < hY w (s + 1) ∧ w' = sw (s + 1) w
def S3 (w w' : Finset (Fin n)) (s : Fin n) : Prop :=
  s ∈ w ∧ s + 1 ∉ w ∧ s + 2 ∈ w ∧ w' = sw (s + 1) w
def PState (w w' : Finset (Fin n)) (s : Fin n) : Prop := S1 w w' s ∨ S2 w w' s ∨ S3 w w' s
def Rm (w : Finset (Fin n)) (s : Fin n) : Prop := SlowBlock w 1 s ∧ ¬ SlowBlock w 1 (s + 2)
def Train (w : Finset (Fin n)) (L : Fin n) : Prop :=
  SlowBlock w 1 L ∧ SlowBlock w 1 (L + 2) ∧
    ((L ∈ w ∧ L + 1 ∈ fac w ∧ L + 2 ∈ w ∧ L + 3 ∈ fac w) ∨
      (L ∈ fac w ∧ L + 1 ∈ w ∧ L + 2 ∈ fac w ∧ L + 3 ∈ w))
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem slowBlock_matched {w : Finset (Fin n)} {a : ℕ} {s : Fin n} (hs : SlowBlock w a s)
    (hw : 2 * w.card < n) (j : ℕ) (hj : j < 2 * a) : s + (j : Fin n) ∈ w ∨ s + (j : Fin n) ∈ fac w := by
  obtain ⟨g, hg, -, hA, hB⟩ := hs
  apply ((MMN.Glider.gliders_partition w hw).2 _).mp
  apply List.mem_flatMap.mpr
  refine ⟨g, hg, ?_⟩
  by_cases hja : j < a
  · apply List.mem_append_left
    rw [hA]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hja, rfl⟩
  · apply List.mem_append_right
    rw [hB]
    refine List.mem_map.mpr ⟨j - a, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_cancel' (by omega : a ≤ j)]
theorem slowBlock_one_overlap {w : Finset (Fin n)} {s : Fin n} (hw : 2 * w.card < n) (hn : 5 ≤ n)
    (h : SlowBlock w 1 s) (h' : SlowBlock w 1 (s + 1)) : False := by
  obtain ⟨g, hg, -, hA, hB⟩ := h
  obtain ⟨g', hg', -, hA', hB'⟩ := h'
  have hB1 : g.B = [s + 1] := by rw [hB]; simp
  have hA1 : g'.A = [s + 1] := by rw [hA']; simp
  have hA0 : g.A = [s] := by rw [hA]; simp
  have hne : g ≠ g' := by
    intro he
    rw [he, hA1] at hA0
    have := List.head_eq_of_cons_eq hA0
    exact (shifts (by omega) s).1 this.symm
  have hnd := (MMN.Glider.gliders_partition w hw).1
  rw [List.nodup_flatMap] at hnd
  haveI : Std.Symm (Function.onFun List.Disjoint fun g : MMN.Glider.GlV n => g.A ++ g.B) :=
    ⟨fun a b h => List.Disjoint.symm h⟩
  have hdis := hnd.2.forall hg hg' hne
  have hdis' : List.Disjoint (g.A ++ g.B) (g'.A ++ g'.B) := hdis
  exact (List.disjoint_left.mp hdis') (show s + 1 ∈ g.A ++ g.B by rw [hB1]; simp)
    (show s + 1 ∈ g'.A ++ g'.B by rw [hA1]; simp)
theorem v1_fac (w : Finset (Fin n)) (hw : 2 * w.card < n) : v1 (fac w) = v1 w := by
  unfold v1 nu
  simp only [MMN.Q_word_fac w hw]
theorem cnt1_three (w : Finset (Fin n)) (hw : 2 * w.card < n) (a b c : Fin n)
    (ha : SlowBlock w 1 a) (hb : SlowBlock w 1 b) (hc : SlowBlock w 1 c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ cnt1 w := by
  have h0 := MMN.Glider.gliders_VW w hw 0
  have h1 := MMN.Glider.gliders_VW w hw 1
  have split : ∀ l : List (MMN.Glider.GlV n), (l.filter fun g => decide (0 < g.speed)).length =
      (l.filter fun g => decide (1 < g.speed)).length +
        (l.filter fun g => decide (g.speed = 1)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih =>
      simp only [List.filter_cons]
      rcases Nat.lt_trichotomy g.speed 1 with h | h | h
      · have : ¬ 0 < g.speed := by omega
        simp [this, show ¬ 1 < g.speed by omega, show g.speed ≠ 1 by omega, ih]
      · simp [h, ih]; omega
      · simp [show 0 < g.speed by omega, h, show g.speed ≠ 1 by omega, ih]; omega
  have hsplit := split (MMN.Glider.gliders w)
  set G := MMN.Glider.gliders w
  have key : ∀ t, SlowBlock w 1 t → ∃ g ∈ G.filter (fun g => decide (g.speed = 1)), g.A = [t] := by
    rintro t ⟨g, hg, hs, hA, -⟩
    exact ⟨g, List.mem_filter.mpr ⟨hg, by simp [hs]⟩, by rw [hA]; simp⟩
  obtain ⟨ga, hga, hAa⟩ := key a ha
  obtain ⟨gb, hgb, hAb⟩ := key b hb
  obtain ⟨gc, hgc, hAc⟩ := key c hc
  have ne : ∀ {g g' : MMN.Glider.GlV n} {t t' : Fin n}, g.A = [t] → g'.A = [t'] → t ≠ t' →
      g ≠ g' := by
    intro g g' t t' h h' hne he
    rw [he, h'] at h
    exact hne (List.head_eq_of_cons_eq h).symm
  have hnd : [ga, gb, gc].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true]
    exact ⟨⟨ne hAa hAb hab, ne hAa hAc hac⟩, ne hAb hAc hbc, not_false⟩
  have hsub : [ga, gb, gc] ⊆ G.filter (fun g => decide (g.speed = 1)) := by
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> assumption
  have hle := hnd.length_le_of_subset hsub
  simp only [List.length_cons, List.length_nil] at hle
  have e0 : (0 : ℕ) + 1 = 1 := rfl
  have e1 : (1 : ℕ) + 1 = 2 := rfl
  rw [e0] at h0
  rw [e1] at h1
  unfold cnt1
  rw [← h0, ← h1]
  omega
theorem push_step (hN : N8In) (w w' : Finset (Fin n)) (hw : 2 * w.card < n) (hpos : 0 < w.card)
    (hn : 5 ≤ n) (hv : v1 w = 1) (s : Fin n) (hR : Rm w s) (hP : PState w w' s) :
    (Rm (fac w) s ∧ PState (fac w) (fac w') s) ∨
      (Rm (fac w) (s + 1) ∧ S1 (fac w) (fac w') (s + 1)) := by
  obtain ⟨-, hMove, hStay, hPred⟩ := hN
  obtain ⟨d01, d02, d12, d13, d23, e11, e21⟩ := shifts hn s
  have hc1 : ((v1 w : ℕ) : Fin n) = 1 := by rw [hv]; simp
  have hc2 : ((2 * v1 w : ℕ) : Fin n) = 2 := by rw [hv]; simp
  have hfw : 2 * (fac w).card < n := by rw [card_fac w hw]; exact hw
  have hdis := disjoint_fac w hw
  obtain ⟨hB, hR2⟩ := hR
  have hBv : SlowBlock w (v1 w) s := by rw [hv]; exact hB
  have move : s ∈ w → hY (fac w) (s + 1) = 0 → Rm (fac w) (s + 1) ∧ s + 1 ∈ fac w ∧
      s + 1 + 1 ∉ fac w ∧ s + 1 + 2 ∉ fac w ∧ s + 1 + 2 ∉ fac (fac w) := by
    intro h0 hh
    obtain ⟨hb, ho⟩ := hMove _ w hw hpos s hBv h0 (by rw [hc1]; exact hh)
    rw [hc1, hv] at hb
    have hop := ho (by rw [hc2, hv]; exact hR2)
    rw [hc1, hv] at hop
    obtain ⟨o1, o2, o3, o4⟩ := hop
    have o1' : s + 1 ∈ fac w := by simpa using o1 0 (by omega)
    have o2' : s + 1 + 1 ∉ fac w := by simpa using o2 0 (by omega)
    have o3' : s + 1 + 2 ∉ fac w := by simpa using o3
    have o4' : s + 1 + 2 ∉ fac (fac w) := by simpa using o4
    refine ⟨⟨hb, fun h3 => ?_⟩, o1', o2', o3', o4'⟩
    rcases slowBlock_matched h3 hfw 0 (by omega) with h | h
    · exact o3' (by simpa using h)
    · exact o4' (by simpa using h)
  have stay : SlowBlock (fac w) 1 s → Rm (fac w) s := by
    intro hb
    refine ⟨hb, fun h3 => ?_⟩
    have h3' : SlowBlock (fac w) (v1 w) (s + 2) := by rw [hv]; exact h3
    obtain ⟨u, hu, he | he⟩ := hPred _ w hw hpos (s + 2) h3'
    · rw [hv] at hu; exact hR2 (he ▸ hu)
    · rw [hv] at hu
      rw [hc1] at he
      have hu1 : u = s + 1 := by
        apply add_right_cancel (b := (1 : Fin n)); rw [← he, e11]
      rw [hu1] at hu
      exact slowBlock_one_overlap hw hn hB hu
  have stayB : ¬ (s ∈ w ∧ hY (fac w) (s + 1) = 0) → SlowBlock (fac w) 1 s := by
    intro hnc
    have := hStay _ w hw hpos s hBv (by rw [hc1]; exact hnc)
    rwa [hv] at this
  rcases hP with ⟨h0, h1, h2, h2f, hw'⟩ | ⟨h0, h1, h2, hh, hw'⟩ | ⟨h0, h1, h2, hw'⟩
  ·
    have hf' : fac w' = sw (s + 1) (fac w) := hw' ▸ fac_sw_open w hw hn s h0 h1 h2 h2f
    have h1f : s + 1 ∈ fac w := adjacent_ten w s h0 h1
    by_cases hc : s ∈ w ∧ hY (fac w) (s + 1) = 0
    · obtain ⟨hRm, o1, o2, o3, o4⟩ := move hc.1 hc.2
      exact Or.inr ⟨hRm, o1, o2, o3, o4, hf'⟩
    · refine Or.inl ⟨stay (stayB hc), Or.inr (Or.inl ⟨Finset.disjoint_left.mp hdis h0, h1f,
        h2f, ?_, hf'⟩)⟩
      by_contra hz
      exact hc ⟨h0, by omega⟩
  ·
    have h1' : s + 1 + 1 ∉ w := by rwa [e11]
    have hf' : fac w' = sw (s + 1) (fac w) := hw' ▸ fac_sw_high w hw hn (s + 1) h1 h1' hh
    have hb := stayB (fun h => h0 h.1)
    have h0f : s ∈ fac w := by
      rcases slowBlock_matched hB hw 0 (by omega) with h | h
      · exact (h0 (by simpa using h)).elim
      · simpa using h
    have h2f : s + 2 ∈ fac w := by
      rw [mem_fac_iff w hw]
      refine ⟨h2, ?_⟩
      rw [← e11, hY_succ w hw]
      simp [h1]
    refine Or.inl ⟨stay hb, Or.inr (Or.inr ⟨h0f, fun h => Finset.disjoint_left.mp hdis h1 h, h2f,
      hf'⟩)⟩
  ·
    have h1f : s + 1 ∈ fac w := adjacent_ten w s h0 h1
    have h2' : s + 1 + 1 ∈ w := by rwa [e11]
    have hf' : fac w' = sw (s + 1) (fac w) := hw' ▸ fac_sw_valley w hw hn (s + 1) h1f h2'
    by_cases hc : s ∈ w ∧ hY (fac w) (s + 1) = 0
    · obtain ⟨hRm, o1, o2, o3, o4⟩ := move hc.1 hc.2
      exact Or.inr ⟨hRm, o1, o2, o3, o4, hf'⟩
    · refine Or.inl ⟨stay (stayB hc), Or.inr (Or.inl ⟨Finset.disjoint_left.mp hdis h0, h1f,
        fun h => Finset.disjoint_left.mp hdis h2 h, ?_, hf'⟩)⟩
      by_contra hz
      exact hc ⟨h0, by omega⟩
theorem v1_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) : v1 (fac^[t] w) = v1 w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', v1_fac _ (by rw [card_iter w hw]; exact hw), ih]
theorem push_iter (hN : N8In) (y y' : Finset (Fin n)) (hy : 2 * y.card < n) (hpos : 0 < y.card)
    (hn : 5 ≤ n) (hv : v1 y = 1) (t : ℕ) (s : Fin n) (hR : Rm (fac^[t] y) s)
    (hP : PState (fac^[t] y) (fac^[t] y') s) :
    (Rm (fac^[t + 1] y) s ∧ PState (fac^[t + 1] y) (fac^[t + 1] y') s) ∨
      (Rm (fac^[t + 1] y) (s + 1) ∧ S1 (fac^[t + 1] y) (fac^[t + 1] y') (s + 1)) := by
  have h := push_step hN (fac^[t] y) (fac^[t] y') (by rw [card_iter y hy]; exact hy)
    (by rw [card_iter y hy]; exact hpos) hn (by rw [v1_iter y hy]; exact hv) s hR hP
  simpa only [Function.iterate_succ_apply'] using h
theorem push_all (hN : N8In) (y y' : Finset (Fin n)) (hy : 2 * y.card < n) (hpos : 0 < y.card)
    (hn : 5 ≤ n) (hv : v1 y = 1) (q : Fin n) (hR : Rm y q) (hS : S1 y y' q) :
    ∀ t, ∃ s, Rm (fac^[t] y) s ∧ PState (fac^[t] y) (fac^[t] y') s := by
  intro t
  induction t with
  | zero => exact ⟨q, hR, Or.inl hS⟩
  | succ t ih =>
    obtain ⟨s, hRs, hPs⟩ := ih
    rcases push_iter hN y y' hy hpos hn hv t s hRs hPs with h | h
    · exact ⟨s, h⟩
    · exact ⟨s + 1, h.1, Or.inl h.2⟩
theorem push_hit (hN : N8In) (y y' : Finset (Fin n)) (hy : 2 * y.card < n) (hpos : 0 < y.card)
    (hn : 5 ≤ n) (hv : v1 y = 1) (q : Fin n) (hR : Rm y q) (hS : S1 y y' q) (p : Fin n) :
    ∃ t, Rm (fac^[t] y) p ∧ S1 (fac^[t] y) (fac^[t] y') p := by
  have key : ∀ m : ℕ, ∃ t, Rm (fac^[t] y) (q + (m : Fin n)) ∧
      S1 (fac^[t] y) (fac^[t] y') (q + (m : Fin n)) := by
    intro m
    induction m with
    | zero => exact ⟨0, by simpa using hR, by simpa using hS⟩
    | succ m ih =>
      obtain ⟨t0, hR0, hS0⟩ := ih
      have he : q + ((m + 1 : ℕ) : Fin n) = q + (m : Fin n) + 1 := by push_cast; ring
      rw [he]
      by_contra H
      have hall : ∀ k, Rm (fac^[t0 + k] y) (q + (m : Fin n)) ∧
          PState (fac^[t0 + k] y) (fac^[t0 + k] y') (q + (m : Fin n)) := by
        intro k
        induction k with
        | zero => exact ⟨hR0, Or.inl hS0⟩
        | succ k ihk =>
          rcases push_iter hN y y' hy hpos hn hv (t0 + k) _ ihk.1 ihk.2 with h | h
          · exact h
          · exact (H ⟨t0 + k + 1, h⟩).elim
      obtain ⟨t, ht, h1, h2⟩ := exists_free_after y hy (q + (m : Fin n)) t0
      have hk := (hall (t - t0)).1.1
      rw [Nat.add_sub_cancel' ht] at hk
      rcases slowBlock_matched hk (by rw [card_iter y hy]; exact hy) 0 (by omega) with h | h
      · exact h1 (by simpa using h)
      · exact h2 (by simpa using h)
  obtain ⟨t, h⟩ := key (p - q).val
  rw [Fin.cast_val_eq_self, add_sub_cancel] at h
  exact ⟨t, h⟩
theorem cnt1_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    cnt1 (fac^[t] w) = cnt1 w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have key : ∀ z : Finset (Fin n), 2 * z.card < n → cnt1 (fac z) = cnt1 z := by
      intro z hz
      unfold cnt1
      simp only [MMN.Q_word_fac z hz]
    rw [Function.iterate_succ_apply', key _ (by rw [card_iter w hw]; exact hw), ih]
theorem train_step (hN : N8In) (w : Finset (Fin n)) (hw : 2 * w.card < n) (hpos : 0 < w.card)
    (hn : 5 ≤ n) (hv : v1 w = 1) (hc : cnt1 w ≤ 2) (L : Fin n) (hT : Train w L) :
    Train (fac w) L ∨ Train (fac w) (L + 1) := by
  obtain ⟨-, hMove, hStay, -⟩ := hN
  have hc1 : ((v1 w : ℕ) : Fin n) = 1 := by rw [hv]; simp
  have hc2 : ((2 * v1 w : ℕ) : Fin n) = 2 := by rw [hv]; simp
  have hfw : 2 * (fac w).card < n := by rw [card_fac w hw]; exact hw
  have hdis := disjoint_fac w hw
  have nd : ∀ {a : Fin n}, a ∈ w → a ∉ fac w := fun h => Finset.disjoint_left.mp hdis h
  have e1 : ∀ a : Fin n, a + 1 + 1 = a + 2 := fun a => by ring
  have e2 : ∀ a : Fin n, a + 2 + 1 = a + 3 := fun a => by ring
  have e3 : ∀ a : Fin n, a + 2 + 2 = a + 4 := fun a => by ring
  have e4 : L + 1 + 2 = L + 3 := by ring
  have e5 : L + 1 + 3 = L + 4 := by ring
  obtain ⟨hBL, hBR, hor⟩ := hT
  have hBLv : SlowBlock w (v1 w) L := by rw [hv]; exact hBL
  have hBRv : SlowBlock w (v1 w) (L + 2) := by rw [hv]; exact hBR
  have stay1 : ∀ a, SlowBlock w (v1 w) a → ¬ (a ∈ w ∧ hY (fac w) (a + 1) = 0) →
      SlowBlock (fac w) 1 a := by
    intro a ha hnc
    have := hStay _ w hw hpos a ha (by rw [hc1]; exact hnc)
    rwa [hv] at this
  have matched1 : ∀ a b, SlowBlock (fac w) 1 a → b = a ∨ b = a + 1 → b ∉ fac w →
      b ∈ fac (fac w) := by
    intro a b ha hb hn'
    rcases hb with rfl | rfl
    · rcases slowBlock_matched ha hfw 0 (by omega) with h | h
      · exact (hn' (by simpa using h)).elim
      · simpa using h
    · rcases slowBlock_matched ha hfw 1 (by omega) with h | h
      · exact (hn' (by simpa using h)).elim
      · simpa using h
  rcases hor with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  ·
    have hh : hY (fac w) (L + 3) = hY (fac w) (L + 1) := by
      have h2' : L + 1 + 1 ∉ fac w := by rw [e1]; exact nd h2
      rw [← e2, hY_succ _ hfw, ← e1, hY_succ _ hfw]
      simp [h1, h2']
    by_cases hz : hY (fac w) (L + 1) = 0
    · right
      obtain ⟨hb1, -⟩ := hMove _ w hw hpos L hBLv h0 (by rw [hc1]; exact hz)
      obtain ⟨hb3, ho⟩ := hMove _ w hw hpos (L + 2) hBRv h2 (by rw [hc1, e2, hh]; exact hz)
      rw [hc1, hv] at hb1 hb3
      rw [e2] at hb3
      have hn4 : ¬ SlowBlock w 1 (L + 4) := by
        intro h4
        have := cnt1_three w hw L (L + 2) (L + 4) hBL hBR h4
          (by simpa using shift_ne hn L 0 2 (by omega) (by omega) (by omega))
          (by simpa using shift_ne hn L 0 4 (by omega) (by omega) (by omega))
          (shift_ne hn L 2 4 (by omega) (by omega) (by omega))
        omega
      have hop := ho (by rw [hc2, hv, e3]; exact hn4)
      rw [hc1, hv, e2] at hop
      obtain ⟨-, o2, -, -⟩ := hop
      have e6 : L + 3 + 1 = L + 4 := by ring
      have o2' : L + 4 ∉ fac w := by simpa [e6] using o2 0 (by omega)
      refine ⟨hb1, by rw [e4]; exact hb3, Or.inl ⟨h1, ?_, by rw [e4]; exact h3, ?_⟩⟩
      · rw [e1]; exact matched1 (L + 1) (L + 2) hb1 (Or.inr (e1 L).symm) (fun h => nd h2 h)
      · rw [e5]; exact matched1 (L + 3) (L + 4) hb3 (Or.inr e6.symm) o2'
    · left
      have hb0 := stay1 L hBLv (fun h => hz h.2)
      have hb2 := stay1 (L + 2) hBRv (fun h => hz (by rw [← hh, ← e2]; exact h.2))
      refine ⟨hb0, hb2, Or.inr ⟨matched1 L L hb0 (Or.inl rfl) (fun h => nd h0 h), h1,
        matched1 (L + 2) (L + 2) hb2 (Or.inl rfl) (fun h => nd h2 h), h3⟩⟩
  ·
    left
    have hb0 := stay1 L hBLv (fun h => nd h.1 h0 |>.elim)
    have hb2 := stay1 (L + 2) hBRv (fun h => nd h.1 h2 |>.elim)
    refine ⟨hb0, hb2, Or.inl ⟨h0, ?_, h2, ?_⟩⟩
    · exact matched1 L (L + 1) hb0 (Or.inr rfl) (fun h => nd h1 h)
    · rw [← e2]; exact matched1 (L + 2) (L + 2 + 1) hb2 (Or.inr rfl) (fun h => nd h3 (e2 L ▸ h))
theorem train_all (hN : N8In) (w : Finset (Fin n)) (hw : 2 * w.card < n) (hpos : 0 < w.card)
    (hn : 5 ≤ n) (hv : v1 w = 1) (hc : cnt1 w ≤ 2) (L : Fin n) (hT : Train w L) :
    ∀ t, ∃ L', Train (fac^[t] w) L' := by
  intro t
  induction t with
  | zero => exact ⟨L, hT⟩
  | succ t ih =>
    obtain ⟨L', hL'⟩ := ih
    have hct : 2 * (fac^[t] w).card < n := by rw [card_iter w hw]; exact hw
    have hc' : cnt1 (fac^[t] w) ≤ 2 := by rw [cnt1_iter w hw]; exact hc
    rcases train_step hN (fac^[t] w) hct (by rw [card_iter w hw]; exact hpos) hn
      (by rw [v1_iter w hw]; exact hv) hc' L' hL' with h | h
    · exact ⟨L', by rw [Function.iterate_succ_apply']; exact h⟩
    · exact ⟨L' + 1, by rw [Function.iterate_succ_apply']; exact h⟩
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem Vl_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    Vl (MMN.word (fac x)) = Vl (MMN.word x) := by
  have hg : ∀ s, gap (MMN.word (fac x)) s = gap (MMN.word x) s := fun s => by
    simp only [gap, MMN.Q_word_fac x hx]
  have hl : (MMN.word (fac x)).length = (MMN.word x).length := by simp [MMN.word]
  unfold Vl
  simp only [hg, hl]
theorem Vl_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    Vl (MMN.word (fac^[t] w)) = Vl (MMN.word w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Vl_fac _ (by rw [card_iter w hw]; exact hw), ih]
theorem nuV_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    nuV (fac^[t] w) = nuV w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [nuV, gap, MMN.Q_word_fac (fac^[t] w) (by rw [card_iter w hw]; exact hw)]
theorem inv_iter (w : Finset (Fin n)) (hw : 2 * w.card < n) (t : ℕ) :
    (fac^[t] w).card = w.card ∧ psiX (fac^[t] w) = psiX w ∧ cnt1 (fac^[t] w) = cnt1 w ∧
      v1 (fac^[t] w) = v1 w ∧ nuV (fac^[t] w) = nuV w ∧ (V23 (fac^[t] w) ↔ V23 w) ∧
      vv (fac^[t] w) 1 = vv w 1 := by
  have hvv : ∀ j, vv (fac^[t] w) j = vv w j := fun j => by
    simp only [vv, Vl_iter w hw t, nuV_iter w hw t]
  refine ⟨card_iter w hw t, by simp only [psiX, Vl_iter w hw t], cnt1_iter w hw t,
    v1_iter w hw t, nuV_iter w hw t, ?_, hvv 1⟩
  simp only [V23, hvv, nuV_iter w hw t]
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem fin_ne_of_val (hn : 5 ≤ n) (k : Fin n) (hk : 3 ≤ k.val) : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 := by
  have v1 : ((1 : Fin n) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have v2 : ((2 : Fin n) : ℕ) = 2 := by
    rw [show (2 : Fin n) = ((2 : ℕ) : Fin n) by simp, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, Fin.val_zero] at hk; omega
  · rw [h, v1] at hk; omega
  · rw [h, v2] at hk; omega
theorem sym_sw_open (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n) (h0 : (0 : Fin n) ∈ z)
    (h1 : (1 : Fin n) ∉ z) (h2 : (2 : Fin n) ∉ z) (h2f : (2 : Fin n) ∉ fac z) (L : List Sym)
    (hs : sym z = [.one, .zero, .free] ++ L) : sym (sw 0 z) = [.free, .one, .zero] ++ L := by
  have hf : fac (sw 0 z) = sw 1 (fac z) := by
    simpa using fac_sw_open z hz hn 0 h0 (by simpa using h1) (by simpa using h2) (by simpa using h2f)
  have hdis := disjoint_fac z hz
  have h1f : (1 : Fin n) ∈ fac z := by simpa using adjacent_ten z 0 h0 (by simpa using h1)
  have hlen : L.length + 3 = n := by
    have := congrArg List.length hs; simp at this; omega
  obtain ⟨d01, d02, d12, -, -, -, e21⟩ := shifts hn 0
  simp only [zero_add] at d01 d02 d12 e21
  have e11 : (1 : Fin n) + 1 = 2 := by ring
  have v1 : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have v2 : ((2 : Fin n) : ℕ) = 2 := by
    rw [show (2 : Fin n) = ((2 : ℕ) : Fin n) by simp, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  apply List.ext_getElem?
  intro k
  have gs : ∀ x : Finset (Fin n),
      (sym x)[k]? = if h : k < n then some (symAt x ⟨k, h⟩) else none := by
    intro x; simp [sym, List.getElem?_ofFn]
  by_cases hkn : k < n
  · rw [gs, dif_pos hkn]
    by_cases hk3 : 3 ≤ k
    · obtain ⟨n0, n1, n2⟩ := fin_ne_of_val hn ⟨k, hkn⟩ hk3
      have hsame : symAt (sw 0 z) ⟨k, hkn⟩ = symAt z ⟨k, hkn⟩ := by
        simp only [symAt, hf, mem_sw, zero_add, e11]
        rw [Equiv.swap_apply_of_ne_of_ne n0 n1, Equiv.swap_apply_of_ne_of_ne n1 n2]
      have h' : some (symAt z ⟨k, hkn⟩) = (sym z)[k]? := by rw [gs, dif_pos hkn]
      rw [hsame, h', hs, List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      simp
    · interval_cases k
      · have e : (⟨0, hkn⟩ : Fin n) = 0 := rfl
        have a1 : (0 : Fin n) ∉ sw 0 z := by
          rw [mem_sw, zero_add, Equiv.swap_apply_left]; exact h1
        have a2 : (0 : Fin n) ∉ fac (sw 0 z) := by
          rw [hf, mem_sw, e11, Equiv.swap_apply_of_ne_of_ne d01 d02]
          exact Finset.disjoint_left.mp hdis h0
        rw [e]; simp [symAt, a1, a2]
      · have e : (⟨1, hkn⟩ : Fin n) = 1 := Fin.ext v1.symm
        have a1 : (1 : Fin n) ∈ sw 0 z := by
          rw [mem_sw, zero_add, Equiv.swap_apply_right]; exact h0
        rw [e]; simp [symAt, a1]
      · have e : (⟨2, hkn⟩ : Fin n) = 2 := Fin.ext v2.symm
        have a1 : (2 : Fin n) ∉ sw 0 z := by
          rw [mem_sw, zero_add, Equiv.swap_apply_of_ne_of_ne d02.symm d12.symm]; exact h2
        have a2 : (2 : Fin n) ∈ fac (sw 0 z) := by
          rw [hf, mem_sw, e11, Equiv.swap_apply_right]; exact h1f
        rw [e]; simp [symAt, a1, a2]
  · rw [gs, dif_neg hkn, eq_comm, List.getElem?_eq_none (by simp; omega)]
theorem hit_cover (z z' : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (h5 : 5 ≤ n) (hv : v1 z = 1)
    (hnu : 2 ≤ nuV z) (hS : S1 z z' 0) :
    (Pat 4 0 z ∧ Pat 1 0 z') ∨ Pat 5 0 z ∨ Pat 6 0 z ∨ Pat 7 0 z ∨ Pat 8 0 z ∨ Pat 9 0 z := by
  obtain ⟨h0, h1, h2, h2f, rfl⟩ := hS
  have hz : 2 * z.card < n := by omega
  have hvv : vv z 1 = 1 := by rw [vv_one_of_nonempty z hz ⟨0, h0⟩]; exact hv
  have h1' : (1 : Fin n) ∉ z := by simpa using h1
  have h2' : (2 : Fin n) ∉ z := by simpa using h2
  have h2f' : (2 : Fin n) ∉ fac z := by simpa using h2f
  have hA : ∀ j : ℕ, j < 1 → (0 : Fin n) + (j : Fin n) ∈ z := fun j hj => by
    interval_cases j; simpa using h0
  have hB : ∀ j : ℕ, j < 1 → (0 : Fin n) + ((1 + j : ℕ) : Fin n) ∉ z := fun j hj => by
    interval_cases j; simpa using h1'
  have hC : (0 : Fin n) + ((2 * 1 : ℕ) : Fin n) ∉ z := by simpa using h2'
  have hD : (0 : Fin n) + ((2 * 1 : ℕ) : Fin n) ∉ fac z := by simpa using h2f'
  obtain ⟨T, hs, hT⟩ := mountain_symbol_prefix z 0 1 hn hA hB hC hD
  have hcnt := mountain_free_count hz hs
  have hs0 : sym z = [.one, .zero, .free] ++ T := by
    simpa [show dk (bb 1) = [.one, .zero] from rfl] using hs
  rcases good_leading T hT with ⟨c, u, hu, ht⟩ | ⟨c, w, R, hw, hR, ht⟩
  · left
    subst ht
    have hc : c + 1 = ell z := by
      simpa [F, List.count_append, List.count_eq_zero.mpr (Rules.free_not_mem_dk u)] using hcnt
    have hell : 3 ≤ ell z := by unfold ell; omega
    have hlen : 3 + c + u.length = n := by
      have := congrArg List.length hs0; simp [F, dk] at this; omega
    have hune : u ≠ [] := by
      rintro rfl
      have hr : (sym z).rotate 2 = .free :: (F c ++ dk (bb 1)) := by
        rw [hs0]
        have := List.rotate_append_length_eq [Sym.one, .zero] (.free :: F c)
        simpa [show dk (bb 1) = [.one, .zero] from rfl] using this
      have := nu_single z hz 2 1 c le_rfl hr
      omega
    have hupos : 0 < u.length := List.length_pos_iff.mpr hune
    constructor
    · refine ⟨0, 1, ell z - 3, dk u, NeZero.pos n, le_rfl, ?_, ⟨0, le_rfl, by omega, by simp⟩,
        hnu, hvv.symm, rfl, Or.inr rfl⟩
      have hF : F 3 ++ F (ell z - 3) = .free :: F c := by
        simp only [F, ← List.replicate_add, ← List.replicate_succ]
        congr 1; omega
      rw [List.rotate_zero, hs0]
      simp only [O, Z, Nat.sub_self, List.replicate_zero, List.append_nil, List.append_assoc,
        ← List.append_assoc (F 3), hF]
      simp
    · have hs' := sym_sw_open z hz h5 h0 h1' h2' h2f' _ hs0
      refine ⟨3 + c, u, by omega, ⟨hu, hune⟩, ?_, ⟨u.length, le_rfl, by omega, ?_⟩⟩
      · have he : ell (sw 0 z) - 1 = c := by unfold ell; rw [card_sw]; unfold ell at hc; omega
        rw [hs', he]
        have := List.rotate_append_length_eq ([Sym.free, .one, .zero] ++ F c) (dk u)
        simp only [List.length_append, List.length_cons, List.length_nil, F,
          List.length_replicate] at this
        rw [show 3 + c = 0 + 1 + 1 + 1 + c by omega]
        simpa [F, List.append_assoc] using this
      · rw [show 3 + c + u.length = n by omega]; simp
  · right
    have hchi : chiPat 0 (vv z 1) z := by
      rw [hvv]
      exact ⟨0, hA, hB, hC, hD, 0, by omega, by simp⟩
    obtain ⟨i, hi2, hi9, hP⟩ := coverage 0 z hn hnu hchi
    interval_cases i
    · obtain ⟨r, a, t, -, -, -, -, -, hav, hodd⟩ := hP
      omega
    · obtain ⟨r, a, c', w', t, -, -, -, -, hav, hodd, -⟩ := hP
      omega
    · exfalso
      obtain ⟨r, a, c', t, hr, -, hs4, ⟨j, hj0, hj1, hjp⟩, -, hav, -, hside⟩ := hP
      have ha : a = 1 := by omega
      subst ha
      have hj : j = 0 := by omega
      subst hj
      have hr0 : r = 0 := by
        have := congrArg Fin.val hjp
        simp only [Nat.add_zero, Fin.val_natCast, Fin.val_zero] at this
        rwa [Nat.mod_eq_of_lt hr] at this
      subst hr0
      have hc' : c' = ell z - 3 := by omega
      rw [List.rotate_zero, hs0, ht] at hs4
      simp only [O, Z, Nat.sub_self, List.replicate_zero, List.append_nil, Tail] at hs4
      have heq : .free :: (F c ++ dk w ++ .free :: R) = F (3 + c') ++ t := by
        simp only [F, List.replicate_add] at hs4 ⊢
        simpa [List.append_assoc] using hs4
      have hct := congrArg (List.count Sym.free) heq
      rw [ht] at hcnt
      simp only [Tail, F, List.count_append, List.count_cons_self, List.count_replicate_self] at hct hcnt
      have hell : 3 ≤ ell z := by unfold ell; omega
      have ht0 : Sym.free ∉ t := List.count_eq_zero.mp (by omega)
      have hAf := all_free_of_eq (.free :: (F c ++ dk w)) R t (3 + c') ht0
        (by simpa [List.append_assoc] using heq)
      obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw.2
      have hm : (if b then Sym.one else Sym.zero) ∈ (.free :: (F c ++ dk (b :: w'))) := by
        simp [dk]
      rw [hAf] at hm
      have := List.eq_of_mem_replicate hm
      cases b <;> simp at this
    · exact Or.inl hP
    · exact Or.inr (Or.inl hP)
    · exact Or.inr (Or.inr (Or.inl hP))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hP)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hP)))
end MMN.O23
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider
def mountain (a : ℕ) : List Bool := List.replicate a true ++ List.replicate a false
@[simp] theorem mountain_length (a : ℕ) : (mountain a).length = 2*a := by
  simp [mountain]; omega
theorem ht_replicate_bool (a : ℕ) (b : Bool) :
    ht (List.replicate a b) = if b then (a : ℤ) else -(a : ℤ) := by
  induction a with
  | zero => simp
  | succ a ih => cases b <;> simp [List.replicate_succ, ih] <;> omega
theorem mountain_height (a t : ℕ) :
    hAt (mountain a) t = ((min t a : ℕ) : ℤ) - ((min (t-a) a : ℕ) : ℤ) := by
  simp [mountain, hAt, List.take_append, ht_append, ht_replicate_bool, sub_eq_add_neg]
theorem mountain_dyck (a : ℕ) : IsDyck (mountain a) := by
  constructor
  · have hh := mountain_height a (2*a)
    rw [← mountain_length a, hAt_length] at hh
    rw [mountain_length] at hh
    simpa [show 2*a-a=a by omega, Nat.min_eq_right (by omega : a ≤ 2*a)] using hh
  · intro t
    change 0 ≤ hAt (mountain a) t
    rw [mountain_height]
    omega
theorem mountain_primitive (a t : ℕ) (ht : 0 < t) (hlt : t < 2*a) :
    0 < hAt (mountain a) t := by
  rw [mountain_height]; omega
theorem mountain_maxH (a : ℕ) : maxH (mountain a) = a := by
  have hlo := hAt_le_maxH (mountain a) (t := a) (by simp; omega)
  rw [mountain_height] at hlo
  have hhi := (peak_spec (mountain a)).2
  rw [mountain_height] at hhi
  omega
theorem mountain_bit (a j : ℕ) (hj : j < 2*a) :
    (mountain a).getD j false = decide (j < a) := by
  by_cases h : j < a
  · rw [mountain, List.getD_append _ _ _ _ (by simpa using h)]
    simp [h]
  · rw [mountain, List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp [h]
theorem mountain_roots (a : ℕ) :
    ups (mountain a) = List.range a ∧
    dns (mountain a) = (List.range a).map (a+·) := by
  have hu : ∀ j < a, lastUp (mountain a) (j+1) = j := by
    intro j hj
    have hs := lastUp_spec (mountain a) (by omega : 1 ≤ j+1)
      (by rw [mountain_maxH]; omega)
    have hb : lastUp (mountain a) (j+1) < 2*a := by
      have := (peak_spec (mountain a)).1
      rw [mountain_length] at this
      omega
    rw [mountain_bit a _ hb] at hs
    have hh := hs.2.2.1
    rw [mountain_height] at hh
    have := of_decide_eq_true hs.2.1
    omega
  have hd : ∀ j < a, lastDown (mountain a) (j+1) = 2*a-(j+1) := by
    intro j hj
    have hs := lastDown_spec (mountain a) (mountain_dyck a).1
      (by omega : 1 ≤ j+1) (by rw [mountain_maxH]; omega)
    have hb : lastDown (mountain a) (j+1) < 2*a := by simpa using hs.2.1
    have hbit : (mountain a).getD (lastDown (mountain a) (j+1)) false = false := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2.1,
        Option.getD_some] using hs.2.2.1
    rw [mountain_bit a _ hb] at hbit
    have hh := hs.2.2.2.1
    rw [mountain_height] at hh
    have := of_decide_eq_false hbit
    omega
  constructor
  · simp only [ups, mountain_maxH]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simpa using hu i (by simpa using hj)
  · simp only [dns, mountain_maxH]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_map, List.length_reverse, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
      rw [hd _ (by omega)]
      omega
theorem adjacent_of_no_between (xs : List ℕ) (hs : xs.Pairwise (· < ·))
    {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) (hab : a < b)
    (hgap : ∀ c ∈ xs, a < c → c < b → False) : (a,b) ∈ xs.zip xs.tail := by
  induction xs with
  | nil => simp at ha
  | cons c xs ih =>
    have hp := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha
    · cases xs with
      | nil => simp at hb; omega
      | cons d ds =>
        have hcd := hp.1 d (by simp)
        have hdb : d = b := by
          rcases List.mem_cons.mp hb with he | hb
          · omega
          rcases List.mem_cons.mp hb with he | hb
          · exact he.symm
          · have hlt := (List.pairwise_cons.mp hp.2).1 b hb
            exact (hgap d (by simp) hcd hlt).elim
        subst b
        simp
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (by
        intro he; have := hp.1 a ha; omega)
      have hh := ih hp.2 ha hb' (fun c hc => hgap c (by simp [hc]))
      cases xs with
      | nil => simp at ha
      | cons d ds => exact List.mem_cons_of_mem _ hh
theorem infix_hill (P H S : List Bool) (hP : IsDyck P) (hH : IsDyck H)
    (hne : H ≠ []) (hpr : ∀ t, 0 < t → t < H.length → 0 < hAt H t) :
    (P.length,H) ∈ hills (P++H++S) := by
  let zs := (List.range ((P++H++S).length+1)).filter fun t => decide (hAt (P++H++S) t = 0)
  have height : ∀ t, t ≤ H.length → hAt (P++H++S) (P.length+t) = hAt H t := by
    intro t ht
    simp only [hAt, List.append_assoc, List.take_append,
      List.take_of_length_le (by omega : P.length ≤ P.length+t),
      Nat.add_sub_cancel_left, ht_append, hP.1, zero_add,
      Nat.sub_eq_zero_of_le ht, List.take_zero, ht_nil, add_zero]
  have ha : P.length ∈ zs := by
    simp only [zs, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    simpa [hAt] using height 0 (Nat.zero_le _)
  have hb : P.length + H.length ∈ zs := by
    simp only [zs, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    rw [height _ le_rfl, hAt_length, hH.1]
  have hadj := adjacent_of_no_between zs (List.pairwise_lt_range.filter _) ha hb
    (by have := List.length_pos_iff.mpr hne; omega) ?_
  · apply List.mem_map.mpr
    refine ⟨(P.length,P.length + H.length),hadj,?_⟩
    simp [seg, List.drop_append, List.take_append]
  · intro c hc hca hcb
    have hz : hAt (P++H++S) c = 0 := by simpa [zs] using (List.mem_filter.mp hc).2
    have hc' : c = P.length + (c-P.length) := by omega
    rw [hc', height _ (by omega)] at hz
    have := hpr (c-P.length) (by omega) (by omega)
    omega
theorem mountain_infix_root (P S : List Bool) (hP : IsDyck P) (a : ℕ) (ha : 0 < a) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length ∈
      gamma (P ++ mountain a ++ S) := by
  unfold gamma
  rw [gammaF_succ]
  apply List.mem_flatMap.mpr
  refine ⟨(P.length,mountain a),infix_hill P (mountain a) S hP (mountain_dyck a)
    (by intro he; have := congrArg List.length he; simp at this; omega)
    (by intro t ht hlt; exact mountain_primitive a t ht (by simpa using hlt)),?_⟩
  apply List.mem_map.mpr
  refine ⟨⟨ups (mountain a),dns (mountain a)⟩,List.mem_cons_self,?_⟩
  rw [(mountain_roots a).1,(mountain_roots a).2]
end MMN.N8Step
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
theorem dyck_of_prefix_of_dyck (P X : List Bool) (hD : IsDyck (P ++ X)) (h0 : ht P = 0) :
    IsDyck P := by
  refine ⟨h0, fun t => ?_⟩
  by_cases ht : t ≤ P.length
  · simpa [List.take_append, Nat.sub_eq_zero_of_le ht] using hD.2 t
  · simpa only [List.take_of_length_le (by omega : P.length ≤ t), h0] using (le_refl (0 : ℤ))
theorem dyck_of_suffix_of_dyck (P S : List Bool) (hD : IsDyck (P ++ S)) (h0 : ht P = 0) :
    IsDyck S := by
  refine ⟨by have := hD.1; rw [ht_append, h0, zero_add] at this; exact this, fun t => ?_⟩
  have := hD.2 (P.length + t)
  rwa [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, ht_append,
    h0, zero_add] at this
variable {n : ℕ} [NeZero n]
theorem mountain_scan (a : ℕ) (ha : 0 < a) :
    ∀ (Ds : List (List Bool)) (_ : ∀ D ∈ Ds, IsDyck D) (c : Fin n) (L1 L2 : List Bool),
    xU Ds = L1 ++ mountain a ++ L2 → (∀ i, ht (L1.drop i) ≤ 0) →
    ((List.range a).map (fun j : ℕ => c + ((L1.length + j : ℕ) : Fin n)),
     (List.range a).map (fun j : ℕ => c + ((L1.length + a + j : ℕ) : Fin n))) ∈ scanGliders Ds c
  | [], _, c, L1, L2, h, _ => by
    exfalso
    have := congrArg List.length h
    simp [xU] at this
    omega
  | D :: Ds, hD, c, L1, L2, h, hsuf => by
    have hD0 := hD D (by simp)
    have hDs : ∀ E ∈ Ds, IsDyck E := fun E hE => hD E (by simp [hE])
    rw [xU_cons] at h
    rcases L1 with _ | ⟨b, L1⟩
    · exfalso
      cases a with
      | zero => omega
      | succ a => simp [mountain, List.replicate_succ] at h
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨-, h⟩ := h
    rw [List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    ·
      have hrec := mountain_scan a ha Ds hDs (c + ((D.length + 1 : ℕ) : Fin n)) a' L2
        (by rw [← List.append_assoc] at h2; exact h2)
        (fun i => by
          have := hsuf (1 + D.length + i)
          rwa [h1, List.drop_cons (by omega), show 1 + D.length + i - 1 = D.length + i by omega,
            List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
            show D.length + i - D.length = i by omega] at this)
      simp only [scanGliders]
      apply List.mem_append_right
      have hl : (b :: L1).length = 1 + D.length + a'.length := by rw [h1]; simp; omega
      convert hrec using 3 <;> funext j <;> rw [hl] <;> push_cast <;> ring
    ·
      have hL1 : ht L1 = 0 := by
        have h1' := hsuf 1
        simp only [List.drop_succ_cons, List.drop_zero] at h1'
        have h2' := hD0.2 L1.length
        rw [h1, List.take_left' rfl] at h2'
        omega
      have hP : IsDyck L1 := dyck_of_prefix_of_dyck L1 c' (h1 ▸ hD0) hL1
      have hc' : IsDyck c' := dyck_of_suffix_of_dyck L1 c' (h1 ▸ hD0) hL1
      have hcne : c' ≠ [] := by
        rintro rfl
        rw [List.nil_append] at h2
        cases Ds with
        | nil =>
          have := congrArg List.length h2
          simp [xU] at this; omega
        | cons E Es =>
          rw [xU_cons] at h2
          cases a with
          | zero => omega
          | succ a => simp [mountain, List.replicate_succ] at h2
      obtain ⟨S, rfl⟩ : ∃ S, c' = mountain a ++ S := by
        rcases List.append_eq_append_iff.mp h2 with ⟨m', h3, -⟩ | ⟨c'', h3, -⟩
        · exact ⟨m', h3⟩
        · rcases c'' with _ | ⟨d, c''⟩
          · exact ⟨[], by simpa using h3.symm⟩
          · exfalso
            have hpr := mountain_primitive a c'.length
              (List.length_pos_iff.mpr hcne)
              (by have := congrArg List.length h3; simp at this; omega)
            have hh : hAt (mountain a) c'.length = ht c' := by
              rw [h3]; simp [hAt, List.take_left' rfl]
            rw [hh, hc'.1] at hpr
            omega
      have hS : IsDyck S := dyck_of_suffix_of_dyck (mountain a) S hc' (mountain_dyck a).1
      have hg := mountain_infix_root L1 S hP a ha
      simp only [scanGliders]
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨_, h1 ▸ (List.append_assoc L1 (mountain a) S).symm ▸ hg, ?_⟩
      simp only [Gl.shift, List.map_map, Function.comp_def, List.length_cons]
      congr 1 <;> apply List.map_congr_left <;> intro j _ <;> push_cast <;> ring
theorem hY_up (y : Finset (Fin n)) (hy : 2 * y.card < n) (t : Fin n) (a : ℕ)
    (h1 : ∀ j < a, t + (j : Fin n) ∈ y) : ∀ j ≤ a, hY y (t + (j : Fin n)) = hY y t + j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Nat.cast_succ, ← add_assoc, hY_succ y hy, if_pos (h1 j (by omega)), ih (by omega)]
    rfl
theorem hY_down (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (a : ℕ)
    (hz : ∀ j < a, s + (j : Fin n) ∉ y) : ∀ j ≤ a, hY y (s + (j : Fin n)) = hY y s - j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Nat.cast_succ, ← add_assoc, hY_succ y hy, if_neg (hz j (by omega)), ih (by omega)]
    omega
theorem hY_mountain (y : Finset (Fin n)) (hy : 2 * y.card < n) (a : ℕ) (t : Fin n)
    (h0 : hY y t = 0) (h1 : ∀ j < a, t + (j : Fin n) ∈ y)
    (hz : ∀ j < a, t + ((a + j : ℕ) : Fin n) ∉ y) :
    (∀ j ≤ a, hY y (t + (j : Fin n)) = j) ∧
      ∀ j ≤ a, hY y (t + ((a + j : ℕ) : Fin n)) = a - j := by
  have hu := hY_up y hy t a h1
  refine ⟨fun j hj => by rw [hu j hj, h0, zero_add], fun j hj => ?_⟩
  have hz' : ∀ j < a, (t + (a : Fin n)) + (j : Fin n) ∉ y := by
    intro j hj; rw [add_assoc, ← Nat.cast_add]; exact hz j hj
  have hd := hY_down y hy (t + (a : Fin n)) a hz' j hj
  rw [add_assoc, ← Nat.cast_add, hu a le_rfl, h0, zero_add] at hd
  exact hd
theorem baseMountain_slowBlock (y : Finset (Fin n)) (hy : 2 * y.card < n) (a : ℕ) (ha : 0 < a)
    (t : Fin n) (h0 : hY y t = 0) (h1 : ∀ j < a, t + (j : Fin n) ∈ y)
    (hz : ∀ j < a, t + ((a + j : ℕ) : Fin n) ∉ y) : SlowBlock y a t := by
  classical
  have hH := hY_mountain y hy a t h0 h1 hz
  have hzf : ∀ j < a, t + ((a + j : ℕ) : Fin n) ∈ fac y := by
    intro j hj
    rw [mem_fac_iff_hY_pos y hy _ (hz j hj), hH.2 j hj.le]
    omega
  obtain ⟨c, hc, hcf⟩ := MMN.exists_unmatched y hy
  obtain ⟨Ds, hne, hD, hword, -⟩ := cut_exists y hy c hc hcf
  set o := off c t with ho
  have hct : c + (o : Fin n) = t := add_off c t
  have hon : o < n := off_lt c t
  have hfit : o + 2 * a ≤ n := by
    by_contra hlt
    have hj : n - o < 2 * a := by omega
    have he : t + ((n - o : ℕ) : Fin n) = c := by
      rw [← hct, add_assoc, ← Nat.cast_add, show o + (n - o) = n by omega, Fin.natCast_self,
        add_zero]
    by_cases hja : n - o < a
    · exact hc (he ▸ h1 _ hja)
    · have := hzf (n - o - a) (by omega)
      rw [show a + (n - o - a) = n - o by omega, he] at this
      exact hcf this
  set L := (word y).rotate c.val with hL
  have hlen : L.length = n := by simp [L, word]
  have hM : (L.drop o).take (2 * a) = mountain a := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hlen, mountain_length]; omega
    · intro j hj hj'
      have hj2 : j < 2 * a := by simpa only [mountain_length] using hj'
      have hh := word_rotate_getD y c (o + j) (by omega)
      rw [Nat.cast_add, ← add_assoc, hct] at hh
      have hbits : decide (t + (j : Fin n) ∈ y) = decide (j < a) := by
        by_cases hja : j < a
        · simp [h1 j hja, hja]
        · have hh := hz (j - a) (by omega)
          rw [Nat.add_sub_cancel' (by omega : a ≤ j)] at hh
          simp [hh, hja]
      have hgd : ((L.drop o).take (2 * a)).getD j false = (mountain a).getD j false := by
        rw [mountain_bit a j hj2, ← hbits, ← hh]
        simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj2, L]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hj', Option.getD_some] using hgd
  have hsplit : xU Ds = L.take o ++ mountain a ++ L.drop (o + 2 * a) := by
    rw [← hword, ← hM, List.append_assoc, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  have hsuf : ∀ i, ht ((L.take o).drop i) ≤ 0 := by
    intro i
    by_cases hi : o ≤ i
    · rw [List.drop_of_length_le (by simp; omega)]; simp
    · rw [List.drop_take]
      have hw := MMN.wsum_eq_ht y c i (o - i) (by omega)
      rw [← hL] at hw
      rw [← hw]
      have hci : c + (i : Fin n) = t - ((o - i : ℕ) : Fin n) := by
        rw [← hct, Nat.cast_sub (by omega)]; ring
      rw [hci]
      have := wsum_le_hZ y t (o - i) (by omega)
      have hz0 : hZ y t ≤ 0 := by unfold hY at h0; omega
      omega
  have hm := mountain_scan a ha Ds hD c _ _ hsplit hsuf
  have hlo : (L.take o).length = o := by simp; omega
  rw [hlo, ← atCut_xU Ds hD, ← hword] at hm
  have hperm := gliders_cut_indep y hy c hc hcf
  have hm' := hperm.mem_iff.mp hm
  obtain ⟨g, hg, hgAB⟩ := List.mem_map.mp hm'
  have hp := Prod.mk.inj hgAB
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · simp only [GlV.speed, hp.1, List.length_map, List.length_range]
  · rw [hp.1]; apply List.map_congr_left; intro j _
    rw [Nat.cast_add, ← add_assoc, hct]
  · rw [hp.2]; apply List.map_congr_left; intro j _
    rw [Nat.add_assoc, Nat.cast_add, ← add_assoc, hct]
end MMN.N8Step
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem cnt1_two_blocks (w : Finset (Fin n)) (hw : 2 * w.card < n) (a b : Fin n)
    (ha : SlowBlock w 1 a) (hb : SlowBlock w 1 b) (hab : a ≠ b) : 2 ≤ cnt1 w := by
  have h0 := MMN.Glider.gliders_VW w hw 0
  have h1 := MMN.Glider.gliders_VW w hw 1
  have split : ∀ l : List (MMN.Glider.GlV n), (l.filter fun g => decide (0 < g.speed)).length =
      (l.filter fun g => decide (1 < g.speed)).length +
        (l.filter fun g => decide (g.speed = 1)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih =>
      simp only [List.filter_cons]
      rcases Nat.lt_trichotomy g.speed 1 with h | h | h
      · have : ¬ 0 < g.speed := by omega
        simp [this, show ¬ 1 < g.speed by omega, show g.speed ≠ 1 by omega, ih]
      · simp [h, ih]; omega
      · simp [show 0 < g.speed by omega, h, show g.speed ≠ 1 by omega, ih]; omega
  have hsplit := split (MMN.Glider.gliders w)
  set G := MMN.Glider.gliders w
  have key : ∀ t, SlowBlock w 1 t → ∃ g ∈ G.filter (fun g => decide (g.speed = 1)), g.A = [t] := by
    rintro t ⟨g, hg, hs, hA, -⟩
    exact ⟨g, List.mem_filter.mpr ⟨hg, by simp [hs]⟩, by rw [hA]; simp⟩
  obtain ⟨ga, hga, hAa⟩ := key a ha
  obtain ⟨gb, hgb, hAb⟩ := key b hb
  have hne : ga ≠ gb := by
    intro he
    rw [he, hAb] at hAa
    exact hab (List.head_eq_of_cons_eq hAa).symm
  have hnd : [ga, gb].Nodup := by simp [hne]
  have hsub : [ga, gb] ⊆ G.filter (fun g => decide (g.speed = 1)) := by
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> assumption
  have hle := hnd.length_le_of_subset hsub
  simp only [List.length_cons, List.length_nil] at hle
  have e0 : (0 : ℕ) + 1 = 1 := rfl
  have e1 : (1 : ℕ) + 1 = 2 := rfl
  rw [e0] at h0
  rw [e1] at h1
  unfold cnt1
  rw [← h0, ← h1]
  omega
theorem slow_after_free (w : Finset (Fin n)) (hw : 2 * w.card < n) (b : Fin n)
    (hf : b - 1 ∉ w) (hff : b - 1 ∉ fac w) (h0 : b ∈ w) (h1 : b + 1 ∉ w) : SlowBlock w 1 b := by
  have hz : hY w (b - 1) = 0 := by
    by_contra h
    exact hff ((mem_fac_iff_hY_pos w hw _ hf).mpr (Nat.pos_of_ne_zero h))
  have hb : hY w b = 0 := by
    have := hY_succ w hw (b - 1)
    rw [sub_add_cancel, if_neg hf, hz] at this
    exact this
  apply baseMountain_slowBlock w hw 1 one_pos b hb
  · intro j hj; interval_cases j; simpa using h0
  · intro j hj; interval_cases j; simpa using h1
theorem slow_open (w : Finset (Fin n)) (hw : 2 * w.card < n) (b : Fin n) (h0 : b ∈ w)
    (h1 : b + 1 ∉ w) (h2 : b + 2 ∉ w) (h2f : b + 2 ∉ fac w) : hY w b = 0 ∧ SlowBlock w 1 b := by
  have hz : hY w (b + 2) = 0 := by
    by_contra h
    exact h2f ((mem_fac_iff_hY_pos w hw _ h2).mpr (Nat.pos_of_ne_zero h))
  have e : b + 1 + 1 = b + 2 := by ring
  have hb : hY w b = 0 := by
    have s1 := hY_succ w hw b
    have s2 := hY_succ w hw (b + 1)
    rw [if_pos h0] at s1
    rw [if_neg h1, s1, e] at s2
    omega
  refine ⟨hb, baseMountain_slowBlock w hw 1 one_pos b hb ?_ ?_⟩
  · intro j hj; interval_cases j; simpa using h0
  · intro j hj; interval_cases j; simpa using h1
theorem sym_read (x : Finset (Fin n)) (r m : ℕ) (L : List Sym) (he : (sym x).rotate r = L)
    (h0 : ((r + m : ℕ) : Fin n) = 0) (k : ℕ) (hk : m + k < L.length) :
    symAt x (k : Fin n) = L[m + k] := by
  rw [← symbol_get x r L he (m + k) hk]
  congr 1
  rw [← add_assoc, Nat.cast_add (r + m), h0, zero_add]
theorem free_of_symAt {x : Finset (Fin n)} {j : Fin n} (h : symAt x j = .free) :
    j ∉ x ∧ j ∉ fac x := by
  unfold symAt at h
  split_ifs at h with h1 h2
  exact ⟨h1, h2⟩
theorem one_of_symAt {x : Finset (Fin n)} {j : Fin n} (h : symAt x j = .one) : j ∈ x := by
  unfold symAt at h
  split_ifs at h with h1 h2
  exact h1
theorem zero_of_symAt {x : Finset (Fin n)} {j : Fin n} (h : symAt x j = .zero) :
    j ∉ x ∧ j ∈ fac x := by
  unfold symAt at h
  split_ifs at h with h1 h2
  exact ⟨h1, h2⟩
theorem sym_read_app (x : Finset (Fin n)) (r m : ℕ) (A B : List Sym)
    (he : (sym x).rotate r = A ++ B) (h0 : ((r + m : ℕ) : Fin n) = 0) (k k' : ℕ)
    (hkk : m + k = A.length + k') (hk' : k' < B.length) : symAt x (k : Fin n) = B[k'] := by
  rw [sym_read x r m (A ++ B) he h0 k (by simp; omega)]
  simp only [hkk]
  rw [List.getElem_append_right (by omega)]
  simp
theorem sw_zero_facts (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n)
    (hS : S1 z (sw 0 z) 0) (h3 : (3 : Fin n) ∉ z) (h3f : (3 : Fin n) ∉ fac z) :
    (0 : Fin n) ∉ sw 0 z ∧ (0 : Fin n) ∉ fac (sw 0 z) ∧ (3 : Fin n) ∉ sw 0 z ∧
      (3 : Fin n) ∉ fac (sw 0 z) ∧ SlowBlock (sw 0 z) 1 1 := by
  obtain ⟨h0, h1, h2, h2f, -⟩ := hS
  have h1' : (1 : Fin n) ∉ z := by simpa using h1
  have hf : fac (sw 0 z) = sw 1 (fac z) := by
    simpa using fac_sw_open z hz hn 0 h0 h1 h2 h2f
  obtain ⟨d01, d02, d12, d13, d23, -, -⟩ := shifts hn 0
  simp only [zero_add] at d01 d02 d12 d13 d23
  have e11 : (1 : Fin n) + 1 = 2 := by ring
  have e12 : (1 : Fin n) + 2 = 3 := by ring
  have d03 : (0 : Fin n) ≠ 3 := by
    simpa using shift_ne hn 0 0 3 (by omega) (by omega) (by omega)
  have hdis := disjoint_fac z hz
  have a0 : (0 : Fin n) ∉ sw 0 z := by rw [mem_sw, zero_add, Equiv.swap_apply_left]; exact h1'
  have a0f : (0 : Fin n) ∉ fac (sw 0 z) := by
    rw [hf, mem_sw, e11, Equiv.swap_apply_of_ne_of_ne d01 d02]
    exact Finset.disjoint_left.mp hdis h0
  have a3 : (3 : Fin n) ∉ sw 0 z := by
    rw [mem_sw, zero_add, Equiv.swap_apply_of_ne_of_ne d03.symm d13.symm]; exact h3
  have a3f : (3 : Fin n) ∉ fac (sw 0 z) := by
    rw [hf, mem_sw, e11, Equiv.swap_apply_of_ne_of_ne d13.symm d23.symm]; exact h3f
  have a1 : (1 : Fin n) ∈ sw 0 z := by rw [mem_sw, zero_add, Equiv.swap_apply_right]; exact h0
  have a2 : (1 : Fin n) + 1 ∉ sw 0 z := by
    rw [e11, mem_sw, zero_add, Equiv.swap_apply_of_ne_of_ne d02.symm d12.symm]; simpa using h2
  have hz' : 2 * (sw 0 z).card < n := by rw [card_sw]; exact hz
  refine ⟨a0, a0f, a3, a3f, (slow_open _ hz' 1 a1 a2 ?_ ?_).2⟩
  · rw [e12]; exact a3
  · rw [e12]; exact a3f
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem read_after (w : Finset (Fin n)) (r : ℕ) (A X : List Sym) (he : (sym w).rotate r = A ++ X)
    (i : ℕ) (hi : i < X.length) :
    symAt w (((r + A.length : ℕ) : Fin n) + (i : Fin n)) = X[i] := by
  have h := symbol_get w r (A ++ X) he (A.length + i) (by simp; omega)
  have e : ((r + (A.length + i) : ℕ) : Fin n) = ((r + A.length : ℕ) : Fin n) + (i : Fin n) := by
    push_cast; ring
  rw [e] at h
  rw [h, List.getElem_append_right (by omega)]
  simp
theorem cast_ne (r j k : ℕ) (hj : j < n) (hk : k < n) (hjk : j ≠ k) :
    ((r + j : ℕ) : Fin n) ≠ ((r + k : ℕ) : Fin n) := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_natCast] at h'
  have := Nat.ModEq.add_left_cancel' r h'
  rw [Nat.ModEq, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at this
  exact hjk this
theorem symAt_sw_far (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n) (q : Fin n)
    (h0 : q ∈ z) (h1 : q + 1 ∉ z) (h2 : q + 2 ∉ z) (h2f : q + 2 ∉ fac z) (p : Fin n)
    (p0 : p ≠ q) (p1 : p ≠ q + 1) (p2 : p ≠ q + 2) : symAt (sw q z) p = symAt z p := by
  have hf := fac_sw_open z hz hn q h0 h1 h2 h2f
  have e : q + 1 + 1 = q + 2 := by ring
  simp only [symAt, hf, mem_sw, e]
  rw [Equiv.swap_apply_of_ne_of_ne p0 p1, Equiv.swap_apply_of_ne_of_ne p1 p2]
theorem symAt_sw_near (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n) (q : Fin n)
    (h0 : q ∈ z) (h1 : q + 1 ∉ z) (h2 : q + 2 ∉ z) (h2f : q + 2 ∉ fac z) :
    symAt (sw q z) q = .free ∧ symAt (sw q z) (q + 1) = .one ∧ symAt (sw q z) (q + 2) = .zero := by
  have hf := fac_sw_open z hz hn q h0 h1 h2 h2f
  obtain ⟨d01, d02, d12, -, -, e11, -⟩ := shifts hn q
  have hdis := disjoint_fac z hz
  have h1f : q + 1 ∈ fac z := adjacent_ten z q h0 h1
  have a0 : q ∉ sw q z := by rw [mem_sw, Equiv.swap_apply_left]; exact h1
  have a0f : q ∉ fac (sw q z) := by
    rw [hf, mem_sw, e11, Equiv.swap_apply_of_ne_of_ne d01 d02]
    exact Finset.disjoint_left.mp hdis h0
  have a1 : q + 1 ∈ sw q z := by rw [mem_sw, Equiv.swap_apply_right]; exact h0
  have a2 : q + 2 ∉ sw q z := by
    rw [mem_sw, Equiv.swap_apply_of_ne_of_ne d02.symm d12.symm]; exact h2
  have a2f : q + 2 ∈ fac (sw q z) := by
    rw [hf, mem_sw, e11, Equiv.swap_apply_right]; exact h1f
  refine ⟨?_, ?_, ?_⟩ <;> simp [symAt, a0, a0f, a1, a2, a2f]
theorem open_of_string (z : Finset (Fin n)) (r : ℕ) (A B : List Sym)
    (hs : (sym z).rotate r = A ++ ([.one, .zero, .free] ++ B)) :
    ((r + A.length : ℕ) : Fin n) ∈ z ∧ ((r + A.length : ℕ) : Fin n) + 1 ∉ z ∧
      ((r + A.length : ℕ) : Fin n) + 2 ∉ z ∧ ((r + A.length : ℕ) : Fin n) + 2 ∉ fac z := by
  have g0 := read_after z r A _ hs 0 (by simp)
  have g1 := read_after z r A _ hs 1 (by simp)
  have g2 := read_after z r A _ hs 2 (by simp)
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at g0 g1 g2
  simp only [List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2
  exact ⟨one_of_symAt g0, (zero_of_symAt g1).1, (free_of_symAt g2).1, (free_of_symAt g2).2⟩
theorem sym_sw_at (z : Finset (Fin n)) (hz : 2 * z.card < n) (hn : 5 ≤ n) (r : ℕ) (A B : List Sym)
    (hs : (sym z).rotate r = A ++ ([.one, .zero, .free] ++ B)) :
    (sym (sw ((r + A.length : ℕ) : Fin n) z)).rotate r = A ++ ([.free, .one, .zero] ++ B) := by
  set q : Fin n := ((r + A.length : ℕ) : Fin n) with hq
  obtain ⟨h0, h1, h2, h2f⟩ := open_of_string z r A B hs
  have hlen : A.length + 3 + B.length = n := by
    have := congrArg List.length hs; simp at this; omega
  obtain ⟨s0, s1, s2⟩ := symAt_sw_near z hz hn q h0 h1 h2 h2f
  have eq_i : ∀ i : ℕ, ((r + (A.length + i) : ℕ) : Fin n) = q + (i : Fin n) := by
    intro i; rw [hq]; push_cast; ring
  apply List.ext_getElem (by simp; omega)
  intro j hj1 hj2
  rw [← symbol_get (sw q z) r _ rfl j hj1]
  have hjn : j < n := by simpa using hj1
  by_cases hA : j < A.length
  · have hjo := symbol_get z r _ hs j (by simp; omega)
    rw [List.getElem_append_left hA] at hjo ⊢
    rw [← hjo]
    have ne : ∀ i : ℕ, i < 3 → ((r + j : ℕ) : Fin n) ≠ q + (i : Fin n) := fun i hi => by
      rw [← eq_i]; exact cast_ne r j _ hjn (by omega) (by omega)
    apply symAt_sw_far z hz hn q h0 h1 h2 h2f
    · simpa using ne 0 (by omega)
    · simpa using ne 1 (by omega)
    · simpa using ne 2 (by omega)
  · by_cases hB : A.length + 3 ≤ j
    · have ne : ∀ i : ℕ, i < 3 → ((r + j : ℕ) : Fin n) ≠ q + (i : Fin n) := fun i hi => by
        rw [← eq_i]; exact cast_ne r j _ hjn (by omega) (by omega)
      rw [symAt_sw_far z hz hn q h0 h1 h2 h2f _ (by simpa using ne 0 (by omega))
        (by simpa using ne 1 (by omega)) (by simpa using ne 2 (by omega)),
        symbol_get z r _ hs j (by simp; omega)]
      obtain ⟨k, rfl⟩ : ∃ k, j = A.length + (k + 3) := ⟨j - A.length - 3, by omega⟩
      simp [List.getElem_append]
    · obtain ⟨i, rfl⟩ : ∃ i, j = A.length + i := ⟨j - A.length, by omega⟩
      rw [eq_i, List.getElem_append_right (by omega)]
      have hi : i < 3 := by omega
      interval_cases i
      · simpa using s0
      · simpa using s1
      · simpa using s2
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem cnt1_eq_gap (w : Finset (Fin n)) :
    cnt1 w = gap (MMN.word w) 0 - gap (MMN.word w) 1 := rfl
theorem cnt1_le_two (w : Finset (Fin n)) (hw : 2 * w.card < n) (hnu : 3 ≤ nuV w)
    (hv3 : 1 < vv w 3) : cnt1 w ≤ 2 := by
  rw [cnt1_eq_gap]
  have hant : Antitone (gap (MMN.word w)) := antitone_nat_of_succ_le (gap_antitone w hw)
  have hG : nuV w = gap (MMN.word w) 0 := rfl
  unfold vv Vl at hv3
  rw [hG, List.getD_eq_getElem _ _ (by simp; omega)] at hv3
  rw [hG] at hnu
  simp only [List.getElem_map, List.getElem_range] at hv3
  by_contra hc
  have hsub : ((List.range (MMN.word w).length).filter
      (fun s => decide (gap (MMN.word w) 0 - 3 < gap (MMN.word w) s))) ⊆ [0] := by
    intro s hs
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
    have : s = 0 := by
      by_contra h
      have := hant (show 1 ≤ s by omega)
      omega
    simp [this]
  have := (List.nodup_range.filter _).length_le_of_subset hsub
  simp only [List.length_cons, List.length_nil] at this
  omega
theorem v1_eq_one (w : Finset (Fin n)) (hw : 2 * w.card < n) (h : 1 ≤ cnt1 w) : v1 w = 1 := by
  rw [cnt1_eq_gap] at h
  have hant : Antitone (gap (MMN.word w)) := antitone_nat_of_succ_le (gap_antitone w hw)
  unfold v1 nu
  have hr : List.range n = 0 :: (List.range (n - 1)).map Nat.succ := by
    have := List.range_succ_eq_map (n := n - 1)
    rwa [Nat.sub_add_cancel (NeZero.one_le)] at this
  rw [hr, List.filter_cons, if_pos (by simp), List.length_cons, List.filter_eq_nil_iff.mpr]
  · rfl
  intro s hs
  simp only [List.mem_map, List.mem_range] at hs
  obtain ⟨a, -, rfl⟩ := hs
  have := hant (show 1 ≤ a + 1 by omega)
  unfold gap at this h
  simp only [decide_eq_true_eq, Nat.succ_eq_add_one, Nat.zero_add] at this h ⊢
  omega
theorem good_ten : Good [Sym.one, .zero] := good_dk (bb 1) (dyck_bb 1)
theorem SQ_ten (s : ℕ) : SQ s [Sym.one, .zero] = 1 - s := by
  show SQ s (dk (bb 1)) = 1 - s
  rw [SQ_dk, bq_bb]
@[simp] theorem SQ_ten_cons (s : ℕ) (L : List Sym) : SQ s (.one :: .zero :: L) = (1 - s) + SQ s L := by
  rw [show (Sym.one :: .zero :: L) = [.one, .zero] ++ L from rfl, SQ_append _ _ _ good_ten, SQ_ten]
@[simp] theorem SQ_F_append (s m : ℕ) (L : List Sym) : SQ s (F m ++ L) = SQ s L := by
  rw [SQ_append _ _ _ (good_F m), SQ_F, zero_add]
theorem good_tenf : Good [Sym.one, .zero, .free] := good_append _ _ good_ten good_free
theorem good_ften : Good [Sym.free, .one, .zero] := (good_free_cons _).mpr good_ten
theorem SQ_tenf (s : ℕ) : SQ s [Sym.one, .zero, .free] = 1 - s := by
  show SQ s ([.one, .zero] ++ [.free]) = _
  rw [SQ_append _ _ _ good_ten, SQ_ten]; simp
theorem SQ_ften (s : ℕ) : SQ s [Sym.free, .one, .zero] = 1 - s := by
  rw [SQ_free_cons, SQ_ten]
theorem cnt1_one_block (w : Finset (Fin n)) (hw : 2 * w.card < n) (a : Fin n)
    (ha : SlowBlock w 1 a) : 1 ≤ cnt1 w := by
  have h0 := MMN.Glider.gliders_VW w hw 0
  have h1 := MMN.Glider.gliders_VW w hw 1
  have split : ∀ l : List (MMN.Glider.GlV n), (l.filter fun g => decide (0 < g.speed)).length =
      (l.filter fun g => decide (1 < g.speed)).length +
        (l.filter fun g => decide (g.speed = 1)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih =>
      simp only [List.filter_cons]
      rcases Nat.lt_trichotomy g.speed 1 with h | h | h
      · have : ¬ 0 < g.speed := by omega
        simp [this, show ¬ 1 < g.speed by omega, show g.speed ≠ 1 by omega, ih]
      · simp [h, ih]; omega
      · simp [show 0 < g.speed by omega, h, show g.speed ≠ 1 by omega, ih]; omega
  have hsplit := split (MMN.Glider.gliders w)
  obtain ⟨g, hg, hs, -, -⟩ := ha
  have hmem : g ∈ (MMN.Glider.gliders w).filter (fun g => decide (g.speed = 1)) :=
    List.mem_filter.mpr ⟨hg, by simp [hs]⟩
  have hle := List.length_pos_of_mem hmem
  have e0 : (0 : ℕ) + 1 = 1 := rfl
  have e1 : (1 : ℕ) + 1 = 2 := rfl
  rw [e0] at h0
  rw [e1] at h1
  unfold cnt1
  rw [← h0, ← h1]
  omega
theorem pair_data (y : Finset (Fin n)) (hy2 : 2 * y.card < n) (hn5 : 5 ≤ n) (r : ℕ)
    (A T : List Sym) (hgA : Good A) (hgT : Good T)
    (hyA : (sym y).rotate r = A ++ ([.one, .zero, .free] ++ ([.one, .zero, .free] ++ T)))
    (q : Fin n) (hq : q = ((r + A.length : ℕ) : Fin n)) :
    q ∈ y ∧ Rm y q ∧ S1 y (sw q y) q ∧ Train (sw q y) (q + 1) ∧ 2 ≤ cnt1 y ∧
      2 ≤ cnt1 (sw q y) ∧ ∀ s, Q s (MMN.word (sw q y)) = Q s (MMN.word y) := by
  have hsA := sym_sw_at y hy2 hn5 r A _ hyA
  rw [← hq] at hsA
  have hs2 : 2 * (sw q y).card < n := by rw [card_sw]; exact hy2
  have ry : ∀ (i : ℕ) (hi : i < 5), symAt y (q + (i : Fin n)) =
      ([Sym.one, .zero, .free] ++ ([.one, .zero, .free] ++ T))[i]'(by simp; omega) :=
    fun i hi => by subst hq; exact read_after y r A _ hyA i _
  have rs : ∀ (i : ℕ) (hi : i < 5), symAt (sw q y) (q + (i : Fin n)) =
      ([Sym.free, .one, .zero] ++ ([.one, .zero, .free] ++ T))[i]'(by simp; omega) :=
    fun i hi => by rw [hq] at hsA ⊢; exact read_after (sw _ y) r A _ hsA i _
  have y0 : q ∈ y := one_of_symAt (by simpa using ry 0 (by omega))
  have y1 : q + 1 ∉ y := (zero_of_symAt (by simpa using ry 1 (by omega))).1
  have y2 : q + 2 ∉ y ∧ q + 2 ∉ fac y := by simpa using ry 2 (by omega)
  have y3 : q + 3 ∈ y := one_of_symAt (by simpa using ry 3 (by omega))
  have y4 : q + 4 ∉ y := (zero_of_symAt (by simpa using ry 4 (by omega))).1
  have s0 : q ∉ sw q y ∧ q ∉ fac (sw q y) := by simpa using rs 0 (by omega)
  have s1 : q + 1 ∈ sw q y := one_of_symAt (by simpa using rs 1 (by omega))
  have s2 : q + 2 ∉ sw q y ∧ q + 2 ∈ fac (sw q y) := by simpa using rs 2 (by omega)
  have s3 : q + 3 ∈ sw q y := one_of_symAt (by simpa using rs 3 (by omega))
  have s4 : q + 4 ∉ sw q y ∧ q + 4 ∈ fac (sw q y) := by simpa using rs 4 (by omega)
  have e10 : q + 1 - 1 = q := by ring
  have e12 : q + 1 + 1 = q + 2 := by ring
  have e13 : q + 1 + 2 = q + 3 := by ring
  have e14 : q + 1 + 3 = q + 4 := by ring
  have e32 : q + 3 - 1 = q + 2 := by ring
  have e23 : q + 2 + 1 = q + 3 := by ring
  have e34 : q + 3 + 1 = q + 4 := by ring
  have B0y := (slow_open y hy2 q y0 y1 y2.1 y2.2).2
  have B3y := slow_after_free y hy2 (q + 3) (by rw [e32]; exact y2.1) (by rw [e32]; exact y2.2) y3
    (by rw [e34]; exact y4)
  have B1s := slow_after_free (sw q y) hs2 (q + 1) (by rw [e10]; exact s0.1)
    (by rw [e10]; exact s0.2) s1 (by rw [e12]; exact s2.1)
  have B3s : SlowBlock (sw q y) 1 (q + 3) := by
    have hz : hY (sw q y) q = 0 := by
      by_contra h
      exact s0.2 ((mem_fac_iff_hY_pos _ hs2 _ s0.1).mpr (Nat.pos_of_ne_zero h))
    have g1 := hY_succ (sw q y) hs2 q
    have g2 := hY_succ (sw q y) hs2 (q + 1)
    have g3 := hY_succ (sw q y) hs2 (q + 2)
    rw [if_neg s0.1, hz] at g1
    rw [if_pos s1, g1, e12] at g2
    rw [if_neg s2.1, g2, e23] at g3
    apply baseMountain_slowBlock (sw q y) hs2 1 one_pos (q + 3) (by rw [g3])
    · intro j hj; interval_cases j; simpa using s3
    · intro j hj; interval_cases j; simpa [e34] using s4.1
  have d03 : q ≠ q + 3 := by simpa using shift_ne hn5 q 0 3 (by omega) (by omega) (by omega)
  have d13 : q + 1 ≠ q + 3 := by simpa using shift_ne hn5 q 1 3 (by omega) (by omega) (by omega)
  refine ⟨y0, ⟨B0y, fun hb => ?_⟩, ⟨y0, y1, y2.1, y2.2, rfl⟩,
    ⟨B1s, (by rw [e13]; exact B3s), Or.inl ⟨s1, (by rw [e12]; exact s2.2), (by rw [e13]; exact s3),
      (by rw [e14]; exact s4.2)⟩⟩, cnt1_two_blocks y hy2 q (q + 3) B0y B3y d03,
    cnt1_two_blocks (sw q y) hs2 (q + 1) (q + 3) B1s B3s d13, fun s => ?_⟩
  · rcases slowBlock_matched hb hy2 0 (by norm_num) with h | h
    · exact y2.1 (by simpa using h)
    · exact y2.2 (by simpa using h)
  · rw [Q_of_symbols (sw q y) r _ hsA (good_append _ _ hgA (good_append _ _ good_ften
      (good_append _ _ good_tenf hgT))) (by simp) s, Q_of_symbols y r _ hyA (good_append _ _ hgA
      (good_append _ _ good_tenf (good_append _ _ good_tenf hgT))) (by simp) s]
    rw [SQ_append _ _ _ hgA, SQ_append _ _ _ hgA, SQ_append _ _ _ good_ften,
      SQ_append _ _ _ good_tenf, SQ_tenf, SQ_ften]
    simp only [SQ_append _ _ _ good_tenf, SQ_tenf]
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rel9_data (hN : N8In) (x y : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n)
    (h : Rel 9 false 0 x y) :
    y.card = x.card ∧ 0 < x.card ∧ v1 y = 1 ∧ psiX y = psiX x ∧ 2 ≤ nuV y ∧ cnt1 y = 2 ∧
      ∃ q, Rm y q ∧ S1 y (sw q y) q ∧ Train (sw q y) (q + 1) ∧ cnt1 (sw q y) = 2 ∧
        (sw q y).card = x.card ∧ v1 (sw q y) = 1 := by
  have hcy := rule_card 9 false 0 x y hn h
  have hψ := part9 0 x y hn h
  obtain ⟨r, u, c, e, ⟨-, hu, hs, -, hnu3, hv3⟩, hy⟩ := h
  have hx2 : 2 * x.card < n := by omega
  have hy2 : 2 * y.card < n := by omega
  have hgu : Good (dk u) := good_dk u hu.1
  have hFe : F e ++ [Sym.free] = .free :: F e := by
    simp only [F, ← List.replicate_succ', List.replicate_succ]
  set A : List Sym := dk u ++ [.free, .free] ++ F c with hA
  have hyA : (sym y).rotate r = A ++ ([.one, .zero, .free] ++ ([.one, .zero, .free] ++ F e)) := by
    rw [hy, hA]; simp [img9, hFe]
  have hlen : A.length + 6 + e = n := by
    have := congrArg List.length hyA; simp [F] at this; omega
  have hAl : 2 ≤ A.length := by rw [hA]; simp [F]; omega
  have hn5 : 5 ≤ n := by omega
  have hgA : Good A := good_append _ _ (good_append _ _ hgu (by simp)) (good_F c)
  obtain ⟨y0, hR, hS, hT, cy2, cs2, hQs⟩ :=
    pair_data y hy2 hn5 r A (F e) hgA (good_F e) hyA _ rfl
  set q : Fin n := ((r + A.length : ℕ) : Fin n)
  have hs2 : 2 * (sw q y).card < n := by rw [card_sw]; exact hy2
  have hQx : ∀ s, Q s (MMN.word x) = MMN.bq s u + ((1 - s) + (1 - s)) := by
    intro s
    rw [Q_of_symbols x r _ hs (good_append _ _ (good_append _ _ (good_append _ _ (good_append _ _
      (good_append _ _ (good_append _ _ hgu good_ten) (good_F c)) (good_F 3)) good_ten) (good_F e))
      good_free) (by simp) s]
    simp [List.append_assoc, SQ_append _ _ _ hgu]
  have hQy : ∀ s, Q s (MMN.word y) = Q s (MMN.word x) := by
    intro s
    rw [Q_of_symbols y r _ hyA (good_append _ _ hgA (good_append _ _ good_tenf
      (good_append _ _ good_tenf (good_F e)))) (by simp) s, hQx, hA]
    simp [List.append_assoc, SQ_append _ _ _ hgu]
  have hc2 := cnt1_le_two x hx2 hnu3 hv3
  have cy : cnt1 y = cnt1 x := by simp only [cnt1, hQy]
  have cs : cnt1 (sw q y) = cnt1 x := by simp only [cnt1, hQs, hQy]
  refine ⟨hcy, hcy ▸ Finset.card_pos.mpr ⟨q, y0⟩, v1_eq_one y hy2 (by omega), hψ, ?_, by omega,
    q, hR, hS, hT, by omega, by rw [card_sw, hcy], v1_eq_one (sw q y) hs2 (by omega)⟩
  have : nuV y = nuV x := by simp only [nuV, gap, hQy]
  omega
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem filter_len_lt (l : List ℕ) (p q : ℕ → Bool) (hpq : ∀ x ∈ l, p x = true → q x = true)
    (x : ℕ) (hx : x ∈ l) (hqx : q x = true) (hpx : p x = false) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have hpq' : ∀ y ∈ l, p y = true → q y = true := fun y hy hp => hpq y (List.mem_cons_of_mem _ hy) hp
    have hle : (l.filter p).length ≤ (l.filter q).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      exact List.countP_mono_left (fun y hy hp => hpq' y hy hp)
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [hqx, hpx]; omega
    · have := ih hpq' hx'
      by_cases hpa : p a = true
      · simp [hpa, hpq a (by simp) hpa]; omega
      · by_cases hqa : q a = true <;> simp [hpa, hqa] <;> omega
theorem V23_of_gap (w : Finset (Fin n)) (h3 : 3 ≤ gap (MMN.word w) 0) (s : ℕ) (hsn : s < n)
    (hg : gap (MMN.word w) s + 2 = gap (MMN.word w) 0) : V23 w := by
  have hG : nuV w = gap (MMN.word w) 0 := rfl
  refine ⟨by rw [hG]; exact h3, ?_⟩
  unfold vv Vl
  rw [hG, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  apply filter_len_lt _ _ _ (fun t _ ht => by simp only [decide_eq_true_eq] at ht ⊢; omega) s
    (by simp [MMN.word]; omega) (by simp only [decide_eq_true_eq]; omega)
  simp only [decide_eq_false_iff_not]; omega
theorem gap_low (w : Finset (Fin n)) (hw : 2 * w.card < n) (hne : w.Nonempty) (s : ℕ)
    (hs : s < vv w 1) : gap (MMN.word w) s = gap (MMN.word w) 0 := by
  rw [vv_one_of_nonempty w hw hne] at hs
  have hant : Antitone (gap (MMN.word w)) := antitone_nat_of_succ_le (gap_antitone w hw)
  have hG : nuV w = gap (MMN.word w) 0 := rfl
  by_contra hne'
  have hlt : gap (MMN.word w) s < gap (MMN.word w) 0 :=
    lt_of_le_of_ne (hant (Nat.zero_le s)) hne'
  have hsub : ((List.range n).filter
      (fun t => decide (gap (MMN.word w) t = nuV w))) ⊆ List.range s := by
    intro t ht
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, hG] at ht
    simp only [List.mem_range]
    by_contra h
    have := hant (show s ≤ t by omega)
    omega
  have := (List.nodup_range.filter _).length_le_of_subset hsub
  simp only [List.length_range] at this
  omega
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem mountain_data (x y y' : Finset (Fin n)) (hn : 2 * x.card + 3 ≤ n) (r a : ℕ)
    (T : List Sym) (ha : 1 ≤ a) (hav : a = vv x 1) (hnu : 2 ≤ nuV x)
    (hcy : y.card = x.card) (hcy' : y'.card = x.card)
    (hs : (sym x).rotate r = dk (bb a) ++ [.free, .free, .free] ++ T)
    (hy : (sym y).rotate r = [.free] ++ dk (bb (a - 1)) ++ [.free] ++ var3 false ++ T)
    (hy' : (sym y').rotate r = [.free] ++ dk (bb (a - 1)) ++ [.free] ++ var3 true ++ T) :
    0 < x.card ∧ v1 y = 1 ∧ v1 y' = 1 ∧ psiX y' = psiX y ∧ 2 ≤ nuV y ∧ ∃ q, Rm y q ∧ S1 y y' q ∧
      (2 ≤ a → V23 y ∧ V23 y' ∧ (cnt1 y = 1 ∨
        (cnt1 y = 2 ∧ Rm y (q - 3) ∧ S1 y (sw (q - 3) y) (q - 3) ∧
          Train (sw (q - 3) y) (q - 2) ∧ cnt1 (sw (q - 3) y) = 2 ∧
          (sw (q - 3) y).card = x.card ∧ v1 (sw (q - 3) y) = 1 ∧ sw (q - 3) y ≠ y'))) := by
  have hx2 : 2 * x.card < n := by omega
  have hy2 : 2 * y.card < n := by omega
  have hgT : Good T := by
    have hh := good_tail x hx2 r (dk (bb a)) (.free :: .free :: T) (good_dk _ (dyck_bb a))
      (by simpa [List.append_assoc] using hs)
    simpa using hh
  set A : List Sym := [.free] ++ dk (bb (a - 1)) ++ [.free] with hA
  have hAl : A.length = 2 * a := by rw [hA]; simp [bb, dk]; omega
  have hyA : (sym y).rotate r = A ++ ([.one, .zero, .free] ++ T) := by
    rw [hy, hA]; simp [var3]
  have hyA' : (sym y').rotate r = A ++ ([.free, .one, .zero] ++ T) := by
    rw [hy', hA]; simp [var3]
  have hlen : A.length + 3 + T.length = n := by
    have := congrArg List.length hyA; simp at this; omega
  have hn5 : 5 ≤ n := by omega
  set q : Fin n := ((r + A.length : ℕ) : Fin n) with hq
  obtain ⟨y0, y1, y2, y2f⟩ : q ∈ y ∧ q + 1 ∉ y ∧ q + 2 ∉ y ∧ q + 2 ∉ fac y :=
    open_of_string y r A T hyA
  have hsw := sym_sw_at y hy2 hn5 r A T hyA
  have hy'eq : y' = sw q y := sym_injective (List.rotate_injective r (hyA'.trans hsw.symm))
  have B0y := (slow_open y hy2 q y0 y1 y2 y2f).2
  have hR : Rm y q := by
    refine ⟨B0y, fun hb => ?_⟩
    rcases slowBlock_matched hb hy2 0 (by norm_num) with h | h
    · exact y2 (by simpa using h)
    · exact y2f (by simpa using h)
  have hQ := Q_mountain_split x y hx2 r a T false ha hs hy
  have hQ' := Q_mountain_split x y' hx2 r a T true ha hs hy'
  have hQyy' : ∀ s, Q s (MMN.word y') = Q s (MMN.word y) := fun s => by
    have := hQ s; have := hQ' s; omega
  have hgyy' : ∀ s, gap (MMN.word y') s = gap (MMN.word y) s := fun s => by
    simp only [gap, hQyy']
  have hv1 : v1 y = 1 := v1_eq_one y hy2 (cnt1_one_block y hy2 q B0y)
  have hv1' : v1 y' = 1 := by
    have : v1 y' = v1 y := by simp only [v1, nu, hQyy']; rfl
    omega
  have q0 := hQ 0
  rw [if_pos (Nat.zero_le _), if_pos le_rfl] at q0
  have hnuy : 2 ≤ nuV y := by
    have : nuV x = Q 0 (MMN.word x) - Q 1 (MMN.word x) := rfl
    show 2 ≤ Q 0 (MMN.word y) - Q 1 (MMN.word y)
    have q1 := hQ 1
    rw [if_neg (by omega : ¬ 1 ≤ 0)] at q1
    split_ifs at q1 <;> omega
  refine ⟨hcy ▸ Finset.card_pos.mpr ⟨q, y0⟩, hv1, hv1',
    psi_eq_of_Q_eq _ _ (by simp [MMN.word]) hQyy', hnuy, q, hR, ⟨y0, y1, y2, y2f, hy'eq⟩, ?_⟩
  intro ha2
  have hne : x.Nonempty := by
    rw [← Finset.card_pos, ← hcy]; exact Finset.card_pos.mpr ⟨q, y0⟩
  have hlow := gap_low x hx2 hne
  rw [← hav] at hlow
  have gx0 : nuV x = Q 0 (MMN.word x) - Q 1 (MMN.word x) := rfl
  have gxa := hlow (a - 1) (by omega)
  have gx1 := hlow 1 (by omega)
  have qa := hQ a
  rw [if_neg (by omega : ¬ a ≤ a - 1), if_neg (by omega : ¬ a ≤ 0)] at qa
  have qa1 := hQ (a - 1)
  rw [if_pos le_rfl, if_neg (by omega : ¬ a - 1 ≤ 0)] at qa1
  have q1 := hQ 1
  rw [if_pos (by omega : 1 ≤ a - 1), if_neg (by omega : ¬ 1 ≤ 0)] at q1
  unfold gap at gxa gx1
  simp only [zero_add] at gxa gx1
  rw [show a - 1 + 1 = a by omega] at gxa
  have gy0 : gap (MMN.word y) 0 = nuV x + 1 := by
    simp only [gap, zero_add]; omega
  have gya : gap (MMN.word y) (a - 1) + 2 = gap (MMN.word y) 0 := by
    rw [gy0]; simp only [gap]; rw [show a - 1 + 1 = a by omega]
    omega
  have V : V23 y := V23_of_gap y (by omega) (a - 1) (by omega) gya
  have V' : V23 y' := V23_of_gap y' (by rw [hgyy']; omega) (a - 1) (by omega)
    (by rw [hgyy', hgyy']; exact gya)
  refine ⟨V, V', ?_⟩
  rcases Nat.lt_or_ge 2 a with ha3 | ha2'
  · left
    have q2 := hQ 2
    rw [if_pos (by omega : 2 ≤ a - 1), if_neg (by omega : ¬ 2 ≤ 0)] at q2
    simp only [Nat.reduceAdd] at gx1
    rw [cnt1_eq_gap]; simp only [gap, zero_add, Nat.reduceAdd]
    omega
  · right
    have ha2e : a = 2 := by omega
    have q2 := hQ 2
    rw [if_neg (by omega : ¬ 2 ≤ a - 1), if_neg (by omega : ¬ 2 ≤ 0)] at q2
    simp only [Nat.reduceAdd] at gx1
    have hc2 : cnt1 y = 2 := by
      rw [cnt1_eq_gap]; simp only [gap, zero_add, Nat.reduceAdd]; omega
    have hyP : (sym y).rotate r =
        [.free] ++ ([.one, .zero, .free] ++ ([.one, .zero, .free] ++ T)) := by
      rw [hyA, hA, ha2e]; simp [bb, dk]
    obtain ⟨-, hRp, hSp, hTp, -, cs2, hQp⟩ :=
      pair_data y hy2 hn5 r [.free] T good_free hgT hyP _ rfl
    have hp3 : q - 3 = ((r + [Sym.free].length : ℕ) : Fin n) := by
      rw [hq, hAl, ha2e]; simp only [List.length_singleton]; push_cast; ring
    have hp2 : q - 2 = ((r + [Sym.free].length : ℕ) : Fin n) + 1 := by
      rw [hq, hAl, ha2e]; simp only [List.length_singleton]; push_cast; ring
    rw [hp3, hp2]
    have hs2 : 2 * (sw ((r + [Sym.free].length : ℕ) : Fin n) y).card < n := by
      rw [card_sw]; exact hy2
    refine ⟨hc2, hRp, hSp, hTp, ?_, by rw [card_sw, hcy], v1_eq_one _ hs2 (by omega), ?_⟩
    · have : cnt1 (sw ((r + [Sym.free].length : ℕ) : Fin n) y) = cnt1 y := by
        simp only [cnt1, hQp]
      omega
    · intro he
      have h1 := sym_sw_at y hy2 hn5 r [.free] _ hyP
      rw [he, hyA', hA, ha2e] at h1
      simp [bb, dk] at h1
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem rel24_data (hN : N8In) (i : ℕ) (hi : i = 2 ∨ i = 4) (x y y' : Finset (Fin n))
    (hn : 2 * x.card + 3 ≤ n) (h : Rel i false 0 x y) (h' : Rel i true 0 x y') :
    y.card = x.card ∧ y'.card = x.card ∧ 0 < x.card ∧ v1 y = 1 ∧ v1 y' = 1 ∧ psiX y' = psiX y ∧
      2 ≤ nuV y ∧ ∃ q, Rm y q ∧ S1 y y' q ∧
        (psiX y = psiX x ∨
          (Succ x.card (psiX y) (psiX x) ∧ V23 y ∧ V23 y' ∧
            (cnt1 y = 1 ∨
              (cnt1 y = 2 ∧ Rm y (q - 3) ∧ S1 y (sw (q - 3) y) (q - 3) ∧
                Train (sw (q - 3) y) (q - 2) ∧ cnt1 (sw (q - 3) y) = 2 ∧
                (sw (q - 3) y).card = x.card ∧ v1 (sw (q - 3) y) = 1 ∧ sw (q - 3) y ≠ y')))) := by
  rcases hi with rfl | rfl
  · have hcy := rule_card 2 false 0 x y hn h
    have hcy' := rule_card 2 true 0 x y' hn h'
    obtain ⟨r, a, t, hx, hy⟩ := h
    obtain ⟨r', a', t', hx', hy'⟩ := h'
    have hψ := part2 false 0 x y hn r a t hx hy
    obtain ⟨hr, ha, hs, hp, hv, hav, hev⟩ := hx
    obtain ⟨hr', ha', hs', hp', -, hav', -⟩ := hx'
    have haa : a = a' := hav.trans hav'.symm
    clear hav'
    subst haa
    have hS : (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: t := by
      simpa [dk_bb_pos a ha, F, List.append_assoc] using hs
    have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: .free :: .free :: t' := by
      simpa [dk_bb_pos a ha, F, List.append_assoc] using hs'
    obtain ⟨j, -, hj, hpj⟩ := hp
    obtain ⟨j', -, hj', hpj'⟩ := hp'
    have hrr := mountain_anchor x 0 r r' a _ _ hr hr' hS hS' j j' hj hj' hpj hpj'
    subst r'
    have htt : t = t' := by simpa using List.append_cancel_left (hS.symm.trans hS')
    subst t'
    obtain ⟨hk, hv1, hv1', hψ', hnu, q, hR, hS1, hdat⟩ := mountain_data x y y' hn r a t ha hav hv
      hcy hcy'
      (by simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
        List.append_assoc] using hs)
      (by simpa only [img2, dk_bb, List.append_assoc] using hy)
      (by simpa only [img2, dk_bb, List.append_assoc] using hy')
    obtain ⟨V, V', hc⟩ := hdat (by omega)
    exact ⟨hcy, hcy', hk, hv1, hv1', hψ', hnu, q, hR, hS1, Or.inr ⟨hψ, V, V', hc⟩⟩
  · have hcy := rule_card 4 false 0 x y hn h
    have hcy' := rule_card 4 true 0 x y' hn h'
    obtain ⟨r, a, c, t, hx, hy⟩ := h
    obtain ⟨r', a', c', t', hx', hy'⟩ := h'
    have hψ := part4 false 0 x y hn r a c t hx hy
    obtain ⟨hr, ha, hs, hp, hv, hav, hodd, -⟩ := hx
    obtain ⟨hr', ha', hs', hp', -, hav', -⟩ := hx'
    have haa : a = a' := hav.trans hav'.symm
    clear hav'
    subst haa
    have hS : (sym x).rotate r = dk (bb a) ++ .free :: .free :: .free :: (F c ++ t) := by
      simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
        List.append_assoc, List.cons_append, List.nil_append] using hs
    have hS' : (sym x).rotate r' = dk (bb a) ++ .free :: .free :: .free :: (F c' ++ t') := by
      simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
        List.append_assoc, List.cons_append, List.nil_append] using hs'
    obtain ⟨j, -, hj, hpj⟩ := hp
    obtain ⟨j', -, hj', hpj'⟩ := hp'
    have hrr := mountain_anchor x 0 r r' a _ _ hr hr' hS hS' j j' (by omega) (by omega) hpj hpj'
    subst r'
    have htt : F c ++ t = F c' ++ t' := by simpa using List.append_cancel_left (hS.symm.trans hS')
    obtain ⟨hk, hv1, hv1', hψ', hnu, q, hR, hS1, hdat⟩ := mountain_data x y y' hn r a (F c ++ t)
      ha hav hv hcy hcy'
      (by simpa only [dk_bb_pos a ha, F, List.replicate_succ, List.replicate_zero,
        List.append_assoc] using hs)
      (by simpa only [img4, dk_bb, List.append_assoc] using hy)
      (by rw [htt]; simpa only [img4, dk_bb, List.append_assoc] using hy')
    refine ⟨hcy, hcy', hk, hv1, hv1', hψ', hnu, q, hR, hS1, ?_⟩
    rcases Nat.lt_or_ge a 2 with ha1 | ha3
    · exact Or.inl (hψ.2 (by omega))
    · obtain ⟨V, V', hc⟩ := hdat ha3
      exact Or.inr ⟨hψ.1 (by omega), V, V', hc⟩
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Disj Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem nat_cast_ne (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    (i : Fin n) ≠ (j : Fin n) := by
  simpa using cast_ne 0 i j hi hj hij
theorem partner_core (z z'' : Finset (Fin n)) (hz2 : 2 * z.card < n) (r : ℕ) (P R : List Sym)
    (d : ℕ) (hs : (sym z).rotate r = P ++ ([.one, .zero] ++ F d ++ [.free, .one, .zero, .free] ++ R))
    (h0 : ((r + P.length : ℕ) : Fin n) = 0) (hS : S1 z (sw 0 z) 0) (s : Fin n) (hs0 : s ≠ 0)
    (hRs : Rm z s) (hP : PState z z'' s) (hcz : cnt1 z = 2) (hc : cnt1 z'' = 2) (L : Fin n)
    (hT : Train z'' L) : P.length + R.length = 0 := by
  have hlen : P.length + d + 6 + R.length = n := by
    have := congrArg List.length hs; simp [F] at this; omega
  have hn5 : 5 ≤ n := by omega
  set k : Fin n := ((d + 3 : ℕ) : Fin n) with hk
  have kv : ∀ i : ℕ, k + (i : Fin n) = ((d + 3 + i : ℕ) : Fin n) := by
    intro i; rw [hk]; push_cast; ring
  have hs' : (sym z).rotate r =
      (P ++ ([.one, .zero] ++ F d)) ++ ([.free, .one, .zero, .free] ++ R) := by
    rw [hs]; simp [List.append_assoc]
  have base : ((r + (P ++ ([Sym.one, .zero] ++ F d)).length : ℕ) : Fin n) = k - 1 := by
    have e : (P ++ ([Sym.one, .zero] ++ F d)).length = P.length + (d + 2) := by
      simp [F] <;> omega
    rw [e, ← add_assoc, Nat.cast_add, h0, zero_add, hk]; push_cast; ring
  have rq := fun (i : ℕ) (hi : i < ([Sym.free, .one, .zero, .free] ++ R).length) =>
    read_after z r _ _ hs' i hi
  simp only [base] at rq
  have zm : symAt z (k - 1) = .free := by simpa using rq 0 (by simp)
  have z0 : symAt z k = .one := by
    have := rq 1 (by simp)
    rw [show k - 1 + ((1 : ℕ) : Fin n) = k by push_cast; ring] at this
    simpa using this
  have z1 : symAt z (k + 1) = .zero := by
    have := rq 2 (by simp)
    rw [show k - 1 + ((2 : ℕ) : Fin n) = k + 1 by push_cast; ring] at this
    simpa using this
  have z2 : symAt z (k + 2) = .free := by
    have := rq 3 (by simp)
    rw [show k - 1 + ((3 : ℕ) : Fin n) = k + 2 by push_cast; ring] at this
    simpa using this
  have hk0 : k ∈ z := one_of_symAt z0
  have hk1 : k + 1 ∉ z := (zero_of_symAt z1).1
  have hk2 : k + 2 ∉ z ∧ k + 2 ∉ fac z := free_of_symAt z2
  have hkm : k - 1 ∉ z ∧ k - 1 ∉ fac z := free_of_symAt zm
  have Bk : SlowBlock z 1 k := slow_after_free z hz2 k hkm.1 hkm.2 hk0 hk1
  obtain ⟨h0z, h1z, h2z, h2fz, -⟩ := hS
  have B0 := (slow_open z hz2 0 h0z h1z h2z h2fz).2
  have nk : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → (i : Fin n) ≠ k + (j : Fin n) := by
    intro i hi j hj; rw [kv]; exact nat_cast_ne i (d + 3 + j) (by omega) (by omega) (by omega)
  have n0k : (0 : Fin n) ≠ k := by simpa using nk 0 (by omega) 0 (by omega)
  have hsk : s = k := by
    by_contra hne
    have := cnt1_three z hz2 0 k s B0 Bk hRs.1 n0k (Ne.symm hs0) (Ne.symm hne)
    omega
  subst hsk
  have hz'' : z'' = sw k z := by
    rcases hP with ⟨-, -, -, -, h⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩
    · exact h
    · exact (h hk0).elim
    · exact (hk2.1 h).elim
  subst hz''
  have hs2 : 2 * (sw k z).card < n := by rw [card_sw]; exact hz2
  have hf := fac_sw_open z hz2 hn5 k hk0 hk1 hk2.1 hk2.2
  have e11 : k + 1 + 1 = k + 2 := by ring
  have far : ∀ i : ℕ, i < 3 → ((i : Fin n) ∈ sw k z ↔ (i : Fin n) ∈ z) ∧
      ((i : Fin n) ∈ fac (sw k z) ↔ (i : Fin n) ∈ fac z) := by
    intro i hi
    have a := nk i hi 0 (by omega)
    have b := nk i hi 1 (by omega)
    have c := nk i hi 2 (by omega)
    simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at a b c
    rw [hf, mem_sw, mem_sw, e11, Equiv.swap_apply_of_ne_of_ne a b,
      Equiv.swap_apply_of_ne_of_ne b c]
    simp
  have f0 := far 0 (by omega)
  have f1 := far 1 (by omega)
  have f2 := far 2 (by omega)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at f0 f1 f2
  have B0'' := (slow_open (sw k z) hs2 0 (f0.1.mpr h0z) (by rw [zero_add, f1.1]; simpa using h1z)
    (by rw [zero_add, f2.1]; simpa using h2z) (by rw [zero_add, f2.2]; simpa using h2fz)).2
  obtain ⟨n0, n1, n2⟩ := symAt_sw_near z hz2 hn5 k hk0 hk1 hk2.1 hk2.2
  have B1'' := slow_after_free (sw k z) hs2 (k + 1)
    (by rw [add_sub_cancel_right]; exact (free_of_symAt n0).1)
    (by rw [add_sub_cancel_right]; exact (free_of_symAt n0).2) (one_of_symAt n1)
    (by rw [e11]; exact (zero_of_symAt n2).1)
  have n01 : (0 : Fin n) ≠ k + 1 := by simpa using nk 0 (by omega) 1 (by omega)
  have only : ∀ b, SlowBlock (sw k z) 1 b → b = 0 ∨ b = k + 1 := by
    intro b hb
    by_contra hne
    push Not at hne
    have := cnt1_three (sw k z) hs2 0 (k + 1) b B0'' B1'' hb n01 (Ne.symm hne.1) (Ne.symm hne.2)
    omega
  obtain ⟨hL, hL2, -⟩ := hT
  have dL : L ≠ L + 2 := by simpa using shift_ne hn5 L 0 2 (by omega) (by omega) (by omega)
  rcases only L hL with rfl | rfl <;> rcases only _ hL2 with h | h
  · exact (dL h.symm).elim
  · exfalso
    have h2 : ((2 : ℕ) : Fin n) = ((d + 3 + 1 : ℕ) : Fin n) := by rw [← kv]; simpa using h
    exact nat_cast_ne 2 (d + 3 + 1) (by omega) (by omega) (by omega) h2
  · rw [show k + 1 + 2 = k + ((3 : ℕ) : Fin n) by push_cast; ring, kv] at h
    have hv := congrArg Fin.val h
    rw [Fin.val_natCast, Fin.val_zero] at hv
    rcases Nat.lt_or_ge (d + 3 + 3) n with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at hv; omega
    · omega
  · exact (dL h.symm).elim
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Final Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
def W10 (z : Finset (Fin n)) : Prop :=
  ∃ r u c t, pat5 0 z r u 1 c [true, false] t
theorem plt_irrefl (A : List ℕ) : ¬ PLT A A := List.lt_irrefl A
theorem plt_trans {A B C : List ℕ} (h1 : PLT A B) (h2 : PLT B C) : PLT A C :=
  List.lt_trans h1 h2
theorem plt_of_gap2 {k : ℕ} {A B : List ℕ} (h : Gap2 k A B) : PLT A B := by
  obtain ⟨r, -, h1, h2⟩ := h
  exact plt_trans h1 h2
theorem succ_gap {k : ℕ} {A P B : List ℕ} (hs : Succ k A P) (hg : Gap2 k A B) : PLT P B := by
  obtain ⟨r, hr, h1, h2⟩ := hg
  have htr : PLT P B ∨ P = B ∨ PLT B P := by
    rcases lt_trichotomy P B with h | h | h <;> simp_all [PLT]
  rcases htr with h | rfl | h
  · exact h
  · exact (hs.2 r hr ⟨h1, h2⟩).elim
  · exact (hs.2 r hr ⟨h1, plt_trans h2 h⟩).elim
theorem hit_good0 (z : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (hpos : 0 < z.card)
    (hv : v1 z = 1) (P0 : List ℕ)
    (hP : psiX z = P0 ∨ (Succ z.card (psiX z) P0 ∧ V23 z)) (hW : psiX z ≠ P0 → ¬ W10 z)
    (hz : Pat 1 0 z ∨ Pat 5 0 z ∨ Pat 6 0 z ∨ Pat 7 0 z ∨ Pat 8 0 z) : Good0 0 P0 z := by
  have hvv : vv z 1 = 1 := by
    rw [vv_one_of_nonempty z (by omega) (Finset.card_pos.mp hpos)]; exact hv
  have hV : psiX z ≠ P0 → V23 z := fun hne => by
    rcases hP with h | ⟨-, h⟩
    · exact (hne h).elim
    · exact h
  have fin : ∀ w : Finset (Fin n), PLT (psiX z) (psiX w) → (psiX z ≠ P0 → Gap2 z.card (psiX z) (psiX w)) →
      PLT P0 (psiX w) := by
    intro w h1 h2
    rcases hP with h | ⟨hs, -⟩
    · exact h ▸ h1
    · exact succ_gap hs (h2 (fun h => plt_irrefl _ (h ▸ hs.1)))
  rcases hz with h | h | h | h | h
  · obtain ⟨w, hw⟩ := rule_exists 1 false 0 z hn h
    refine ⟨1, Or.inl rfl, w, hw, ?_⟩
    obtain ⟨r, u, hx, hy⟩ := hw
    have hp := part1 0 z w hn r u hx hy
    exact fin w hp.1 (fun hne => hp.2 (hV hne))
  · obtain ⟨w, hw⟩ := rule_exists 5 false 0 z hn h
    refine ⟨5, by omega, w, hw, ?_⟩
    obtain ⟨r, u, a, c, w', t, hx, hy⟩ := hw
    have hp := part5 0 z w hn r u a c w' t hx hy
    refine fin w hp.1 (fun hne => hp.2 ⟨by have := hx.2.2.2.2.2.2.2.1; omega, hV hne, ?_⟩)
    rintro rfl
    have ha : a = 1 := by have := hx.2.2.2.2.2.2.2.1; omega
    subst ha
    exact hW hne ⟨r, u, c, t, hx⟩
  · obtain ⟨w, hw⟩ := rule_exists 6 false 0 z hn h
    exact ⟨6, by omega, w, hw, fin w (plt_of_gap2 (part678 6 (by omega) 0 z w hn hw))
      (fun _ => part678 6 (by omega) 0 z w hn hw)⟩
  · obtain ⟨w, hw⟩ := rule_exists 7 false 0 z hn h
    exact ⟨7, by omega, w, hw, fin w (plt_of_gap2 (part678 7 (by omega) 0 z w hn hw))
      (fun _ => part678 7 (by omega) 0 z w hn hw)⟩
  · obtain ⟨w, hw⟩ := rule_exists 8 false 0 z hn h
    exact ⟨8, by omega, w, hw, fin w (plt_of_gap2 (part678 8 (by omega) 0 z w hn hw))
      (fun _ => part678 8 (by omega) 0 z w hn hw)⟩
theorem not_w10_of_pat1 (z : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (h : Pat 1 0 z) :
    ¬ W10 z := by
  rintro ⟨r, u, c, t, h5⟩
  have := MMN.Disj.dom_disjoint 1 5 0 z hn h ⟨r, u, 1, c, [true, false], t, h5⟩
  omega
theorem cnt1_two (z : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (hS : S1 z (sw 0 z) 0)
    (hz : Pat 9 0 z ∨ W10 z) : 2 ≤ cnt1 z := by
  have hz2 : 2 * z.card < n := by omega
  obtain ⟨h0, h1, h2, h2f, -⟩ := hS
  have hB0 := (slow_open z hz2 0 h0 h1 h2 h2f).2
  have fin : ∀ r m k : ℕ, ∀ A B : List Sym, (sym z).rotate r = A ++ ([.free, .one, .zero] ++ B) →
      ((r + m : ℕ) : Fin n) = 0 → m + (k - 1) = A.length → 1 ≤ k → k < n → 2 ≤ cnt1 z := by
    intro r m k A B hs hm hk hk1 hkn
    have g0 := sym_read_app z r m A _ hs hm (k - 1) 0 (by omega) (by simp)
    have g1 := sym_read_app z r m A _ hs hm k 1 (by omega) (by simp)
    have g2 := sym_read_app z r m A _ hs hm (k + 1) 2 (by omega) (by simp)
    simp only [List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2
    have ek : ((k - 1 : ℕ) : Fin n) = (k : Fin n) - 1 := by
      rw [Nat.cast_sub hk1]; simp
    rw [ek] at g0
    push_cast at g2
    have hb := slow_after_free z hz2 (k : Fin n) (free_of_symAt g0).1 (free_of_symAt g0).2
      (one_of_symAt g1) (zero_of_symAt g2).1
    refine cnt1_two_blocks z hz2 0 (k : Fin n) hB0 hb (fun h => ?_)
    have := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt hkn] at this
    omega
  have hlen : ∀ r : ℕ, ((sym z).rotate r).length = n := fun r => by simp
  rcases hz with ⟨r, u, c, e, hr, hu, hs, ⟨j, hj1, hj2, hjp⟩, -, -⟩ | ⟨r, u, c, t, hr, hu, -, hs,
    ⟨j, hj1, hj2, hjp⟩, -⟩
  · have hj : j = u.length := by omega
    subst hj
    have hs' : (sym z).rotate r = (dk u ++ [.one, .zero] ++ F c ++ [.free, .free]) ++
        ([.free, .one, .zero] ++ (F e ++ [.free])) := by
      rw [hs]; simp only [show F 3 = [.free, .free, .free] from rfl, List.append_assoc,
        List.cons_append, List.nil_append]
    have hl := hlen r
    rw [hs'] at hl
    simp [F] at hl
    exact fin r u.length (5 + c) _ _ hs' hjp (by simp [F, dk]; omega) (by omega) (by simp [dk] at hl; omega)
  · have hj : j = u.length := by omega
    subst hj
    have hs' : (sym z).rotate r = (dk u ++ [.one, .zero] ++ F c) ++
        ([.free, .one, .zero] ++ ([.free] ++ t)) := by
      rw [hs]; simp only [O, Z, Nat.sub_self, List.replicate_zero, List.append_nil,
        show dk [true, false] = [.one, .zero] from rfl, List.append_assoc, List.cons_append,
        List.nil_append]
    have hl := hlen r
    rw [hs'] at hl
    simp [F] at hl
    exact fin r u.length (3 + c) _ _ hs' hjp (by simp [F, dk]; omega) (by omega) (by simp [dk] at hl; omega)
theorem hit_partner_false (hN : N8In) (z z'' : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n)
    (hz : Pat 9 0 z ∨ W10 z) (hV : V23 z) (hS : S1 z (sw 0 z) 0) (s : Fin n) (hs : s ≠ 0)
    (hRs : Rm z s) (hP : PState z z'' s) (hcz : cnt1 z = 2) (hc : cnt1 z'' = 2)
    (hcard : z''.card = z.card) (L : Fin n) (hT : Train z'' L) : False := by
  have hz2 : 2 * z.card < n := by omega
  rcases hz with ⟨r, u, c, e, hr, hu, hs9, ⟨j, hj1, hj2, hjp⟩, -, -⟩ |
    ⟨r, u, c, t, hr, hu, -, hs5, ⟨j, hj1, hj2, hjp⟩, -⟩
  · have hj : j = u.length := by omega
    subst hj
    have hs' : (sym z).rotate r =
        dk u ++ ([.one, .zero] ++ F (c + 2) ++ [.free, .one, .zero, .free] ++ F e) := by
      rw [hs9]
      simp only [F, List.replicate_add, List.append_assoc]
      simp [List.replicate_succ']
      rw [← List.replicate_succ', List.replicate_succ]
    have h := partner_core z z'' hz2 r (dk u) (F e) (c + 2) hs' (by simpa [dk_length] using hjp)
      hS s hs hRs hP hcz hc L hT
    simp only [dk_length] at h
    exact hu.2 (List.length_eq_zero_iff.mp (by omega))
  · have hj : j = u.length := by omega
    subst hj
    have hs' : (sym z).rotate r =
        dk u ++ ([.one, .zero] ++ F c ++ [.free, .one, .zero, .free] ++ t) := by
      rw [hs5]; simp [O, Z, dk]
    have h := partner_core z z'' hz2 r (dk u) t c hs' (by simpa [dk_length] using hjp)
      hS s hs hRs hP hcz hc L hT
    simp only [dk_length] at h
    have hu0 : u = [] := List.length_eq_zero_iff.mp (by omega)
    have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst hu0 ht0
    have hg : Good ([Sym.one, .zero] ++ F c ++ [.free, .one, .zero, .free]) :=
      good_append _ _ (good_append _ _ good_ten (good_F c)) ((good_free_cons _).mpr
        (good_append _ _ good_ten good_free))
    have hs'' : (sym z).rotate r = [Sym.one, .zero] ++ F c ++ [.free, .one, .zero, .free] := by
      simpa using hs'
    have hQ : ∀ s, Q s (MMN.word z) = (1 - s) + (1 - s) := fun s => by
      rw [Q_of_symbols z r _ hs'' hg (by simp) s]
      simp
    have h3 := hV.1
    have : nuV z = Q 0 (MMN.word z) - Q 1 (MMN.word z) := rfl
    rw [hQ, hQ] at this
    omega
theorem hit_self_false (z : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (hv : v1 z = 1)
    (hS : S1 z (sw 0 z) 0) (hz : Pat 4 0 z ∨ Pat 9 0 z) (hc : cnt1 (sw 0 z) = 2) (L : Fin n)
    (hT : Train (sw 0 z) L) : False := by
  have hz2 : 2 * z.card < n := by omega
  have hpos : 0 < z.card := Finset.card_pos.mpr ⟨0, hS.1⟩
  have hn5 : 5 ≤ n := by omega
  have hvv : vv z 1 = 1 := by
    rw [vv_one_of_nonempty z hz2 ⟨0, hS.1⟩]; exact hv
  have h3 : symAt z ((3 : ℕ) : Fin n) = .free := by
    rcases hz with ⟨r, a, c, t, hr, -, hs, ⟨j, hj1, hj2, hjp⟩, -, hav, -, -⟩ |
      ⟨r, u, c, e, hr, hu, hs, ⟨j, hj1, hj2, hjp⟩, -, -⟩
    · have ha : a = 1 := by omega
      subst ha
      have hj : j = 0 := by omega
      subst hj
      have hs' : (sym z).rotate r = [.one, .zero, .free] ++ ([.free, .free] ++ F c ++ t) := by
        rw [hs]; simp only [O, Z, Nat.sub_self, List.replicate_zero, List.append_nil,
          show F 3 = [.free, .free, .free] from rfl, List.append_assoc, List.cons_append,
          List.nil_append]
      have := sym_read_app z r 0 _ _ hs' hjp 3 0 (by simp) (by simp)
      simpa using this
    · have hj : j = u.length := by omega
      subst hj
      have hF : F c ++ F 3 = [.free, .free] ++ F (c + 1) := by
        simp only [F, ← List.replicate_add]
        rw [show c + 3 = 2 + (c + 1) by omega, List.replicate_add]; rfl
      have hs' : (sym z).rotate r = (dk u ++ [.one, .zero, .free]) ++
          ([.free] ++ F (c + 1) ++ [.one, .zero] ++ F e ++ [.free]) := by
        rw [hs]
        simp only [List.append_assoc]
        rw [← List.append_assoc (F c) (F 3), hF]
        simp
      have := sym_read_app z r u.length _ _ hs' hjp 3 0 (by simp [dk]) (by simp)
      simpa using this
  have h3' := free_of_symAt h3
  simp only [Nat.cast_ofNat] at h3'
  obtain ⟨a0, a0f, a3, a3f, hB1⟩ := sw_zero_facts z hz2 hn5 hS h3'.1 h3'.2
  obtain ⟨hbL, hbR, hor⟩ := hT
  have hz' : 2 * (sw 0 z).card < n := by rw [card_sw]; exact hz2
  have nL : L ≠ 1 := by
    rintro rfl
    rw [show (1 : Fin n) + 2 = 3 by ring] at hor
    rcases hor with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩
    · exact a3 h
    · exact a3f h
  have nR : L + 2 ≠ 1 := by
    intro h
    have e : L + 1 = 0 := by rw [show L + 1 = L + 2 - 1 by ring, h]; ring
    rw [e] at hor
    rcases hor with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩
    · exact a0f h
    · exact a0 h
  have := cnt1_three (sw 0 z) hz' L (L + 2) 1 hbL hbR hB1
    (by simpa using shift_ne hn5 L 0 2 (by omega) (by omega) (by omega)) nL nR
  omega
end MMN.O23
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Final Finset Fin.CommRing
theorem O3_of (hN : N8In) : O3 := by
  intro n _ x y hn h
  obtain ⟨hcy, hk, hv, hψ, hnu, -, q, hR, hS, hT, hcT, hcardT, hvT⟩ := rel9_data hN x y hn h
  have hy : 2 * y.card < n := by omega
  obtain ⟨t, -, hSt⟩ := push_hit hN y (sw q y) hy (by omega) (by omega) hv q hR hS 0
  obtain ⟨L, hL⟩ := train_all hN (sw q y) (by omega) (by omega) (by omega) hvT (by omega) (q + 1) hT t
  obtain ⟨hcz, hψz, -, hvz, hnuz, -, -⟩ := inv_iter y hy t
  obtain ⟨-, -, hcTt, -, -, -, -⟩ := inv_iter (sw q y) (by omega) t
  have hz' : fac^[t] (sw q y) = sw 0 (fac^[t] y) := hSt.2.2.2.2
  rw [hz'] at hL hcTt
  have hnz : 2 * (fac^[t] y).card + 3 ≤ n := by omega
  have hb : psiX (fac^[t] y) = psiX x := hψz.trans hψ
  have hG := fun hz => hit_good0 _ hnz (by omega) (hvz.trans hv) (psiX x) (Or.inl hb) (fun h => (h hb).elim) hz
  refine ⟨t, ?_⟩
  rcases hit_cover _ _ hnz (by omega) (hvz.trans hv) (hnuz ▸ hnu) hSt with ⟨h4, -⟩ | h5 | h6 | h7 | h8 | h9
  · exact (hit_self_false _ hnz (hvz.trans hv) (hz' ▸ hSt) (Or.inl h4) (hcTt.trans hcT) L hL).elim
  · exact hG (Or.inr (Or.inl h5))
  · exact hG (Or.inr (Or.inr (Or.inl h6)))
  · exact hG (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  · exact hG (Or.inr (Or.inr (Or.inr (Or.inr h8))))
  · exact (hit_self_false _ hnz (hvz.trans hv) (hz' ▸ hSt) (Or.inr h9) (hcTt.trans hcT) L hL).elim
theorem O2_of (hN : N8In) (hO3 : O3) : O2 := by
  intro n _ i x y y' hn hi h h'
  obtain ⟨hcy, hcy', hk, hv, hv', hψ', hnu, q, hR, hS, hcase⟩ := rel24_data hN i hi x y y' hn h h'
  have hy : 2 * y.card < n := by omega
  have hy' : 2 * y'.card < n := by omega
  obtain ⟨t, -, hSt⟩ := push_hit hN y y' hy (by omega) (by omega) hv q hR hS 0
  obtain ⟨hcz, hψz, hc1z, hvz, hnuz, hVz, -⟩ := inv_iter y hy t
  obtain ⟨hcz', hψz', -, hvz', -, hVz', -⟩ := inv_iter y' hy' t
  have hz' : fac^[t] y' = sw 0 (fac^[t] y) := hSt.2.2.2.2
  have hnz : 2 * (fac^[t] y).card + 3 ≤ n := by omega
  have hnz' : 2 * (fac^[t] y').card + 3 ≤ n := by omega
  have hex : psiX y ≠ psiX x → ¬ (Pat 9 0 (fac^[t] y) ∨ W10 (fac^[t] y)) := by
    intro hne hz
    rcases hcase with he | ⟨-, hVy, -, h1 | ⟨h2, hRp, hSp, hTp, hcp, hcardp, hvp, hnep⟩⟩
    · exact hne he
    · have := cnt1_two _ hnz (hz' ▸ hSt) hz
      omega
    · obtain ⟨s, hRs, hPs⟩ := push_all hN y (sw (q - 3) y) hy (by omega) (by omega) hv (q - 3)
        hRp hSp t
      obtain ⟨L, hL⟩ := train_all hN (sw (q - 3) y) (by omega) (by omega) (by omega) hvp (by omega) (q - 2)
        hTp t
      obtain ⟨hcpt, -, hc1p, -, -, -, -⟩ := inv_iter (sw (q - 3) y) (by omega) t
      have hs0 : s ≠ 0 := by
        rintro rfl
        have h1 : fac^[t] (sw (q - 3) y) = sw 0 (fac^[t] y) := by
          rcases hPs with hP | hP | hP
          · exact hP.2.2.2.2
          · exact (hP.1 hSt.1).elim
          · exact (hSt.2.2.1 hP.2.2.1).elim
        exact hnep (iter_fac_inj (by omega) hy' t (h1.trans hz'.symm))
      exact hit_partner_false hN _ _ hnz hz (hVz.mpr hVy) (hz' ▸ hSt) s hs0 hRs hPs (hc1z.trans h2)
        (hc1p.trans hcp) (by omega) L hL
  have hP : psiX (fac^[t] y) = psiX x ∨
      (Succ (fac^[t] y).card (psiX (fac^[t] y)) (psiX x) ∧ V23 (fac^[t] y)) := by
    rcases hcase with he | ⟨hs, hV, -, -⟩
    · exact Or.inl (hψz.trans he)
    · rw [hψz, hcz, hcy]; exact Or.inr ⟨hs, hVz.mpr hV⟩
  have hW : psiX (fac^[t] y) ≠ psiX x → ¬ W10 (fac^[t] y) := fun hne hw =>
    hex (by rwa [← hψz]) (Or.inr hw)
  rcases hit_cover _ _ hnz (by omega) (hvz.trans hv) (hnuz ▸ hnu) hSt with ⟨h4, h1⟩ | h5 | h6 | h7 | h8 | h9
  ·
    right
    refine ⟨t, Or.inl (hit_good0 _ hnz' (by omega) (hvz'.trans hv') (psiX x) ?_ ?_ (Or.inl h1))⟩
    · rcases hcase with he | ⟨hs, hV, hV', -⟩
      · exact Or.inl (hψz'.trans (hψ'.trans he))
      · rw [hψz', hψ', hcz', hcy']
        exact Or.inr ⟨hs, hVz'.mpr hV'⟩
    · exact fun _ => not_w10_of_pat1 _ hnz' h1
  all_goals left; refine ⟨t, ?_⟩
  · exact Or.inl (hit_good0 _ hnz (by omega) (hvz.trans hv) _ hP hW (Or.inr (Or.inl h5)))
  · exact Or.inl (hit_good0 _ hnz (by omega) (hvz.trans hv) _ hP hW (Or.inr (Or.inr (Or.inl h6))))
  · exact Or.inl (hit_good0 _ hnz (by omega) (hvz.trans hv) _ hP hW (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
  · exact Or.inl (hit_good0 _ hnz (by omega) (hvz.trans hv) _ hP hW (Or.inr (Or.inr (Or.inr (Or.inr h8)))))
  ·
    by_cases he : psiX y = psiX x
    · obtain ⟨w, hw⟩ := rule_exists 9 false 0 _ hnz h9
      obtain ⟨t', ht'⟩ := hO3 n _ w hnz hw
      exact Or.inr ⟨w, hw, t', by rwa [hψz, he] at ht'⟩
    · exact (hex he (Or.inl h9)).elim
theorem O23_of (hN : N8In) : O2 ∧ O3 := ⟨O2_of hN (O3_of hN), O3_of hN⟩
end MMN.O23
namespace MMN.Flip
open KneserW KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
def nu (x : Finset (Fin n)) : ℕ := Q 0 (word x) - Q 1 (word x)
def v1 (x : Finset (Fin n)) : ℕ :=
  ((List.range n).filter fun s => decide (Q s (word x) - Q (s + 1) (word x) = nu x)).length
def chiPat (p : Fin n) (a : ℕ) (z : Finset (Fin n)) : Prop :=
  ∃ st : Fin n, (∀ j < a, st + (j : Fin n) ∈ z) ∧ (∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ z) ∧
    st + ((2 * a : ℕ) : Fin n) ∉ z ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac z ∧
    ∃ j < a, p = st + (((if a % 2 = 0 then a else 0) + j : ℕ) : Fin n)
theorem card_iterate_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (t : ℕ) :
    (fac^[t] x).card = x.card := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', card_fac _ (by omega), ih]
theorem Q_iterate_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (s t : ℕ) :
    Q s (word (fac^[t] x)) = Q s (word x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Q_word_fac _ (by rw [card_iterate_fac x hx]; exact hx), ih]
theorem nu_iterate_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (t : ℕ) :
    nu (fac^[t] x) = nu x := by
  simp only [nu, Q_iterate_fac x hx]
theorem v1_iterate_fac (x : Finset (Fin n)) (hx : 2 * x.card < n) (t : ℕ) :
    v1 (fac^[t] x) = v1 x := by
  simp only [v1, Q_iterate_fac x hx, nu_iterate_fac x hx]
theorem v1_pos (x : Finset (Fin n)) : 0 < v1 x := by
  have hmem : 0 ∈ (List.range n).filter
      (fun s => decide (Q s (word x) - Q (s + 1) (word x) = nu x)) := by
    simp [nu, NeZero.pos n]
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
def OpenBlock (a : ℕ) (st : Fin n) (z : Finset (Fin n)) : Prop :=
  (∀ j < a, st + (j : Fin n) ∈ z) ∧
  (∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ z) ∧
  st + ((2 * a : ℕ) : Fin n) ∉ z ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac z
theorem chiPat_iff (p : Fin n) (a : ℕ) (z : Finset (Fin n)) :
    chiPat p a z ↔ ∃ st, OpenBlock a st z ∧
      ∃ j < a, p = st + (((if a % 2 = 0 then a else 0) + j : ℕ) : Fin n) := by
  simp only [chiPat, OpenBlock, and_assoc]
theorem positive_blocks_cover (a : ℕ) (ha : 0 < a) (st p : Fin n) (offset : ℕ) :
    ∃ r > 0, ∃ j < a, p = st + ((r * a : ℕ) : Fin n) + ((offset + j : ℕ) : Fin n) := by
  let q : Fin n := p - st - (offset : Fin n)
  refine ⟨q.val / a + n, Nat.add_pos_right _ (NeZero.pos n), q.val % a,
    Nat.mod_lt _ ha, ?_⟩
  have hdiv := Nat.div_add_mod q.val a
  have heq : (q.val / a + n) * a + (offset + q.val % a) = q.val + n * a + offset := by
    nlinarith
  rw [add_assoc, ← Nat.cast_add, heq]
  simp only [Nat.cast_add, Nat.cast_mul, Fin.natCast_self, zero_mul, add_zero,
    Fin.cast_val_eq_self]
  dsimp [q]
  abel
theorem chiPat_of_open_multiples (x : Finset (Fin n)) (a : ℕ) (ha : 0 < a)
    (st : Fin n)
    (hopen : ∀ r : ℕ, 0 < r → ∃ t, OpenBlock a
      (st + ((r * a : ℕ) : Fin n)) (fac^[t] x)) (p : Fin n) :
    ∃ t, chiPat p a (fac^[t] x) := by
  obtain ⟨r, hr, j, hj, hp⟩ := positive_blocks_cover a ha st p
    (if a % 2 = 0 then a else 0)
  obtain ⟨t, ht⟩ := hopen r hr
  exact ⟨t, (chiPat_iff p a _).mpr ⟨_, ht, j, hj, hp⟩⟩
theorem counter_hits_on_increment (c : ℕ → ℕ) (hzero : c 0 = 0)
    (hstep : ∀ t, c (t + 1) = c t ∨ c (t + 1) = c t + 1)
    (hunbounded : ∀ r, ∃ t, r ≤ c t) (r : ℕ) (hr : 0 < r) :
    ∃ t, c (t + 1) = r ∧ c (t + 1) = c t + 1 := by
  let t := Nat.find (hunbounded r)
  have ht : r ≤ c t := Nat.find_spec (hunbounded r)
  have htpos : 0 < t := by
    by_contra h
    have : t = 0 := by omega
    rw [this, hzero] at ht
    omega
  have hprev : ¬r ≤ c (t - 1) := Nat.find_min (hunbounded r) (by omega)
  have hs := hstep (t - 1)
  have he : t - 1 + 1 = t := by omega
  rw [he] at hs
  refine ⟨t - 1, ?_, ?_⟩ <;> rw [he] <;> omega
def AdvancingTrack (x : Finset (Fin n)) (a : ℕ) : Prop :=
  ∃ st : Fin n, ∃ c : ℕ → ℕ,
    c 0 = 0 ∧
    (∀ t, c (t + 1) = c t ∨ c (t + 1) = c t + 1) ∧
    (∀ r, ∃ t, r ≤ c t) ∧
    ∀ t, c (t + 1) = c t + 1 →
      OpenBlock a (st + ((c (t + 1) * a : ℕ) : Fin n)) (fac^[t + 1] x)
theorem flip_vertex_of_advancingTrack (x : Finset (Fin n))
    (htrack : AdvancingTrack x (v1 x)) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) := by
  obtain ⟨st, c, hzero, hstep, hu, ho⟩ := htrack
  apply chiPat_of_open_multiples x (v1 x) (v1_pos x) st ?_ p
  intro r hr
  obtain ⟨t, ht, hinc⟩ := counter_hits_on_increment c hzero hstep hu r hr
  refine ⟨t + 1, ?_⟩
  simpa only [ht] using ho t hinc
end MMN.Flip
namespace MMN.Flip
open KneserW KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem Q_zero_word (x : Finset (Fin n)) : Q 0 (word x) = x.card := by
  classical
  simp only [Q, Function.iterate_zero, id_eq, word]
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  simpa [Function.comp_def] using
    ((List.nodup_finRange n).card_eq_countP (P := fun i => i ∈ x)).symm
theorem r10_fixed_of_no_ones (l : List Bool) (h : true ∉ l) : r10 l = l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b
    · simpa using congrArg (false :: ·) (ih (by simpa using h))
    · simp at h
theorem rc_fixed_of_no_ones (l : List Bool) (h : true ∉ l) : rc l = l := by
  rw [rc_of_not l, r10_fixed_of_no_ones l h]
  intro he
  exact h (List.mem_of_getLast? he)
theorem Q_succ_zero_of_Q_one_zero (x : Finset (Fin n))
    (h : Q 1 (word x) = 0) (s : ℕ) : Q (s + 1) (word x) = 0 := by
  have hzero : (rc (word x)).count true = 0 := h
  have hf := rc_fixed_of_no_ones (rc (word x)) (List.count_eq_zero.mp hzero)
  have hi : rc^[s] (rc (word x)) = rc (word x) := by
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply', ih, hf]
  simpa only [Q, Function.iterate_succ_apply, hi] using hzero
theorem v1_eq_one_of_Q_one_zero (x : Finset (Fin n)) (hx : 0 < x.card)
    (h : Q 1 (word x) = 0) : v1 x = 1 := by
  have hn : nu x = x.card := by simp [nu, Q_zero_word, h]
  have he : ∀ s, (Q s (word x) - Q (s + 1) (word x) = nu x) ↔ s = 0 := by
    intro s
    cases s with
    | zero => simp [nu]
    | succ s => simp [Q_succ_zero_of_Q_one_zero x h, hn, (Nat.ne_of_gt hx).symm]
  simp only [v1, he]
  rw [List.filter_eq]
  simp [List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr (NeZero.pos n))]
theorem isolated_of_Q_one_zero (x : Finset (Fin n)) (hn : 2 ≤ n)
    (h : Q 1 (word x) = 0) : ∀ i ∈ x, i + 1 ∉ x := by
  intro i hi hnext
  let w := (word x).rotate i.val
  have hlen : 2 ≤ w.length := by simpa [w, word] using hn
  have hfirst : w[0]? = some true := by
    simp [w, word_rotate, List.getElem?_ofFn, NeZero.pos n, hi]
  have hsecond : w[1]? = some true := by
    have he : (⟨1, show 1 < n by omega⟩ : Fin n) = 1 := by
      apply Fin.ext
      simp [Fin.val_one, Nat.mod_eq_of_lt (show 1 < n by omega)]
    simpa [w, word_rotate, List.getElem?_ofFn, show 1 < n by omega, he] using hnext
  have hrot : Q 1 w = 0 := by
    rw [← Q_isRotated 1 (⟨i.val, rfl⟩ : word x ~r w)]
    exact h
  obtain ⟨u, hu⟩ : ∃ u, w = true :: true :: u := by
    cases hw : w with
    | nil => simp [hw] at hlen
    | cons b l =>
      cases hl : l with
      | nil => simp [hw, hl] at hlen
      | cons c l =>
        simp only [hw, hl, List.getElem?_cons_zero, Option.some.injEq] at hfirst
        simp only [hw, hl, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hsecond
        exact ⟨l, by rw [hfirst, hsecond]⟩
  rw [hu] at hrot
  change (rc (true :: true :: u)).count true = 0 at hrot
  rw [rc_of_head _ (by simp), r10_tt] at hrot
  simp at hrot
end MMN.Flip
namespace MMN.Flip
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
private theorem positive_fold_min (xs : List ℕ) (hne : xs ≠ [])
    (hpos : ∀ a ∈ xs, 0 < a) :
    xs.foldr (fun a b => if b = 0 then a else min a b) 0 ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases he : xs = []
    · subst xs; simp
    · have ht := ih he (fun b hb => hpos b (by simp [hb]))
      have hp := hpos _ (List.mem_cons_of_mem a ht)
      rw [List.foldr_cons, if_neg (by omega)]
      rcases le_total a (xs.foldr (fun a b => if b = 0 then a else min a b) 0) with h | h
      · rw [Nat.min_eq_left h]; exact List.mem_cons_self
      · rw [Nat.min_eq_right h]; exact List.mem_cons_of_mem a ht
theorem gliders_nonempty (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : gliders x ≠ [] := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
  have hm := (gliders_partition x hx).2 p |>.mpr (Or.inl hp)
  intro he
  simp [he] at hm
theorem vmin_attained (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : ∃ g ∈ gliders x, g.speed = vmin x := by
  have hn : (gliders x).map GlV.speed ≠ [] := by
    simpa using gliders_nonempty x hx hpos
  have hp : ∀ a ∈ (gliders x).map GlV.speed, 0 < a := by
    intro a ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
    exact (gliders_wf x hx g hg).2
  exact List.mem_map.mp (positive_fold_min _ hn hp)
theorem glider_speed_le_n (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (g : GlV n) (hg : g ∈ gliders x) : g.speed ≤ n := by
  have hd := (List.nodup_flatMap.mp (gliders_partition x hx).1).1 g hg
  simpa only [GlV.speed, Fintype.card_fin] using hd.of_append_left.length_le_card
theorem gliders_length_eq_nu (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    (gliders x).length = nu x := by
  have hf : (gliders x).filter (fun g => decide (0 < g.speed)) = gliders x := by
    apply List.filter_eq_self.mpr
    intro g hg
    exact decide_eq_true (gliders_wf x hx g hg).2
  simpa only [hf, nu] using gliders_VW x hx 0
private theorem range_filter_lt_length (N m : ℕ) :
    ((List.range N).filter fun s => decide (s < m)).length = min N m := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.filter_append, List.length_append,
      List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all <;> omega
theorem v1_eq_vmin (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : v1 x = vmin x := by
  obtain ⟨g,hg,he⟩ := vmin_attained x hx hpos
  have hbound : vmin x ≤ n := he ▸ glider_speed_le_n x hx g hg
  have hh : ∀ s, Q s (word x) - Q (s + 1) (word x) = nu x ↔ s < vmin x := by
    intro s
    rw [← gliders_VW x hx s, ← gliders_length_eq_nu x hx,
      List.length_filter_eq_length_iff]
    constructor
    · intro h
      have hs := h g hg
      simpa only [decide_eq_true_eq, he] using hs
    · intro h q hq
      exact decide_eq_true (h.trans_le (vmin_le x hx q hq))
  simp only [v1, hh]
  rw [range_filter_lt_length, Nat.min_eq_right hbound]
def SlowBlock (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ∃ g ∈ gliders x, g.speed = a ∧
    g.A = (List.range a).map (fun j : ℕ => st + (j : Fin n)) ∧
    g.B = (List.range a).map (fun j => st + ((a + j : ℕ) : Fin n))
def SlowRightmost (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  SlowBlock x a st ∧ ¬ SlowBlock x a (st + ((2 * a : ℕ) : Fin n))
theorem SlowBlock.matched {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hx : 2 * x.card < n) (j : ℕ) (hj : j < 2 * a) :
    st + (j : Fin n) ∈ x ∨ st + (j : Fin n) ∈ fac x := by
  obtain ⟨g,hg,_,hA,hB⟩ := hs
  apply (gliders_partition x hx).2 _ |>.mp
  apply List.mem_flatMap.mpr
  refine ⟨g,hg,?_⟩
  by_cases hja : j < a
  · apply List.mem_append_left
    rw [hA]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hja,rfl⟩
  · apply List.mem_append_right
    rw [hB]
    refine List.mem_map.mpr ⟨j-a,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_cancel' (by omega : a ≤ j)]
theorem exists_slowBlock (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : ∃ st, SlowBlock x (v1 x) st := by
  obtain ⟨g,hg,he⟩ := vmin_attained x hx hpos
  obtain ⟨st,hA,hB⟩ := gliders_clean x hx g hg he
  have hv : g.speed = v1 x := he.trans (v1_eq_vmin x hx hpos).symm
  refine ⟨st,g,hg,hv,?_,?_⟩
  · change g.A = ((List.range g.speed).flatMap (fun j : ℕ => [(j : Fin n)])).map
      (fun j => st + j) at hA
    simpa only [hv, ← List.map_eq_flatMap, List.map_map, Function.comp_def] using hA
  · simpa only [hv] using hB
theorem exists_slowRightmost (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : ∃ st, SlowRightmost x (v1 x) st := by
  classical
  obtain ⟨st,hs⟩ := exists_slowBlock x hx hpos
  let a := v1 x
  have ha : 0 < a := v1_pos x
  by_contra h
  have hnext : ∀ q, SlowBlock x a q → SlowBlock x a (q + ((2*a : ℕ) : Fin n)) := by
    intro q hq
    by_contra hn
    exact h ⟨q,hq,hn⟩
  have hall : ∀ r : ℕ, SlowBlock x a (st + ((r * (2*a) : ℕ) : Fin n)) := by
    intro r
    induction r with
    | zero => simpa using hs
    | succ r ih => simpa only [Nat.succ_mul, Nat.cast_add, add_assoc] using hnext _ ih
  obtain ⟨p,hp,hpf⟩ := MMN.exists_unmatched x hx
  obtain ⟨r,_,j,hj,he⟩ := positive_blocks_cover (2*a) (by omega) st p 0
  have hm := (hall r).matched hx j hj
  simp only [zero_add] at he
  rw [← he] at hm
  exact hm.elim hp hpf
end MMN.Flip
namespace MMN.Flip
open KneserFactor
variable {n : ℕ} [NeZero n]
theorem exists_fac_period (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∃ T : ℕ, 0 < T ∧ T ≤ 2 ^ n ∧ fac^[T] x = x := by
  classical
  let S := {z : Finset (Fin n) // z.card = x.card}
  let f : S → S := fun z => ⟨fac z.val,
    (card_fac _ (by rw [z.property]; exact hx)).trans z.property⟩
  let y : S := ⟨x, rfl⟩
  have hi : Function.Injective f := by
    intro z w h
    apply Subtype.ext
    exact fac_inj (by rw [z.property]; exact hx) (by rw [w.property]; exact hx)
      (congrArg Subtype.val h)
  have hit : ∀ t, (f^[t] y).val = fac^[t] x := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Function.iterate_succ_apply']
      change fac ((f^[t] y).val) = fac (fac^[t] x)
      rw [ih]
  have hp := hi.mem_periodicPts y
  let T := Function.minimalPeriod f y
  refine ⟨T, Function.minimalPeriod_pos_of_mem_periodicPts hp, ?_, ?_⟩
  · calc
      T ≤ Fintype.card S := Function.minimalPeriod_le_card
      _ ≤ Fintype.card (Finset (Fin n)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = 2 ^ n := by simp
  · have he := congrArg Subtype.val (Function.iterate_minimalPeriod (f := f) (x := y))
    simpa only [hit] using he
end MMN.Flip
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem adjacent_ten (x : Finset (Fin n)) (p : Fin n)
    (hp : p ∈ x) (hq : p + 1 ∉ x) : p + 1 ∈ fac x := by
  have hr : ret x p = 2 := by
    apply ret_eq_of x p 2 (by omega)
    · rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, wsum_succ, wsum_succ, wsum_zero]
      simp [sgn, hp, hq]
    · intro t ht ht2
      have : t = 1 := by omega
      subst t
      simp [wsum_one x p hp]
  exact Finset.mem_image.mpr ⟨p, hp, by simp [mate, hr]⟩
theorem always_covered_successor (P : ℕ → Fin n → Prop) (T : ℕ) (hT : 0 < T)
    (hperiod : ∀ t p, P (t + T) p ↔ P t p)
    (hdis : ∀ t p, P t p → ¬ P (t + 1) p)
    (hten : ∀ t p, P t p → ¬ P t (p + 1) → P (t + 1) (p + 1))
    (p : Fin n) (hp : ∀ t, P t p ∨ P (t + 1) p) :
    ∀ t, P t (p + 1) ∨ P (t + 1) (p + 1) := by
  intro t
  by_contra h
  push Not at h
  have hp0 : ¬ P t p := fun ht => h.2 (hten t p ht h.1)
  have hp1 : P (t + 1) p := (hp t).resolve_left hp0
  have pair_step : ∀ s, P s p → ¬ P s (p + 1) →
      P (s + 2) p ∧ ¬ P (s + 2) (p + 1) := by
    intro s hs hq
    have hn := hdis s p hs
    have hnext := (hp (s + 1)).resolve_left hn
    have hqn := hten s p hs hq
    exact ⟨by simpa [Nat.add_assoc] using hnext,
      by simpa [Nat.add_assoc] using hdis (s + 1) (p + 1) hqn⟩
  have hall : ∀ m, P (t + 1 + 2 * m) p ∧ ¬ P (t + 1 + 2 * m) (p + 1) := by
    intro m
    induction m with
    | zero => simpa using And.intro hp1 h.2
    | succ m ih =>
      have he : t + 1 + 2 * (m + 1) = (t + 1 + 2 * m) + 2 := by omega
      rw [he]
      exact pair_step _ ih.1 ih.2
  have hm := hall (T - 1)
  have hlast := hten (t + 1 + 2 * (T - 1)) p hm.1 hm.2
  have he : t + 1 + 2 * (T - 1) + 1 = (t + T) + T := by omega
  rw [he] at hlast
  exact h.1 ((hperiod t (p + 1)).mp ((hperiod (t + T) (p + 1)).mp hlast))
theorem exists_unmatched_iterate (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (p : Fin n) : ∃ t, p ∉ fac^[t] x ∧ p ∉ fac (fac^[t] x) := by
  classical
  obtain ⟨T, hT, _, hcycle⟩ := exists_fac_period x hx
  let P : ℕ → Fin n → Prop := fun t q => q ∈ fac^[t] x
  have hper : ∀ t q, P (t + T) q ↔ P t q := by
    intro t q
    dsimp [P]
    rw [Function.iterate_add_apply, hcycle]
  have hdis : ∀ t q, P t q → ¬ P (t + 1) q := by
    intro t q hq
    have hc : 2 * (fac^[t] x).card < n := by rw [card_iterate_fac x hx]; exact hx
    exact fun h => Finset.disjoint_left.mp (disjoint_fac _ hc) hq
      (by simpa only [P, Function.iterate_succ_apply'] using h)
  have hten : ∀ t q, P t q → ¬ P t (q + 1) → P (t + 1) (q + 1) := by
    intro t q hq hn
    simpa only [P, Function.iterate_succ_apply'] using adjacent_ten (fac^[t] x) q hq hn
  by_contra h
  have hp : ∀ t, P t p ∨ P (t + 1) p := by
    intro t
    by_cases ht : P t p
    · exact Or.inl ht
    · right
      by_contra ht1
      exact h ⟨t, ht, by simpa only [P, Function.iterate_succ_apply'] using ht1⟩
  have hall : ∀ (m t : ℕ), P t (p + (m : Fin n)) ∨ P (t + 1) (p + (m : Fin n)) := by
    intro m
    induction m with
    | zero => simpa using hp
    | succ m ih =>
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        always_covered_successor P T hT hper hdis hten (p + (m : Fin n)) ih
  obtain ⟨q, hq, hqf⟩ := MMN.exists_unmatched x hx
  have hf := hall (q - p).val 0
  have he : p + ((q - p).val : Fin n) = q := by simp
  rw [he] at hf
  exact hf.elim hq (by simpa [P] using hqf)
theorem exists_unmatched_iterate_after (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (p : Fin n) (s : ℕ) : ∃ t, s ≤ t ∧ p ∉ fac^[t] x ∧ p ∉ fac (fac^[t] x) := by
  have hc : 2 * (fac^[s] x).card < n := by rw [card_iterate_fac x hx]; exact hx
  obtain ⟨t, ht, htf⟩ := exists_unmatched_iterate (fac^[s] x) hc p
  exact ⟨t + s, by omega, by simpa only [Function.iterate_add_apply] using ht,
    by simpa only [Function.iterate_add_apply] using htf⟩
end MMN.Flip
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem counter_unbounded_of_matched (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (a : ℕ) (st : Fin n) (c : ℕ → ℕ) (hc : Monotone c)
    (hm : ∀ t, st + ((c t * a : ℕ) : Fin n) ∈ fac^[t] x ∨
      st + ((c t * a : ℕ) : Fin n) ∈ fac (fac^[t] x)) :
    ∀ r, ∃ t, r ≤ c t := by
  intro r
  induction r with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,hst,ht,htf⟩ := exists_unmatched_iterate_after x hx
      (st + ((c s * a : ℕ) : Fin n)) s
    have hle := hc hst
    have hne : c s ≠ c t := by
      intro he
      have h := hm t
      rw [← he] at h
      exact h.elim ht htf
    exact ⟨t, by omega⟩
noncomputable def localCounter (x : Finset (Fin n))
    (R : Finset (Fin n) → Fin n → Prop) (a : ℕ) (st : Fin n) : ℕ → ℕ := by
  classical
  exact fun t => Nat.rec 0 (fun t c =>
    if R (fac^[t+1] x) (st + ((c*a : ℕ) : Fin n)) then c else c+1) t
theorem advancingTrack_of_local_rule (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (a : ℕ) (R : Finset (Fin n) → Fin n → Prop) (st : Fin n) (hstart : R x st)
    (hmatched : ∀ t q, R (fac^[t] x) q → q ∈ fac^[t] x ∨ q ∈ fac (fac^[t] x))
    (hstep : ∀ t q, R (fac^[t] x) q →
      R (fac^[t+1] x) q ∨
        (R (fac^[t+1] x) (q + (a : Fin n)) ∧
          OpenBlock a (q + (a : Fin n)) (fac^[t+1] x))) :
    AdvancingTrack x a := by
  classical
  let c := localCounter x R a st
  have hz : c 0 = 0 := rfl
  have hrec : ∀ t, c (t+1) =
      if R (fac^[t+1] x) (st + ((c t*a : ℕ) : Fin n)) then c t else c t+1 := by
    intro t
    rfl
  have hinc : ∀ t, c (t+1) = c t ∨ c (t+1) = c t+1 := by
    intro t
    rw [hrec]
    split_ifs <;> simp
  have hadd : ∀ m : ℕ, st + (((m+1)*a : ℕ) : Fin n) =
      (st + ((m*a : ℕ) : Fin n)) + (a : Fin n) := by
    intro m
    simp only [Nat.add_mul, one_mul, Nat.cast_add, add_assoc]
  have hstate : ∀ t, R (fac^[t] x) (st + ((c t*a : ℕ) : Fin n)) := by
    intro t
    induction t with
    | zero => simpa only [hz, zero_mul, Nat.cast_zero, add_zero, Function.iterate_zero_apply] using hstart
    | succ t ih =>
      rw [hrec]
      split_ifs with h
      · exact h
      · rw [hadd]
        exact ((hstep t _ ih).resolve_left h).1
  have hopen : ∀ t, c (t+1) = c t+1 →
      OpenBlock a (st + ((c (t+1)*a : ℕ) : Fin n)) (fac^[t+1] x) := by
    intro t ht
    have hn : ¬ R (fac^[t+1] x) (st + ((c t*a : ℕ) : Fin n)) := by
      intro h
      have he := hrec t
      rw [if_pos h] at he
      omega
    rw [ht, hadd]
    exact ((hstep t _ (hstate t)).resolve_left hn).2
  have hmono : Monotone c := monotone_nat_of_le_succ (fun t => by
    rcases hinc t with h | h <;> omega)
  exact ⟨st,c,hz,hinc,
    counter_unbounded_of_matched x hx a st c hmono (fun t => hmatched t _ (hstate t)),hopen⟩
end MMN.Flip
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
def SlowStep (x : Finset (Fin n)) : Prop :=
  ∀ st, SlowRightmost x (v1 x) st →
    SlowRightmost (fac x) (v1 x) st ∨
      (SlowRightmost (fac x) (v1 x) (st + (v1 x : Fin n)) ∧
        OpenBlock (v1 x) (st + (v1 x : Fin n)) (fac x))
theorem advancingTrack_of_slowSteps (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) (hstep : ∀ t, SlowStep (fac^[t] x)) :
    AdvancingTrack x (v1 x) := by
  obtain ⟨st,hst⟩ := exists_slowRightmost x hx hpos
  apply advancingTrack_of_local_rule x hx (v1 x)
    (fun z q => SlowRightmost z (v1 x) q) st hst
  · intro t q hq
    have hc : 2 * (fac^[t] x).card < n := by rw [card_iterate_fac x hx]; exact hx
    have hm := hq.1.matched hc 0 (by have := v1_pos x; omega)
    simpa only [Nat.cast_zero, add_zero] using hm
  · intro t q hq
    have hs := hstep t
    simp only [SlowStep, v1_iterate_fac x hx] at hs
    simpa only [Function.iterate_succ_apply'] using hs q hq
theorem flip_vertex_of_slowSteps (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) (hstep : ∀ t, SlowStep (fac^[t] x)) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) :=
  flip_vertex_of_advancingTrack x (advancingTrack_of_slowSteps x hx hpos hstep) p
end MMN.Flip
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
def translate (x : Finset (Fin n)) (q : Fin n) : Finset (Fin n) :=
  x.image (fun i => i + q)
@[simp] theorem mem_translate (x : Finset (Fin n)) (i q : Fin n) :
    i + q ∈ translate x q ↔ i ∈ x := by
  simp [translate]
@[simp] theorem translate_zero (x : Finset (Fin n)) : translate x 0 = x := by
  simp [translate]
theorem translate_add (x : Finset (Fin n)) (p q : Fin n) :
    translate (translate x p) q = translate x (p + q) := by
  simp only [translate, Finset.image_image, Function.comp_def, add_assoc]
def Isolated (x : Finset (Fin n)) : Prop := ∀ i ∈ x, i + 1 ∉ x
theorem Isolated.translate {x : Finset (Fin n)} (h : Isolated x) (q : Fin n) :
    Isolated (translate x q) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  simpa [show j + q + 1 = (j + 1) + q by abel] using h j hj
theorem fac_of_isolated {x : Finset (Fin n)} (h : Isolated x) :
    fac x = translate x 1 := by
  classical
  apply Finset.image_congr
  intro i hi
  have hr : ret x i = 2 := by
    apply ret_eq_of x i 2 (by omega)
    · rw [show (2 : ℕ) = 1 + 1 by rfl, wsum_succ, wsum_one x i hi]
      simp [sgn, h i hi]
    · intro t ht ht2
      have : t = 1 := by omega
      rw [this, wsum_one x i hi]
      decide
  simp [mate, hr]
theorem iterate_fac_of_isolated {x : Finset (Fin n)} (h : Isolated x) (t : ℕ) :
    fac^[t] x = translate x (t : Fin n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, fac_of_isolated (h.translate _), translate_add]
    simp
theorem isolated_has_gap {x : Finset (Fin n)} (h : Isolated x)
    (hx : 0 < x.card) (hn : 2 * x.card < n) :
    ∃ i ∈ x, i + 2 ∉ x := by
  classical
  by_contra hnogo
  push Not at hnogo
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hx
  obtain ⟨c, hcx, hcf⟩ := exists_unmatched x hn
  have hm : ∀ r : ℕ, i + ((2 * r : ℕ) : Fin n) ∈ x := by
    intro r
    induction r with
    | zero => simpa using hi
    | succ r ih =>
      have := hnogo _ ih
      convert this using 1 <;> push_cast <;> ring
  let d := (c - i).val
  have he : c = i + ((2 * (d / 2) : ℕ) : Fin n) + ((d % 2 : ℕ) : Fin n) := by
    rw [add_assoc, ← Nat.cast_add, Nat.div_add_mod]
    simp [d]
  have hr : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hr with hr | hr
  · apply hcx
    rw [he, hr]
    simpa using hm (d / 2)
  · apply hcf
    rw [he, hr, fac_of_isolated h]
    simpa using hm (d / 2)
theorem openBlock_one_of_isolated_gap {x : Finset (Fin n)} (h : Isolated x)
    {i : Fin n} (hi : i ∈ x) (hg : i + 2 ∉ x) : OpenBlock 1 i x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have : j = 0 := by omega
    simpa [this] using hi
  · intro j hj
    have : j = 0 := by omega
    simpa [this] using h i hi
  · simpa using hg
  · rw [fac_of_isolated h]
    have he : i + ((2 * 1 : ℕ) : Fin n) = (i + 1) + 1 := by push_cast; ring
    rw [he, mem_translate]
    exact h i hi
theorem openBlock_one_translate {x : Finset (Fin n)} (h : Isolated x)
    {i : Fin n} (hi : i ∈ x) (hg : i + 2 ∉ x) (q : Fin n) :
    OpenBlock 1 (i + q) (translate x q) := by
  apply openBlock_one_of_isolated_gap (h.translate q)
  · exact (mem_translate x i q).mpr hi
  · simpa [show i + q + 2 = (i + 2) + q by abel] using hg
end MMN.Flip
namespace MMN.Flip.Motion
open Finset
theorem period_zero_of_stationary {m : ℕ} [NeZero m]
    (v c : Fin m → ℝ) (N T : ℝ)
    (hv : Monotone v) (hfirst : 0 < v 0)
    (hroom : 2 * ∑ j, v j < N)
    (heq : ∀ i, N * c i = v i * T +
      ∑ j, 2 * min (v i) (v j) * (c i - c j))
    (hstationary : c 0 = 0) : T = 0 := by
  have hsum0 : (∑ j, 2 * min (v 0) (v j) * (c 0 - c j)) =
      -(2 * v 0 * ∑ j, c j) := by
    simp only [hstationary, zero_sub,
      min_eq_left (hv (Fin.zero_le _)), mul_neg, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  have hrow0 := heq 0
  rw [hsum0, hstationary, mul_zero] at hrow0
  have hT : T = 2 * ∑ j, c j := by nlinarith
  have hc : ∀ i, c i = 0 := by
      have hall : ∀ r : ℕ, ∀ i : Fin m, i.val < r → c i = 0 := by
        intro r
        induction r with
        | zero => intro i hi; omega
        | succ r ihr =>
          intro i hi
          by_cases hil : i.val < r
          · exact ihr i hil
          have hir : i.val = r := by omega
          have hweighted : (∑ j, 2 * min (v i) (v j) * c j) = v i * T := by
            rw [hT, ← mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hji : j < i
            · rw [ihr j (by change j.val < i.val at hji; omega)]
              ring
            · have hij : i ≤ j := le_of_not_gt hji
              rw [min_eq_left (hv hij)]
              ring
          have hbound : (∑ j, 2 * min (v i) (v j)) < N := by
            calc
              _ ≤ ∑ j, 2 * v j := Finset.sum_le_sum fun j _ => by
                linarith [min_le_right (v i) (v j)]
              _ = 2 * ∑ j, v j := (Finset.mul_sum _ _ _).symm
              _ < N := hroom
          have hrow := heq i
          simp_rw [mul_sub] at hrow
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hweighted] at hrow
          have hprod : (N - ∑ j, 2 * min (v i) (v j)) * c i = 0 := by
            nlinarith [hrow]
          exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (sub_pos.mpr hbound))
      exact fun i => hall m i i.isLt
  simp only [hc, Finset.sum_const_zero, mul_zero] at hT
  exact hT
theorem slow_winding_pos {m : ℕ} [NeZero m]
    (v c : Fin m → ℝ) (N T : ℝ)
    (hv : Monotone v) (hfirst : 0 < v 0)
    (hroom : 2 * ∑ j, v j < N) (hT : 0 < T) (hc : 0 ≤ c 0)
    (heq : ∀ i, N * c i = v i * T +
      ∑ j, 2 * min (v i) (v j) * (c i - c j)) : 0 < c 0 := by
  by_contra h
  have hz : c 0 = 0 := le_antisymm (le_of_not_gt h) hc
  have := period_zero_of_stationary v c N T hv hfirst hroom heq hz
  linarith
end MMN.Flip.Motion
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
structure PeriodicMotionData (x : Finset (Fin n)) (a : ℕ) where
  others : ℕ
  speeds : Fin (others + 1) → ℕ
  winding : Fin (others + 1) → ℕ
  sorted : Monotone speeds
  first_speed : speeds 0 = a
  mass : ∑ i, speeds i = x.card
  period : ℕ
  period_pos : 0 < period
  equations : ∀ i, (n : ℝ) * (winding i : ℝ) = (speeds i : ℝ) * (period : ℝ) +
    ∑ j, 2 * min (speeds i : ℝ) (speeds j : ℝ) * ((winding i : ℝ) - (winding j : ℝ))
  start : Fin n
  moves : ℕ → ℕ
  zero : moves 0 = 0
  step : ∀ t, moves (t + 1) = moves t ∨ moves (t + 1) = moves t + 1
  lap : ∀ t, moves (t + period) = moves t + moves period
  displacement : a * moves period = n * winding 0
  open_after_move : ∀ t, moves (t + 1) = moves t + 1 →
    OpenBlock a (start + ((moves (t + 1) * a : ℕ) : Fin n)) (fac^[t + 1] x)
theorem counter_unbounded_of_lap (c : ℕ → ℕ) (P : ℕ) (hzero : c 0 = 0)
    (hpos : 0 < c P) (hlap : ∀ t, c (t + P) = c t + c P) :
    ∀ r, ∃ t, r ≤ c t := by
  have hmul : ∀ r, c (r * P) = r * c P := by
    intro r
    induction r with
    | zero => simpa using hzero
    | succ r ih => rw [Nat.succ_mul, hlap, ih, Nat.succ_mul]
  intro r
  refine ⟨r * P, ?_⟩
  rw [hmul]
  exact Nat.le_mul_of_pos_right r hpos
theorem PeriodicMotionData.advancing {x : Finset (Fin n)} {a : ℕ}
    (D : PeriodicMotionData x a) (hx : 2 * x.card < n) (ha : 0 < a) :
    AdvancingTrack x a := by
  have hfirst : (0 : ℝ) < (D.speeds 0 : ℝ) := by
    exact_mod_cast (D.first_speed ▸ ha)
  have hroom : (2 : ℝ) * ∑ j, (D.speeds j : ℝ) < (n : ℝ) := by
    have hn : 2 * (∑ j, D.speeds j) < n := by rw [D.mass]; exact hx
    exact_mod_cast hn
  have hwreal := Motion.slow_winding_pos
    (fun i => (D.speeds i : ℝ)) (fun i => (D.winding i : ℝ)) (n : ℝ) (D.period : ℝ)
    (fun i j hij => Nat.cast_le.mpr (D.sorted hij)) hfirst hroom
    (by exact_mod_cast D.period_pos) (Nat.cast_nonneg _) D.equations
  have hw : 0 < D.winding 0 := by exact_mod_cast hwreal
  have hm : 0 < D.moves D.period := by
    have hd := D.displacement
    have hn := NeZero.pos n
    by_contra h
    have hz : D.moves D.period = 0 := by omega
    rw [hz, mul_zero] at hd
    have := Nat.mul_pos hn hw
    omega
  exact ⟨D.start, D.moves, D.zero, D.step,
    counter_unbounded_of_lap D.moves D.period D.zero hm D.lap, D.open_after_move⟩
theorem flip_vertex_of_periodicMotionData (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (D : PeriodicMotionData x (v1 x)) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) :=
  flip_vertex_of_advancingTrack x (D.advancing hx (v1_pos x)) p
end MMN.Flip
namespace MMN.Flip
open KneserW KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem periodic_motion_data_exists_of_Q_one_zero (x : Finset (Fin n))
    (hx : 0 < x.card) (hn : 2 * x.card < n) (hq : Q 1 (word x) = 0) :
    Nonempty (PeriodicMotionData x (v1 x)) := by
  have hs : Isolated x := isolated_of_Q_one_zero x (by omega) hq
  obtain ⟨i, hi, hg⟩ := isolated_has_gap hs hx hn
  have hcard : x.card - 1 + 1 = x.card := by omega
  have ha := v1_eq_one_of_Q_one_zero x hx hq
  rw [ha]
  refine ⟨{
    others := x.card - 1
    speeds := fun _ => 1
    winding := fun _ => 1
    sorted := fun _ _ _ => le_rfl
    first_speed := rfl
    mass := by simp [hcard]
    period := n
    period_pos := NeZero.pos n
    equations := by intro j; simp
    start := i
    moves := id
    zero := rfl
    step := fun t => Or.inr rfl
    lap := fun t => rfl
    displacement := by simp
    open_after_move := ?_
  }⟩
  intro t ht
  simpa only [id_eq, mul_one, iterate_fac_of_isolated hs] using
    openBlock_one_translate hs hi hg ((t + 1 : ℕ) : Fin n)
theorem flip_vertex_of_Q_one_zero (x : Finset (Fin n))
    (hx : 0 < x.card) (hn : 2 * x.card < n) (hq : Q 1 (word x) = 0) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) := by
  obtain ⟨D⟩ := periodic_motion_data_exists_of_Q_one_zero x hx hn hq
  exact flip_vertex_of_periodicMotionData x hn D p
theorem nu_le_card (x : Finset (Fin n)) : nu x ≤ x.card := by
  simp only [nu, Q_zero_word]
  exact Nat.sub_le _ _
end MMN.Flip
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem wsum_translate (x : Finset (Fin n)) (q i : Fin n) (d : ℕ) :
    wsum (translate x q) (i + q) d = wsum x i d := by
  unfold wsum
  apply Finset.sum_congr rfl
  intro j hj
  simp only [show i + q + (j : Fin n) = (i + (j : Fin n)) + q by abel,
    sgn, mem_translate]
theorem ret_translate (x : Finset (Fin n)) (q i : Fin n) :
    ret (translate x q) (i + q) = ret x i := by
  have he : wsum (translate x q) (i+q) = wsum x i :=
    funext (wsum_translate x q i)
  unfold ret
  split_ifs with ht hx hx
  · apply Nat.find_congr'
    intro d
    rw [wsum_translate]
  · exact False.elim (hx (by simpa only [he] using ht))
  · exact False.elim (ht (by simpa only [he] using hx))
  · rfl
theorem mate_translate (x : Finset (Fin n)) (q i : Fin n) :
    mate (translate x q) (i + q) = mate x i + q := by
  simp only [mate, ret_translate]
  abel
theorem fac_translate (x : Finset (Fin n)) (q : Fin n) :
    fac (translate x q) = translate (fac x) q := by
  classical
  simp only [fac, translate, Finset.image_image, Function.comp_def]
  apply Finset.image_congr
  intro i hi
  exact mate_translate x q i
theorem OpenBlock.translate {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) (q : Fin n) :
    OpenBlock a (st + q) (translate x q) := by
  rcases h with ⟨hA,hB,hc,hcf⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    simpa only [show st + q + (j : Fin n) = (st + (j : Fin n)) + q by abel,
      mem_translate] using hA j hj
  · intro j hj
    simpa only [show st + q + ((a+j : ℕ) : Fin n) =
      (st + ((a+j : ℕ) : Fin n)) + q by abel, mem_translate] using hB j hj
  · simpa only [show st + q + ((2*a : ℕ) : Fin n) =
      (st + ((2*a : ℕ) : Fin n)) + q by abel, mem_translate] using hc
  · simpa only [fac_translate, show st + q + ((2*a : ℕ) : Fin n) =
      (st + ((2*a : ℕ) : Fin n)) + q by abel, mem_translate] using hcf
theorem iterate_fac_of_translate {x : Finset (Fin n)} {a : ℕ}
    (h : fac x = translate x (a : Fin n)) (t : ℕ) :
    fac^[t] x = translate x ((t*a : ℕ) : Fin n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, fac_translate, h, translate_add]
    congr 1
    push_cast
    ring
theorem advancingTrack_of_translate {x : Finset (Fin n)} {a : ℕ}
    (h : fac x = translate x (a : Fin n)) {st : Fin n}
    (ho : OpenBlock a st x) : AdvancingTrack x a := by
  refine ⟨st,id,rfl,fun t => Or.inr rfl,fun r => ⟨r,le_rfl⟩,?_⟩
  intro t ht
  simpa only [id_eq, iterate_fac_of_translate h] using
    ho.translate (((t+1)*a : ℕ) : Fin n)
end MMN.Flip
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
def Bump (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  (∀ j < a, st + (j : Fin n) ∈ x) ∧
  (∀ j < a, st + ((a+j : ℕ) : Fin n) ∉ x)
theorem Bump.wsum {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (t : ℕ) (ht : t ≤ 2*a) :
    wsum x st t = if t ≤ a then (t : ℤ) else 2*(a : ℤ)-t := by
  induction t with
  | zero => simp [wsum_zero]
  | succ t ih =>
    rw [wsum_succ, ih (by omega)]
    by_cases hta : t < a
    · have hm := h.1 t hta
      simp only [sgn, if_pos hm, if_pos (by omega : t ≤ a),
        if_pos (by omega : t+1 ≤ a), Nat.cast_add, Nat.cast_one]
    · have hn := h.2 (t-a) (by omega)
      rw [Nat.add_sub_cancel' (by omega : a ≤ t)] at hn
      simp only [sgn, if_neg hn, if_neg (by omega : ¬ t+1 ≤ a)]
      split_ifs <;> push_cast <;> omega
theorem Bump.ret {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (ha : 0 < a) : ret x st = 2*a := by
  apply ret_eq_of x st (2*a) (by omega)
  · rw [h.wsum _ le_rfl, if_neg (by omega : ¬ 2*a ≤ a)]
    push_cast
    ring
  · intro t ht hta
    rw [h.wsum t (by omega)]
    split_ifs <;> omega
theorem Bump.tail {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (j : ℕ) (hj : j < a) :
    Bump x (a-j) (st + (j : Fin n)) := by
  constructor
  · intro r hr
    simpa only [add_assoc, ← Nat.cast_add] using h.1 (j+r) (by omega)
  · intro r hr
    have hh := h.2 r (by omega)
    have he : j + (a-j+r) = a+r := by omega
    simpa only [add_assoc, ← Nat.cast_add, he] using hh
theorem Bump.mate {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (j : ℕ) (hj : j < a) :
    mate x (st + (j : Fin n)) = st + ((a+(a-1-j) : ℕ) : Fin n) := by
  have hr := (h.tail j hj).ret (by omega)
  simp only [KneserFactor.mate, hr, add_assoc, ← Nat.cast_add]
  congr 2
  omega
theorem Bump.zeros_mem_fac {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : Bump x a st) (j : ℕ) (hj : j < a) :
    st + ((a+j : ℕ) : Fin n) ∈ fac x := by
  classical
  have hi : a-1-j < a := by omega
  have hm := h.mate (a-1-j) hi
  have he : a-1-(a-1-j) = j := by omega
  rw [he] at hm
  exact Finset.mem_image.mpr ⟨_,h.1 _ hi,hm⟩
end MMN.Flip
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
def UniformRuns (a : ℕ) (x : Finset (Fin n)) : Prop :=
  ∀ p ∈ x, ∃ st j, j < a ∧ p = st + (j : Fin n) ∧ Bump x a st
theorem UniformRuns.fac {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) : fac x = translate x (a : Fin n) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨st,j,hj,rfl,hb⟩ := h i hi
    rw [hb.mate j hj]
    have hm := (mem_translate x (st + ((a-1-j : ℕ) : Fin n)) (a : Fin n)).mpr
      (hb.1 (a-1-j) (by omega))
    convert hm using 1 <;> push_cast <;> ring
  · intro hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨st,j,hj,rfl,hb⟩ := h i hi
    have hm := hb.zeros_mem_fac j hj
    convert hm using 1 <;> push_cast <;> ring
theorem UniformRuns.translate {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) (q : Fin n) : UniformRuns a (translate x q) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨st,j,hj,rfl,hb⟩ := h i hi
  refine ⟨st+q,j,hj,by abel,?_,?_⟩
  · intro r hr
    simpa only [show st+q+(r : Fin n) = (st+(r : Fin n))+q by abel,
      mem_translate] using hb.1 r hr
  · intro r hr
    simpa only [show st+q+((a+r : ℕ) : Fin n) =
      (st+((a+r : ℕ) : Fin n))+q by abel, mem_translate] using hb.2 r hr
theorem UniformRuns.iterate {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) (t : ℕ) : UniformRuns a (KneserFactor.fac^[t] x) := by
  rw [iterate_fac_of_translate h.fac]
  exact h.translate _
theorem UniformRuns.next {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) (ha : 0 < a) {st : Fin n} (hb : Bump x a st)
    (hm : st + ((2*a : ℕ) : Fin n) ∈ x) :
    Bump x a (st + ((2*a : ℕ) : Fin n)) := by
  obtain ⟨q,j,hj,he,hq⟩ := h _ hm
  have hz : j = 0 := by
    by_contra hn
    have hp := hq.1 (j-1) (by omega)
    have hneg := hb.2 (a-1) (by omega)
    apply hneg
    have heq : st + ((a+(a-1) : ℕ) : Fin n) = q + ((j-1 : ℕ) : Fin n) := by
      apply add_right_cancel (b := (1 : Fin n))
      calc
        st + ((a+(a-1) : ℕ) : Fin n) + 1 =
            st + ((a+(a-1)+1 : ℕ) : Fin n) := by push_cast; ring
        _ = st + ((2*a : ℕ) : Fin n) := by congr 2; omega
        _ = q + (j : Fin n) := he
        _ = q + ((j-1+1 : ℕ) : Fin n) := by congr 2; omega
        _ = q + ((j-1 : ℕ) : Fin n) + 1 := by push_cast; ring
    rwa [heq]
  simp only [hz, Nat.cast_zero, add_zero] at he
  rw [he]
  exact hq
theorem UniformRuns.exists_open {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) (ha : 0 < a) (hx : 0 < x.card)
    (hn : 2*x.card < n) : ∃ st, OpenBlock a st x := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hx
  obtain ⟨st,j,hj,he,hb⟩ := h p hp
  have hopen : ∀ q, Bump x a q → q + ((2*a : ℕ) : Fin n) ∉ x → OpenBlock a q x := by
    intro q hq hgap
    refine ⟨hq.1,hq.2,hgap,?_⟩
    rw [h.fac, show q+((2*a : ℕ) : Fin n) = (q+(a : Fin n))+(a : Fin n) by
      push_cast; ring, mem_translate]
    simpa only [Nat.add_zero] using hq.2 0 ha
  by_contra hno
  have hnext : ∀ q, Bump x a q → Bump x a (q+((2*a : ℕ) : Fin n)) := by
    intro q hq
    apply h.next ha hq
    by_contra hg
    exact hno ⟨q,hopen q hq hg⟩
  have hall : ∀ r : ℕ, Bump x a (st+((r*(2*a) : ℕ) : Fin n)) := by
    intro r
    induction r with
    | zero => simpa using hb
    | succ r ih => simpa only [Nat.succ_mul, Nat.cast_add, add_assoc] using hnext _ ih
  obtain ⟨c,hcx,hcf⟩ := MMN.exists_unmatched x hn
  obtain ⟨r,hr,i,hi,hc⟩ := positive_blocks_cover (2*a) (by omega) st c 0
  simp only [zero_add] at hc
  by_cases hia : i < a
  · exact hcx (hc ▸ (hall r).1 i hia)
  · have hm := (hall r).zeros_mem_fac (i-a) (by omega)
    rw [Nat.add_sub_cancel' (by omega : a ≤ i)] at hm
    exact hcf (hc ▸ hm)
theorem advancingTrack_of_uniformRuns {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) (ha : 0 < a) (hx : 0 < x.card)
    (hn : 2*x.card < n) : AdvancingTrack x a := by
  obtain ⟨st,ho⟩ := h.exists_open ha hx hn
  exact advancingTrack_of_translate h.fac ho
theorem flip_vertex_of_uniformRuns (x : Finset (Fin n)) (hx : 0 < x.card)
    (hn : 2*x.card < n) (h : UniformRuns (v1 x) x) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) :=
  flip_vertex_of_advancingTrack x (advancingTrack_of_uniformRuns h (v1_pos x) hx hn) p
end MMN.Flip
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem card_translate (x : Finset (Fin n)) (q : Fin n) :
    (translate x q).card = x.card := by
  classical
  exact Finset.card_image_of_injective x (fun _ _ h => add_right_cancel h)
theorem uniformRuns_of_fac {x : Finset (Fin n)} {a : ℕ}
    (hx : 2*x.card < n) (h : UniformRuns a (fac x)) : UniformRuns a x := by
  have hcard : 2*(translate (fac x) (-(a : Fin n))).card < n := by
    rw [card_translate, card_fac x hx]
    exact hx
  have he : x = translate (fac x) (-(a : Fin n)) := by
    apply fac_inj hx hcard
    rw [fac_translate, h.fac, translate_add]
    simp
  rw [he]
  exact h.translate _
theorem uniformRuns_iterate_iff (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a t : ℕ) : UniformRuns a (fac^[t] x) ↔ UniformRuns a x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    constructor
    · intro h
      apply ih.mp
      apply uniformRuns_of_fac (by rw [card_iterate_fac x hx]; exact hx)
      simpa only [Function.iterate_succ_apply'] using h
    · intro h
      exact h.iterate _
end MMN.Flip
namespace MMN.Glider
open KneserW
theorem root_bits (D : List Bool) (hD : IsDyck D) :
    (∀ p ∈ ups D, p < D.length ∧ D.getD p false = true) ∧
    (∀ p ∈ dns D, p < D.length ∧ D.getD p false = false) := by
  constructor
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hj' := List.mem_range.mp hj
    have hs := lastUp_spec D (by omega : 1 ≤ j+1) (by omega)
    exact ⟨hs.1.trans_le (peak_spec D).1,hs.2.1⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hj' := List.mem_range.mp (List.mem_reverse.mp hj)
    have hs := lastDown_spec D hD.1 (by omega : 1 ≤ j+1) (by omega)
    exact ⟨hs.2.1,by simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hs.2.1, Option.getD_some] using hs.2.2.1⟩
end MMN.Glider
namespace MMN.Glider
open KneserW
def mountain (a : ℕ) : List Bool := List.replicate a true ++ List.replicate a false
@[simp] theorem mountain_length (a : ℕ) : (mountain a).length = 2*a := by
  simp [mountain]; omega
theorem ht_replicate_bool (a : ℕ) (b : Bool) :
    ht (List.replicate a b) = if b then (a : ℤ) else -(a : ℤ) := by
  induction a with
  | zero => simp
  | succ a ih => cases b <;> simp [List.replicate_succ, ih] <;> omega
theorem mountain_height (a t : ℕ) :
    hAt (mountain a) t = ((min t a : ℕ) : ℤ) - ((min (t-a) a : ℕ) : ℤ) := by
  simp [mountain, hAt, List.take_append, ht_append, ht_replicate_bool, sub_eq_add_neg]
theorem mountain_dyck (a : ℕ) : IsDyck (mountain a) := by
  constructor
  · have hh := mountain_height a (2*a)
    rw [← mountain_length a, hAt_length] at hh
    rw [mountain_length] at hh
    simpa [show 2*a-a=a by omega, Nat.min_eq_right (by omega : a ≤ 2*a)] using hh
  · intro t
    change 0 ≤ hAt (mountain a) t
    rw [mountain_height]
    omega
theorem mountain_primitive (a t : ℕ) (ht : 0 < t) (hlt : t < 2*a) :
    0 < hAt (mountain a) t := by
  rw [mountain_height]; omega
theorem mountain_maxH (a : ℕ) : maxH (mountain a) = a := by
  have hlo := hAt_le_maxH (mountain a) (t := a) (by simp; omega)
  rw [mountain_height] at hlo
  have hhi := (peak_spec (mountain a)).2
  rw [mountain_height] at hhi
  omega
theorem mountain_bit (a j : ℕ) (hj : j < 2*a) :
    (mountain a).getD j false = decide (j < a) := by
  by_cases h : j < a
  · rw [mountain, List.getD_append _ _ _ _ (by simpa using h)]
    simp [h]
  · rw [mountain, List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp [h]
theorem mountain_roots (a : ℕ) :
    ups (mountain a) = List.range a ∧
    dns (mountain a) = (List.range a).map (a+·) := by
  have hu : ∀ j < a, lastUp (mountain a) (j+1) = j := by
    intro j hj
    have hs := lastUp_spec (mountain a) (by omega : 1 ≤ j+1)
      (by rw [mountain_maxH]; omega)
    have hb : lastUp (mountain a) (j+1) < 2*a := by
      have := (peak_spec (mountain a)).1
      rw [mountain_length] at this
      omega
    rw [mountain_bit a _ hb] at hs
    have hh := hs.2.2.1
    rw [mountain_height] at hh
    have := of_decide_eq_true hs.2.1
    omega
  have hd : ∀ j < a, lastDown (mountain a) (j+1) = 2*a-(j+1) := by
    intro j hj
    have hs := lastDown_spec (mountain a) (mountain_dyck a).1
      (by omega : 1 ≤ j+1) (by rw [mountain_maxH]; omega)
    have hb : lastDown (mountain a) (j+1) < 2*a := by simpa using hs.2.1
    have hbit : (mountain a).getD (lastDown (mountain a) (j+1)) false = false := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2.1,
        Option.getD_some] using hs.2.2.1
    rw [mountain_bit a _ hb] at hbit
    have hh := hs.2.2.2.1
    rw [mountain_height] at hh
    have := of_decide_eq_false hbit
    omega
  constructor
  · simp only [ups, mountain_maxH]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simpa using hu i (by simpa using hj)
  · simp only [dns, mountain_maxH]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_map, List.length_reverse, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
      rw [hd _ (by omega)]
      omega
theorem adjacent_of_no_between (xs : List ℕ) (hs : xs.Pairwise (· < ·))
    {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) (hab : a < b)
    (hgap : ∀ c ∈ xs, a < c → c < b → False) : (a,b) ∈ xs.zip xs.tail := by
  induction xs with
  | nil => simp at ha
  | cons c xs ih =>
    have hp := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha
    · cases xs with
      | nil => simp at hb; omega
      | cons d ds =>
        have hcd := hp.1 d (by simp)
        have hdb : d = b := by
          rcases List.mem_cons.mp hb with he | hb
          · omega
          rcases List.mem_cons.mp hb with he | hb
          · exact he.symm
          · have hlt := (List.pairwise_cons.mp hp.2).1 b hb
            exact (hgap d (by simp) hcd hlt).elim
        subst b
        simp
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (by
        intro he; have := hp.1 a ha; omega)
      have hh := ih hp.2 ha hb' (fun c hc => hgap c (by simp [hc]))
      cases xs with
      | nil => simp at ha
      | cons d ds => exact List.mem_cons_of_mem _ hh
theorem suffix_hill (P H : List Bool) (hP : IsDyck P) (hH : IsDyck H)
    (hne : H ≠ []) (hpr : ∀ t, 0 < t → t < H.length → 0 < hAt H t) :
    (P.length,H) ∈ hills (P++H) := by
  let zs := (List.range ((P++H).length+1)).filter fun t => decide (hAt (P++H) t = 0)
  have height : ∀ t, hAt (P++H) (P.length+t) = hAt H t := by
    intro t
    simp only [hAt, List.take_append, List.take_of_length_le (by omega : P.length ≤ P.length+t),
      Nat.add_sub_cancel_left, ht_append, hP.1, zero_add]
  have ha : P.length ∈ zs := by
    simp [zs, hAt, List.take_append, hP.1]
  have hb : (P++H).length ∈ zs := by
    simp [zs, height, hAt_length, hH.1]
  have hadj := adjacent_of_no_between zs (List.pairwise_lt_range.filter _) ha hb
    (by have := List.length_pos_iff.mpr hne; simp only [List.length_append]; omega) ?_
  · apply List.mem_map.mpr
    refine ⟨(P.length,(P++H).length),hadj,?_⟩
    simp [seg]
  · intro c hc hca hcb
    have hz : hAt (P++H) c = 0 := by simpa [zs] using (List.mem_filter.mp hc).2
    have hc' : c = P.length + (c-P.length) := by omega
    rw [hc', height] at hz
    have := hpr (c-P.length) (by omega) (by simp only [List.length_append] at hcb; omega)
    omega
theorem mountain_suffix_root (P : List Bool) (hP : IsDyck P) (a : ℕ) (ha : 0 < a) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length ∈
      gamma (P ++ mountain a) := by
  unfold gamma
  rw [gammaF_succ]
  apply List.mem_flatMap.mpr
  refine ⟨(P.length,mountain a),suffix_hill P (mountain a) hP (mountain_dyck a)
    (by intro he; have := congrArg List.length he; simp at this; omega)
    (by intro t ht hlt; exact mountain_primitive a t ht (by simpa using hlt)),?_⟩
  apply List.mem_map.mpr
  refine ⟨⟨ups (mountain a),dns (mountain a)⟩,List.mem_cons_self,?_⟩
  rw [(mountain_roots a).1,(mountain_roots a).2]
end MMN.Glider
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem dyck_suffix_contains_mountain (L D : List Bool) (hD : IsDyck D) (hne : D ≠ [])
    (a : ℕ) (hDL : D <:+ L) (hML : mountain a <:+ L) : mountain a <:+ D := by
  rcases List.suffix_or_suffix_of_suffix hML hDL with h | h
  · exact h
  · obtain ⟨P,hP⟩ := h
    have hlen := congrArg List.length hP
    have hpht := congrArg ht hP
    rw [ht_append, hD.1, (mountain_dyck a).1, add_zero] at hpht
    have hz : P = [] := by
      by_contra hp
      have ht : hAt (mountain a) P.length = 0 := by
        rw [← hP]
        simpa [hAt] using hpht
      have hpos := List.length_pos_iff.mpr hp
      have hdpos := List.length_pos_iff.mpr hne
      have hpr := mountain_primitive a P.length hpos (by simp at hlen; omega)
      omega
    rw [hz, List.nil_append] at hP
    rw [hP]
theorem dyck_prefix_of_append (P H : List Bool) (h : IsDyck (P++H)) (hH : IsDyck H) :
    IsDyck P := by
  have hz : ht P = 0 := by have := h.1; rw [ht_append, hH.1, add_zero] at this; exact this
  refine ⟨hz,?_⟩
  intro t
  by_cases ht : t ≤ P.length
  · simpa [List.take_append, Nat.sub_eq_zero_of_le ht] using h.2 t
  · simpa only [List.take_of_length_le (by omega : P.length ≤ t), hz] using (le_refl (0 : ℤ))
theorem split_last_block (Ds : List (List Bool)) (hne : Ds ≠ []) :
    ∃ P D, Ds = P ++ [D] := by
  induction Ds with
  | nil => contradiction
  | cons D Ds ih =>
    by_cases he : Ds = []
    · subst Ds; exact ⟨[],D,rfl⟩
    · obtain ⟨P,E,hP⟩ := ih he
      exact ⟨D::P,E,by simp [hP]⟩
theorem fU_append (P S : List (List Bool)) : fU (P++S) = fU P ++ fU S := by
  simp [fU]
theorem cut_mountain_suffix (Ds : List (List Bool)) (hne : Ds ≠ [])
    (hD : ∀ D ∈ Ds, IsDyck D) (a : ℕ)
    (hM : mountain a <:+ xU Ds)
    (hmatched : (fU Ds).getD ((xU Ds).length-1) false = true) :
    ∃ P E, Ds = P ++ [E ++ mountain a] ∧ IsDyck E := by
  obtain ⟨P,D,rfl⟩ := split_last_block Ds hne
  have hd := hD D (by simp)
  have hdne : D ≠ [] := by
    intro he
    subst D
    have hf : fU (P++[[]]) = fU P ++ [false] := by simp [fU_append, fU_cons, fU]
    have hl : (xU (P++[[]])).length = (fU P).length+1 := by
      rw [xU_append, fU_length]
      simp [xU_cons, show xU [] = [] from rfl]
    rw [hf, hl, Nat.add_sub_cancel] at hmatched
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self] at hmatched
    contradiction
  have hs : D <:+ xU (P++[D]) := by
    refine ⟨xU P ++ [false],?_⟩
    simp [xU_append, xU_cons, show xU [] = [] from rfl]
  obtain ⟨E,hE⟩ := dyck_suffix_contains_mountain _ D hd hdne a hs hM
  refine ⟨P,E,by rw [hE],?_⟩
  exact dyck_prefix_of_append E (mountain a) (hE ▸ hd) (mountain_dyck a)
variable {n : ℕ} [NeZero n]
theorem mountain_suffix_atCut (Ds : List (List Bool)) (hne : Ds ≠ [])
    (hD : ∀ D ∈ Ds, IsDyck D) (a : ℕ) (ha : 0 < a) (c : Fin n)
    (hM : mountain a <:+ xU Ds)
    (hmatched : (fU Ds).getD ((xU Ds).length-1) false = true) :
    (((List.range a).map fun j : ℕ => c + (((xU Ds).length-2*a+j : ℕ) : Fin n)),
     ((List.range a).map fun j : ℕ => c + (((xU Ds).length-2*a+a+j : ℕ) : Fin n))) ∈
      atCut (xU Ds) c := by
  obtain ⟨P,E,hPE,hE⟩ := cut_mountain_suffix Ds hne hD a hM hmatched
  rw [atCut_xU Ds hD, hPE, scanGliders_append]
  apply List.mem_append_right
  rw [scanGliders]
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨(Gl.mk (List.range a) ((List.range a).map (a+·))).shift E.length,
    mountain_suffix_root E hE a ha,?_⟩
  have hl : (xU (P ++ [E ++ mountain a])).length = (xU P).length+1+E.length+2*a := by
    simp [xU_append, xU_cons, show xU [] = [] from rfl]; omega
  dsimp [Gl.shift]
  simp only [List.map_map, Function.comp_def, hl]
  have he : (xU P).length+1+E.length+2*a-2*a = (xU P).length+1+E.length := by omega
  rw [he]
  congr 1 <;> apply List.map_congr_left <;> intro j hj <;> push_cast <;> ring
end MMN.Glider
namespace MMN.Flip
open KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem glider_eq_of_shared_position (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g h : GlV n) (hg : g ∈ gliders x) (hh : h ∈ gliders x) (p : Fin n)
    (hgp : p ∈ g.A ++ g.B) (hhp : p ∈ h.A ++ h.B) : g = h := by
  classical
  by_contra hne
  have hpair := (List.nodup_flatMap.mp (gliders_partition x hx).1).2
  letI : Std.Symm (fun g h : GlV n => List.Disjoint (g.A ++ g.B) (h.A ++ h.B)) :=
    ⟨fun _ _ h => h.symm⟩
  have hd := hpair.forall hg hh hne
  exact List.disjoint_left.mp hd hgp hhp
theorem slow_candidates_exclusive (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a : ℕ) (ha : 0 < a) (st : Fin n) :
    ¬ (SlowBlock x a st ∧ SlowBlock x a (st+(a : Fin n))) := by
  rintro ⟨⟨g,hg,hgs,hgA,hgB⟩,⟨h,hh,hhs,hhA,hhB⟩⟩
  have hpB : st+(a : Fin n) ∈ g.B := by
    rw [hgB]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr ha,by simp⟩
  have hpA : st+(a : Fin n) ∈ h.A := by
    rw [hhA]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr ha,by simp⟩
  have he := glider_eq_of_shared_position x hx g h hg hh (st+(a : Fin n))
    (List.mem_append_right _ hpB) (List.mem_append_left _ hpA)
  have hd := (List.nodup_flatMap.mp (gliders_partition x hx).1).1 g hg
  rw [← he] at hpA
  exact List.disjoint_left.mp hd.disjoint hpA hpB
theorem SlowBlock.rightmost_of_unmatched {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hx : 2*x.card < n) (ha : 0 < a)
    (he : st + ((2*a : ℕ) : Fin n) ∉ x)
    (hef : st + ((2*a : ℕ) : Fin n) ∉ fac x) : SlowRightmost x a st := by
  refine ⟨hs,?_⟩
  intro hnext
  have hm := hnext.matched hx 0 (by omega)
  simp only [Nat.cast_zero, add_zero] at hm
  exact hm.elim he hef
end MMN.Flip
namespace MMN.Flip
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem OpenBlock.length_lt {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) : 2*a < n := by
  have hb : Bump x a st := ⟨h.1,h.2.1⟩
  have hm : ∀ j < 2*a, st+(j : Fin n) ∈ x ∨ st+(j : Fin n) ∈ fac x := by
    intro j hj
    by_cases hj' : j < a
    · exact Or.inl (h.1 j hj')
    · have hh := hb.zeros_mem_fac (j-a) (by omega)
      rw [Nat.add_sub_cancel' (by omega : a ≤ j)] at hh
      exact Or.inr hh
  by_contra hn
  have hj : (2*a)%n < 2*a := (Nat.mod_lt _ (NeZero.pos n)).trans_le (by omega)
  have hh := hm ((2*a)%n) hj
  have hc : (((2*a)%n : ℕ) : Fin n) = ((2*a : ℕ) : Fin n) := by
    apply Fin.ext
    simp only [Fin.val_natCast, Nat.mod_mod]
  rw [hc] at hh
  exact hh.elim h.2.2.1 h.2.2.2
theorem OpenBlock.cut_suffix {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) :
    mountain a <:+ (word x).rotate (st+((2*a : ℕ) : Fin n)).val := by
  classical
  let c : Fin n := st+((2*a : ℕ) : Fin n)
  let L := (word x).rotate c.val
  have hl : L.length = n := by simp [L, word]
  have hn := h.length_lt
  have he : ∀ j : ℕ, c+((n-2*a+j : ℕ) : Fin n) = st+(j : Fin n) := by
    intro j
    dsimp [c]
    rw [add_assoc, ← Nat.cast_add]
    have hh : 2*a+(n-2*a+j) = n+j := by omega
    rw [hh, Nat.cast_add, Fin.natCast_self, zero_add]
  have hd : L.drop (n-2*a) = mountain a := by
    apply List.ext_getElem
    · simp only [List.length_drop, hl, mountain_length]; omega
    · intro j hj hj'
      have hj2 : j < 2*a := by simpa only [mountain_length] using hj'
      have hh := word_rotate_getD x c (n-2*a+j) (by omega)
      rw [he] at hh
      have hdrop : (L.drop (n-2*a)).getD j false = L.getD (n-2*a+j) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hbits : decide (st+(j : Fin n) ∈ x) = decide (j<a) := by
        by_cases hja : j<a
        · simp [h.1 j hja, hja]
        · have hh := h.2.1 (j-a) (by omega)
          rw [Nat.add_sub_cancel' (by omega : a ≤ j)] at hh
          simp [hh, hja]
      have hgd : (L.drop (n-2*a)).getD j false = (mountain a).getD j false := by
        rw [hdrop, show L = (word x).rotate c.val from rfl, hh, hbits, mountain_bit a j hj2]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hj', Option.getD_some] using hgd
  refine ⟨L.take (n-2*a),?_⟩
  rw [← hd, List.take_append_drop]
theorem OpenBlock.slowBlock {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) (hx : 2*x.card < n) (ha : 0 < a) : SlowBlock x a st := by
  classical
  let c : Fin n := st+((2*a : ℕ) : Fin n)
  obtain ⟨Ds,hne,hD,hword,hfac⟩ := cut_exists x hx c h.2.2.1 h.2.2.2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hM : mountain a <:+ xU Ds := by rw [← hword]; exact h.cut_suffix
  have hmatched : (fU Ds).getD ((xU Ds).length-1) false = true := by
    rw [hlen, ← hfac, word_rotate_getD _ c _ (by have := NeZero.pos n; omega)]
    apply decide_eq_true
    have hb : Bump x a st := ⟨h.1,h.2.1⟩
    have hm := hb.zeros_mem_fac (a-1) (by omega)
    convert hm using 1
    have hn := h.length_lt
    have he : c+((n-1 : ℕ) : Fin n) = st+((a+(a-1) : ℕ) : Fin n) := by
      dsimp [c]
      rw [add_assoc, ← Nat.cast_add]
      have hh : 2*a+(n-1) = n+(a+(a-1)) := by omega
      rw [hh, Nat.cast_add, Fin.natCast_self, zero_add]
    exact he
  have hm := mountain_suffix_atCut Ds hne hD a ha c hM hmatched
  rw [hlen] at hm
  have he : ∀ j : ℕ, c+((n-2*a+j : ℕ) : Fin n) = st+(j : Fin n) := by
    intro j
    dsimp [c]
    rw [add_assoc, ← Nat.cast_add]
    have hh : 2*a+(n-2*a+j) = n+j := by have := h.length_lt; omega
    rw [hh, Nat.cast_add, Fin.natCast_self, zero_add]
  have heB : ∀ j : ℕ, c+((n-2*a+a+j : ℕ) : Fin n) = st+((a+j : ℕ) : Fin n) := by
    intro j; simpa only [Nat.add_assoc] using he (a+j)
  simp only [he, heB] at hm
  rw [← hword] at hm
  have hperm := gliders_cut_indep x hx c h.2.2.1 h.2.2.2
  have hm' := hperm.mem_iff.mp hm
  obtain ⟨g,hg,hgAB⟩ := List.mem_map.mp hm'
  have hp := Prod.mk.inj hgAB
  refine ⟨g,hg,?_,hp.1,hp.2⟩
  simp only [GlV.speed, hp.1, List.length_map, List.length_range]
theorem OpenBlock.slowRightmost {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) (hx : 2*x.card < n) (ha : 0 < a) : SlowRightmost x a st :=
  (h.slowBlock hx ha).rightmost_of_unmatched hx ha h.2.2.1 h.2.2.2
theorem slow_transition_of_exposed_candidate (x : Finset (Fin n))
    (hx : 2*x.card < n) (a : ℕ) (ha : 0 < a) (st : Fin n)
    (ho : OpenBlock a st (fac x) ∨ OpenBlock a (st+(a : Fin n)) (fac x)) :
    SlowRightmost (fac x) a st ∨
      (SlowRightmost (fac x) a (st+(a : Fin n)) ∧
        OpenBlock a (st+(a : Fin n)) (fac x)) := by
  have hy : 2*(fac x).card < n := by rw [card_fac x hx]; exact hx
  rcases ho with ho | ho
  · exact Or.inl (ho.slowRightmost hy ha)
  · exact Or.inr ⟨ho.slowRightmost hy ha,ho⟩
theorem slowStep_iff_unexposed_stays (x : Finset (Fin n)) (hx : 2*x.card < n) :
    SlowStep x ↔ ∀ st, SlowRightmost x (v1 x) st →
      ¬ OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x) →
      SlowRightmost (fac x) (v1 x) st := by
  constructor
  · intro hs st hst hm
    rcases hs st hst with hs | hs
    · exact hs
    · exact (hm hs.2).elim
  · intro hc st hst
    by_cases hm : OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x)
    · exact slow_transition_of_exposed_candidate x hx (v1 x) (v1_pos x) st (Or.inr hm)
    exact Or.inl (hc st hst hm)
end MMN.Flip
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem root_mem_gammaF {D H : List Bool} {o f : ℕ}
    (hh : (o,H) ∈ hills D) :
    (Gl.mk (ups H) (dns H)).shift o ∈ gammaF (f+1) D := by
  rw [gammaF_succ]
  exact List.mem_flatMap.mpr ⟨(o,H),hh,List.mem_map.mpr
    ⟨⟨ups H,dns H⟩,List.mem_cons_self,rfl⟩⟩
variable {n : ℕ} [NeZero n]
def placeGlider (c : Fin n) (o : ℕ) (g : Gl) : GlV n :=
  ⟨g.A.map (fun j => c+((o+j : ℕ) : Fin n)),
   g.B.map (fun j => c+((o+j : ℕ) : Fin n))⟩
theorem placeGlider_mem {x : Finset (Fin n)} {oD : ℕ × List Bool} {g : Gl}
    (hD : oD ∈ blocks ((word x).rotate (cut0 x).val)) (hg : g ∈ gamma oD.2) :
    placeGlider (cut0 x) oD.1 g ∈ gliders x :=
  List.mem_flatMap.mpr ⟨oD,hD,List.mem_map.mpr ⟨g,hg,rfl⟩⟩
end MMN.Glider
namespace MMN.Flip
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem no_slowBlock_at_other_glider (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a : ℕ) (ha : 0 < a) (st : Fin n) (g : GlV n) (hg : g ∈ gliders x)
    (hp : st ∈ g.A ++ g.B) (hs : g.speed ≠ a) : ¬ SlowBlock x a st := by
  rintro ⟨q,hq,hqa,hA,hB⟩
  have hpq : st ∈ q.A := by
    rw [hA]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr ha,by simp⟩
  have he := glider_eq_of_shared_position x hx g q hg hq st hp
    (List.mem_append_left _ hpq)
  exact hs (he ▸ hqa)
end MMN.Flip
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem child_endpoint_root (H : List Bool) (hH : IsDyck H) (hne : H ≠ [])
    (u : ℕ) (E : List Bool) (hE : (u,E) ∈ children H) :
    u+E.length ∈ ups H ++ dns H := by
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at hE
  rcases hE with (hE | hE) | hE
  · obtain ⟨⟨l,r⟩,hlr,he⟩ := hE
    cases he
    have hr : r ∈ ups H := List.mem_of_mem_tail (List.of_mem_zip hlr).2
    have hlt := zip_tail_lt (ups_pairwise H) hlr
    have hb := (root_bits H hH).1 r hr
    have he : l+1+(seg H (l+1) r).length = r := by
      rw [length_seg H _ hb.1.le]; omega
    rw [he]
    exact List.mem_append_left _ hr
  · obtain ⟨⟨l,r⟩,hlr,he⟩ := hE
    cases he
    have hr : r ∈ dns H := List.mem_of_mem_tail (List.of_mem_zip hlr).2
    have hlt := zip_tail_lt (dns_pairwise H hH.1) hlr
    have hb := (root_bits H hH).2 r hr
    have he : l+1+((seg H (l+1) r).map not).length = r := by
      rw [List.length_map, length_seg H _ hb.1.le]; omega
    rw [he]
    exact List.mem_append_right _ hr
  · cases hE
    have hpos := maxH_pos hH hne
    have hhead : (dns H).headD 0 = lastDown H (maxH H) := by
      simpa [dns, List.map_reverse] using down_head H hpos
    have hs := lastDown_spec H hH.1 hpos le_rfl
    have he : peak H+((seg H (peak H) ((dns H).headD 0)).map not).length =
        lastDown H (maxH H) := by
      rw [hhead,List.length_map,length_seg H _ hs.2.1.le]; omega
    rw [he]
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨maxH H-1,List.mem_reverse.mpr (List.mem_range.mpr (by omega)),by congr 1; omega⟩
theorem mountain_suffix_root_mem_gammaF (P : List Bool) (hP : IsDyck P)
    (a f : ℕ) (ha : 0 < a) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length ∈
      gammaF (f+1) (P++mountain a) := by
  have hh := suffix_hill P (mountain a) hP (mountain_dyck a)
    (by intro he; have := congrArg List.length he; simp at this; omega)
    (by intro t ht hlt; exact mountain_primitive a t ht (by simpa using hlt))
  simpa [(mountain_roots a).1,(mountain_roots a).2] using root_mem_gammaF (f := f) hh
theorem mountain_suffix_maxH (P : List Bool) (hP : IsDyck P) (a : ℕ) :
    a ≤ maxH (P++mountain a) := by
  have hh := hAt_le_maxH (P++mountain a) (t := P.length+a) (by simp; omega)
  have he : hAt (P++mountain a) (P.length+a) = hAt (mountain a) a := by
    simp only [hAt, List.take_append,
      List.take_of_length_le (by omega : P.length ≤ P.length+a),
      Nat.add_sub_cancel_left, ht_append, hP.1, zero_add]
  rw [he, mountain_height] at hh
  simp only [min_self, Nat.sub_self, Nat.zero_min, Nat.cast_zero, sub_zero] at hh
  exact_mod_cast hh
variable {n : ℕ} [NeZero n]
def ChildTailAt (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ∃ oD ∈ blocks ((word x).rotate (cut0 x).val), ∃ o H,
    (o,H) ∈ hills oD.2 ∧ ∃ u P, (u,P++mountain a) ∈ children H ∧ IsDyck P ∧
    st = cut0 x + ((oD.1+o+u+P.length : ℕ) : Fin n)
end MMN.Glider
namespace MMN.Flip
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem childTailAt_slowRightmost {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hx : 2*x.card < n) (ha : 0 < a) (hc : ChildTailAt x a st) :
    SlowRightmost x a st := by
  obtain ⟨⟨d,D⟩,hD,o,H,hH,u,P,hchild,hP,rfl⟩ := hc
  have hdy := cut_blocks_dyck x hx (d,D) hD
  have hh := hills_spec hdy hH
  have hshort := children_short H hh.1 hh.2 _ hchild
  have hsmall := children_maxH_lt H hh.1 hh.2 (hills_primitive hdy hH) _ hchild
  dsimp at hshort hsmall
  have hspeed : a < maxH H := (mountain_suffix_maxH P hP a).trans_lt hsmall
  have hlen : H.length ≤ D.length := hills_length_le hH
  have hroot : (Gl.mk (ups H) (dns H)).shift o ∈ gamma D := root_mem_gammaF hH
  have hmroot : (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length ∈
      gammaF D.length (P++mountain a) := by
    have hdpos : D.length ≠ 0 := by
      simp only [List.length_append,mountain_length] at hshort
      omega
    obtain ⟨f,hf⟩ := Nat.exists_eq_succ_of_ne_zero hdpos
    rw [hf]
    exact mountain_suffix_root_mem_gammaF P hP a f ha
  have hmchild := mem_gammaF_child hH hchild hmroot
  change (((Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length).shift u).shift o ∈
    gamma D at hmchild
  have hmem := placeGlider_mem hD hmchild
  have hmemroot := placeGlider_mem hD hroot
  have hend := child_endpoint_root H hh.1 hh.2 u (P++mountain a) hchild
  simp only [List.length_append,mountain_length] at hend
  constructor
  · refine ⟨_,hmem,?_,?_,?_⟩
    · simp [placeGlider, Gl.shift, GlV.speed]
    · simp only [placeGlider, Gl.shift, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro j hj
      push_cast
      ring
    · simp only [placeGlider, Gl.shift, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro j hj
      push_cast
      ring
  · apply no_slowBlock_at_other_glider x hx a ha _ _ hmemroot
    · change _ ∈ ((ups H).map (o+·)).map (fun j => cut0 x+((d+j : ℕ) : Fin n)) ++
        ((dns H).map (o+·)).map (fun j => cut0 x+((d+j : ℕ) : Fin n))
      rw [← List.map_append, ← List.map_append]
      apply List.mem_map.mpr
      refine ⟨o+(u+(P.length+2*a)),List.mem_map.mpr ⟨_,hend,rfl⟩,?_⟩
      push_cast
      ring
    · simpa [placeGlider, Gl.shift, GlV.speed, ups] using (ne_of_gt hspeed)
end MMN.Flip
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
def BaseBeforeHigherAt (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ∃ oD ∈ blocks ((word x).rotate (cut0 x).val), ∃ o H,
    (o,mountain a) ∈ hills oD.2 ∧
    (o+2*a,H) ∈ hills oD.2 ∧ a < maxH H ∧
    st = cut0 x + ((oD.1+o : ℕ) : Fin n)
end MMN.Glider
namespace MMN.Flip
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem baseBeforeHigherAt_slowRightmost {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hx : 2*x.card < n) (ha : 0 < a) (hc : BaseBeforeHigherAt x a st) :
    SlowRightmost x a st := by
  obtain ⟨⟨d,D⟩,hD,o,H,hM,hH,hspeed,rfl⟩ := hc
  have hdy := cut_blocks_dyck x hx (d,D) hD
  have hh := hills_spec hdy hH
  have hroot : (Gl.mk (ups H) (dns H)).shift (o+2*a) ∈ gamma D :=
    root_mem_gammaF hH
  have hmroot : (Gl.mk (List.range a) ((List.range a).map (a+·))).shift o ∈ gamma D := by
    simpa [gamma, (mountain_roots a).1,(mountain_roots a).2] using
      (root_mem_gammaF (f := D.length) hM)
  have hmem := placeGlider_mem hD hmroot
  have hmemroot := placeGlider_mem hD hroot
  have hzero : 0 ∈ ups H := by
    apply List.mem_map.mpr
    refine ⟨0,List.mem_range.mpr (by omega),?_⟩
    exact lastUp_one H hh.1 hh.2 (hills_primitive hdy hH)
  constructor
  · refine ⟨_,hmem,?_,?_,?_⟩
    · simp [placeGlider, Gl.shift, GlV.speed]
    · simp only [placeGlider, Gl.shift, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro j hj
      push_cast
      ring
    · simp only [placeGlider, Gl.shift, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro j hj
      push_cast
      ring
  · apply no_slowBlock_at_other_glider x hx a ha _ _ hmemroot
    · apply List.mem_append_left
      change _ ∈ ((ups H).map (o+2*a+·)).map (fun j => cut0 x+((d+j : ℕ) : Fin n))
      apply List.mem_map.mpr
      refine ⟨o+2*a,List.mem_map.mpr ⟨0,hzero,by simp⟩,?_⟩
      push_cast
      ring
    · simpa [placeGlider, Gl.shift, GlV.speed, ups] using (ne_of_gt hspeed)
def StationaryCertificate (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ChildTailAt (fac x) a st ∨ BaseBeforeHigherAt (fac x) a st
theorem stationary_of_certificate {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hx : 2*x.card < n) (ha : 0 < a) (hc : StationaryCertificate x a st) :
    SlowRightmost (fac x) a st := by
  have hy : 2*(fac x).card < n := by rw [card_fac x hx]; exact hx
  exact hc.elim (childTailAt_slowRightmost hy ha) (baseBeforeHigherAt_slowRightmost hy ha)
end MMN.Flip
namespace MMN.Flip
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
def GliderImage (g h : GlV n) : Prop := h = g ∨ h.A = g.B
theorem glider_B_nonempty (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g : GlV n) (hg : g ∈ gliders x) : g.B ≠ [] := by
  have hw := gliders_wf x hx g hg
  intro he
  rw [he] at hw
  simp only [List.length_nil] at hw
  omega
theorem gliders_nodup (x : Finset (Fin n)) (hx : 2*x.card < n) :
    (gliders x).Nodup := by
  have hp := (List.nodup_flatMap.mp (gliders_partition x hx).1).2
  apply hp.imp_of_mem
  intro g h hg hh hd he
  subst h
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (glider_B_nonempty x hx g hg)
  exact List.disjoint_left.mp hd (List.mem_append_right _ hp) (List.mem_append_right _ hp)
theorem gliderImage_injective (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g j h : GlV n) (hg : g ∈ gliders x) (hj : j ∈ gliders x)
    (hr : GliderImage g h) (hs : GliderImage j h) : g = j := by
  rcases hr with hr | hr
  · subst h
    rcases hs with hs | hs
    · exact hs
    · obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (glider_B_nonempty x hx j hj)
      exact glider_eq_of_shared_position x hx g j hg hj p
        (List.mem_append_left _ (hs.symm ▸ hp)) (List.mem_append_right _ hp)
  · rcases hs with hs | hs
    · subst h
      obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (glider_B_nonempty x hx g hg)
      exact glider_eq_of_shared_position x hx g j hg hj p
        (List.mem_append_right _ hp) (List.mem_append_left _ (hr.symm ▸ hp))
    · obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (glider_B_nonempty x hx g hg)
      have he : g.B = j.B := hr.symm.trans hs
      exact glider_eq_of_shared_position x hx g j hg hj p
        (List.mem_append_right _ hp) (List.mem_append_right _ (he ▸ hp))
theorem list_relation_bijection {α β : Type*} (xs : List α) (ys : List β)
    (hxs : xs.Nodup) (hys : ys.Nodup) (hlen : xs.length = ys.length)
    (R : α → β → Prop)
    (hinj : ∀ g ∈ xs, ∀ j ∈ xs, ∀ h, R g h → R j h → g = j)
    (hex : ∀ g ∈ xs, ∃ h ∈ ys, R g h) :
    ∃ F : {g // g ∈ xs} → {h // h ∈ ys},
      Function.Bijective F ∧ ∀ g, R g.val (F g).val := by
  classical
  let F : {g // g ∈ xs} → {h // h ∈ ys} := fun g =>
    ⟨Classical.choose (hex g.val g.property), (Classical.choose_spec (hex g.val g.property)).1⟩
  have hF : ∀ g, R g.val (F g).val := fun g =>
    (Classical.choose_spec (hex g.val g.property)).2
  have hI : Function.Injective F := by
    intro g j he
    apply Subtype.ext
    apply hinj g.val g.property j.val j.property (F g).val (hF g)
    rw [he]
    exact hF j
  have hc : Fintype.card {g // g ∈ xs} = Fintype.card {h // h ∈ ys} := by
    rw [Fintype.card_of_subtype xs.toFinset (fun _ => List.mem_toFinset),
      Fintype.card_of_subtype ys.toFinset (fun _ => List.mem_toFinset),
      List.toFinset_card_of_nodup hxs, List.toFinset_card_of_nodup hys]
    exact hlen
  exact ⟨F,(Fintype.bijective_iff_injective_and_card F).mpr ⟨hI,hc⟩,hF⟩
noncomputable def speedGliders (x : Finset (Fin n)) (a : ℕ) : List (GlV n) := by
  classical
  exact (gliders x).filter (fun g => decide (g.speed = a))
@[simp] theorem mem_speedGliders (x : Finset (Fin n)) (a : ℕ) (g : GlV n) :
    g ∈ speedGliders x a ↔ g ∈ gliders x ∧ g.speed = a := by
  classical
  simp [speedGliders]
private theorem exact_speed_count (gs : List (GlV n)) (a : ℕ) (ha : 0 < a) :
    (gs.filter (fun g => decide (g.speed = a))).length =
      (gs.filter (fun g => decide (a-1 < g.speed))).length -
      (gs.filter (fun g => decide (a < g.speed))).length := by
  have hc : (gs.filter (fun g => decide (a-1 < g.speed))).length =
      (gs.filter (fun g => decide (g.speed = a))).length +
      (gs.filter (fun g => decide (a < g.speed))).length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      by_cases he : g.speed = a
      · have hl : a-1 < g.speed := by omega
        have hn : ¬ a < g.speed := by omega
        simp [he,hl,hn,ih,show a-1<a from by omega]
        omega
      · by_cases hl : a < g.speed
        · have hl' : a-1 < g.speed := by omega
          simp [he,hl,hl',ih,Nat.add_assoc]
        · have hl' : ¬ a-1 < g.speed := by omega
          simp [he,hl,hl',ih]
  omega
theorem speedGliders_length_fac (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a : ℕ) (ha : 0 < a) : (speedGliders x a).length = (speedGliders (fac x) a).length := by
  have hy : 2*(fac x).card < n := by rw [card_fac x hx]; exact hx
  unfold speedGliders
  rw [exact_speed_count _ a ha,exact_speed_count _ a ha,
    gliders_VW x hx (a-1),gliders_VW x hx a,
    gliders_VW (fac x) hy (a-1),gliders_VW (fac x) hy a]
  simp only [Q_word_fac x hx]
theorem speedGliders_predecessor (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a : ℕ) (ha : 0 < a)
    (hex : ∀ g ∈ speedGliders x a,
      ∃ h ∈ speedGliders (fac x) a, GliderImage g h)
    (h : GlV n) (hh : h ∈ speedGliders (fac x) a) :
    ∃ g ∈ speedGliders x a, GliderImage g h := by
  classical
  have hy : 2*(fac x).card < n := by rw [card_fac x hx]; exact hx
  obtain ⟨F,hF,hR⟩ := list_relation_bijection (speedGliders x a)
    (speedGliders (fac x) a)
    ((gliders_nodup x hx).filter _) ((gliders_nodup _ hy).filter _)
    (speedGliders_length_fac x hx a ha) GliderImage
    (fun g hg j hj h hr hs => gliderImage_injective x hx g j h
      ((mem_speedGliders x a g).mp hg).1 ((mem_speedGliders x a j).mp hj).1 hr hs) hex
  obtain ⟨g,hg⟩ := hF.2 ⟨h,hh⟩
  exact ⟨g.val,g.property,by simpa only [hg] using hR g⟩
end MMN.Flip
namespace MMN.Flip
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
def blockGlider (a : ℕ) (st : Fin n) : GlV n :=
  ⟨(List.range a).map (fun j : ℕ => st+(j : Fin n)),
   (List.range a).map (fun j => st+((a+j : ℕ) : Fin n))⟩
@[simp] theorem blockGlider_speed (a : ℕ) (st : Fin n) :
    (blockGlider a st).speed = a := by simp [blockGlider,GlV.speed]
theorem slowBlock_iff_blockGlider (x : Finset (Fin n)) (a : ℕ) (st : Fin n) :
    SlowBlock x a st ↔ blockGlider a st ∈ gliders x := by
  constructor
  · rintro ⟨g,hg,_,hA,hB⟩
    have he : g = blockGlider a st := by cases g; simp_all [blockGlider]
    exact he ▸ hg
  · intro h
    exact ⟨_,h,blockGlider_speed a st,rfl,rfl⟩
theorem minimum_glider_as_block (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hpos : 0 < x.card) (g : GlV n) (hg : g ∈ gliders x)
    (ha : g.speed = v1 x) : ∃ st, g = blockGlider (v1 x) st := by
  obtain ⟨st,hA,hB⟩ := gliders_clean x hx g hg (ha.trans (v1_eq_vmin x hx hpos))
  rw [ha] at hA hB
  change g.A = ((List.range (v1 x)).flatMap (fun j : ℕ => [(j : Fin n)])).map
    (fun j => st+j) at hA
  simp only [← List.map_eq_flatMap, List.map_map, Function.comp_def] at hA
  refine ⟨st,?_⟩
  cases g
  simp_all [blockGlider]
theorem blockGlider_A_injective (a : ℕ) (ha : 0 < a) :
    Function.Injective (fun st : Fin n => (blockGlider a st).A) := by
  intro s t he
  have hh := congrArg (fun L : List (Fin n) => L[0]?) he
  simpa [blockGlider,List.getElem?_map,List.getElem?_range,ha] using hh
theorem blockGlider_B (a : ℕ) (st : Fin n) :
    (blockGlider a st).B = (blockGlider a (st+(a : Fin n))).A := by
  simp [blockGlider,Nat.cast_add,add_assoc]
theorem blockGlider_image_iff (a : ℕ) (ha : 0 < a) (s t : Fin n) :
    GliderImage (blockGlider a s) (blockGlider a t) ↔
      t = s ∨ t = s+(a : Fin n) := by
  constructor
  · rintro (he | he)
    · exact Or.inl (blockGlider_A_injective a ha (congrArg GlV.A he))
    · rw [blockGlider_B] at he
      exact Or.inr (blockGlider_A_injective a ha he)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (blockGlider_B a s).symm
def MinimumForward (x : Finset (Fin n)) : Prop :=
  ∀ st, SlowBlock x (v1 x) st →
    SlowBlock (fac x) (v1 x) st ∨
      (SlowBlock (fac x) (v1 x) (st+(v1 x : Fin n)) ∧
        (¬ SlowBlock x (v1 x) (st+((2*v1 x : ℕ) : Fin n)) →
          OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x)))
theorem minimumForward_images (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hpos : 0 < x.card) (hf : MinimumForward x) :
    ∀ g ∈ speedGliders x (v1 x),
      ∃ h ∈ speedGliders (fac x) (v1 x), GliderImage g h := by
  intro g hg
  obtain ⟨hgm,hga⟩ := (mem_speedGliders x (v1 x) g).mp hg
  obtain ⟨s,rfl⟩ := minimum_glider_as_block x hx hpos g hgm hga
  have hs := (slowBlock_iff_blockGlider x (v1 x) s).mpr hgm
  rcases hf s hs with h | ⟨h,_⟩
  · exact ⟨_,(mem_speedGliders _ _ _).mpr
      ⟨(slowBlock_iff_blockGlider _ _ _).mp h,blockGlider_speed _ _⟩,Or.inl rfl⟩
  · exact ⟨_,(mem_speedGliders _ _ _).mpr
      ⟨(slowBlock_iff_blockGlider _ _ _).mp h,blockGlider_speed _ _⟩,
      (blockGlider_image_iff _ (v1_pos x) _ _).mpr (Or.inr rfl)⟩
theorem minimumForward_predecessor (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hpos : 0 < x.card) (hf : MinimumForward x) (t : Fin n)
    (ht : SlowBlock (fac x) (v1 x) t) :
    ∃ s, SlowBlock x (v1 x) s ∧ (t = s ∨ t = s+(v1 x : Fin n)) := by
  have hm : blockGlider (v1 x) t ∈ speedGliders (fac x) (v1 x) :=
    (mem_speedGliders _ _ _).mpr
      ⟨(slowBlock_iff_blockGlider _ _ _).mp ht,blockGlider_speed _ _⟩
  obtain ⟨g,hg,hr⟩ := speedGliders_predecessor x hx (v1 x) (v1_pos x)
    (minimumForward_images x hx hpos hf) _ hm
  obtain ⟨hgm,hga⟩ := (mem_speedGliders _ _ _).mp hg
  obtain ⟨s,rfl⟩ := minimum_glider_as_block x hx hpos g hgm hga
  exact ⟨s,(slowBlock_iff_blockGlider _ _ _).mpr hgm,
    (blockGlider_image_iff _ (v1_pos x) _ _).mp hr⟩
theorem stationary_rightmost_of_minimumForward (x : Finset (Fin n))
    (hx : 2*x.card < n) (hpos : 0 < x.card) (hf : MinimumForward x)
    (st : Fin n) (hs : SlowRightmost x (v1 x) st)
    (ht : SlowBlock (fac x) (v1 x) st) : SlowRightmost (fac x) (v1 x) st := by
  refine ⟨ht,?_⟩
  intro hn
  obtain ⟨q,hq,he | he⟩ := minimumForward_predecessor x hx hpos hf _ hn
  · exact hs.2 (he.symm ▸ hq)
  · have hqeq : st+(v1 x : Fin n) = q := by
      apply add_right_cancel (b := (v1 x : Fin n))
      calc
        (st+(v1 x : Fin n))+(v1 x : Fin n) = st+((2*v1 x : ℕ) : Fin n) := by push_cast; ring
        _ = q+(v1 x : Fin n) := he
    exact slow_candidates_exclusive x hx (v1 x) (v1_pos x) st ⟨hs.1,hqeq.symm ▸ hq⟩
theorem slowStep_of_minimumForward (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hpos : 0 < x.card) (hf : MinimumForward x) : SlowStep x := by
  intro st hs
  rcases hf st hs.1 with ht | ⟨ht,ho⟩
  · exact Or.inl (stationary_rightmost_of_minimumForward x hx hpos hf st hs ht)
  · have hopen := ho hs.2
    exact Or.inr ⟨hopen.slowRightmost (by rw [card_fac x hx]; exact hx) (v1_pos x),hopen⟩
end MMN.Flip
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
theorem seg_getD (D : List Bool) (o e j : ℕ) (hj : j < (seg D o e).length) :
    o+j < D.length ∧ (seg D o e).getD j false = D.getD (o+j) false := by
  have hh := hj
  simp only [seg, List.length_take, List.length_drop] at hh
  refine ⟨by omega,?_⟩
  simp only [seg, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by omega : j < e-o), List.getElem?_drop]
theorem hill_getD (D : List Bool) {o : ℕ} {h : List Bool}
    (ho : (o,h) ∈ hills D) (j : ℕ) (hj : j < h.length) :
    o+j < D.length ∧ h.getD j false = D.getD (o+j) false := by
  obtain ⟨⟨b,e⟩,hb,he⟩ := List.mem_map.mp ho
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  exact seg_getD D b e j hj
theorem block_getD (D : List Bool) {o : ℕ} {h : List Bool}
    (ho : (o,h) ∈ blocks D) (j : ℕ) (hj : j < h.length) :
    o+j < D.length ∧ h.getD j false = D.getD (o+j) false := by
  obtain ⟨⟨b,e⟩,hb,he⟩ := List.mem_map.mp ho
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  exact seg_getD D (b+1) e j hj
theorem notseg_getD (D : List Bool) (o e j : ℕ) (hj : j < ((seg D o e).map not).length) :
    o+j < D.length ∧ ((seg D o e).map not).getD j false = xor true (D.getD (o+j) false) := by
  rw [List.length_map] at hj
  obtain ⟨h1, h2⟩ := seg_getD D o e j hj
  refine ⟨h1, ?_⟩
  rw [← h2]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
theorem child_getD (h : List Bool) (oE : ℕ × List Bool) (hE : oE ∈ children h) :
    ∃ fl : Bool, ∀ j < oE.2.length,
      oE.1 + j < h.length ∧ oE.2.getD j false = xor fl (h.getD (oE.1 + j) false) := by
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at hE
  rcases hE with (⟨ab, -, rfl⟩ | ⟨ab, -, rfl⟩) | rfl
  · exact ⟨false, fun j hj => by simpa using seg_getD h _ _ j hj⟩
  · exact ⟨true, fun j hj => notseg_getD h _ _ j hj⟩
  · exact ⟨true, fun j hj => notseg_getD h _ _ j hj⟩
theorem root_getD (D : List Bool) (hD : IsDyck D) :
    (∀ p ∈ ups D, p < D.length ∧ D.getD p false = true) ∧
    (∀ p ∈ dns D, p < D.length ∧ D.getD p false = false) := by
  constructor
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hj' := List.mem_range.mp hj
    have hs := lastUp_spec D (by omega : 1 ≤ j+1) (by omega)
    exact ⟨hs.1.trans_le (peak_spec D).1,hs.2.1⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hj' := List.mem_range.mp (List.mem_reverse.mp hj)
    have hs := lastDown_spec D hD.1 (by omega : 1 ≤ j+1) (by omega)
    exact ⟨hs.2.1,by simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hs.2.1, Option.getD_some] using hs.2.2.1⟩
theorem gammaF_bits (fuel : ℕ) : ∀ (D : List Bool), IsDyck D → ∀ g ∈ gammaF fuel D,
    ∃ b : Bool, (∀ p ∈ g.A, p < D.length ∧ D.getD p false = b) ∧
      (∀ p ∈ g.B, p < D.length ∧ D.getD p false = !b) := by
  induction fuel with
  | zero => intro D _ g hg; simp [gammaF] at hg
  | succ fuel ih =>
    intro D hD g hg
    rw [gammaF_succ] at hg
    obtain ⟨⟨o,h⟩,ho,hmap⟩ := List.mem_flatMap.mp hg
    obtain ⟨q,hcons,rfl⟩ := List.mem_map.mp hmap
    have hh := hills_spec hD ho
    obtain ⟨b, hA, hB⟩ : ∃ b : Bool, (∀ p ∈ q.A, p < h.length ∧ h.getD p false = b) ∧
        (∀ p ∈ q.B, p < h.length ∧ h.getD p false = !b) := by
      rcases List.mem_cons.mp hcons with rfl | hchild
      · exact ⟨true, (root_getD h hh.1).1, (root_getD h hh.1).2⟩
      · obtain ⟨oE,hE,hmap2⟩ := List.mem_flatMap.mp hchild
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hmap2
        obtain ⟨b', hA', hB'⟩ := ih oE.2 (children_dyck h hh.1 hh.2 oE hE) r hr
        obtain ⟨fl, hfl⟩ := child_getD h oE hE
        refine ⟨xor fl b', ?_, ?_⟩
        · intro p hp
          obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
          obtain ⟨h1, h2⟩ := hA' p' hp'
          obtain ⟨h3, h4⟩ := hfl p' h1
          refine ⟨h3, ?_⟩
          rw [← h2, h4]; cases fl <;> simp
        · intro p hp
          obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
          obtain ⟨h1, h2⟩ := hB' p' hp'
          obtain ⟨h3, h4⟩ := hfl p' h1
          refine ⟨h3, ?_⟩
          rw [h4] at h2
          cases fl <;> cases b' <;> simp_all
    refine ⟨b, ?_, ?_⟩
    · intro p hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2⟩ := hA p' hp'
      obtain ⟨h3, h4⟩ := hill_getD D ho p' h1
      exact ⟨h3, h4 ▸ h2⟩
    · intro p hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2⟩ := hB p' hp'
      obtain ⟨h3, h4⟩ := hill_getD D ho p' h1
      exact ⟨h3, h4 ▸ h2⟩
variable {n : ℕ} [NeZero n]
theorem glider_bits (x : Finset (Fin n)) (hx : 2 * x.card < n) (g : GlV n) (hg : g ∈ gliders x) :
    ∃ b : Bool, (∀ p ∈ g.A, decide (p ∈ x) = b) ∧ (∀ p ∈ g.B, decide (p ∈ x) = !b) := by
  classical
  obtain ⟨oD, hoD, hmap⟩ := List.mem_flatMap.mp hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hmap
  have hDy := cut_blocks_dyck x hx oD hoD
  obtain ⟨b, hA, hB⟩ := gammaF_bits _ oD.2 hDy g0 hg0
  have hlen : ((word x).rotate (cut0 x).val).length = n := by simp [word]
  have key : ∀ p, p < oD.2.length → decide (cut0 x + ((oD.1 + p : ℕ) : Fin n) ∈ x) =
      oD.2.getD p false := by
    intro p hp
    obtain ⟨h1, h2⟩ := block_getD _ hoD p hp
    rw [h2, word_rotate_getD x _ _ (by omega)]
  refine ⟨b, ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    rw [key p' (hA p' hp').1, (hA p' hp').2]
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    rw [key p' (hB p' hp').1, (hB p' hp').2]
theorem SlowBlock.bits {x : Finset (Fin n)} {a : ℕ} {st : Fin n} (hx : 2 * x.card < n)
    (hs : SlowBlock x a st) (ha : 0 < a) :
    (st ∈ x ∧ (∀ j < a, st + (j : Fin n) ∈ x) ∧ ∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ x) ∨
    (st ∉ x ∧ (∀ j < a, st + (j : Fin n) ∉ x) ∧ ∀ j < a, st + ((a + j : ℕ) : Fin n) ∈ x) := by
  classical
  obtain ⟨g, hg, -, hA, hB⟩ := hs
  obtain ⟨b, hbA, hbB⟩ := glider_bits x hx g hg
  have hA' : ∀ j < a, decide (st + (j : Fin n) ∈ x) = b := fun j hj =>
    hbA _ (by rw [hA]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hB' : ∀ j < a, decide (st + ((a + j : ℕ) : Fin n) ∈ x) = !b := fun j hj =>
    hbB _ (by rw [hB]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have h0 := hA' 0 ha
  simp only [Nat.cast_zero, add_zero] at h0
  cases b
  · right
    refine ⟨by simpa using h0, fun j hj => by simpa using hA' j hj, fun j hj => by
      simpa using hB' j hj⟩
  · left
    refine ⟨by simpa using h0, fun j hj => by simpa using hA' j hj, fun j hj => by
      simpa using hB' j hj⟩
theorem SlowBlock.matched' {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hx : 2 * x.card < n) (j : ℕ) (hj : j < 2 * a) :
    st + (j : Fin n) ∈ x ∨ st + (j : Fin n) ∈ fac x := by
  obtain ⟨g,hg,_,hA,hB⟩ := hs
  apply (gliders_partition x hx).2 _ |>.mp
  apply List.mem_flatMap.mpr
  refine ⟨g,hg,?_⟩
  by_cases hja : j < a
  · apply List.mem_append_left
    rw [hA]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hja,rfl⟩
  · apply List.mem_append_right
    rw [hB]
    refine List.mem_map.mpr ⟨j-a,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_cancel' (by omega : a ≤ j)]
end MMN.N8Step
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem SlowBlock.speed_pos {x : Finset (Fin n)} {a : ℕ} {st : Fin n} (hx : 2 * x.card < n)
    (hs : SlowBlock x a st) : 0 < a := by
  obtain ⟨g, hg, hsp, -⟩ := hs
  have := (gliders_wf x hx g hg).2
  simp only [GlV.speed] at hsp
  omega
theorem stationary_base (x : Finset (Fin n)) (hx : 2 * x.card < n) (a : ℕ)
    (st : Fin n) (hs : SlowBlock x a st) (hi : st ∉ x)
    (h0 : hY (fac x) st = 0) : SlowBlock (fac x) a st := by
  have ha := hs.speed_pos hx
  rcases hs.bits hx ha with ⟨h, -⟩ | ⟨-, hA, hB⟩
  · exact absurd h hi
  have hcard : 2 * (fac x).card < n := by rw [card_fac x hx]; exact hx
  apply baseMountain_slowBlock (fac x) hcard a ha st h0
  · intro j hj
    have := (hs.matched' hx j (by omega)).resolve_left (hA j hj)
    exact this
  · intro j hj hf
    exact Finset.disjoint_left.mp (disjoint_fac x hx) (hB j hj) hf
end MMN.N8Step
namespace MMN.N8Step
open KneserW
def SameBack (L : List Bool) (i a : ℕ) : Prop :=
  ∀ j < a, j ≤ i ∧ L.getD (i - j) false = L.getD i false
def SameFwd (L : List Bool) (i a : ℕ) : Prop :=
  ∀ j < a, i + j < L.length ∧ L.getD (i + j) false = L.getD i false
def Good (a : ℕ) (L : List Bool) : Prop :=
  (∀ i, i + 1 < L.length → L.getD i false ≠ L.getD (i+1) false →
      SameBack L i a ∧ SameFwd L (i+1) a) ∧
  (L = [] ∨ (SameFwd L 0 a ∧ SameBack L (L.length - 1) a))
theorem getD_app_lt (L1 L2 : List Bool) {i : ℕ} (h : i < L1.length) :
    (L1 ++ L2).getD i false = L1.getD i false := List.getD_append _ _ _ _ h
theorem getD_app_ge (L1 L2 : List Bool) {i : ℕ} (h : L1.length ≤ i) :
    (L1 ++ L2).getD i false = L2.getD (i - L1.length) false := List.getD_append_right _ _ _ _ h
theorem Good.append {a : ℕ} {L1 L2 : List Bool} (h1 : Good a L1) (h2 : Good a L2) :
    Good a (L1 ++ L2) := by
  obtain ⟨c1, e1⟩ := h1
  obtain ⟨c2, e2⟩ := h2
  have hlen : (L1 ++ L2).length = L1.length + L2.length := List.length_append
  constructor
  · intro i hi hne
    rw [hlen] at hi
    by_cases hA : i + 1 < L1.length
    · rw [getD_app_lt _ _ (by omega), getD_app_lt _ _ hA] at hne
      obtain ⟨hb, hf⟩ := c1 i hA hne
      constructor
      · intro j hj
        obtain ⟨h1, h2⟩ := hb j hj
        refine ⟨h1, ?_⟩
        rw [getD_app_lt _ _ (by omega), getD_app_lt _ _ (by omega), h2]
      · intro j hj
        obtain ⟨h1, h2⟩ := hf j hj
        refine ⟨by rw [hlen]; omega, ?_⟩
        rw [getD_app_lt _ _ h1, getD_app_lt _ _ hA, h2]
    by_cases hB : L1.length ≤ i
    · rw [getD_app_ge _ _ hB, getD_app_ge _ _ (by omega)] at hne
      have hi' : i - L1.length + 1 < L2.length := by omega
      rw [show i + 1 - L1.length = i - L1.length + 1 by omega] at hne
      obtain ⟨hb, hf⟩ := c2 (i - L1.length) hi' hne
      constructor
      · intro j hj
        obtain ⟨h1, h2⟩ := hb j hj
        refine ⟨by omega, ?_⟩
        rw [getD_app_ge _ _ (by omega), getD_app_ge _ _ hB,
          show i - j - L1.length = i - L1.length - j by omega, h2]
      · intro j hj
        obtain ⟨h1, h2⟩ := hf j hj
        refine ⟨by rw [hlen]; omega, ?_⟩
        rw [getD_app_ge _ _ (by omega), getD_app_ge _ _ (by omega),
          show i + 1 + j - L1.length = i - L1.length + 1 + j by omega,
          show i + 1 - L1.length = i - L1.length + 1 by omega, h2]
    ·
      have hi1 : i + 1 = L1.length := by omega
      have hL1 : L1 ≠ [] := by intro h; simp [h] at hi1
      have hL2 : L2 ≠ [] := by intro h; simp [h] at hi; omega
      obtain ⟨-, hb⟩ := e1.resolve_left hL1
      obtain ⟨hf, -⟩ := e2.resolve_left hL2
      constructor
      · intro j hj
        obtain ⟨h1, h2⟩ := hb j hj
        refine ⟨by omega, ?_⟩
        rw [getD_app_lt _ _ (by omega), getD_app_lt _ _ (by omega),
          show i = L1.length - 1 by omega, h2]
      · intro j hj
        obtain ⟨h1, h2⟩ := hf j hj
        refine ⟨by rw [hlen]; omega, ?_⟩
        rw [getD_app_ge _ _ (by omega), getD_app_ge _ _ (by omega),
          show i + 1 + j - L1.length = 0 + j by omega,
          show i + 1 - L1.length = 0 by omega, h2]
  · by_cases hL1 : L1 = []
    · subst hL1; simpa using e2
    by_cases hL2 : L2 = []
    · subst hL2; simpa using e1
    right
    obtain ⟨hf1, -⟩ := e1.resolve_left hL1
    obtain ⟨-, hb2⟩ := e2.resolve_left hL2
    have hp1 := List.length_pos_iff.mpr hL1
    have hp2 := List.length_pos_iff.mpr hL2
    constructor
    · intro j hj
      obtain ⟨h1, h2⟩ := hf1 j hj
      refine ⟨by rw [hlen]; omega, ?_⟩
      rw [getD_app_lt _ _ h1, getD_app_lt _ _ hp1, h2]
    · intro j hj
      obtain ⟨h1, h2⟩ := hb2 j hj
      refine ⟨by rw [hlen]; omega, ?_⟩
      rw [hlen, getD_app_ge _ _ (by omega), getD_app_ge _ _ (by omega),
        show L1.length + L2.length - 1 - j - L1.length = L2.length - 1 - j by omega,
        show L1.length + L2.length - 1 - L1.length = L2.length - 1 by omega, h2]
theorem good_nil (a : ℕ) : Good a [] := ⟨fun i hi => by simp at hi, Or.inl rfl⟩
theorem getD_map_not (L : List Bool) {i : ℕ} (h : i < L.length) :
    (L.map not).getD i false = !(L.getD i false) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem Good.map_not {a : ℕ} {L : List Bool} (hg : Good a L) : Good a (L.map not) := by
  obtain ⟨c, e⟩ := hg
  have hl : (L.map not).length = L.length := List.length_map _
  constructor
  · intro i hi hne
    rw [hl] at hi
    rw [getD_map_not _ (by omega), getD_map_not _ hi] at hne
    obtain ⟨hb, hf⟩ := c i hi (by intro h; exact hne (by rw [h]))
    constructor
    · intro j hj
      obtain ⟨h1, h2⟩ := hb j hj
      exact ⟨h1, by rw [getD_map_not _ (by omega), getD_map_not _ (by omega), h2]⟩
    · intro j hj
      obtain ⟨h1, h2⟩ := hf j hj
      exact ⟨by rw [hl]; exact h1, by rw [getD_map_not _ h1, getD_map_not _ hi, h2]⟩
  · by_cases hL : L = []
    · left; simp [hL]
    rcases e with h | ⟨hf, hb⟩
    · exact absurd h hL
    · right
      have hp := List.length_pos_iff.mpr hL
      constructor
      · intro j hj
        obtain ⟨h1, h2⟩ := hf j hj
        exact ⟨by rw [hl]; exact h1, by rw [getD_map_not _ h1, getD_map_not _ (by omega), h2]⟩
      · intro j hj
        obtain ⟨h1, h2⟩ := hb j hj
        refine ⟨by rw [hl]; exact h1, ?_⟩
        rw [hl, getD_map_not _ (by omega), getD_map_not _ (by omega), h2]
theorem good_replicate {a r : ℕ} (hr : a ≤ r) (b : Bool) : Good a (List.replicate r b) := by
  have hget : ∀ i, i < r → (List.replicate r b).getD i false = b := by
    intro i hi; simp [List.getD_eq_getElem?_getD, hi]
  constructor
  · intro i hi hne
    simp only [List.length_replicate] at hi
    exact absurd ((hget i (by omega)).trans (hget (i+1) hi).symm) hne
  · rcases Nat.eq_zero_or_pos r with h0 | h0
    · left; simp [h0]
    · right
      simp only [List.length_replicate]
      constructor
      · intro j hj
        exact ⟨by simp; omega, by rw [hget _ (by omega), hget _ (by omega)]⟩
      · intro j hj
        exact ⟨by omega, by rw [hget _ (by omega), hget _ (by omega)]⟩
theorem Good.cons_same {a : ℕ} {L : List Bool} (hg : Good a L) (hne : L ≠ [])
    (b : Bool) (hb : L.getD 0 false = b) : Good a (b :: L) := by
  have h := (good_replicate (r := 1) (a := 1) le_rfl b)
  obtain ⟨c, e⟩ := hg
  obtain ⟨hf, hbk⟩ := e.resolve_left hne
  have hp := List.length_pos_iff.mpr hne
  have gs : ∀ i, (b :: L).getD (i+1) false = L.getD i false := by intro i; simp
  have g0 : (b :: L).getD 0 false = b := by simp
  constructor
  · intro i hi hne'
    simp only [List.length_cons] at hi
    rcases i with _ | i
    · rw [g0, gs, hb] at hne'; exact absurd rfl hne'
    · rw [gs, gs] at hne'
      obtain ⟨hb', hf'⟩ := c i (by omega) hne'
      constructor
      · intro j hj
        obtain ⟨h1, h2⟩ := hb' j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 - j = (i - j) + 1 by omega, gs, gs, h2]
      · intro j hj
        obtain ⟨h1, h2⟩ := hf' j hj
        refine ⟨by simp; omega, ?_⟩
        rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, gs, gs, h2]
  · right
    constructor
    · intro j hj
      rcases j with _ | j
      · exact ⟨by simp, by simp⟩
      · obtain ⟨h1, h2⟩ := hf j (by omega)
        refine ⟨by simp; omega, ?_⟩
        rw [Nat.zero_add, gs]; rw [Nat.zero_add] at h2; rw [h2, hb, g0]
    · intro j hj
      simp only [List.length_cons, Nat.add_sub_cancel]
      obtain ⟨h1, h2⟩ := hbk j hj
      refine ⟨by omega, ?_⟩
      have e1 : L.length - j = (L.length - 1 - j) + 1 := by omega
      have e2 : L.length = (L.length - 1) + 1 := by omega
      rw [e1, gs]
      conv_rhs => rw [e2, gs]
      exact h2
end MMN.N8Step
namespace MMN.N8Step
open KneserW MMN.Glider
theorem gammaF_fuel : ∀ (f f' : ℕ) (D : List Bool), IsDyck D → D.length < f → D.length < f' →
    gammaF f D = gammaF f' D
  | 0, _, _, _, h, _ => by omega
  | _, 0, _, _, _, h => by omega
  | f+1, f'+1, D, hD, h1, h2 => by
    rw [gammaF_succ, gammaF_succ]
    apply List.flatMap_congr
    intro oh ho
    have hh := hills_spec hD ho
    have hl := hills_length_le ho
    congr 2
    apply List.flatMap_congr
    intro oE hE
    have hs := children_short oh.2 hh.1 hh.2 oE hE
    rw [gammaF_fuel f f' oE.2 (children_dyck oh.2 hh.1 hh.2 oE hE) (by omega) (by omega)]
def SpeedGe (a : ℕ) (W : List Bool) : Prop := ∀ g ∈ gamma W, a ≤ g.speed
theorem SpeedGe.child {a : ℕ} {W : List Bool} (hW : IsDyck W) (hs : SpeedGe a W) {o : ℕ}
    {h : List Bool} (ho : (o,h) ∈ hills W) {oE : ℕ × List Bool} (hE : oE ∈ children h) :
    SpeedGe a oE.2 := by
  intro g hg
  have hh := hills_spec hW ho
  have hsh := children_short h hh.1 hh.2 oE hE
  have hl := hills_length_le ho
  unfold gamma at hg
  rw [gammaF_fuel _ W.length _ (children_dyck h hh.1 hh.2 oE hE) (by omega) (by omega)] at hg
  have := hs _ (mem_gammaF_child ho hE hg)
  simpa using this
theorem root_mem_gamma {W : List Bool} {o : ℕ} {h : List Bool} (ho : (o,h) ∈ hills W) :
    (Gl.mk (ups h) (dns h)).shift o ∈ gamma W := by
  unfold gamma
  rw [gammaF_succ]
  exact List.mem_flatMap.mpr ⟨(o,h),ho,List.mem_map.mpr
    ⟨⟨ups h,dns h⟩,List.mem_cons_self,rfl⟩⟩
theorem SpeedGe.hill_maxH {a : ℕ} {W : List Bool} (hs : SpeedGe a W) {o : ℕ}
    {h : List Bool} (ho : (o,h) ∈ hills W) : a ≤ maxH h := by
  have := hs _ (root_mem_gamma ho)
  simpa [Gl.speed, Gl.shift, ups] using this
theorem hills_ne_nil {E : List Bool} (hE : IsDyck E) (hne : E ≠ []) : ∃ o h, (o,h) ∈ hills E := by
  have hf := hills_flatten E hE
  rcases hh : hills E with _ | ⟨⟨o,h⟩, t⟩
  · rw [hh] at hf; simp at hf; exact absurd hf hne
  · exact ⟨o, h, by simp⟩
theorem SpeedGe.maxH_ge {a : ℕ} {E : List Bool} (hE : IsDyck E) (hne : E ≠ [])
    (hs : SpeedGe a E) : a ≤ maxH E := by
  obtain ⟨o, h, ho⟩ := hills_ne_nil hE hne
  exact (hs.hill_maxH ho).trans (hills_maxH_le E ho)
theorem dyck_head {E : List Bool} (hE : IsDyck E) (hne : E ≠ []) : E.getD 0 false = true := by
  rcases E with _ | ⟨b, E⟩
  · exact absurd rfl hne
  · have := hE.2 1
    cases b <;> simp_all
theorem rise_split (a : ℕ) : ∀ Us : List (List Bool),
    (∀ U ∈ Us, U ≠ [] → Good a U ∧ U.getD 0 false = true) →
    ∃ L r, rise Us = L ++ List.replicate r true ∧
      ((L = [] ∧ r = Us.length) ∨
        (L ≠ [] ∧ Good a L ∧ L.getD 0 false = true ∧
          ∃ i, ∃ hi : i < Us.length, Us[i] ≠ [] ∧ r = Us.length - 1 - i))
  | [], _ => ⟨[], 0, by simp [rise], Or.inl ⟨rfl, rfl⟩⟩
  | U :: Us, hU => by
    obtain ⟨L, r, hr, hc⟩ := rise_split a Us (fun V hV => hU V (by simp [hV]))
    have hrise : rise (U :: Us) = true :: (U ++ rise Us) := by simp [rise]
    by_cases hUe : U = []
    · subst hUe
      rcases hc with ⟨rfl, hr0⟩ | ⟨hL, hg, h0, i, hi, hne, hri⟩
      · refine ⟨[], r+1, by rw [hrise, hr]; simp [List.replicate_succ], Or.inl ⟨rfl, by simp [hr0]⟩⟩
      · refine ⟨true :: L, r, by rw [hrise, hr]; simp, Or.inr ⟨by simp, hg.cons_same hL true h0,
          by simp, i+1, by simp; omega, by simpa using hne, by simp; omega⟩⟩
    · obtain ⟨hgU, hU0⟩ := hU U (by simp) hUe
      rcases hc with ⟨rfl, hr0⟩ | ⟨hL, hg, h0, i, hi, hne, hri⟩
      · refine ⟨true :: U, r, by rw [hrise, hr]; simp, Or.inr ⟨by simp,
          hgU.cons_same hUe true hU0, by simp, 0, by simp, by simpa using hUe, by simp [hr0]⟩⟩
      · have hUL : (U ++ L).getD 0 false = true := by
          rw [getD_app_lt _ _ (List.length_pos_iff.mpr hUe)]; exact hU0
        refine ⟨true :: (U ++ L), r, by rw [hrise, hr]; simp, Or.inr ⟨by simp,
          (hgU.append hg).cons_same (by simp [hUe]) true hUL, by simp, i+1, by simp; omega,
          by simpa using hne, by simp; omega⟩⟩
theorem fall_split (a : ℕ) : ∀ Vs : List (List Bool),
    (∀ V ∈ Vs, V ≠ [] → Good a V ∧ V.getD 0 false = true) →
    ∃ L t, fall Vs = L ++ List.replicate t false ∧
      ((L = [] ∧ t = Vs.length) ∨
        (L ≠ [] ∧ Good a L ∧ L.getD 0 false = false ∧
          ∃ i, ∃ hi : i < Vs.length, Vs[i] ≠ [] ∧ t = Vs.length - i))
  | [], _ => ⟨[], 0, by simp [fall], Or.inl ⟨rfl, rfl⟩⟩
  | V :: Vs, hV => by
    obtain ⟨L, t, ht, hc⟩ := fall_split a Vs (fun W hW => hV W (by simp [hW]))
    have hfall : fall (V :: Vs) = V.map not ++ (false :: fall Vs) := by simp [fall]
    by_cases hVe : V = []
    · subst hVe
      rcases hc with ⟨rfl, ht0⟩ | ⟨hL, hg, h0, i, hi, hne, hti⟩
      · refine ⟨[], t+1, by rw [hfall, ht]; simp [List.replicate_succ], Or.inl ⟨rfl, by simp [ht0]⟩⟩
      · refine ⟨false :: L, t, by rw [hfall, ht]; simp, Or.inr ⟨by simp, hg.cons_same hL false h0,
          by simp, i+1, by simp; omega, by simpa using hne, by simp; omega⟩⟩
    · obtain ⟨hgV, hV0⟩ := hV V (by simp) hVe
      have hVn : (V.map not).getD 0 false = false := by
        rw [getD_map_not _ (List.length_pos_iff.mpr hVe), hV0]; rfl
      have hVne : V.map not ≠ [] := by simpa using hVe
      rcases hc with ⟨rfl, ht0⟩ | ⟨hL, hg, h0, i, hi, hne, hti⟩
      · refine ⟨V.map not, t+1, by rw [hfall, ht]; simp [List.replicate_succ], Or.inr ⟨hVne,
          hgV.map_not, hVn, 0, by simp, by simpa using hVe, by simp [ht0]⟩⟩
      · refine ⟨V.map not ++ (false :: L), t, by rw [hfall, ht]; simp, Or.inr ⟨by simp,
          hgV.map_not.append (hg.cons_same hL false h0),
          by rw [getD_app_lt _ _ (List.length_pos_iff.mpr hVne)]; exact hVn,
          i+1, by simp; omega, by simpa using hne, by simp; omega⟩⟩
end MMN.N8Step
namespace MMN.N8Step
open KneserW MMN.Glider
theorem good_flatten {a : ℕ} : ∀ Ls : List (List Bool), (∀ L ∈ Ls, Good a L) → Good a Ls.flatten
  | [], _ => good_nil a
  | L :: Ls, h => by
    rw [List.flatten_cons]
    exact (h L (by simp)).append (good_flatten Ls (fun M hM => h M (by simp [hM])))
theorem good_or_nil {a : ℕ} {L : List Bool} (h : L = [] ∨ Good a L) : Good a L := by
  rcases h with rfl | h
  · exact good_nil a
  · exact h
theorem upWord_child {h U : List Bool} (hH : 0 < maxH h) (hU : U ∈ upWords h) (hne : U ≠ []) :
    ∃ oE ∈ children h, oE.2 = U := by
  rw [upWords_eq h hH] at hU
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hU
    exact ⟨(ab.1+1, seg h (ab.1+1) ab.2), by
      simp only [children, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨ab, hab, rfl⟩), rfl⟩
  · simp at hU; exact absurd hU hne
theorem downWord_child {h V : List Bool} (hH : 0 < maxH h) (hV : V ∈ downWords h) :
    ∃ oE ∈ children h, oE.2 = V := by
  rw [downWords_eq h hH] at hV
  rcases List.mem_cons.mp hV with rfl | hV
  · refine ⟨(peak h, (seg h (peak h) ((dns h).headD 0)).map not), ?_, rfl⟩
    simp only [children, List.mem_append, List.mem_singleton]
    exact Or.inr trivial
  · obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hV
    exact ⟨(ab.1+1, (seg h (ab.1+1) ab.2).map not), by
      simp only [children, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨ab, hab, rfl⟩), rfl⟩
theorem good_of_speed (a : ℕ) (ha : 0 < a) : ∀ N (W : List Bool), W.length ≤ N → IsDyck W →
    SpeedGe a W → Good a W := by
  intro N
  induction N with
  | zero =>
    intro W hl _ _
    have : W = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact good_nil a
  | succ N ih =>
    intro W hl hW hs
    rw [← hills_flatten W hW]
    apply good_flatten
    intro L hL
    obtain ⟨⟨o,h⟩, ho, rfl⟩ := List.mem_map.mp hL
    dsimp only
    have hh := hills_spec hW ho
    have hpr := hills_primitive hW ho
    have hlen := hills_length_le ho
    have hH : a ≤ maxH h := hs.hill_maxH ho
    have hchild : ∀ oE ∈ children h, oE.2 ≠ [] →
        Good a oE.2 ∧ oE.2.getD 0 false = true ∧ a ≤ maxH oE.2 := by
      intro oE hE hne
      have hsE := hs.child hW ho hE
      have hD := children_dyck h hh.1 hh.2 oE hE
      have hsh := children_short h hh.1 hh.2 oE hE
      exact ⟨ih _ (by omega) hD hsE, dyck_head hD hne, hsE.maxH_ge hD hne⟩
    have hU : ∀ U ∈ upWords h, U ≠ [] → Good a U ∧ U.getD 0 false = true ∧ a ≤ maxH U := by
      intro U hUm hne
      obtain ⟨oE, hE, rfl⟩ := upWord_child (by omega) hUm hne
      exact hchild oE hE hne
    have hV : ∀ V ∈ downWords h, V ≠ [] → Good a V ∧ V.getD 0 false = true ∧ a ≤ maxH V := by
      intro V hVm hne
      obtain ⟨oE, hE, rfl⟩ := downWord_child (by omega) hVm
      exact hchild oE hE hne
    obtain ⟨L1, r, hr, hc1⟩ := rise_split a (upWords h) (fun U hU' hne => ⟨(hU U hU' hne).1,
      (hU U hU' hne).2.1⟩)
    obtain ⟨L2, t, ht, hc2⟩ := fall_split a (downWords h) (fun V hV' hne => ⟨(hV V hV' hne).1,
      (hV V hV' hne).2.1⟩)
    have hra : a ≤ r := by
      rcases hc1 with ⟨-, rfl⟩ | ⟨-, -, -, i, hi, hne, rfl⟩
      · rw [upWords_length]; exact hH
      · have h1 := (hU _ (List.getElem_mem hi) hne).2.2
        have h2 := upWords_slope h i hi
        omega
    have hta : a ≤ t := by
      rcases hc2 with ⟨-, rfl⟩ | ⟨-, -, -, i, hi, hne, rfl⟩
      · rw [downWords_length]; exact hH
      · have h1 := (hV _ (List.getElem_mem hi) hne).2.2
        have h2 := downWords_slope h hh.1 hh.2 hpr i hi
        omega
    have hg1 : Good a L1 := good_or_nil (hc1.imp (fun h => h.1) (fun h => h.2.1))
    have hg2 : Good a L2 := good_or_nil (hc2.imp (fun h => h.1) (fun h => h.2.1))
    rw [← gapWords_reassemble h hh.1 hh.2 hpr, hr, ht]
    exact (hg1.append (good_replicate hra true)).append (hg2.append (good_replicate hta false))
end MMN.N8Step
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
theorem dyck_last {D : List Bool} (hD : IsDyck D) (hne : D ≠ []) :
    D.getD (D.length - 1) false = false := by
  obtain ⟨L, b, rfl⟩ := (List.eq_nil_or_concat D).resolve_left hne
  have h1 := hD.2 L.length
  have h2 := hD.1
  simp only [List.concat_eq_append] at hD hne h1 h2 ⊢
  rw [List.take_left] at h1
  rw [ht_append] at h2
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [getD_app_ge _ _ le_rfl, Nat.sub_self]
  cases b
  · rfl
  · simp at h2; omega
theorem xU_last_false (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D)
    (hne : (xU Ds).length ≠ 0) : (xU Ds).getD ((xU Ds).length - 1) false = false := by
  induction Ds with
  | nil => simp [xU] at hne
  | cons D Ds ih =>
    rw [xU_cons]
    by_cases hE : (xU Ds).length = 0
    · have hE' : xU Ds = [] := List.eq_nil_of_length_eq_zero hE
      rw [hE']
      by_cases hDe : D = []
      · subst hDe; simp
      · simp only [List.append_nil, List.length_cons]
        rw [Nat.add_sub_cancel, show D.length = (D.length - 1) + 1 by
          have := List.length_pos_iff.mpr hDe; omega, List.getD_cons_succ]
        exact dyck_last (hD D (by simp)) hDe
    · simp only [List.length_cons, List.length_append, Nat.add_sub_cancel]
      rw [show D.length + (xU Ds).length = (D.length + (xU Ds).length - 1) + 1 by omega,
        List.getD_cons_succ, getD_app_ge _ _ (by omega),
        show D.length + (xU Ds).length - 1 - D.length = (xU Ds).length - 1 by omega]
      exact ih (fun E hE => hD E (by simp [hE])) hE
theorem xU_peak (a : ℕ) : ∀ (Ds : List (List Bool)), (∀ D ∈ Ds, IsDyck D ∧ Good a D) →
    ∀ i, i + 1 < (xU Ds).length → (xU Ds).getD i false = true →
    (xU Ds).getD (i+1) false = false →
    (∀ j < a, j ≤ i ∧ (xU Ds).getD (i - j) false = true) ∧
    (∀ j < a, i + 1 + j < (xU Ds).length ∧ (fU Ds).getD (i + 1 + j) false = true)
  | [], _, i, hi, _, _ => by simp [xU] at hi
  | D :: Ds, hD, i, hi, h1, h0 => by
    obtain ⟨hDy, hDg⟩ := hD D (by simp)
    rw [xU_cons] at hi h1 h0 ⊢
    rw [fU_cons]
    simp only [List.length_cons, List.length_append] at hi ⊢
    rcases i with _ | i
    · simp at h1
    rw [List.getD_cons_succ] at h1
    rw [List.getD_cons_succ] at h0
    by_cases hA : i + 1 < D.length
    · rw [getD_app_lt _ _ (by omega)] at h1
      rw [getD_app_lt _ _ hA] at h0
      obtain ⟨hb, hf⟩ := hDg.1 i hA (by rw [h1, h0]; simp)
      constructor
      · intro j hj
        obtain ⟨h2, h3⟩ := hb j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 - j = (i - j) + 1 by omega, List.getD_cons_succ,
          getD_app_lt _ _ (by omega), h3, h1]
      · intro j hj
        obtain ⟨h2, h3⟩ := hf j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, List.getD_cons_succ,
          getD_app_lt _ _ (by simp; omega), getD_map_not _ h2, h3, h0]; rfl
    by_cases hB : D.length ≤ i
    · rw [getD_app_ge _ _ hB] at h1
      rw [getD_app_ge _ _ (by omega)] at h0
      rw [show i + 1 - D.length = (i - D.length) + 1 by omega] at h0
      obtain ⟨hb, hf⟩ := xU_peak a Ds (fun E hE => hD E (by simp [hE])) (i - D.length)
        (by omega) h1 h0
      constructor
      · intro j hj
        obtain ⟨h2, h3⟩ := hb j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 - j = (i - j) + 1 by omega, List.getD_cons_succ,
          getD_app_ge _ _ (by omega), show i - j - D.length = i - D.length - j by omega, h3]
      · intro j hj
        obtain ⟨h2, h3⟩ := hf j hj
        refine ⟨by omega, ?_⟩
        rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, List.getD_cons_succ,
          getD_app_ge _ _ (by simp; omega), List.length_map,
          show i + 1 + j - D.length = i - D.length + 1 + j by omega, h3]
    ·
      exfalso
      have hi' : i = D.length - 1 := by omega
      have hne : D ≠ [] := by intro h; simp [h] at hB
      rw [getD_app_lt _ _ (by omega), hi', dyck_last hDy hne] at h1
      exact absurd h1 (by simp)
end MMN.N8Step
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
private theorem positive_fold_min (xs : List ℕ) (hne : xs ≠ [])
    (hpos : ∀ a ∈ xs, 0 < a) :
    xs.foldr (fun a b => if b = 0 then a else min a b) 0 ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases he : xs = []
    · subst xs; simp
    · have ht := ih he (fun b hb => hpos b (by simp [hb]))
      have hp := hpos _ (List.mem_cons_of_mem a ht)
      rw [List.foldr_cons, if_neg (by omega)]
      rcases le_total a (xs.foldr (fun a b => if b = 0 then a else min a b) 0) with h | h
      · rw [Nat.min_eq_left h]; exact List.mem_cons_self
      · rw [Nat.min_eq_right h]; exact List.mem_cons_of_mem a ht
theorem vmin_attained' (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : ∃ g ∈ gliders x, g.speed = vmin x := by
  have hne : gliders x ≠ [] := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
    have hm := (gliders_partition x hx).2 p |>.mpr (Or.inl hp)
    intro he
    simp [he] at hm
  have hn : (gliders x).map GlV.speed ≠ [] := by simpa using hne
  have hp : ∀ a ∈ (gliders x).map GlV.speed, 0 < a := by
    intro a ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
    exact (gliders_wf x hx g hg).2
  exact List.mem_map.mp (positive_fold_min _ hn hp)
private theorem range_filter_lt_length (N m : ℕ) :
    ((List.range N).filter fun s => decide (s < m)).length = min N m := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.filter_append, List.length_append,
      List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all <;> omega
theorem v1_eq_vmin' (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : v1 x = vmin x := by
  obtain ⟨g,hg,he⟩ := vmin_attained' x hx hpos
  have hbound : vmin x ≤ n := by
    have hd := (List.nodup_flatMap.mp (gliders_partition x hx).1).1 g hg
    have := hd.of_append_left.length_le_card
    simp only [Fintype.card_fin] at this
    simp only [GlV.speed] at he
    omega
  have hlen : (gliders x).length = nu x := by
    have hf : (gliders x).filter (fun g => decide (0 < g.speed)) = gliders x := by
      apply List.filter_eq_self.mpr
      intro g hg
      exact decide_eq_true (gliders_wf x hx g hg).2
    simpa only [hf, nu] using gliders_VW x hx 0
  have hh : ∀ s, Q s (word x) - Q (s + 1) (word x) = nu x ↔ s < vmin x := by
    intro s
    rw [← gliders_VW x hx s, ← hlen, List.length_filter_eq_length_iff]
    constructor
    · intro h
      have hs := h g hg
      simpa only [decide_eq_true_eq, he] using hs
    · intro h q hq
      exact decide_eq_true (h.trans_le (vmin_le x hx q hq))
  simp only [v1, hh]
  rw [range_filter_lt_length, Nat.min_eq_right hbound]
theorem v1_pos' (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card) : 0 < v1 x := by
  obtain ⟨g,hg,he⟩ := vmin_attained' x hx hpos
  rw [v1_eq_vmin' x hx hpos, ← he]
  exact (gliders_wf x hx g hg).2
theorem v1_le_speed (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (g : GlV n) (hg : g ∈ gliders x) : v1 x ≤ g.speed := by
  rw [v1_eq_vmin' x hx hpos]; exact vmin_le x hx g hg
theorem cut0_blocks_good (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D)
    (hword : (word x).rotate (cut0 x).val = xU Ds) : ∀ D ∈ Ds, IsDyck D ∧ Good (v1 x) D := by
  intro D hDm
  refine ⟨hD D hDm, ?_⟩
  have hD' : D ∈ (blocks (xU Ds)).map Prod.snd := by rw [blocks_xU_words Ds hD]; exact hDm
  obtain ⟨oD, hoD, rfl⟩ := List.mem_map.mp hD'
  apply good_of_speed (v1 x) (v1_pos' x hx hpos) _ _ le_rfl (hD _ hDm)
  intro g hg
  have hm : (⟨g.A.map fun a => cut0 x + ((oD.1 + a : ℕ) : Fin n),
      g.B.map fun b => cut0 x + ((oD.1 + b : ℕ) : Fin n)⟩ : GlV n) ∈ gliders x := by
    simp only [gliders]
    exact List.mem_flatMap.mpr ⟨oD, by rw [hword]; exact hoD, List.mem_map.mpr ⟨g, hg, rfl⟩⟩
  have := v1_le_speed x hx hpos _ hm
  simpa [GlV.speed, Gl.speed] using this
theorem rotate_bit (x : Finset (Fin n)) (c : Fin n) (L : List Bool)
    (h : (word x).rotate c.val = L) (t : ℕ) (ht : t < n) :
    L.getD t false = decide (c + (t : Fin n) ∈ x) := by
  rw [← h, word_rotate_getD x c t ht]
theorem peak_run (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (p : Fin n) (hp : p ∈ x) (hq : p + 1 ∉ x) :
    ∀ j < v1 x, p - (j : Fin n) ∈ x ∧ p + ((1 + j : ℕ) : Fin n) ∈ fac x := by
  classical
  set c := cut0 x
  obtain ⟨Ds, -, hD, hword, hfac⟩ := cut_exists x hx c (cut0_spec x hx).1 (cut0_spec x hx).2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hg := cut0_blocks_good x hx hpos Ds hD hword
  set i := off c p
  have hci : c + (i : Fin n) = p := add_off c p
  have hin : i < n := off_lt c p
  have h1 : (xU Ds).getD i false = true := by
    rw [rotate_bit x c _ hword i hin, hci]; simp [hp]
  have hi1 : i + 1 < n := by
    by_contra hc
    have he : i = (xU Ds).length - 1 := by omega
    rw [he, xU_last_false Ds hD (by omega)] at h1
    exact absurd h1 (by simp)
  have h0 : (xU Ds).getD (i+1) false = false := by
    rw [rotate_bit x c _ hword (i+1) hi1, Nat.cast_succ, ← add_assoc, hci]; simp [hq]
  obtain ⟨hb, hf⟩ := xU_peak (v1 x) Ds hg i (by omega) h1 h0
  intro j hj
  constructor
  · obtain ⟨h2, h3⟩ := hb j hj
    rw [rotate_bit x c _ hword (i - j) (by omega)] at h3
    have he : c + ((i - j : ℕ) : Fin n) = p - (j : Fin n) := by
      rw [Nat.cast_sub h2, ← hci]; ring
    rw [he] at h3
    simpa using h3
  · obtain ⟨h2, h3⟩ := hf j hj
    rw [rotate_bit (fac x) c _ hfac (i + 1 + j) (by omega)] at h3
    have he : c + ((i + 1 + j : ℕ) : Fin n) = p + ((1 + j : ℕ) : Fin n) := by
      rw [← hci]; push_cast; ring
    rw [he] at h3
    simpa using h3
end MMN.N8Step
namespace MMN.N8Step
open KneserW MMN.Glider
theorem Gl.shift_shift (g : Gl) (a b : ℕ) : (g.shift a).shift b = g.shift (b + a) := by
  simp only [Gl.shift, List.map_map, Function.comp_def, Gl.mk.injEq]
  constructor <;> apply List.map_congr_left <;> intro x _ <;> ring
theorem Gl.shift_zero (g : Gl) : g.shift 0 = g := by
  simp [Gl.shift]
def ChildOK (h : List Bool) (oE : ℕ × List Bool) (fl' : Bool) : Prop :=
  (∀ j < oE.2.length, oE.1 + j < h.length ∧
    oE.2.getD j false = xor fl' (h.getD (oE.1 + j) false)) ∧
  oE.1 + oE.2.length < h.length ∧ h.getD (oE.1 + oE.2.length) false = xor fl' true
inductive IsNode (D : List Bool) : ℕ → List Bool → Bool → Prop
  | root : IsNode D 0 D false
  | child {o : ℕ} {W : List Bool} {fl : Bool} {o' : ℕ} {h : List Bool}
      (oE : ℕ × List Bool) (fl' : Bool) :
      IsNode D o W fl → (o', h) ∈ hills W → oE ∈ children h → ChildOK h oE fl' →
      IsNode D (o + o' + oE.1) oE.2 (xor fl fl')
theorem seg_length_le (l : List Bool) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ l.length) :
    (seg l a b).length = b - a := by
  simp only [seg, List.length_take, List.length_drop]; omega
theorem childOK_of_mem (h : List Bool) (hh : IsDyck h) (hne : h ≠ []) (oE : ℕ × List Bool)
    (hE : oE ∈ children h) : ∃ fl', ChildOK h oE fl' := by
  have hH := maxH_pos hh hne
  simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at hE
  rcases hE with (⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩) | rfl
  · obtain ⟨a, b⟩ := ab
    obtain ⟨k, hk, hkH, rfl, rfl⟩ := up_pair hab
    have hs := lastUp_spec h hk (by omega : k ≤ maxH h)
    have hs' := lastUp_spec h (by omega : 1 ≤ k+1) hkH
    have ho := lastUp_order h hk hkH
    have hp := (peak_spec h).1
    refine ⟨false, fun j hj => by simpa using seg_getD h _ _ j hj, ?_, ?_⟩
    · rw [seg_length_le _ _ _ (by omega) (by omega)]; dsimp only; omega
    · rw [seg_length_le _ _ _ (by omega) (by omega)]; dsimp only
      rw [show lastUp h k + 1 + (lastUp h (k+1) - (lastUp h k + 1)) = lastUp h (k+1) by omega]
      simpa using hs'.2.1
  · obtain ⟨a, b⟩ := ab
    obtain ⟨k, hk, hkH, rfl, rfl⟩ := down_pair hab
    have hs := lastDown_spec h hh.1 hk (by omega : k ≤ maxH h)
    have hs' := lastDown_spec h hh.1 (by omega : 1 ≤ k+1) hkH
    have ho := lastDown_order h hh.1 hk hkH
    refine ⟨true, fun j hj => notseg_getD h _ _ j hj, ?_, ?_⟩
    · rw [List.length_map, seg_length_le _ _ _ (by omega) (by omega)]; dsimp only; omega
    · rw [List.length_map, seg_length_le _ _ _ (by omega) (by omega)]; dsimp only
      rw [show lastDown h (k+1) + 1 + (lastDown h k - (lastDown h (k+1) + 1)) = lastDown h k by
        omega]
      have := hs.2.2.1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2.1,
        Option.getD_some] at this ⊢
      simp [this]
  · have hd : (dns h).headD 0 = lastDown h (maxH h) := down_head h hH
    have hs := lastDown_spec h hh.1 hH le_rfl
    refine ⟨true, fun j hj => notseg_getD h _ _ j hj, ?_, ?_⟩
    · rw [List.length_map, hd, seg_length_le _ _ _ hs.1 (by omega)]; dsimp only; omega
    · rw [List.length_map, hd, seg_length_le _ _ _ hs.1 (by omega)]; dsimp only
      rw [show peak h + (lastDown h (maxH h) - peak h) = lastDown h (maxH h) by omega]
      have := hs.2.2.1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.2.1,
        Option.getD_some] at this ⊢
      simp [this]
theorem node_spec {D : List Bool} (hD : IsDyck D) {o : ℕ} {W : List Bool} {fl : Bool}
    (hn : IsNode D o W fl) : IsDyck W ∧ o + W.length ≤ D.length ∧
      ∀ j < W.length, D.getD (o + j) false = xor fl (W.getD j false) := by
  induction hn with
  | root => exact ⟨hD, by simp, fun j _ => by simp⟩
  | @child o W fl o' h oE fl' hn ho hE hok ih =>
    obtain ⟨hW, hlen, hbits⟩ := ih
    have hh := hills_spec hW ho
    have hl := hills_length_le ho
    refine ⟨children_dyck h hh.1 hh.2 oE hE, ?_, ?_⟩
    · have h1 := hok.2.1
      have h2 := hill_getD W ho _ h1
      omega
    · intro j hj
      obtain ⟨h1, h2⟩ := hok.1 j hj
      obtain ⟨h3, h4⟩ := hill_getD W ho _ h1
      rw [show o + o' + oE.1 + j = o + (o' + (oE.1 + j)) by omega, hbits _ h3, ← h4, h2]
      cases fl <;> cases fl' <;> simp
theorem node_next {D : List Bool} (hD : IsDyck D) {o : ℕ} {W : List Bool} {fl : Bool}
    (hn : IsNode D o W fl) :
    (o = 0 ∧ W = D ∧ fl = false) ∨
      (o + W.length < D.length ∧ D.getD (o + W.length) false = xor fl true) := by
  cases hn with
  | root => exact Or.inl ⟨rfl, rfl, rfl⟩
  | @child o0 W0 fl0 o' h oE fl' hn ho hE hok =>
    right
    obtain ⟨hW, hlen, hbits⟩ := node_spec hD hn
    obtain ⟨h3, h4⟩ := hill_getD W0 ho _ hok.2.1
    refine ⟨by omega, ?_⟩
    rw [show o0 + o' + oE.1 + oE.2.length = o0 + (o' + (oE.1 + oE.2.length)) by omega,
      hbits _ h3, ← h4, hok.2.2]
    cases fl0 <;> cases fl' <;> simp
theorem glider_node_aux {D : List Bool} (hD : IsDyck D) (f : ℕ) : ∀ {o : ℕ} {W : List Bool}
    {fl : Bool}, IsNode D o W fl → ∀ g ∈ gammaF f W,
    ∃ o2 W2 fl2 o2' h2, IsNode D o2 W2 fl2 ∧ (o2', h2) ∈ hills W2 ∧
      g.shift o = (Gl.mk (ups h2) (dns h2)).shift (o2 + o2') := by
  induction f with
  | zero => intro o W fl _ g hg; simp [gammaF] at hg
  | succ f ih =>
    intro o W fl hn g hg
    obtain ⟨hW, -, -⟩ := node_spec hD hn
    rw [gammaF_succ] at hg
    obtain ⟨⟨o',h⟩, ho, hmap⟩ := List.mem_flatMap.mp hg
    obtain ⟨q, hcons, rfl⟩ := List.mem_map.mp hmap
    rcases List.mem_cons.mp hcons with rfl | hchild
    · exact ⟨o, W, fl, o', h, hn, ho, by rw [Gl.shift_shift]⟩
    · obtain ⟨oE, hE, hmap2⟩ := List.mem_flatMap.mp hchild
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmap2
      have hh := hills_spec hW ho
      obtain ⟨fl', hok⟩ := childOK_of_mem h hh.1 hh.2 oE hE
      have hn' := IsNode.child oE fl' hn ho hE hok
      obtain ⟨o2, W2, fl2, o2', h2, hn2, ho2, he⟩ := ih hn' r hr
      refine ⟨o2, W2, fl2, o2', h2, hn2, ho2, ?_⟩
      rw [Gl.shift_shift, Gl.shift_shift, ← he]
theorem glider_node {D : List Bool} (hD : IsDyck D) (g : Gl) (hg : g ∈ gamma D) :
    ∃ o W fl o' h, IsNode D o W fl ∧ (o', h) ∈ hills W ∧
      g = (Gl.mk (ups h) (dns h)).shift (o + o') := by
  obtain ⟨o2, W2, fl2, o2', h2, hn2, ho2, he⟩ := glider_node_aux hD _ IsNode.root g hg
  rw [Gl.shift_zero] at he
  exact ⟨o2, W2, fl2, o2', h2, hn2, ho2, he⟩
theorem node_gamma {D : List Bool} (hD : IsDyck D) {o : ℕ} {W : List Bool} {fl : Bool}
    (hn : IsNode D o W fl) : ∀ g ∈ gamma W, g.shift o ∈ gamma D := by
  induction hn with
  | root => intro g hg; rwa [Gl.shift_zero]
  | @child o W fl o' h oE fl' hn ho hE hok ih =>
    intro g hg
    obtain ⟨hW, -, -⟩ := node_spec hD hn
    have hh := hills_spec hW ho
    have hsh := children_short h hh.1 hh.2 oE hE
    have hl := hills_length_le ho
    unfold gamma at hg
    rw [gammaF_fuel _ W.length _ (children_dyck h hh.1 hh.2 oE hE) (by omega) (by omega)] at hg
    have hm := mem_gammaF_child ho hE hg
    have := ih _ hm
    rw [Gl.shift_shift, Gl.shift_shift] at this
    exact this
theorem node_glider {D : List Bool} (hD : IsDyck D) {o : ℕ} {W : List Bool} {fl : Bool}
    (hn : IsNode D o W fl) {o' : ℕ} {h : List Bool} (ho : (o', h) ∈ hills W) :
    (Gl.mk (ups h) (dns h)).shift (o + o') ∈ gamma D := by
  have := node_gamma hD hn _ (root_mem_gamma ho)
  rwa [Gl.shift_shift] at this
end MMN.N8Step
namespace MMN.N8Step
open KneserW MMN.Glider
theorem lt_peak (l : List Bool) {t : ℕ} (ht : t < peak l) : hAt l t < maxH l := by
  have hle : t ≤ l.length := by have := (peak_spec l).1; omega
  have h1 := hAt_le_maxH l hle
  rcases lt_or_eq_of_le h1 with h | h
  · exact h
  · exfalso
    cases hf : (List.range (l.length+1)).find? (fun t => decide (hAt l t = (maxH l : ℤ))) with
    | none =>
      have := List.find?_eq_none.mp hf t (List.mem_range.mpr (by omega))
      simp [h] at this
    | some p =>
      have hp : peak l = p := by simp [peak, hf]
      rw [hp] at ht
      obtain ⟨-, i, hi, hgi, hall⟩ := List.find?_eq_some_iff_getElem.mp hf
      simp only [List.getElem_range] at hgi
      subst hgi
      have := hall t ht
      simp only [List.getElem_range] at this
      simp [h] at this
theorem take_eq_of_bits (l M : List Bool) (t : ℕ) (hl : t ≤ l.length) (hM : t ≤ M.length)
    (hb : ∀ j < t, l.getD j false = M.getD j false) : l.take t = M.take t := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have := hb i (by simp at h1; omega)
    simp only [List.length_take] at h1 h2
    simp only [List.getElem_take]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < l.length),
      List.getElem?_eq_getElem (by omega : i < M.length)] using this
theorem hAt_add (l M : List Bool) (s t : ℕ) (hst : s + t ≤ l.length) (htM : t ≤ M.length)
    (hb : ∀ j < t, l.getD (s+j) false = M.getD j false) : hAt l (s+t) = hAt l s + hAt M t := by
  unfold hAt
  rw [List.take_add, ht_append]
  congr 1
  rw [take_eq_of_bits (l.drop s) M t (by simp; omega) htM (fun j hj => by
    rw [← hb j hj]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop])]
theorem hAt_add_not (l M : List Bool) (s t : ℕ) (hst : s + t ≤ l.length) (htM : t ≤ M.length)
    (hb : ∀ j < t, l.getD (s+j) false = !(M.getD j false)) :
    hAt l (s+t) = hAt l s - hAt M t := by
  have := hAt_add l (M.map not) s t hst (by simpa using htM) (fun j hj => by
    rw [hb j hj, getD_map_not _ (by omega)])
  rw [this, hAt_not]; ring
theorem mountain_getD (a j : ℕ) : (mountain a).getD j false = decide (j < a) := by
  by_cases h : j < 2*a
  · exact mountain_bit a j h
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp; omega
theorem hill_is_mountain {W : List Bool} (hW : IsDyck W) {e : ℕ} {h : List Bool}
    (ho : (e, h) ∈ hills W) {a : ℕ} (ha : 0 < a)
    (hb : ∀ j < 2*a, j < h.length → h.getD j false = decide (j < a)) : h = mountain a := by
  have hh := hills_spec hW ho
  have hpr := hills_primitive hW ho
  have hcmp : ∀ t, t ≤ h.length → t ≤ 2*a → hAt h t = hAt (mountain a) t := by
    intro t h1 h2
    unfold hAt
    rw [take_eq_of_bits h (mountain a) t h1 (by simp; omega) (fun j hj => by
      rw [hb j (by omega) (by omega), mountain_getD])]
  have hm : 2*a ≤ h.length := by
    by_contra hlt
    have h1 := hcmp h.length le_rfl (by omega)
    rw [hAt_length, hh.1.1] at h1
    have := mountain_primitive a h.length (List.length_pos_iff.mpr hh.2) (by omega)
    omega
  have hm2 : h.length = 2*a := by
    by_contra hne
    have h1 := hcmp (2*a) hm le_rfl
    have h2 : hAt (mountain a) (2*a) = 0 := by rw [mountain_height]; simp; omega
    have := hpr (2*a) (by omega) (by omega)
    omega
  apply List.ext_getElem (by simp [hm2])
  intro j h1 h2
  have := hb j (by simp at h2; omega) h1
  have e1 : h.getD j false = h[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  have e2 : (mountain a).getD j false = (mountain a)[j] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rw [← e1, ← e2, this, mountain_getD]
theorem next_in_sorted : ∀ (xs : List ℕ), xs.Pairwise (· < ·) → ∀ {b c : ℕ}, b ∈ xs → c ∈ xs →
    b < c → ∃ d, (b, d) ∈ xs.zip xs.tail
  | [], _, _, _, hb, _, _ => by simp at hb
  | x :: xs, hs, b, c, hb, hc, hbc => by
    have hp := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hb with rfl | hb'
    · cases xs with
      | nil => simp at hc; omega
      | cons y ys => exact ⟨y, by simp⟩
    · have hc' : c ∈ xs := by
        rcases List.mem_cons.mp hc with rfl | hc'
        · have := hp.1 b hb'; omega
        · exact hc'
      obtain ⟨d, hd⟩ := next_in_sorted xs hp.2 hb' hc' hbc
      cases xs with
      | nil => simp at hb'
      | cons y ys => exact ⟨d, List.mem_cons_of_mem _ hd⟩
theorem hills_next {W : List Bool} (hW : IsDyck W) {o : ℕ} {h : List Bool}
    (ho : (o, h) ∈ hills W) (hlt : o + h.length < W.length) :
    ∃ h', (o + h.length, h') ∈ hills W := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp ho
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm := List.of_mem_zip hab
  have hmb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hbl : b ≤ W.length := by have := List.mem_range.mp hmb.1; omega
  have hlt' : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have hlen : (seg W a b).length = b - a := seg_length_le W a b hlt'.le hbl
  rw [hlen, show a + (b - a) = b by omega]
  have hW0 : W.length ∈ (List.range (W.length+1)).filter fun t => decide (hAt W t = 0) := by
    simp [hW.1]
  obtain ⟨d, hd⟩ := next_in_sorted _ (List.pairwise_lt_range.filter _)
    (List.mem_of_mem_tail hm.2) hW0 (by rw [hlen] at hlt; omega)
  exact ⟨seg W b d, List.mem_map.mpr ⟨(b, d), hd, rfl⟩⟩
theorem hills_end {W : List Bool} {o : ℕ} {h : List Bool} (ho : (o, h) ∈ hills W)
    (hne : h ≠ []) : o + h.length ≤ W.length := by
  have := (hill_getD W ho (h.length - 1) (by have := List.length_pos_iff.mpr hne; omega)).1
  have := List.length_pos_iff.mpr hne
  omega
end MMN.N8Step
namespace MMN.N8Step
open KneserW MMN.Glider
theorem bulge_contra {hP : List Bool} (hD : IsDyck hP) (hne : hP ≠ [])
    (hpr : ∀ t, 0 < t → t < hP.length → 0 < hAt hP t)
    {k : ℕ} (hk : 1 ≤ k) (hkH : k + 1 ≤ maxH hP) {a : ℕ} (ha : 0 < a)
    (hA : 2*a ≤ lastUp hP (k+1))
    (hb1 : ∀ j < 2*a, hP.getD (lastUp hP (k+1) - 2*a + j) false = decide (j < a))
    (hb2 : ∀ j < 2*a, lastUp hP (k+1) + j < hP.length →
      hP.getD (lastUp hP (k+1) + j) false = decide (j < a)) : False := by
  have hs := lastUp_spec hP (by omega : 1 ≤ k+1) hkH
  set A' := lastUp hP (k+1) with hAdef
  have hpk := peak_spec hP
  have hstep := hAt_step hP A' (by omega) false
  rw [hs.2.1, if_pos rfl] at hstep
  have hA0 : hAt hP A' = k := by have := hs.2.2.1; push_cast at this; omega
  have hm : ∀ t, t ≤ 2*a → hAt (mountain a) t = ((min t a : ℕ) : ℤ) - ((min (t-a) a : ℕ) : ℤ) :=
    fun t _ => mountain_height a t
  have hpre : ∀ t, t ≤ 2*a → hAt hP (A' - 2*a + t) = hAt hP (A' - 2*a) + hAt (mountain a) t :=
    fun t ht => hAt_add hP (mountain a) _ t (by omega) (by simp; omega)
      (fun j hj => by rw [hb1 j (by omega), mountain_getD])
  have hbase : hAt hP (A' - 2*a) = k := by
    have := hpre (2*a) le_rfl
    rw [show A' - 2*a + 2*a = A' by omega, hA0, hm _ le_rfl] at this
    simp at this; omega
  have hmid : hAt hP (A' - a) = k + a := by
    have := hpre a (by omega)
    rw [show A' - 2*a + a = A' - a by omega, hbase, hm _ (by omega)] at this
    simp at this; omega
  have hpost : ∀ t, t ≤ 2*a → A' + t ≤ hP.length → hAt hP (A' + t) = k + hAt (mountain a) t :=
    fun t ht htl => by
      rw [hAt_add hP (mountain a) _ t htl (by simp; omega) (fun j hj => by
        rw [hb2 j (by omega) (by omega), mountain_getD]), hA0]
  have hfit : A' + 2*a ≤ hP.length := by
    by_contra hlt
    have := hpost (hP.length - A') (by omega) (by omega)
    rw [show A' + (hP.length - A') = hP.length by omega, hAt_length, hD.1, hm _ (by omega)] at this
    omega
  have hpeak : A' + 2*a < peak hP := by
    by_contra hle
    have h1 := lt_peak hP (show A' - a < peak hP by omega)
    have h2 := hpost (peak hP - A') (by omega) (by omega)
    rw [show A' + (peak hP - A') = peak hP by omega, hpk.2, hm _ (by omega)] at h2
    rw [hmid] at h1
    omega
  have hfl := lastUp_floor hP (by omega : 1 ≤ k+1) hkH (t := A' + 2*a) (by omega) (by omega)
  rw [hpost _ le_rfl hfit, hm _ le_rfl] at hfl
  simp at hfl; omega
theorem down_contra {hP : List Bool} (hD : IsDyck hP)
    (hpr : ∀ t, 0 < t → t < hP.length → 0 < hAt hP t)
    {k : ℕ} (hk : 1 ≤ k) (hkH : k ≤ maxH hP) {a : ℕ} (ha : 0 < a)
    (hB : 2*a ≤ lastDown hP k)
    (hb1 : ∀ j < 2*a, hP.getD (lastDown hP k - 2*a + j) false = !decide (j < a))
    (hb2 : ∀ j < 2*a, lastDown hP k + j < hP.length →
      hP.getD (lastDown hP k + j) false = !decide (j < a)) : False := by
  have hs := lastDown_spec hP hD.1 hk hkH
  set B' := lastDown hP k with hBdef
  have hB0 : hAt hP B' = k := hs.2.2.2.1
  have hm : ∀ t, hAt (mountain a) t = ((min t a : ℕ) : ℤ) - ((min (t-a) a : ℕ) : ℤ) :=
    fun t => mountain_height a t
  have hpre : ∀ t, t ≤ 2*a → hAt hP (B' - 2*a + t) = hAt hP (B' - 2*a) - hAt (mountain a) t :=
    fun t ht => hAt_add_not hP (mountain a) _ t (by omega) (by simp; omega)
      (fun j hj => by rw [hb1 j (by omega), mountain_getD])
  have hbase : hAt hP (B' - 2*a) = k := by
    have := hpre (2*a) le_rfl
    rw [show B' - 2*a + 2*a = B' by omega, hB0, hm] at this
    simp at this; omega
  have hmid : hAt hP (B' - a) = k - a := by
    have := hpre a (by omega)
    rw [show B' - 2*a + a = B' - a by omega, hbase, hm] at this
    simp at this; omega
  have hka : (a : ℤ) < k := by
    have := hpr (B' - a) (by omega) (by omega)
    rw [hmid] at this; omega
  have hpost : ∀ t, t ≤ 2*a → B' + t ≤ hP.length → hAt hP (B' + t) = k - hAt (mountain a) t :=
    fun t ht htl => by
      rw [hAt_add_not hP (mountain a) _ t htl (by simp; omega) (fun j hj => by
        rw [hb2 j (by omega) (by omega), mountain_getD]), hB0]
  have hfit : B' + 2*a ≤ hP.length := by
    by_contra hlt
    have := hpost (hP.length - B') (by omega) (by omega)
    rw [show B' + (hP.length - B') = hP.length by omega, hAt_length, hD.1, hm] at this
    omega
  have hc := lastDown_ceiling hP hD.1 hk hkH (t := B' + 2*a) (by omega) hfit
  rw [hpost _ le_rfl hfit, hm] at hc
  simp at hc; omega
end MMN.N8Step
namespace MMN.N8Step
open KneserW MMN.Glider
theorem root_mountain_shift (a e : ℕ) :
    (Gl.mk (ups (mountain a)) (dns (mountain a))).shift e =
      (Gl.mk (List.range a) ((List.range a).map (a+·))).shift e := by
  rw [(mountain_roots a).1, (mountain_roots a).2]
theorem sibling_list {D : List Bool} (hD : IsDyck D) {a : ℕ} (ha : 0 < a) {o : ℕ}
    {W : List Bool} {fl : Bool} (hn : IsNode D o W fl) (hfl : fl = false) {o' : ℕ}
    (ho : (o', mountain a) ∈ hills W)
    (hbits : ∀ j < 2*a, o + o' + 2*a + j < D.length ∧
      D.getD (o + o' + 2*a + j) false = decide (j < a)) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift (o + o' + 2*a) ∈ gamma D := by
  obtain ⟨hW, hlen, hbW⟩ := node_spec hD hn
  have hmne : mountain a ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hend := hills_end ho hmne
  rw [mountain_length] at hend
  have hγ : ∀ j < 2*a, o' + j < W.length ∧ W.getD (o' + j) false = decide (j < a) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hill_getD W ho j (by simp; omega)
    exact ⟨h1, by rw [← h2, mountain_getD]⟩
  by_cases hlt : o' + 2*a < W.length
  · obtain ⟨h', ho'⟩ := hills_next hW ho (by simpa using hlt)
    rw [mountain_length] at ho'
    have hm := hill_is_mountain hW ho' ha (fun j hj hjl => by
      obtain ⟨h3, h4⟩ := hill_getD W ho' j hjl
      rw [h4]
      have h5 := hbW _ h3
      rw [hfl, Bool.false_xor] at h5
      rw [← h5, show o + (o' + 2*a + j) = o + o' + 2*a + j by omega]
      exact (hbits j hj).2)
    subst hm
    have := node_glider hD hn ho'
    rwa [root_mountain_shift, show o + (o' + 2*a) = o + o' + 2*a by omega] at this
  · exfalso
    have hq : o' + 2*a = W.length := by omega
    cases hn with
    | root =>
      have := (hbits 0 (by omega)).1
      omega
    | @child oP WP flP oP' hP oE fl' hnP hoP hE hok =>
      obtain ⟨hWP, hlenP, hbWP⟩ := node_spec hD hnP
      have hh := hills_spec hWP hoP
      have hprP := hills_primitive hWP hoP
      have hH := maxH_pos hh.1 hh.2
      have hPbit : ∀ u < hP.length, D.getD (oP + oP' + u) false = xor flP (hP.getD u false) := by
        intro u hu
        obtain ⟨h1, h2⟩ := hill_getD WP hoP u hu
        rw [h2, show oP + oP' + u = oP + (oP' + u) by omega, hbWP _ h1]
      have hcb : ∀ j < oE.2.length, D.getD (oP + oP' + oE.1 + j) false =
          xor (xor flP fl') (oE.2.getD j false) := hbW
      have hend2 := hok.2.1
      have hafter : ∀ j < 2*a, oE.1 + oE.2.length + j < hP.length →
          hP.getD (oE.1 + oE.2.length + j) false = xor flP (decide (j < a)) := by
        intro j hj hl
        have h1 := hPbit _ hl
        have h2 := (hbits j hj).2
        rw [show oP + oP' + oE.1 + o' + 2*a + j = oP + oP' + (oE.1 + oE.2.length + j) by
          omega, h1] at h2
        rw [← h2]; cases flP <;> simp
      simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at hE
      rcases hE with (⟨⟨a1, b1⟩, hab, rfl⟩ | ⟨⟨a1, b1⟩, hab, rfl⟩) | rfl
      ·
        obtain ⟨k, hk, hkH, rfl, rfl⟩ := up_pair hab
        have hs := lastUp_spec hP hk (by omega : k ≤ maxH hP)
        have hs' := lastUp_spec hP (by omega : 1 ≤ k+1) hkH
        have hord := lastUp_order hP hk hkH
        have hpk := (peak_spec hP).1
        have hsl := seg_length_le hP (lastUp hP k + 1) (lastUp hP (k+1)) (by omega) (by omega)
        dsimp only at *
        rw [hsl] at hq hcb hafter hγ
        have hflP : flP = false := by
          have h1 := hcb o' (by omega)
          have h2 := hPbit (lastUp hP k + 1 + o') (by omega)
          obtain ⟨-, h3⟩ := seg_getD hP (lastUp hP k + 1) (lastUp hP (k+1)) o' (by rw [hsl]; omega)
          rw [show oP + oP' + (lastUp hP k + 1) + o' = oP + oP' + (lastUp hP k + 1 + o') by
            omega, h2, h3] at h1
          rw [hfl] at h1
          cases flP <;> simp_all
        subst hflP
        apply bulge_contra hh.1 hh.2 hprP hk hkH ha (by omega)
        · intro j hj
          obtain ⟨-, h3⟩ := seg_getD hP (lastUp hP k + 1) (lastUp hP (k+1)) (o' + j)
            (by rw [hsl]; omega)
          rw [show lastUp hP (k+1) - 2*a + j = lastUp hP k + 1 + (o' + j) by omega, ← h3]
          exact (hγ j hj).2
        · intro j hj hl
          have := hafter j hj (by omega)
          rw [show lastUp hP k + 1 + (lastUp hP (k+1) - (lastUp hP k + 1)) + j =
            lastUp hP (k+1) + j by omega] at this
          simpa using this
      ·
        obtain ⟨k, hk, hkH, rfl, rfl⟩ := down_pair hab
        have hs := lastDown_spec hP hh.1.1 hk (by omega : k ≤ maxH hP)
        have hs' := lastDown_spec hP hh.1.1 (by omega : 1 ≤ k+1) hkH
        have hord := lastDown_order hP hh.1.1 hk hkH
        have hsl := seg_length_le hP (lastDown hP (k+1) + 1) (lastDown hP k) (by omega) (by omega)
        dsimp only at *
        rw [List.length_map, hsl] at hq hcb hafter hγ
        have hflP : flP = true := by
          have h1 := hcb o' (by omega)
          have h2 := hPbit (lastDown hP (k+1) + 1 + o') (by omega)
          obtain ⟨-, h3⟩ := notseg_getD hP (lastDown hP (k+1) + 1) (lastDown hP k) o'
            (by rw [List.length_map, hsl]; omega)
          rw [show oP + oP' + (lastDown hP (k+1) + 1) + o' =
            oP + oP' + (lastDown hP (k+1) + 1 + o') by omega, h2, h3] at h1
          rw [hfl] at h1
          cases flP <;> cases hP.getD (lastDown hP (k + 1) + 1 + o') false <;> simp_all
        subst hflP
        apply down_contra hh.1 hprP hk (by omega) ha (by omega)
        · intro j hj
          obtain ⟨-, h3⟩ := notseg_getD hP (lastDown hP (k+1) + 1) (lastDown hP k) (o' + j)
            (by rw [List.length_map, hsl]; omega)
          rw [show lastDown hP k - 2*a + j = lastDown hP (k+1) + 1 + (o' + j) by omega]
          have h4 := (hγ j hj).2
          rw [h3] at h4
          rw [← h4]; cases hP.getD (lastDown hP (k + 1) + 1 + (o' + j)) false <;> rfl
        · intro j hj hl
          have := hafter j hj (by omega)
          rw [show lastDown hP (k+1) + 1 + (lastDown hP k - (lastDown hP (k+1) + 1)) + j =
            lastDown hP k + j by omega] at this
          simpa using this
      ·
        have hdh := down_head hP hH
        have hs := lastDown_spec hP hh.1.1 hH le_rfl
        have hsl := seg_length_le hP (peak hP) (lastDown hP (maxH hP)) hs.1 (by omega)
        change (dns hP).headD 0 = lastDown hP (maxH hP) at hdh
        dsimp only at *
        rw [hdh] at hq hcb hafter hγ
        rw [List.length_map, hsl] at hq hcb hafter hγ
        have hflP : flP = true := by
          have h1 := hcb o' (by omega)
          have h2 := hPbit (peak hP + o') (by omega)
          obtain ⟨-, h3⟩ := notseg_getD hP (peak hP) (lastDown hP (maxH hP)) o'
            (by rw [List.length_map, hsl]; omega)
          rw [show oP + oP' + peak hP + o' = oP + oP' + (peak hP + o') by omega, h2, h3] at h1
          rw [hfl] at h1
          cases flP <;> cases hP.getD (peak hP + o') false <;> simp_all
        subst hflP
        apply down_contra hh.1 hprP hH le_rfl ha (by omega)
        · intro j hj
          obtain ⟨-, h3⟩ := notseg_getD hP (peak hP) (lastDown hP (maxH hP)) (o' + j)
            (by rw [List.length_map, hsl]; omega)
          rw [show lastDown hP (maxH hP) - 2*a + j = peak hP + (o' + j) by omega]
          have h4 := (hγ j hj).2
          rw [h3] at h4
          rw [← h4]; cases hP.getD (peak hP + (o' + j)) false <;> rfl
        · intro j hj hl
          have := hafter j hj (by omega)
          rw [show peak hP + (lastDown hP (maxH hP) - peak hP) + j =
            lastDown hP (maxH hP) + j by omega] at this
          simpa using this
end MMN.N8Step
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
theorem blocks_sep : ∀ (Ds : List (List Bool)), (∀ D ∈ Ds, IsDyck D) →
    ∀ oD ∈ blocks (xU Ds), oD.1 + oD.2.length ≤ (xU Ds).length ∧
      (oD.1 + oD.2.length = (xU Ds).length ∨
        ((xU Ds).getD (oD.1 + oD.2.length) false = false ∧
          (fU Ds).getD (oD.1 + oD.2.length) false = false))
  | [], _, oD, h => by simp [blocks, xU, isSep] at h
  | D :: Ds, hD, oD, h => by
    rw [blocks_xU_cons D Ds (hD D (by simp))] at h
    rw [xU_cons, fU_cons]
    rcases List.mem_cons.mp h with rfl | h
    · dsimp only
      refine ⟨by simp; omega, ?_⟩
      cases Ds with
      | nil => left; simp [xU]; omega
      | cons E Es =>
        right
        rw [show 1 + D.length = D.length + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
          getD_app_ge _ _ le_rfl, getD_app_ge _ _ (by simp), Nat.sub_self, List.length_map,
          Nat.sub_self, xU_cons, fU_cons]
        simp
    · obtain ⟨oE, hoE, rfl⟩ := List.mem_map.mp h
      obtain ⟨h1, h2⟩ := blocks_sep Ds (fun E hE => hD E (by simp [hE])) oE hoE
      dsimp only
      refine ⟨by simp; omega, ?_⟩
      rw [show D.length + 1 + oE.1 + oE.2.length = (D.length + (oE.1 + oE.2.length)) + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ, getD_app_ge _ _ (by omega),
        getD_app_ge _ _ (by simp), List.length_map,
        show D.length + (oE.1 + oE.2.length) - D.length = oE.1 + oE.2.length by omega]
      rcases h2 with h2 | h2
      · left; simp only [List.length_cons, List.length_append]; omega
      · right; exact h2
variable {n : ℕ} [NeZero n]
def placeAt (c : Fin n) (o : ℕ) (g : Gl) : GlV n :=
  ⟨g.A.map (fun j => c + ((o + j : ℕ) : Fin n)), g.B.map (fun j => c + ((o + j : ℕ) : Fin n))⟩
theorem placeAt_mem {x : Finset (Fin n)} {Ds : List (List Bool)}
    (hword : (word x).rotate (cut0 x).val = xU Ds) {oD : ℕ × List Bool}
    (hoD : oD ∈ blocks (xU Ds)) {g : Gl} (hg : g ∈ gamma oD.2) :
    placeAt (cut0 x) oD.1 g ∈ gliders x := by
  simp only [gliders]
  exact List.mem_flatMap.mpr ⟨oD, by rw [hword]; exact hoD, List.mem_map.mpr ⟨g, hg, rfl⟩⟩
theorem slowBlock_of_root {x : Finset (Fin n)} {Ds : List (List Bool)}
    (hword : (word x).rotate (cut0 x).val = xU Ds) {oD : ℕ × List Bool}
    (hoD : oD ∈ blocks (xU Ds)) {a e : ℕ}
    (hg : (Gl.mk (List.range a) ((List.range a).map (a+·))).shift e ∈ gamma oD.2) :
    SlowBlock x a (cut0 x + ((oD.1 + e : ℕ) : Fin n)) := by
  refine ⟨_, placeAt_mem hword hoD hg, ?_, ?_, ?_⟩
  · simp [placeAt, GlV.speed, Gl.shift]
  · simp only [placeAt, Gl.shift, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro j _; push_cast; ring
  · simp only [placeAt, Gl.shift, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro j _; push_cast; ring
theorem SlowBlock.node {x : Finset (Fin n)} (hx : 2 * x.card < n) {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hn : st ∈ x) {Ds : List (List Bool)} (hD : ∀ D ∈ Ds, IsDyck D)
    (hword : (word x).rotate (cut0 x).val = xU Ds) :
    ∃ oD ∈ blocks (xU Ds), ∃ o W o', IsNode oD.2 o W false ∧ (o', mountain a) ∈ hills W ∧
      cut0 x + ((oD.1 + (o + o') : ℕ) : Fin n) = st := by
  classical
  have ha := hs.speed_pos hx
  have hbits := hs.bits hx ha
  have hb : ∀ j < 2*a, decide (st + (j : Fin n) ∈ x) = decide (j < a) := by
    rcases hbits with ⟨-, h1, h0⟩ | ⟨h, -⟩
    · intro j hj
      by_cases hja : j < a
      · simp [h1 j hja, hja]
      · have := h0 (j - a) (by omega)
        rw [Nat.add_sub_cancel' (by omega)] at this
        simp [this, hja]
    · exact absurd hn h
  obtain ⟨g, hg, hsp, hA, -⟩ := hs
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  simp only [gliders] at hg
  obtain ⟨oD, hoD, hmap⟩ := List.mem_flatMap.mp hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hmap
  rw [hword] at hoD
  have hDy : IsDyck oD.2 := by
    have := cut_blocks_dyck x hx oD (by rw [hword]; exact hoD); exact this
  obtain ⟨o, W, fl, o', h, hnd, ho, rfl⟩ := glider_node hDy g0 hg0
  obtain ⟨hW, hWl, hWb⟩ := node_spec hDy hnd
  have hh := hills_spec hW ho
  have hpr := hills_primitive hW ho
  have hH := maxH_pos hh.1 hh.2
  have hu0 : lastUp h 1 = 0 := by
    have hs1 := lastUp_spec h le_rfl hH
    have hst := hAt_step h (lastUp h 1) (by have := (peak_spec h).1; omega) false
    rw [hs1.2.1, if_pos rfl, hs1.2.2.1] at hst
    by_contra hne
    have := hpr (lastUp h 1) (by omega) (by have := (peak_spec h).1; omega)
    push_cast at hst; omega
  have hst : cut0 x + ((oD.1 + (o + o') : ℕ) : Fin n) = st := by
    have h1 : ((Gl.mk (ups h) (dns h)).shift (o + o')).A.head? =
        some (o + o' + lastUp h 1) := by
      simp [Gl.shift, ups, List.head?_map, List.head?_range]; omega
    have h2 := congrArg List.head? hA
    simp only [List.head?_map, h1] at h2
    rw [hu0] at h2
    cases a with
    | zero => omega
    | succ a =>
      simp [List.head?_range] at h2
      rw [← h2]; push_cast; ring
  have hpos : ∀ u < h.length, decide (st + (u : Fin n) ∈ x) = xor fl (h.getD u false) := by
    intro u hu
    obtain ⟨h1, h2⟩ := hill_getD W ho u hu
    obtain ⟨h3, h4⟩ := block_getD _ hoD (o + (o' + u)) (by omega)
    rw [h2, ← hWb _ h1, h4, rotate_bit x (cut0 x) _ hword _ (by rw [hlen] at h3; exact h3)]
    congr 2
    rw [← hst]; push_cast; ring
  have hfl : fl = false := by
    have h1 := hpos 0 (List.length_pos_iff.mpr hh.2)
    rw [hb 0 (by omega), dyck_head hh.1 hh.2] at h1
    simp at h1; cases fl <;> simp_all
  subst hfl
  have hm := hill_is_mountain hW ho ha (fun j hj hjl => by
    have := hpos j hjl
    rw [hb j hj] at this
    simpa using this.symm)
  subst hm
  exact ⟨oD, hoD, o, W, o', hnd, ho, hst⟩
end MMN.N8Step
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem after_block {x : Finset (Fin n)} (hx : 2 * x.card < n) {Ds : List (List Bool)}
    (hD : ∀ D ∈ Ds, IsDyck D) (hword : (word x).rotate (cut0 x).val = xU Ds)
    (hfac : (word (fac x)).rotate (cut0 x).val = fU Ds) {oD : ℕ × List Bool}
    (hoD : oD ∈ blocks (xU Ds)) :
    cut0 x + ((oD.1 + oD.2.length : ℕ) : Fin n) ∉ x ∧
      cut0 x + ((oD.1 + oD.2.length : ℕ) : Fin n) ∉ fac x := by
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  obtain ⟨hle, h⟩ := blocks_sep Ds hD oD hoD
  rcases lt_or_eq_of_le hle with hlt | heq
  · rcases h with h | ⟨h1, h2⟩
    · omega
    rw [hlen] at hlt
    rw [rotate_bit x _ _ hword _ hlt] at h1
    rw [rotate_bit (fac x) _ _ hfac _ hlt] at h2
    simp only [decide_eq_false_iff_not] at h1 h2
    exact ⟨h1, h2⟩
  · rw [heq, hlen, Fin.natCast_self, add_zero]; exact cut0_spec x hx
theorem sibling_slow {x : Finset (Fin n)} (hx : 2 * x.card < n) {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hn : st ∈ x)
    (h1 : ∀ j < a, st + ((2 * a + j : ℕ) : Fin n) ∈ x)
    (hz : ∀ j < a, st + ((3 * a + j : ℕ) : Fin n) ∈ fac x) :
    SlowBlock x a (st + ((2 * a : ℕ) : Fin n)) := by
  classical
  have ha := hs.speed_pos hx
  obtain ⟨Ds, -, hD, hword, hfac⟩ := cut_exists x hx (cut0 x) (cut0_spec x hx).1 (cut0_spec x hx).2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  obtain ⟨oD, hoD, o, W, o', hnd, ho, hst⟩ := hs.node hx hn hD hword
  have hDy : IsDyck oD.2 := cut_blocks_dyck x hx oD (by rw [hword]; exact hoD)
  obtain ⟨hW, hWl, -⟩ := node_spec hDy hnd
  have hmne : mountain a ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hend := hills_end ho hmne
  rw [mountain_length] at hend
  set E := o + o' + 2*a with hE
  have hvert : ∀ j, cut0 x + ((oD.1 + (E + j) : ℕ) : Fin n) = st + ((2 * a + j : ℕ) : Fin n) := by
    intro j; rw [← hst, hE]; push_cast; ring
  have hxb : ∀ j < 2*a, st + ((2 * a + j : ℕ) : Fin n) ∈ x ∨
      st + ((2 * a + j : ℕ) : Fin n) ∈ fac x := by
    intro j hj
    by_cases hja : j < a
    · exact Or.inl (h1 j hja)
    · right; have := hz (j - a) (by omega)
      rwa [show 3 * a + (j - a) = 2 * a + j by omega] at this
  have hin : ∀ j < 2*a, E + j < oD.2.length := by
    intro j hj
    by_contra hge
    have hj0 : oD.2.length - E < 2*a := by omega
    have := after_block hx hD hword hfac hoD
    rw [show oD.1 + oD.2.length = oD.1 + (E + (oD.2.length - E)) by omega, hvert] at this
    rcases hxb _ hj0 with h | h
    · exact this.1 h
    · exact this.2 h
  have hbits : ∀ j < 2*a, o + o' + 2*a + j < oD.2.length ∧
      oD.2.getD (o + o' + 2*a + j) false = decide (j < a) := by
    intro j hj
    refine ⟨hin j hj, ?_⟩
    obtain ⟨h3, h4⟩ := block_getD _ hoD (E + j) (hin j hj)
    rw [h4, rotate_bit x (cut0 x) _ hword _ (by rw [hlen] at h3; exact h3), hvert]
    by_cases hja : j < a
    · rw [decide_eq_true (h1 j hja)]; simp [hja]
    · have := hz (j - a) (by omega)
      rw [show 3 * a + (j - a) = 2 * a + j by omega] at this
      have hnx : st + ((2 * a + j : ℕ) : Fin n) ∉ x := fun hm =>
        Finset.disjoint_left.mp (disjoint_fac x hx) hm this
      rw [decide_eq_false hnx]; simp [hja]
  have hg := sibling_list hDy ha hnd rfl ho hbits
  have := slowBlock_of_root hword hoD hg
  rwa [show oD.1 + (o + o' + 2*a) = oD.1 + (E + 0) by omega, hvert, Nat.add_zero] at this
theorem after_glider {x : Finset (Fin n)} (hx : 2 * x.card < n) {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hn : st ∈ x) :
    st + ((2 * a : ℕ) : Fin n) ∈ x ∨
      (st + ((2 * a : ℕ) : Fin n) ∉ x ∧ st + ((2 * a : ℕ) : Fin n) ∉ fac x) := by
  classical
  have ha := hs.speed_pos hx
  obtain ⟨Ds, -, hD, hword, hfac⟩ := cut_exists x hx (cut0 x) (cut0_spec x hx).1 (cut0_spec x hx).2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  obtain ⟨oD, hoD, o, W, o', hnd, ho, hst⟩ := hs.node hx hn hD hword
  have hDy : IsDyck oD.2 := cut_blocks_dyck x hx oD (by rw [hword]; exact hoD)
  obtain ⟨hW, hWl, hWb⟩ := node_spec hDy hnd
  have hmne : mountain a ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hend := hills_end ho hmne
  rw [mountain_length] at hend
  have hv : ∀ t, cut0 x + ((oD.1 + (o + o' + 2*a) + t : ℕ) : Fin n) =
      st + ((2 * a + t : ℕ) : Fin n) := by
    intro t; rw [← hst]; push_cast; ring
  have hone : o + o' + 2*a < oD.2.length → oD.2.getD (o + o' + 2*a) false = true := by
    intro hlt
    by_cases hW2 : o' + 2*a < W.length
    · obtain ⟨h', ho'⟩ := hills_next hW ho (by simpa using hW2)
      rw [mountain_length] at ho'
      have hh := hills_spec hW ho'
      obtain ⟨h3, h4⟩ := hill_getD W ho' 0 (List.length_pos_iff.mpr hh.2)
      rw [show o + o' + 2*a = o + (o' + 2*a + 0) by omega, hWb _ h3, ← h4, dyck_head hh.1 hh.2]
      rfl
    · rcases node_next hDy hnd with ⟨rfl, rfl, -⟩ | ⟨-, h2⟩
      · omega
      · rw [show o + o' + 2*a = o + W.length by omega, h2]; rfl
  rcases lt_or_eq_of_le (show o + o' + 2*a ≤ oD.2.length by omega) with hlt | heq
  · left
    obtain ⟨h3, h4⟩ := block_getD _ hoD _ hlt
    have := hone hlt
    rw [h4, rotate_bit x (cut0 x) _ hword _ (by rw [hlen] at h3; exact h3)] at this
    have h5 := hv 0
    simp only [Nat.add_zero] at h5
    rw [h5] at this
    simpa using this
  · right
    have := after_block hx hD hword hfac hoD
    have h5 := hv 0
    simp only [Nat.add_zero] at h5
    rw [← heq, h5] at this
    exact this
theorem unmatched_succ {x : Finset (Fin n)} (hx : 2 * x.card < n) {p : Fin n} (hp : p ∉ x)
    (hpf : p ∉ fac x) (hq : p + 1 ∉ x) : p + 1 ∉ fac x := by
  have h0 : hY x p = 0 := by
    by_contra h
    exact hpf ((mem_fac_iff_hY_pos x hx p hp).mpr (by omega))
  rw [mem_fac_iff_hY_pos x hx _ hq, hY_succ x hx, if_neg hp, h0]
  omega
end MMN.N8Step
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem pos_succ (st : Fin n) (k : ℕ) :
    st + ((k : ℕ) : Fin n) + 1 = st + ((k + 1 : ℕ) : Fin n) := by
  push_cast; ring
theorem pos_sub (st : Fin n) (k i : ℕ) (h : i ≤ k) :
    st + ((k : ℕ) : Fin n) - ((i : ℕ) : Fin n) = st + ((k - i : ℕ) : Fin n) := by
  rw [show k = (k - i) + i by omega, Nat.cast_add, Nat.add_sub_cancel]; ring
theorem moving_window {x : Finset (Fin n)} (hx : 2 * x.card < n) (hpos : 0 < x.card)
    {st : Fin n} (hs : SlowBlock x (v1 x) st) (hn : st ∈ x) :
    ∀ j < v1 x, st + ((2 * v1 x + j : ℕ) : Fin n) ∉ fac x := by
  have ha := hs.speed_pos hx
  set a := v1 x with hadef
  have hb := hs.bits hx ha
  have hz0 : ∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ x := by
    rcases hb with ⟨-, -, h0⟩ | ⟨h, -⟩
    · exact h0
    · exact absurd hn h
  intro j hj
  induction j with
  | zero =>
    rcases after_glider hx hs hn with h | ⟨-, h⟩
    · exact fun hf => Finset.disjoint_left.mp (disjoint_fac x hx) h hf
    · simpa using h
  | succ j ih =>
    intro hf
    have hq := ih (by omega)
    have hnx : st + ((2 * a + (j + 1) : ℕ) : Fin n) ∉ x := fun h =>
      Finset.disjoint_left.mp (disjoint_fac x hx) h hf
    have e1 := pos_succ st (2 * a + j)
    rw [show 2 * a + j + 1 = 2 * a + (j + 1) by omega] at e1
    by_cases hqx : st + ((2 * a + j : ℕ) : Fin n) ∈ x
    · have := (peak_run x hx hpos _ hqx (by rw [e1]; exact hnx) (j + 1) (by omega)).1
      rw [pos_sub st _ _ (by omega), show 2 * a + j - (j + 1) = a + (a - 1) by omega] at this
      exact hz0 (a - 1) (by omega) this
    · have := unmatched_succ hx hqx hq (by rw [e1]; exact hnx)
      rw [e1] at this
      exact this hf
theorem minimum_moving' (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st) (hn : st ∈ x)
    (h0 : hY (fac x) (st + (v1 x : Fin n)) = 0) :
    SlowBlock (fac x) (v1 x) (st + (v1 x : Fin n)) ∧
      (¬ SlowBlock x (v1 x) (st + ((2 * v1 x : ℕ) : Fin n)) →
        OpenBlock (v1 x) (st + (v1 x : Fin n)) (fac x)) := by
  have ha := hs.speed_pos hx
  have hw := moving_window hx hpos hs hn
  set a := v1 x with hadef
  have hy : 2 * (fac x).card < n := by rw [card_fac x hx]; exact hx
  have hz0 : ∀ j < a, st + ((a + j : ℕ) : Fin n) ∉ x := by
    rcases hs.bits hx ha with ⟨-, -, h0⟩ | ⟨h, -⟩
    · exact h0
    · exact absurd hn h
  have hy1 : ∀ j < a, st + (a : Fin n) + (j : Fin n) ∈ fac x := by
    intro j hj
    have := hs.matched' hx (a + j) (by omega)
    rw [show st + (a : Fin n) + (j : Fin n) = st + ((a + j : ℕ) : Fin n) by push_cast; ring]
    exact this.resolve_left (hz0 j hj)
  have hy0 : ∀ j < a, st + (a : Fin n) + ((a + j : ℕ) : Fin n) ∉ fac x := by
    intro j hj
    rw [show st + (a : Fin n) + ((a + j : ℕ) : Fin n) = st + ((2 * a + j : ℕ) : Fin n) by
      push_cast; ring]
    exact hw j hj
  refine ⟨baseMountain_slowBlock (fac x) hy a ha _ h0 hy1 hy0, fun hns => ?_⟩
  have h3 : st + (a : Fin n) + ((2 * a : ℕ) : Fin n) ∉ fac x := by
    rw [show st + (a : Fin n) + ((2 * a : ℕ) : Fin n) = st + ((2 * a + a : ℕ) : Fin n) by
      push_cast; ring]
    intro hf
    have hq := hw (a - 1) (by omega)
    have e1 := pos_succ st (2 * a + (a - 1))
    rw [show 2 * a + (a - 1) + 1 = 2 * a + a by omega] at e1
    have hnx : st + ((2 * a + a : ℕ) : Fin n) ∉ x := fun h =>
      Finset.disjoint_left.mp (disjoint_fac x hx) h hf
    by_cases hqx : st + ((2 * a + (a - 1) : ℕ) : Fin n) ∈ x
    · apply hns
      have hr := peak_run x hx hpos _ hqx (by rw [e1]; exact hnx)
      apply sibling_slow hx hs hn
      · intro j hj
        have := (hr (a - 1 - j) (by omega)).1
        rwa [pos_sub st _ _ (by omega), show 2 * a + (a - 1) - (a - 1 - j) = 2 * a + j by
          omega] at this
      · intro j hj
        have := (hr j hj).2
        rwa [show st + ((2 * a + (a - 1) : ℕ) : Fin n) + ((1 + j : ℕ) : Fin n) =
          st + ((3 * a + j : ℕ) : Fin n) by
            rw [add_assoc, ← Nat.cast_add, show 2 * a + (a - 1) + (1 + j) = 3 * a + j by
              omega]] at this
    · have := unmatched_succ hx hqx hq (by rw [e1]; exact hnx)
      rw [e1] at this
      exact this hf
  refine ⟨hy1, hy0, h3, ?_⟩
  ·
    intro hf
    have hH := (hY_mountain (fac x) hy a _ h0 hy1 hy0).2 a le_rfl
    rw [Nat.sub_self, show a + a = 2 * a by omega] at hH
    have := (mem_fac_iff_hY_pos (fac x) hy _ h3).mp hf
    omega
end MMN.N8Step
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
end MMN.N8Step
namespace MMN.N8Copy
open KneserW MMN.Glider MMN.N8Step
theorem hill_of_zeros (E : List Bool) {o e : ℕ} (hoe : o < e) (he : e ≤ E.length)
    (h0 : hAt E o = 0) (h1 : hAt E e = 0) (hpos : ∀ t, o < t → t < e → hAt E t ≠ 0) :
    (o, seg E o e) ∈ hills E := by
  let zs := (List.range (E.length+1)).filter fun t => decide (hAt E t = 0)
  have ha : o ∈ zs := by
    simp only [zs, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, h0⟩
  have hb : e ∈ zs := by
    simp only [zs, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, h1⟩
  have hadj := MMN.N8Step.adjacent_of_no_between zs (List.pairwise_lt_range.filter _) ha hb hoe
    (fun c hc hca hcb => hpos c hca hcb (by simpa [zs] using (List.mem_filter.mp hc).2))
  exact List.mem_map.mpr ⟨(o,e), hadj, rfl⟩
theorem hills_self {w : List Bool} (hw : IsDyck w)
    (hpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t) {o : ℕ} {h : List Bool}
    (hh : (o,h) ∈ hills w) : o = 0 ∧ h = w := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  have hm := List.of_mem_zip hab
  have hma := List.mem_filter.mp hm.1
  have hmb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hza : hAt w a = 0 := by simpa using hma.2
  have hzb : hAt w b = 0 := by simpa using hmb.2
  have hbl : b ≤ w.length := by have := List.mem_range.mp hmb.1; omega
  have hlt : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have ha0 : a = 0 := by
    by_contra hne
    have := hpr a (by omega) (by omega); omega
  have hbw : b = w.length := by
    by_contra hne
    have := hpr b (by omega) (by omega); omega
  subst ha0 hbw
  refine ⟨he.1.symm, ?_⟩
  rw [← he.2]; simp [seg]
theorem shift_zero (q : Gl) : q.shift 0 = q := by
  cases q; simp [Gl.shift]
theorem shift_shift (q : Gl) (a b : ℕ) : (q.shift a).shift b = q.shift (b + a) := by
  cases q; simp [Gl.shift, List.map_map, Function.comp_def, Nat.add_assoc]
theorem gammaF_hill_sub {E w : List Bool} {o : ℕ} (hwE : (o,w) ∈ hills E) (hw : IsDyck w)
    (hpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t) :
    ∀ (f : ℕ) (q : Gl), q ∈ gammaF f w → q.shift o ∈ gammaF f E
  | 0, q, hq => by simp [gammaF] at hq
  | f+1, q, hq => by
    rw [gammaF_succ] at hq ⊢
    obtain ⟨⟨o',h'⟩, hh, hq1⟩ := List.mem_flatMap.mp hq
    obtain ⟨ho', hh'⟩ := hills_self hw hpr hh
    simp only at ho' hh' hq1
    rw [hh'] at hq1
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq1
    exact List.mem_flatMap.mpr ⟨(o,w), hwE, List.mem_map.mpr ⟨q', hq', by rw [ho', shift_zero]⟩⟩
theorem up_pair_mem (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    (lastUp l k, lastUp l (k+1)) ∈ (ups l).zip (ups l).tail := by
  apply List.mem_iff_getElem.mpr
  refine ⟨k-1, by simp [ups]; omega, ?_⟩
  simp only [List.getElem_zip, List.getElem_tail, ups, List.getElem_map, List.getElem_range]
  congr 2 <;> omega
theorem down_pair_mem (l : List Bool) {k : ℕ} (hk : 1 ≤ k) (hH : k+1 ≤ maxH l) :
    (lastDown l (k+1), lastDown l k) ∈ (dns l).zip (dns l).tail := by
  apply List.mem_iff_getElem.mpr
  refine ⟨maxH l - (k+1), by simp [dns]; omega, ?_⟩
  simp only [List.getElem_zip, List.getElem_tail, dns, List.getElem_map, List.getElem_reverse,
    List.getElem_range, List.length_range]
  congr 2 <;> omega
theorem seg_seg (l : List Bool) (a b o e : ℕ) (hoe : o ≤ e) (he : a + e ≤ b) :
    seg (seg l a b) o e = seg l (a+o) (a+e) := by
  simp only [seg, List.drop_take, List.take_take, List.drop_drop]
  congr 1; omega
theorem seg_map_not (l : List Bool) (a b : ℕ) : seg (l.map not) a b = (seg l a b).map not := by
  simp [seg, List.map_drop, List.map_take]
theorem length_seg' (l : List Bool) {a b : ℕ} (hb : b ≤ l.length) : (seg l a b).length = b - a := by
  simp only [seg, List.length_take, List.length_drop]; omega
theorem hAt_seg_le (l : List Bool) {a b t : ℕ} (ht : a + t ≤ b) :
    hAt (seg l a b) t = hAt l (a + t) - hAt l a := by
  rw [hAt_seg]; congr 3; omega
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW MMN.Glider MMN.N8Step
theorem hAt_one_of_dyck {w : List Bool} (hw : IsDyck w) (hne : w ≠ []) : hAt w 1 = 1 := by
  obtain ⟨m, hm⟩ := hw.shape hne
  rw [hm]; simp [hAt]
theorem hAt_in_not (Y w : List Bool) {s : ℕ} (hsl : s + w.length ≤ Y.length)
    (hseg : seg Y s (s + w.length) = w.map not) {t : ℕ} (ht : t ≤ w.length) :
    hAt Y (s+t) = hAt Y s - hAt w t := by
  have h1 := hAt_seg_le Y (a := s) (b := s + w.length) (t := t) (by omega)
  rw [hseg, hAt_not] at h1
  linarith
theorem hAt_in (Y w : List Bool) {s : ℕ} (hsl : s + w.length ≤ Y.length)
    (hseg : seg Y s (s + w.length) = w) {t : ℕ} (ht : t ≤ w.length) :
    hAt Y (s+t) = hAt Y s + hAt w t := by
  have h1 := hAt_seg_le Y (a := s) (b := s + w.length) (t := t) (by omega)
  rw [hseg] at h1
  linarith
theorem map_not_not (w : List Bool) : (w.map not).map not = w := by
  simp [List.map_map, Function.comp_def]
theorem dent_mem (Y w : List Bool) (hY : IsDyck Y) (hYne : Y ≠ [])
    (hw : IsDyck w) (hwne : w ≠ []) (hwpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t)
    {s : ℕ} (hps : peak Y ≤ s) (hsl : s + w.length ≤ Y.length)
    (hseg : seg Y s (s + w.length) = w.map not)
    (hle : ∀ t, s ≤ t → t ≤ Y.length → hAt Y t ≤ hAt Y s) :
    ∃ oE ∈ children Y, ∃ o', (o', w) ∈ hills oE.2 ∧ oE.1 + o' = s := by
  have hH := maxH_pos hY hYne
  have hp := peak_spec Y
  have hwl : 0 < w.length := List.length_pos_iff.mpr hwne
  have hin : ∀ t, t ≤ w.length → hAt Y (s+t) = hAt Y s - hAt w t :=
    fun t ht => hAt_in_not Y w hsl hseg ht
  have hwe : hAt w w.length = 0 := by rw [hAt_length]; exact hw.1
  have h1 := hin 1 (by omega)
  rw [hAt_one_of_dyck hw hwne] at h1
  have hs1 := hY.2 (s+1)
  change 0 ≤ hAt Y (s+1) at hs1
  have hsH : hAt Y s ≤ maxH Y := hAt_le_maxH Y (by omega)
  have hYl : hAt Y Y.length = 0 := by rw [hAt_length]; exact hY.1
  have hend := hin w.length le_rfl
  rw [hwe, sub_zero] at hend
  obtain ⟨k, hk⟩ : ∃ k : ℕ, hAt Y s = k := ⟨(hAt Y s).toNat, by omega⟩
  have hwin : ∀ (b B : ℕ), b ≤ s → s + w.length ≤ B → B ≤ Y.length → hAt Y b = k →
      (s - b, w) ∈ hills ((seg Y b B).map not) := by
    intro b B hbs hsB hB hb
    have hD : ∀ t, b + t ≤ B → hAt ((seg Y b B).map not) t = k - hAt Y (b+t) := by
      intro t ht; rw [hAt_not, hAt_seg_le Y ht, hb]; ring
    have hmem := hill_of_zeros ((seg Y b B).map not) (o := s - b) (e := s - b + w.length)
      (by omega) (by simp [length_seg' Y hB]; omega)
      (by rw [hD _ (by omega), show b + (s-b) = s by omega, hk]; ring)
      (by rw [hD _ (by omega), show b + (s - b + w.length) = s + w.length by omega, hend, hk]; ring)
      (by
        intro t ht1 ht2
        rw [hD _ (by omega), show b + t = s + (t - (s-b)) by omega, hin _ (by omega), hk]
        have := hwpr (t - (s-b)) (by omega) (by omega)
        omega)
    have hsegw : seg ((seg Y b B).map not) (s-b) (s-b+w.length) = w := by
      rw [seg_map_not, seg_seg Y b B _ _ (by omega) (by omega),
        show b + (s-b) = s by omega, show b + (s - b + w.length) = s + w.length by omega, hseg,
        map_not_not]
    rwa [hsegw] at hmem
  rcases Nat.lt_or_ge k (maxH Y) with hkH | hkH
  ·
    have hk1 : 1 ≤ k := by omega
    have hs1' := lastDown_spec Y hY.1 (by omega : 1 ≤ k+1) (by omega : k+1 ≤ maxH Y)
    have hs0 := lastDown_spec Y hY.1 hk1 (by omega : k ≤ maxH Y)
    have hB1 : lastDown Y (k+1) < s := by
      by_contra hc
      have := hle (lastDown Y (k+1)) (by omega) (by omega)
      rw [hs1'.2.2.2.1, hk] at this; push_cast at this; omega
    have hB0 : s + w.length ≤ lastDown Y k := by
      obtain ⟨t, ht1, ht2, ht3, ht4⟩ := down_cross Y (s + w.length) Y.length k (by omega) le_rfl
        (by rw [hend, hk]) (by rw [hYl]; omega)
      have := hs0.2.2.2.2 t ht2 (by omega) ht3 ht4
      omega
    have hstep := hAt_step Y (lastDown Y (k+1)) hs1'.2.1 true
    rw [hs1'.2.2.1, hs1'.2.2.2.1] at hstep
    simp only [Bool.false_eq_true, ite_false] at hstep
    refine ⟨(lastDown Y (k+1) + 1, (seg Y (lastDown Y (k+1) + 1) (lastDown Y k)).map not), ?_,
      s - (lastDown Y (k+1) + 1), hwin _ _ (by omega) hB0 (by omega) (by rw [hstep]; push_cast; ring),
      by simp only; omega⟩
    simp only [children, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨_, down_pair_mem Y hk1 (by omega), rfl⟩)
  ·
    have hkH' : k = maxH Y := by have := hsH; rw [hk] at this; push_cast at this; omega
    have hsB := lastDown_spec Y hY.1 hH le_rfl
    have hB : s + w.length ≤ lastDown Y (maxH Y) := by
      obtain ⟨t, ht1, ht2, ht3, ht4⟩ := down_cross Y (s + w.length) Y.length (maxH Y) (by omega)
        le_rfl (by rw [hend, hk, hkH']) (by rw [hYl]; omega)
      have := hsB.2.2.2.2 t ht2 (by omega) ht3 ht4
      omega
    refine ⟨(peak Y, (seg Y (peak Y) (lastDown Y (maxH Y))).map not), ?_, s - peak Y,
      hwin _ _ hps hB (by omega) (by rw [hp.2, hkH']), by simp only; omega⟩
    simp only [children, List.mem_append, List.mem_singleton]
    right
    unfold dns
    rw [down_head Y hH]
theorem bulge_mem (Y w : List Bool) (hY : IsDyck Y) (hYne : Y ≠ [])
    (hYpr : ∀ t, 0 < t → t < Y.length → 0 < hAt Y t)
    (hw : IsDyck w) (hwne : w ≠ []) (hwpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t)
    {s : ℕ} (hsp : s + w.length ≤ peak Y)
    (hseg : seg Y s (s + w.length) = w)
    (hge : ∀ t, s ≤ t → t ≤ peak Y → hAt Y s ≤ hAt Y t) :
    ∃ oE ∈ children Y, ∃ o', (o', w) ∈ hills oE.2 ∧ oE.1 + o' = s := by
  have hH := maxH_pos hY hYne
  have hp := peak_spec Y
  have hwl : 0 < w.length := List.length_pos_iff.mpr hwne
  have hin : ∀ t, t ≤ w.length → hAt Y (s+t) = hAt Y s + hAt w t :=
    fun t ht => hAt_in Y w (by omega) hseg ht
  have hwe : hAt w w.length = 0 := by rw [hAt_length]; exact hw.1
  have hend := hin w.length le_rfl
  rw [hwe, add_zero] at hend
  have hYl : hAt Y Y.length = 0 := by rw [hAt_length]; exact hY.1
  have hspos : 0 < hAt Y s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · exfalso
      subst h0
      rw [zero_add, hAt_zero] at hend
      rcases Nat.lt_or_ge w.length Y.length with hl | hl
      · have := hYpr w.length hwl hl; omega
      · have hpl : peak Y = Y.length := by omega
        have := hp.2; rw [hpl, hYl] at this; omega
    · exact hYpr s h0 (by omega)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, hAt Y s = k := ⟨(hAt Y s).toNat, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have h1 := hin 1 (by omega)
  rw [hAt_one_of_dyck hw hwne] at h1
  have hkH : k + 1 ≤ maxH Y := by
    have := hAt_le_maxH Y (t := s+1) (by omega); rw [h1, hk] at this; push_cast at this; omega
  have hA0 := lastUp_spec Y hk1 (by omega : k ≤ maxH Y)
  have hA1 := lastUp_spec Y (by omega : 1 ≤ k+1) hkH
  have hlt0 : lastUp Y k + 1 ≤ s := by
    by_contra hc
    have hstep := hAt_step Y (lastUp Y k) (by omega) false
    rw [hA0.2.1, hA0.2.2.1] at hstep
    simp only [ite_true] at hstep
    have := hge (lastUp Y k) (by omega) (by omega)
    rw [hk] at this; omega
  have hlt1 : s + w.length ≤ lastUp Y (k+1) := by
    obtain ⟨t, ht1, ht2, ht3, ht4⟩ := up_cross Y (s + w.length) (peak Y) ((k+1 : ℕ) : ℤ) hsp hp.1
      (by rw [hend, hk]; push_cast; omega) (by rw [hp.2]; exact_mod_cast hkH)
    have := hA1.2.2.2 t ht2 ht3 ht4
    omega
  have hD : ∀ t, lastUp Y k + 1 + t ≤ lastUp Y (k+1) →
      hAt (seg Y (lastUp Y k + 1) (lastUp Y (k+1))) t = hAt Y (lastUp Y k + 1 + t) - k := by
    intro t ht; rw [hAt_seg_le Y ht, hA0.2.2.1]
  set a := lastUp Y k + 1 with ha
  have hmem := hill_of_zeros (seg Y a (lastUp Y (k+1))) (o := s - a) (e := s - a + w.length)
    (by omega) (by rw [length_seg' Y (by omega)]; omega)
    (by rw [hD _ (by omega), show a + (s-a) = s by omega, hk]; ring)
    (by rw [hD _ (by omega), show a + (s - a + w.length) = s + w.length by omega, hend, hk]; ring)
    (by
      intro t ht1 ht2
      rw [hD _ (by omega), show a + t = s + (t - (s-a)) by omega, hin _ (by omega), hk]
      have := hwpr (t - (s-a)) (by omega) (by omega)
      omega)
  have hsegw : seg (seg Y a (lastUp Y (k+1))) (s-a) (s-a+w.length) = w := by
    rw [seg_seg Y a _ _ _ (by omega) (by omega), show a + (s-a) = s by omega,
      show a + (s - a + w.length) = s + w.length by omega, hseg]
  rw [hsegw] at hmem
  refine ⟨(a, seg Y a (lastUp Y (k+1))), ?_, s - a, hmem, by simp only; omega⟩
  simp only [children, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨_, up_pair_mem Y hk1 hkH, rfl⟩)
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem cast_succ_add (s : Fin n) (j : ℕ) : s + ((j+1 : ℕ) : Fin n) = s + (j : Fin n) + 1 := by
  push_cast; ring
theorem hY_step (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (j : ℕ) :
    ((hY y (s + ((j+1 : ℕ) : Fin n)) : ℕ) : ℤ) =
      max 0 ((hY y (s + (j : Fin n)) : ℤ) + sgn y (s + (j : Fin n))) := by
  rw [cast_succ_add, hY_succ y hy]
  unfold sgn
  split_ifs <;> omega
theorem hY_ge_walk (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) :
    ∀ j : ℕ, (hY y s : ℤ) + wsum y s j ≤ hY y (s + (j : Fin n))
  | 0 => by simp [wsum_zero]
  | j+1 => by
    have := hY_ge_walk y hy s j
    rw [hY_step y hy, wsum_succ]
    omega
theorem hY_exact (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) :
    ∀ j : ℕ, (∀ i : ℕ, i ≤ j → 0 ≤ (hY y s : ℤ) + wsum y s i) →
      (hY y (s + (j : Fin n)) : ℤ) = hY y s + wsum y s j
  | 0, _ => by simp [wsum_zero]
  | j+1, h => by
    have ih := hY_exact y hy s j (fun i hi => h i (by omega))
    have hj := h (j+1) le_rfl
    rw [hY_step y hy, ih]
    rw [wsum_succ] at hj ⊢
    omega
theorem hY_exact_pos (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) :
    ∀ j : ℕ, (∀ i : ℕ, i < j → 0 < hY y (s + (i : Fin n))) →
      (hY y (s + (j : Fin n)) : ℤ) = hY y s + wsum y s j
  | 0, _ => by simp [wsum_zero]
  | j+1, h => by
    have ih := hY_exact_pos y hy s j (fun i hi => h i (by omega))
    have hj := h j (by omega)
    rw [hY_step y hy, wsum_succ]
    have := sgn_cases y (s + (j : Fin n))
    omega
theorem hY_le_walk (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) :
    ∀ j : ℕ, (hY y (s + (j : Fin n)) : ℤ) ≤ hY y s + wsum y s j ∨
      ∃ i : ℕ, i ≤ j ∧ (hY y (s + (j : Fin n)) : ℤ) ≤ wsum y s j - wsum y s i
  | 0 => by simp [wsum_zero]
  | j+1 => by
    rw [hY_step y hy, wsum_succ]
    rcases hY_le_walk y hy s j with h | ⟨i, hi, h⟩
    · by_cases hc : (hY y (s + (j : Fin n)) : ℤ) + sgn y (s + (j : Fin n)) ≤ 0
      · right; exact ⟨j+1, le_rfl, by rw [wsum_succ]; omega⟩
      · left; omega
    · by_cases hc : (hY y (s + (j : Fin n)) : ℤ) + sgn y (s + (j : Fin n)) ≤ 0
      · right; exact ⟨j+1, le_rfl, by rw [wsum_succ]; omega⟩
      · right; exact ⟨i, by omega, by omega⟩
theorem hY_zero_of_min (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (h0 : hY y s = 0)
    (j : ℕ) (hmin : ∀ i : ℕ, i ≤ j → wsum y s j ≤ wsum y s i) : hY y (s + (j : Fin n)) = 0 := by
  have h00 := hmin 0 (Nat.zero_le _)
  rw [wsum_zero] at h00
  rcases hY_le_walk y hy s j with h | ⟨i, hi, h⟩
  · rw [h0] at h; omega
  · have := hmin i hi; omega
theorem hY_zero_exists (y : Finset (Fin n)) (hy : 2 * y.card < n) : ∃ c, hY y c = 0 := by
  obtain ⟨c, hc, hcf⟩ := MMN.exists_unmatched y hy
  refine ⟨c, ?_⟩
  by_contra hne
  exact hcf ((mem_fac_iff_hY_pos y hy c hc).mpr (by omega))
theorem fin_sub_add (s : Fin n) (a b : ℕ) (hab : b ≤ a) :
    s - (a : Fin n) + (b : Fin n) = s - ((a - b : ℕ) : Fin n) := by
  rw [Nat.cast_sub hab]; ring
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem infix_gamma (P w S : List Bool) (hP : IsDyck P) (hw : IsDyck w) (hne : w ≠ [])
    (hpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t) (q : Gl) (hq : q ∈ gamma w) :
    q.shift P.length ∈ gamma (P ++ w ++ S) := by
  have hh := infix_hill P w S hP hw hne hpr
  have hl := hills_length_le hh
  unfold gamma at hq ⊢
  rw [gammaF_fuel _ ((P ++ w ++ S).length + 1) w hw (by omega) (by omega)] at hq
  exact gammaF_hill_sub hh hw hpr _ q hq
theorem hill_scan (w : List Bool) (hw : IsDyck w) (hne : w ≠ [])
    (hpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t) (q : Gl) (hq : q ∈ gamma w) :
    ∀ (Ds : List (List Bool)) (_ : ∀ D ∈ Ds, IsDyck D) (c : Fin n) (L1 L2 : List Bool),
    xU Ds = L1 ++ w ++ L2 → (∀ i, ht (L1.drop i) ≤ 0) →
    (q.A.map (fun a => c + ((L1.length + a : ℕ) : Fin n)),
     q.B.map (fun b => c + ((L1.length + b : ℕ) : Fin n))) ∈ scanGliders Ds c
  | [], _, c, L1, L2, h, _ => by
    exfalso
    have := congrArg List.length h
    simp [xU] at this
    have := List.length_pos_iff.mpr hne
    omega
  | D :: Ds, hD, c, L1, L2, h, hsuf => by
    have hD0 := hD D (by simp)
    have hDs : ∀ E ∈ Ds, IsDyck E := fun E hE => hD E (by simp [hE])
    obtain ⟨m, hm⟩ := hw.shape hne
    rw [xU_cons] at h
    rcases L1 with _ | ⟨b, L1⟩
    · exfalso
      rw [hm] at h; simp at h
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨-, h⟩ := h
    rw [List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    ·
      have hrec := hill_scan w hw hne hpr q hq Ds hDs (c + ((D.length + 1 : ℕ) : Fin n)) a' L2
        (by rw [← List.append_assoc] at h2; exact h2)
        (fun i => by
          have := hsuf (1 + D.length + i)
          rwa [h1, List.drop_cons (by omega), show 1 + D.length + i - 1 = D.length + i by omega,
            List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
            show D.length + i - D.length = i by omega] at this)
      simp only [scanGliders]
      apply List.mem_append_right
      have hl : (b :: L1).length = 1 + D.length + a'.length := by rw [h1]; simp; omega
      convert hrec using 3 <;> funext j <;> rw [hl] <;> push_cast <;> ring
    ·
      have hL1 : ht L1 = 0 := by
        have h1' := hsuf 1
        simp only [List.drop_succ_cons, List.drop_zero] at h1'
        have h2' := hD0.2 L1.length
        rw [h1, List.take_left' rfl] at h2'
        omega
      have hP : IsDyck L1 := dyck_of_prefix_of_dyck L1 c' (h1 ▸ hD0) hL1
      have hc' : IsDyck c' := dyck_of_suffix_of_dyck L1 c' (h1 ▸ hD0) hL1
      have hcne : c' ≠ [] := by
        rintro rfl
        rw [List.nil_append] at h2
        cases Ds with
        | nil =>
          rw [hm] at h2; simp [xU] at h2
        | cons E Es =>
          rw [xU_cons, hm] at h2; simp at h2
      obtain ⟨S, rfl⟩ : ∃ S, c' = w ++ S := by
        rcases List.append_eq_append_iff.mp h2 with ⟨m', h3, -⟩ | ⟨c'', h3, -⟩
        · exact ⟨m', h3⟩
        · rcases c'' with _ | ⟨d, c''⟩
          · exact ⟨[], by simpa using h3.symm⟩
          · exfalso
            have hl3 := congrArg List.length h3
            simp at hl3
            have hpr' := hpr c'.length (List.length_pos_iff.mpr hcne) (by omega)
            have hh : hAt w c'.length = ht c' := by
              rw [h3]; simp [hAt, List.take_left' rfl]
            rw [hh, hc'.1] at hpr'
            omega
      have hg := infix_gamma L1 w S hP hw hne hpr q hq
      simp only [scanGliders]
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨_, h1 ▸ (List.append_assoc L1 w S).symm ▸ hg, ?_⟩
      simp only [Gl.shift, List.map_map, Function.comp_def, List.length_cons]
      congr 1 <;> apply List.map_congr_left <;> intro j _ <;> push_cast <;> ring
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem wsum_eq_hAt (y : Finset (Fin n)) (t : Fin n) (w : List Bool)
    (hbits : ∀ i < w.length, (t + (i : Fin n) ∈ y ↔ w.getD i false = true)) :
    ∀ j, j ≤ w.length → wsum y t j = hAt w j
  | 0, _ => by simp [wsum_zero]
  | j+1, hj => by
    rw [wsum_succ, wsum_eq_hAt y t w hbits j (by omega), hAt_step w j (by omega) false]
    congr 1
    unfold sgn
    by_cases hb : w.getD j false = true
    · rw [if_pos ((hbits j (by omega)).mpr hb), if_pos hb]
    · have : t + (j : Fin n) ∉ y := fun h => hb ((hbits j (by omega)).mp h)
      rw [if_neg this, if_neg hb]
theorem hY_eq_hAt (y : Finset (Fin n)) (hy : 2 * y.card < n) (t : Fin n) (h0 : hY y t = 0)
    (w : List Bool) (hw : IsDyck w)
    (hbits : ∀ i < w.length, (t + (i : Fin n) ∈ y ↔ w.getD i false = true))
    (j : ℕ) (hj : j ≤ w.length) : (hY y (t + (j : Fin n)) : ℤ) = hAt w j := by
  rw [hY_exact y hy t j (fun i hi => by
      rw [h0, wsum_eq_hAt y t w hbits i (by omega)]; have := hw.2 i; simp only [hAt]; push_cast
      linarith),
    h0, wsum_eq_hAt y t w hbits j hj]
  simp
theorem baseHill (y : Finset (Fin n)) (hy : 2 * y.card < n) (t : Fin n) (h0 : hY y t = 0)
    (w : List Bool) (hw : IsDyck w) (hne : w ≠ [])
    (hpr : ∀ i, 0 < i → i < w.length → 0 < hAt w i)
    (hbits : ∀ i < w.length, (t + (i : Fin n) ∈ y ↔ w.getD i false = true))
    (q : Gl) (hq : q ∈ gamma w) :
    ∃ g ∈ gliders y, g.A = q.A.map (fun a : ℕ => t + (a : Fin n)) ∧
      g.B = q.B.map (fun b : ℕ => t + (b : Fin n)) := by
  classical
  have hwl : 0 < w.length := List.length_pos_iff.mpr hne
  have hin : ∀ i < w.length, t + (i : Fin n) ∈ y ∨ t + (i : Fin n) ∈ fac y := by
    intro i hi
    by_cases hb : w.getD i false = true
    · exact Or.inl ((hbits i hi).mpr hb)
    · right
      have hny : t + (i : Fin n) ∉ y := fun h => hb ((hbits i hi).mp h)
      rw [mem_fac_iff_hY_pos y hy _ hny]
      have h1 := hY_eq_hAt y hy t h0 w hw hbits i (by omega)
      have h2 := hAt_step w i hi false
      have h3 := hw.2 (i+1)
      change 0 ≤ hAt w (i+1) at h3
      rw [h2] at h3
      simp only [hb, Bool.false_eq_true, ite_false] at h3
      omega
  obtain ⟨c, hc, hcf⟩ := MMN.exists_unmatched y hy
  obtain ⟨Ds, -, hD, hword, -⟩ := cut_exists y hy c hc hcf
  set o := off c t with ho
  have hct : c + (o : Fin n) = t := add_off c t
  have hon : o < n := off_lt c t
  have hfit : o + w.length ≤ n := by
    by_contra hlt
    have he : t + ((n - o : ℕ) : Fin n) = c := by
      rw [← hct, add_assoc, ← Nat.cast_add, show o + (n - o) = n by omega, Fin.natCast_self,
        add_zero]
    rcases hin (n - o) (by omega) with h | h <;> rw [he] at h
    · exact hc h
    · exact hcf h
  set L := (word y).rotate c.val with hL
  have hlen : L.length = n := by simp [L, word]
  have hM : (L.drop o).take w.length = w := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hlen]; omega
    · intro j hj hj'
      have hh := word_rotate_getD y c (o + j) (by omega)
      rw [Nat.cast_add, ← add_assoc, hct] at hh
      have hgd : ((L.drop o).take w.length).getD j false = w.getD j false := by
        have hb := hbits j hj'
        rw [show ((L.drop o).take w.length).getD j false = L.getD (o + j) false by
          simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj', L], hh]
        by_cases hm : t + (j : Fin n) ∈ y
        · rw [decide_eq_true hm, hb.mp hm]
        · have : w.getD j false = false := by
            by_contra hc'; exact hm (hb.mpr (by simpa using hc'))
          rw [decide_eq_false hm, this]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hj', Option.getD_some] using hgd
  have hsplit : xU Ds = L.take o ++ w ++ L.drop (o + w.length) := by
    have h1 : L = L.take o ++ ((L.drop o).take w.length ++ (L.drop o).drop w.length) := by
      rw [List.take_append_drop, List.take_append_drop]
    have h2 : (L.drop o).drop w.length = L.drop (o + w.length) := by
      simp [List.drop_drop, Nat.add_comm]
    rw [hM, h2] at h1
    rw [← hword, List.append_assoc]; exact h1
  have hsuf : ∀ i, ht ((L.take o).drop i) ≤ 0 := by
    intro i
    by_cases hi : o ≤ i
    · rw [List.drop_of_length_le (by simp; omega)]; simp
    · rw [List.drop_take]
      have hw' := MMN.wsum_eq_ht y c i (o - i) (by omega)
      rw [← hL] at hw'
      rw [← hw']
      have hci : c + (i : Fin n) = t - ((o - i : ℕ) : Fin n) := by
        rw [← hct, Nat.cast_sub (by omega)]; ring
      rw [hci]
      have := wsum_le_hZ y t (o - i) (by omega)
      have hz0 : hZ y t ≤ 0 := by unfold hY at h0; omega
      omega
  have hm := hill_scan w hw hne hpr q hq Ds hD c _ _ hsplit hsuf
  have hlo : (L.take o).length = o := by simp; omega
  rw [hlo, ← atCut_xU Ds hD, ← hword] at hm
  have hperm := gliders_cut_indep y hy c hc hcf
  obtain ⟨g, hg, hgAB⟩ := List.mem_map.mp (hperm.mem_iff.mp hm)
  have hp := Prod.mk.inj hgAB
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hp.1]; apply List.map_congr_left; intro j _
    rw [Nat.cast_add, ← add_assoc, hct]
  · rw [hp.2]; apply List.map_congr_left; intro j _
    rw [Nat.cast_add, ← add_assoc, hct]
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem peak_le_of_dom (l : List Bool) {d : ℕ} (hd : d ≤ l.length)
    (hdom : ∀ t, d ≤ t → t ≤ l.length → hAt l t ≤ hAt l d) : peak l ≤ d := by
  by_contra hc
  have hp := peak_spec l
  have h1 := hdom (peak l) (by omega) hp.1
  have h2 := hAt_le_maxH l hd
  exact peak_first l (by omega : d < peak l) (by omega)
def bitsAt (y : Finset (Fin n)) (t : Fin n) (m : ℕ) : List Bool :=
  (List.range m).map fun i : ℕ => decide (t + (i : Fin n) ∈ y)
theorem bitsAt_length (y : Finset (Fin n)) (t : Fin n) (m : ℕ) : (bitsAt y t m).length = m := by
  simp [bitsAt]
theorem bitsAt_getD (y : Finset (Fin n)) (t : Fin n) (m : ℕ) {i : ℕ} (hi : i < m) :
    (bitsAt y t m).getD i false = decide (t + (i : Fin n) ∈ y) := by
  simp [bitsAt, List.getD_eq_getElem?_getD, hi]
theorem bitsAt_bits (y : Finset (Fin n)) (t : Fin n) (m : ℕ) :
    ∀ i < (bitsAt y t m).length, (t + (i : Fin n) ∈ y ↔ (bitsAt y t m).getD i false = true) := by
  intro i hi
  rw [bitsAt_length] at hi
  rw [bitsAt_getD y t m hi]; simp
theorem excursion (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (hs : 0 < hY y s) :
    ∃ d0 m : ℕ, 1 ≤ d0 ∧ d0 < m ∧ hY y (s - (d0 : Fin n)) = 0 ∧
      hY y (s - (d0 : Fin n) + (m : Fin n)) = 0 ∧
      (∀ i, 0 < i → i < m → 0 < hY y (s - (d0 : Fin n) + (i : Fin n))) := by
  obtain ⟨c, hc⟩ := hY_zero_exists y hy
  have hex0 : ∃ d : ℕ, hY y (s - (d : Fin n)) = 0 :=
    ⟨(s - c).val, by rw [Fin.cast_val_eq_self]; simpa using hc⟩
  have hex1 : ∃ d : ℕ, hY y (s + (d : Fin n)) = 0 :=
    ⟨(c - s).val, by rw [Fin.cast_val_eq_self]; simpa using hc⟩
  set d0 := Nat.find hex0
  set d1 := Nat.find hex1
  have h0 : hY y (s - (d0 : Fin n)) = 0 := Nat.find_spec hex0
  have h1 : hY y (s + (d1 : Fin n)) = 0 := Nat.find_spec hex1
  have hd0 : 1 ≤ d0 := by
    by_contra hz
    have : d0 = 0 := by omega
    rw [this] at h0; simp at h0; omega
  have hd1 : 1 ≤ d1 := by
    by_contra hz
    have : d1 = 0 := by omega
    rw [this] at h1; simp at h1; omega
  refine ⟨d0, d0 + d1, hd0, by omega, h0, ?_, ?_⟩
  · rw [show s - (d0 : Fin n) + ((d0 + d1 : ℕ) : Fin n) = s + (d1 : Fin n) by push_cast; ring]
    exact h1
  · intro i hi1 hi2
    rcases Nat.lt_or_ge i d0 with hlt | hge
    · rw [fin_sub_add s d0 i hlt.le]
      have := Nat.find_min hex0 (show d0 - i < d0 by omega)
      omega
    · rw [show s - (d0 : Fin n) + (i : Fin n) = s + ((i - d0 : ℕ) : Fin n) by
        rw [Nat.cast_sub hge]; ring]
      rcases Nat.eq_zero_or_pos (i - d0) with he | hp
      · rw [he]; simpa using hs
      · have := Nat.find_min hex1 (show i - d0 < d1 by omega)
        omega
theorem excursion_word (y : Finset (Fin n)) (hy : 2 * y.card < n) (t : Fin n) (m : ℕ)
    (h0 : hY y t = 0) (hm : hY y (t + (m : Fin n)) = 0) (h2 : 2 ≤ m)
    (hpos : ∀ i, 0 < i → i < m → 0 < hY y (t + (i : Fin n))) :
    IsDyck (bitsAt y t m) ∧ (∀ i, 0 < i → i < m → 0 < hAt (bitsAt y t m) i) ∧
      ∀ j, j ≤ m → hAt (bitsAt y t m) j = hY y (t + (j : Fin n)) := by
  have hbits := bitsAt_bits y t m
  have hlen := bitsAt_length y t m
  have ht0 : t ∈ y := by
    by_contra hn
    have := hY_succ y hy t
    rw [if_neg hn, h0] at this
    have h1 := hpos 1 (by omega) (by omega)
    simp only [Nat.cast_one] at h1
    omega
  have hex : ∀ j, j ≤ m → hAt (bitsAt y t m) j = hY y (t + (j : Fin n)) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · simp [h0]
    have hw := wsum_eq_hAt y t (bitsAt y t m) hbits j (by omega)
    have hsplit := wsum_add y t 1 (j - 1)
    rw [show 1 + (j - 1) = j by omega] at hsplit
    have hs1 : wsum y t 1 = 1 := by simp [wsum, sgn, ht0]
    have hc1 : hY y (t + 1) = 1 := by rw [hY_succ y hy, if_pos ht0, h0]
    have hexact := hY_exact_pos y hy (t + 1) (j - 1) (fun i hi => by
      have := hpos (1 + i) (by omega) (by omega)
      rwa [Nat.cast_add, Nat.cast_one, ← add_assoc] at this)
    rw [show t + 1 + ((j - 1 : ℕ) : Fin n) = t + (j : Fin n) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, hc1] at hexact
    rw [← hw, hsplit, hs1, hexact]
    simp only [Nat.cast_one]
  refine ⟨⟨?_, fun i => ?_⟩, fun i hi1 hi2 => ?_, hex⟩
  · have h := hAt_length (bitsAt y t m)
    rw [hlen, hex m le_rfl, hm] at h
    simpa using h.symm
  · change 0 ≤ hAt (bitsAt y t m) i
    rcases Nat.lt_or_ge m i with hlt | hge
    · have : hAt (bitsAt y t m) i = hAt (bitsAt y t m) m := by
        simp only [hAt, List.take_of_length_le (by omega : (bitsAt y t m).length ≤ i),
          List.take_of_length_le (by omega : (bitsAt y t m).length ≤ m)]
      rw [this, hex m le_rfl]; omega
    · rw [hex i hge]; omega
  · rw [hex i hi2.le]; exact_mod_cast hpos i hi1 hi2
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem seg_bitsAt (y : Finset (Fin n)) (t : Fin n) (m d k : ℕ) (hk : d + k ≤ m) :
    seg (bitsAt y t m) d (d + k) = bitsAt y (t + (d : Fin n)) k := by
  apply List.ext_getElem
  · rw [length_seg' (bitsAt y t m) (by rw [bitsAt_length]; exact hk), bitsAt_length]; omega
  · intro i h1 h2
    rw [bitsAt_length] at h2
    simp only [seg, List.getElem_take, List.getElem_drop, bitsAt, List.getElem_map,
      List.getElem_range]
    push_cast; ring_nf
theorem bitsAt_eq (y : Finset (Fin n)) (t : Fin n) (v : List Bool)
    (hb : ∀ i < v.length, (t + (i : Fin n) ∈ y ↔ v.getD i false = true)) :
    bitsAt y t v.length = v := by
  apply List.ext_getElem (by simp [bitsAt_length])
  intro i h1 h2
  have hbi := hb i h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hbi
  have := bitsAt_getD y t v.length h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  rw [this]
  by_cases hm : t + (i : Fin n) ∈ y
  · rw [decide_eq_true hm, hbi.mp hm]
  · rw [decide_eq_false hm]
    exact (Bool.eq_false_iff.mpr (fun h => hm (hbi.mpr h))).symm
theorem child_transfer (y : Finset (Fin n)) (hy : 2 * y.card < n) (t0 : Fin n) (m : ℕ)
    (h0 : hY y t0 = 0) (hYd : IsDyck (bitsAt y t0 m)) (hm : 0 < m)
    (hYpr : ∀ i, 0 < i → i < m → 0 < hAt (bitsAt y t0 m) i)
    {oE : ℕ × List Bool} (hE : oE ∈ children (bitsAt y t0 m)) {o' : ℕ} {w : List Bool}
    (hw : (o', w) ∈ hills oE.2) (q : Gl) (hq : q ∈ gamma w) :
    ∃ g ∈ gliders y, g.A = q.A.map (fun a : ℕ => t0 + ((oE.1 + o' : ℕ) : Fin n) + (a : Fin n)) ∧
      g.B = q.B.map (fun b : ℕ => t0 + ((oE.1 + o' : ℕ) : Fin n) + (b : Fin n)) := by
  set Y := bitsAt y t0 m with hYdef
  have hYl : Y.length = m := bitsAt_length y t0 m
  have hYne : Y ≠ [] := by intro h; rw [h] at hYl; simp at hYl; omega
  have hEd := children_dyck Y hYd hYne oE hE
  have hEs := children_short Y hYd hYne oE hE
  have hwd := hills_spec hEd hw
  have hwpr := hills_primitive hEd hw
  have hwl := hills_length_le hw
  have hY0 : (0, Y) ∈ hills Y := by
    have := hill_of_zeros Y (o := 0) (e := Y.length) (by omega) le_rfl (by simp)
      (by rw [hAt_length]; exact hYd.1)
      (fun t h1 h2 => by have := hYpr t h1 (by omega); omega)
    simpa [seg] using this
  have hq1 : q ∈ gammaF m w := by
    unfold gamma at hq
    rwa [gammaF_fuel _ m w hwd.1 (by omega) (by omega)] at hq
  have hq2 := gammaF_hill_sub hw hwd.1 hwpr m q hq1
  have hq3 := mem_gammaF_child hY0 hE hq2
  have hq4 : ((q.shift o').shift oE.1).shift 0 ∈ gamma Y := by
    unfold gamma; rwa [hYl]
  obtain ⟨g, hg, hA, hB⟩ := baseHill y hy t0 h0 Y hYd hYne (by rwa [hYl]) (bitsAt_bits y t0 m) _ hq4
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hA]; simp only [Gl.shift, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro a _; push_cast; ring
  · rw [hB]; simp only [Gl.shift, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro a _; push_cast; ring
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem wsum_shift (y : Finset (Fin n)) (s : Fin n) (i k : ℕ) :
    wsum y (s + (i : Fin n)) k = wsum y s (i + k) - wsum y s i := by
  have := wsum_add y s i k; omega
theorem copy_mtn (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (w : List Bool)
    (hw : IsDyck w) (hne : w ≠ []) (hpr : ∀ i, 0 < i → i < w.length → 0 < hAt w i)
    (hbits : ∀ i < w.length, (s + (i : Fin n) ∈ y ↔ w.getD i false = false))
    (hpk : 0 < hY y (s + (peak w : Fin n)))
    (E : ℕ) (hE : w.length ≤ E) (hE0 : hY y (s + (E : Fin n)) = 0)
    (hU : ∀ j, j ≤ E → wsum y s j ≤ 0) (q : Gl) (hq : q ∈ gamma w) :
    ∃ g ∈ gliders y, g.A = q.A.map (fun a : ℕ => s + (a : Fin n)) ∧
      g.B = q.B.map (fun b : ℕ => s + (b : Fin n)) := by
  have hwl : 0 < w.length := List.length_pos_iff.mpr hne
  have hbn : ∀ i < (w.map not).length, (s + (i : Fin n) ∈ y ↔ (w.map not).getD i false = true) := by
    intro i hi
    rw [List.length_map] at hi
    rw [hbits i hi]
    simp [List.getD_eq_getElem?_getD, hi]
  have hW : ∀ j, j ≤ w.length → wsum y s j = - hAt w j := by
    intro j hj
    rw [wsum_eq_hAt y s (w.map not) hbn j (by simpa using hj), hAt_not]
  have hP := peak_spec w
  have hposw : ∀ i, i ≤ w.length → 0 < hY y (s + (i : Fin n)) := by
    intro i hi
    rcases Nat.lt_or_ge (peak w) i with hlt | hge
    · have hg := hY_ge_walk y hy (s + (peak w : Fin n)) (i - peak w)
      rw [wsum_shift, show peak w + (i - peak w) = i by omega, hW i hi, hW _ hP.1, hP.2,
        add_assoc, ← Nat.cast_add, show peak w + (i - peak w) = i by omega] at hg
      have := hAt_le_maxH w hi
      omega
    · by_contra hz
      have h0 : hY y (s + (i : Fin n)) = 0 := by omega
      have := hY_zero_of_min y hy (s + (i : Fin n)) h0 (peak w - i) (fun i' hi' => by
        rw [wsum_shift, wsum_shift, hW _ (by omega), hW _ (by omega), hW _ (by omega),
          show i + (peak w - i) = peak w by omega, hP.2]
        have := hAt_le_maxH w (t := i + i') (by omega)
        omega)
      rw [add_assoc, ← Nat.cast_add, show i + (peak w - i) = peak w by omega] at this
      omega
  have hs0 : 0 < hY y s := by have := hposw 0 (by omega); simpa using this
  obtain ⟨d0, m, hd0, hdm, h0, hm0, hpos⟩ := excursion y hy s hs0
  have ht0s : s - (d0 : Fin n) + (d0 : Fin n) = s := by ring
  generalize s - (d0 : Fin n) = t0 at h0 hm0 hpos ht0s
  have hshift : ∀ k : ℕ, t0 + ((d0 + k : ℕ) : Fin n) = s + (k : Fin n) := by
    intro k; rw [Nat.cast_add, ← add_assoc, ht0s]
  have hwm : d0 + w.length < m := by
    by_contra hc
    have := hposw (m - d0) (by omega)
    rw [← hshift, show d0 + (m - d0) = m by omega] at this
    omega
  have hmE : m - d0 ≤ E := by
    by_contra hc
    have := hpos (d0 + E) (by omega) (by omega)
    rw [hshift] at this
    omega
  obtain ⟨hYd, hYpr, hYh⟩ := excursion_word y hy t0 m h0 hm0 (by omega) hpos
  have hdom : ∀ t, d0 ≤ t → t ≤ (bitsAt y t0 m).length →
      hAt (bitsAt y t0 m) t ≤ hAt (bitsAt y t0 m) d0 := by
    intro t ht1 ht2
    rw [bitsAt_length] at ht2
    rw [hYh t ht2, hYh d0 (by omega), ht0s,
      show t = d0 + (t - d0) by omega, hshift]
    have hex := hY_exact_pos y hy s (t - d0) (fun i hi => by
      have := hpos (d0 + i) (by omega) (by omega); rwa [hshift] at this)
    have := hU (t - d0) (by omega)
    omega
  have hseg : seg (bitsAt y t0 m) d0 (d0 + w.length) = w.map not := by
    rw [seg_bitsAt y t0 m d0 _ (by omega), ht0s]
    have := bitsAt_eq y s (w.map not) hbn
    rwa [List.length_map] at this
  obtain ⟨oE, hE', o', hw', ho'⟩ := dent_mem (bitsAt y t0 m) w hYd
    (by intro h; have := bitsAt_length y t0 m; rw [h] at this; simp at this; omega)
    hw hne hpr (peak_le_of_dom _ (by rw [bitsAt_length]; omega) hdom)
    (by rw [bitsAt_length]; omega) hseg (fun t h1 h2 => hdom t h1 h2)
  obtain ⟨g, hg, hA, hB⟩ := child_transfer y hy t0 m h0 hYd (by omega) hYpr hE' hw' q hq
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hA, ho', ht0s]
  · rw [hB, ho', ht0s]
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem hills_mem_spec {E w : List Bool} {o : ℕ} (hw : (o, w) ∈ hills E) :
    hAt E o = 0 ∧ o + w.length ≤ E.length ∧ seg E o (o + w.length) = w := by
  obtain ⟨⟨a,b⟩, hab, he⟩ := List.mem_map.mp hw
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hm := List.of_mem_zip hab
  have hma := List.mem_filter.mp hm.1
  have hmb := List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have hlt : a < b := zip_tail_lt (List.pairwise_lt_range.filter _) hab
  have hbl : b ≤ E.length := by have := List.mem_range.mp hmb.1; omega
  have hl : (seg E a b).length = b - a := length_seg' E hbl
  refine ⟨by simpa using hma.2, by omega, by rw [hl, show a + (b - a) = b by omega]⟩
theorem peak_eq (l : List Bool) {d : ℕ} (hd : d ≤ l.length)
    (hdom : ∀ t, t ≤ l.length → hAt l t ≤ hAt l d) (hlt : ∀ t, t < d → hAt l t < hAt l d) :
    peak l = d := by
  have h1 := peak_le_of_dom l hd (fun t _ h2 => hdom t h2)
  have hp := peak_spec l
  have h2 := hAt_le_maxH l hd
  by_contra hne
  have := hlt (peak l) (by omega)
  omega
section Moving
variable (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (h : List Bool)
  (hh : IsDyck h) (hne : h ≠ []) (hpr : ∀ i, 0 < i → i < h.length → 0 < hAt h i)
  (hbits : ∀ i < h.length, (s + (i : Fin n) ∈ y ↔ h.getD i false = false))
  (hmov : hY y (s + (peak h : Fin n)) = 0)
include hbits in
theorem wsum_mtn : ∀ j, j ≤ h.length → wsum y s j = - hAt h j := by
  have hbn : ∀ i < (h.map not).length, (s + (i : Fin n) ∈ y ↔ (h.map not).getD i false = true) := by
    intro i hi
    rw [List.length_map] at hi
    rw [hbits i hi]
    simp [List.getD_eq_getElem?_getD, hi]
  intro j hj
  rw [wsum_eq_hAt y s (h.map not) hbn j (by simpa using hj), hAt_not]
include hy hbits hmov in
theorem carry_post (i : ℕ) (hpi : peak h ≤ i) (hil : i ≤ h.length) :
    (hY y (s + (i : Fin n)) : ℤ) = maxH h - hAt h i := by
  have hW := wsum_mtn y s h hbits
  have hP := peak_spec h
  have hex := hY_exact y hy (s + (peak h : Fin n)) (i - peak h) (fun i' hi' => by
    rw [hmov, wsum_shift, hW _ (by omega), hW _ hP.1, hP.2]
    have := hAt_le_maxH h (t := peak h + i') (by omega)
    push_cast; omega)
  rw [add_assoc, ← Nat.cast_add, show peak h + (i - peak h) = i by omega, hmov, wsum_shift,
    show peak h + (i - peak h) = i by omega, hW _ hil, hW _ hP.1, hP.2] at hex
  rw [hex]; push_cast; ring
include hy hh hne hbits hmov in
theorem copy_top {o' : ℕ} {w : List Bool}
    (hw : (o', w) ∈ hills ((seg h (peak h) (lastDown h (maxH h))).map not))
    (q : Gl) (hq : q ∈ gamma w) :
    ∃ g ∈ gliders y, g.A = q.A.map (fun a : ℕ => s + ((peak h + o' : ℕ) : Fin n) + (a : Fin n)) ∧
      g.B = q.B.map (fun b : ℕ => s + ((peak h + o' : ℕ) : Fin n) + (b : Fin n)) := by
  have hH := maxH_pos hh hne
  have hP := peak_spec h
  have hB := lastDown_spec h hh.1 hH le_rfl
  set T := (seg h (peak h) (lastDown h (maxH h))).map not with hT
  have hTd : IsDyck T := top_dyck h hh.1 hH
  have hTl : T.length = lastDown h (maxH h) - peak h := by
    rw [hT, List.length_map, length_seg' h (by omega)]
  have hTh : ∀ t, t ≤ T.length → hAt T t = maxH h - hAt h (peak h + t) := by
    intro t ht
    rw [hT, hAt_not, hAt_seg_le h (by omega), hP.2]; ring
  obtain ⟨hz, hol, hsg⟩ := hills_mem_spec hw
  have hwd := hills_spec hTd hw
  have hwpr := hills_primitive hTd hw
  have hc := carry_post y hy s h hbits hmov (peak h + o') (by omega) (by omega)
  rw [← hTh o' (by omega), hz] at hc
  have hbw : ∀ i < w.length,
      (s + ((peak h + o' : ℕ) : Fin n) + (i : Fin n) ∈ y ↔ w.getD i false = true) := by
    intro i hi
    rw [add_assoc, ← Nat.cast_add, hbits _ (by omega), ← hsg]
    simp only [seg, hT, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      List.getElem?_map]
    rw [if_pos (by omega), if_pos (by omega), show peak h + o' + i = peak h + (o' + i) by omega]
    rcases hx : h[peak h + (o' + i)]? with _ | b
    · simp at hx; omega
    · cases b <;> simp
  exact baseHill y hy _ (by exact_mod_cast hc) w hwd.1 hwd.2 hwpr hbw q hq
end Moving
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem bits_notseg (y : Finset (Fin n)) (s : Fin n) (h : List Bool)
    (hbits : ∀ i < h.length, (s + (i : Fin n) ∈ y ↔ h.getD i false = false))
    {a b : ℕ} (hb : b ≤ h.length) {o' : ℕ} {w : List Bool}
    (hw : (o', w) ∈ hills ((seg h a b).map not)) :
    ∀ i < w.length, (s + ((a + o' : ℕ) : Fin n) + (i : Fin n) ∈ y ↔ w.getD i false = true) := by
  obtain ⟨-, hol, hsg⟩ := hills_mem_spec hw
  rw [List.length_map, length_seg' h hb] at hol
  intro i hi
  rw [add_assoc, ← Nat.cast_add, hbits _ (by omega), ← hsg]
  simp only [seg, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    List.getElem?_map]
  rw [if_pos (by omega), if_pos (by omega), show a + o' + i = a + (o' + i) by omega]
  rcases hx : h[a + (o' + i)]? with _ | c
  · simp at hx; omega
  · cases c <;> simp
section Moving
variable (y : Finset (Fin n)) (hy : 2 * y.card < n) (s : Fin n) (h : List Bool)
  (hh : IsDyck h) (hne : h ≠ []) (hpr : ∀ i, 0 < i → i < h.length → 0 < hAt h i)
  (hbits : ∀ i < h.length, (s + (i : Fin n) ∈ y ↔ h.getD i false = false))
  (hmov : hY y (s + (peak h : Fin n)) = 0)
  (E : ℕ) (hE : h.length ≤ E) (hE0 : hY y (s + (E : Fin n)) = 0)
  (hU : ∀ j, j ≤ E → wsum y s j ≤ 0)
include hy hh hne hpr hbits hmov hE hE0 hU in
theorem copy_dent {k : ℕ} (hk : 1 ≤ k) (hkH : k + 1 ≤ maxH h) {o' : ℕ} {w : List Bool}
    (hw : (o', w) ∈ hills ((seg h (lastDown h (k+1) + 1) (lastDown h k)).map not))
    (q : Gl) (hq : q ∈ gamma w) :
    ∃ g ∈ gliders y,
      g.A = q.A.map (fun a : ℕ => s + ((lastDown h (k+1) + 1 + o' : ℕ) : Fin n) + (a : Fin n)) ∧
      g.B = q.B.map (fun b : ℕ => s + ((lastDown h (k+1) + 1 + o' : ℕ) : Fin n) + (b : Fin n)) := by
  have hH := maxH_pos hh hne
  have hP := peak_spec h
  have hBs := lastDown_spec h hh.1 hH le_rfl
  have hB1 := lastDown_spec h hh.1 (by omega : 1 ≤ k+1) hkH
  have hBk := lastDown_spec h hh.1 hk (by omega : k ≤ maxH h)
  have hord := lastDown_order h hh.1 hk hkH
  set B := lastDown h (maxH h) with hBdef
  set B1 := lastDown h (k+1) with hB1def
  have hBB1 : B ≤ B1 := by
    by_contra hc
    have := lastDown_ceiling h hh.1 (by omega : 1 ≤ k+1) hkH (t := B) (by omega) (by omega)
    rw [hBs.2.2.2.1] at this; push_cast at this; omega
  have hW := wsum_mtn y s h hbits
  have hcp := carry_post y hy s h hbits hmov
  have hhl : 0 < h.length := List.length_pos_iff.mpr hne
  have hpk1 : 1 ≤ peak h := by
    rcases Nat.eq_zero_or_pos (peak h) with h0 | h0
    · have := hP.2; rw [h0, hAt_zero] at this; omega
    · exact h0
  have hDk := dent_dyck h hh.1 hk hkH
  obtain ⟨hz, hol, hsg⟩ := hills_mem_spec hw
  rw [List.length_map, length_seg' h (by omega)] at hol
  have hstep := hAt_step h B1 hB1.2.1 true
  rw [hB1.2.2.1, hB1.2.2.2.1] at hstep
  simp only [Bool.false_eq_true, ite_false] at hstep
  have hlev : hAt h (B1 + 1 + o') = k := by
    have := hz
    rw [hAt_not, hAt_seg_le h (by omega), hstep] at this
    push_cast at this; linarith
  set t0 := s + (B : Fin n) with ht0
  have hsh : ∀ j : ℕ, t0 + (j : Fin n) = s + ((B + j : ℕ) : Fin n) := by
    intro j; rw [ht0, Nat.cast_add, add_assoc]
  have h0 : hY y t0 = 0 := by
    have := hcp B hBs.1 (by omega); rw [hBs.2.2.2.1] at this
    have h' : (hY y (s + (B : Fin n)) : ℤ) = 0 := by rw [this]; ring
    exact_mod_cast h'
  have hpost : ∀ j : ℕ, 1 ≤ j → B + j ≤ h.length → 0 < hY y (t0 + (j : Fin n)) := by
    intro j hj1 hj2
    rw [hsh]
    have := hcp (B + j) (by omega) hj2
    have := lastDown_ceiling h hh.1 hH le_rfl (t := B + j) (by omega) hj2
    omega
  have hex : ∃ j : ℕ, 1 ≤ j ∧ hY y (t0 + (j : Fin n)) = 0 :=
    ⟨E - B, by omega, by rw [hsh, show B + (E - B) = E by omega]; exact hE0⟩
  have hm := Nat.find_spec hex
  have hmE : Nat.find hex ≤ E - B :=
    Nat.find_min' hex ⟨by omega, by rw [hsh, show B + (E - B) = E by omega]; exact hE0⟩
  have hmin : ∀ i, i < Nat.find hex → ¬(1 ≤ i ∧ hY y (t0 + (i : Fin n)) = 0) :=
    fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = m at hm hmE hmin
  have hmh : h.length - B < m := by
    by_contra hc
    have := hpost m hm.1 (by omega)
    omega
  have hpos : ∀ i, 0 < i → i < m → 0 < hY y (t0 + (i : Fin n)) := by
    intro i hi1 hi2
    have := hmin i hi2
    push_neg at this
    exact Nat.pos_of_ne_zero (this hi1)
  obtain ⟨hYd, hYpr, hYh⟩ := excursion_word y hy t0 m h0 hm.2 (by omega) hpos
  have hval : ∀ j, j ≤ h.length - B → hAt (bitsAt y t0 m) j = maxH h - hAt h (B + j) := by
    intro j hj
    rw [hYh j (by omega), hsh, hcp (B + j) (by omega) (by omega)]
  have hpeak : peak (bitsAt y t0 m) = h.length - B := by
    apply peak_eq _ (by rw [bitsAt_length]; omega)
    · intro t ht
      rw [bitsAt_length] at ht
      rw [hval _ le_rfl, show B + (h.length - B) = h.length by omega, hAt_length, hh.1]
      rcases le_or_gt t (h.length - B) with hle | hlt
      · rw [hval t hle]
        have := hh.2 (B + t); change 0 ≤ hAt h (B + t) at this; omega
      · rw [hYh t ht, hsh]
        have hexact := hY_exact_pos y hy (s + (h.length : Fin n)) (B + t - h.length) (fun i hi => by
          have := hpos (h.length - B + i) (by omega) (by omega)
          rwa [hsh, show B + (h.length - B + i) = h.length + i by omega, Nat.cast_add,
            ← add_assoc] at this)
        rw [add_assoc, ← Nat.cast_add, show h.length + (B + t - h.length) = B + t by omega,
          wsum_shift, show h.length + (B + t - h.length) = B + t by omega,
          hW _ le_rfl, hAt_length, hh.1, hcp _ hP.1 le_rfl, hAt_length, hh.1] at hexact
        have := hU (B + t) (by omega)
        push_cast at hexact ⊢
        omega
    · intro t ht
      rw [hval t (by omega), hval _ le_rfl, show B + (h.length - B) = h.length by omega,
        hAt_length, hh.1]
      have := hpr (B + t) (by omega) (by omega)
      omega
  set r := B1 + 1 + o' - B with hr
  have hrr : t0 + (r : Fin n) = s + ((B1 + 1 + o' : ℕ) : Fin n) := by
    rw [hsh, show B + r = B1 + 1 + o' by omega]
  have hseg : seg (bitsAt y t0 m) r (r + w.length) = w := by
    rw [seg_bitsAt y t0 m r _ (by omega), hrr]
    exact bitsAt_eq y _ w (bits_notseg y s h hbits (by omega) hw)
  obtain ⟨oE, hE', o'', hw', ho''⟩ := bulge_mem (bitsAt y t0 m) w hYd
    (by intro he; have := bitsAt_length y t0 m; rw [he] at this; simp at this; omega)
    (fun i h1 h2 => hYpr i h1 (by rwa [bitsAt_length] at h2))
    (hills_spec hDk hw).1 (hills_spec hDk hw).2 (hills_primitive hDk hw)
    (by rw [hpeak]; omega) hseg
    (by
      intro t ht1 ht2
      rw [hpeak] at ht2
      rw [hval r (by omega), hval t ht2, show B + r = B1 + 1 + o' by omega, hlev]
      have := lastDown_ceiling h hh.1 (by omega : 1 ≤ k+1) hkH (t := B + t) (by omega) (by omega)
      push_cast at this ⊢
      omega)
  obtain ⟨g, hg, hA, hB⟩ := child_transfer y hy t0 m h0 hYd (by omega) hYpr hE' hw' q hq
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hA, ho'', hrr]
  · rw [hB, ho'', hrr]
end Moving
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem gammaF_mono : ∀ (f : ℕ) (D : List Bool) (q : Gl), q ∈ gammaF f D → q ∈ gammaF (f+1) D
  | 0, _, _, hq => by simp [gammaF] at hq
  | f+1, D, q, hq => by
    rw [gammaF_succ] at hq ⊢
    obtain ⟨oh, ho, hq⟩ := List.mem_flatMap.mp hq
    refine List.mem_flatMap.mpr ⟨oh, ho, ?_⟩
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    refine List.mem_map.mpr ⟨q', ?_, rfl⟩
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      obtain ⟨oE, hE, hq''⟩ := List.mem_flatMap.mp hq'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq''
      exact List.mem_flatMap.mpr ⟨oE, hE, List.mem_map.mpr ⟨r, gammaF_mono f oE.2 r hr, rfl⟩⟩
theorem gammaF_mono' (D : List Bool) (q : Gl) (f : ℕ) (hq : q ∈ gammaF f D) :
    ∀ k, q ∈ gammaF (f + k) D
  | 0 => hq
  | k+1 => gammaF_mono _ D q (gammaF_mono' D q f hq k)
theorem mem_gamma_of_gammaF {D : List Bool} (hD : IsDyck D) {f : ℕ} {q : Gl}
    (hq : q ∈ gammaF f D) : q ∈ gamma D := by
  have h1 := gammaF_mono' D q f hq (D.length + 1)
  unfold gamma
  rwa [gammaF_fuel (f + (D.length + 1)) (D.length + 1) D hD (by omega) (by omega)] at h1
theorem gammaF_hill_dec {D : List Bool} (hD : IsDyck D) :
    ∀ (f : ℕ) (q : Gl), q ∈ gammaF f D →
      ∃ o w, (o, w) ∈ hills D ∧ ∃ q3 ∈ gamma w, q = q3.shift o
  | 0, q, hq => by simp [gammaF] at hq
  | f+1, q, hq => by
    rw [gammaF_succ] at hq
    obtain ⟨⟨o,w⟩, ho, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    refine ⟨o, w, ho, q', ?_, rfl⟩
    have hw := hills_spec hD ho
    have hwpr := hills_primitive hD ho
    have h0 : (0, w) ∈ hills w := by
      have := hill_of_zeros w (o := 0) (e := w.length) (List.length_pos_iff.mpr hw.2) le_rfl
        (by simp) (by rw [hAt_length]; exact hw.1.1)
        (fun t h1 h2 => by have := hwpr t h1 h2; omega)
      simpa [seg] using this
    have : q'.shift 0 ∈ gammaF (f+1) w := by
      rw [gammaF_succ]
      exact List.mem_flatMap.mpr ⟨(0,w), h0, List.mem_map.mpr ⟨q', hq', rfl⟩⟩
    rw [shift_zero] at this
    exact mem_gamma_of_gammaF hw.1 this
theorem lastUp_top (l : List Bool) (hH : 1 ≤ maxH l) : lastUp l (maxH l) + 1 = peak l := by
  have hs := lastUp_spec l hH le_rfl
  have hp := peak_spec l
  have hle : peak l ≤ lastUp l (maxH l) + 1 := by
    by_contra hc
    exact peak_first l (by omega : lastUp l (maxH l) + 1 < peak l) hs.2.2.1
  omega
def Mv (x y : Finset (Fin n)) (A : List (Fin n)) : Prop :=
  A ≠ [] ∧ A.getD 0 0 ∈ x ∧ hY y (A.getD (A.length - 1) 0 + 1) = 0
theorem getD_map_range {α : Type*} (f : ℕ → α) {N i : ℕ} (hi : i < N) (d : α) :
    ((List.range N).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]
theorem root_mv (x y : Finset (Fin n)) (p : Fin n) (o : ℕ) (h : List Bool) (hh : IsDyck h)
    (hne : h ≠ []) (hpr : ∀ t, 0 < t → t < h.length → 0 < hAt h t)
    (hx0 : p + (o : Fin n) ∈ x) (hmov : hY y (p + (o : Fin n) + (peak h : Fin n)) = 0) :
    Mv x y ((ups h).map (fun a : ℕ => p + ((o + a : ℕ) : Fin n))) := by
  have hH := maxH_pos hh hne
  have h1 := lastUp_one h hh hne hpr
  have htop := lastUp_top h hH
  refine ⟨by simp [ups]; omega, ?_, ?_⟩
  · simp only [ups, List.map_map, Function.comp_def]
    rw [getD_map_range _ (by omega), zero_add, h1, add_zero]; exact hx0
  · simp only [ups, List.map_map, Function.comp_def, List.length_map, List.length_range]
    rw [getD_map_range _ (by omega), show maxH h - 1 + 1 = maxH h by omega,
      show p + ((o + lastUp h (maxH h) : ℕ) : Fin n) + 1 = p + (o : Fin n) + (peak h : Fin n) by
        rw [← htop]; push_cast; ring]
    exact hmov
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
def absA (p : Fin n) (q : Gl) : List (Fin n) := q.A.map (fun a : ℕ => p + (a : Fin n))
def absB (p : Fin n) (q : Gl) : List (Fin n) := q.B.map (fun b : ℕ => p + (b : Fin n))
theorem absA_shift (p : Fin n) (o : ℕ) (q : Gl) :
    absA p (q.shift o) = absA (p + (o : Fin n)) q := by
  simp only [absA, Gl.shift, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro a _; push_cast; ring
theorem absB_shift (p : Fin n) (o : ℕ) (q : Gl) :
    absB p (q.shift o) = absB (p + (o : Fin n)) q := by
  simp only [absB, Gl.shift, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro a _; push_cast; ring
theorem bits_seg (P : Fin n → Prop) (p : Fin n) (N : List Bool) (b : Bool)
    (hb : ∀ i < N.length, (P (p + (i : Fin n)) ↔ N.getD i false = b)) (a e : ℕ) :
    ∀ i < (seg N a e).length, (P (p + (a : Fin n) + (i : Fin n)) ↔ (seg N a e).getD i false = b) := by
  intro i hi
  obtain ⟨h1, h2⟩ := seg_getD N a e i hi
  rw [h2, add_assoc, ← Nat.cast_add]
  exact hb _ h1
theorem bits_hill (P : Fin n → Prop) (p : Fin n) (N : List Bool) (b : Bool)
    (hb : ∀ i < N.length, (P (p + (i : Fin n)) ↔ N.getD i false = b))
    {o : ℕ} {h : List Bool} (ho : (o, h) ∈ hills N) :
    ∀ i < h.length, (P (p + (o : Fin n) + (i : Fin n)) ↔ h.getD i false = b) := by
  obtain ⟨-, -, hsg⟩ := hills_mem_spec ho
  have := bits_seg P p N b hb o (o + h.length)
  rwa [hsg] at this
theorem ind (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∀ (f : ℕ) (N : List Bool) (p : Fin n), IsDyck N →
    (∀ i < N.length, (p + (i : Fin n) ∈ fac x ↔ N.getD i false = false)) →
    (∀ i < N.length, (p + (i : Fin n) ∈ x ↔ N.getD i false = true)) →
    ∀ E : ℕ, N.length ≤ E → hY (fac x) (p + (E : Fin n)) = 0 →
    (∀ j, j ≤ E → wsum (fac x) p j ≤ 0) →
    ∀ q ∈ gammaF f N, ¬ Mv x (fac x) (absA p q) →
      ∃ g ∈ gliders (fac x), g.A = absA p q ∧ g.B = absB p q
  | 0, _, _, _, _, _, _, _, _, _, q, hq, _ => by simp [gammaF] at hq
  | f+1, N, p, hN, hby, hbx, E, hE, hE0, hU, q, hq, hmv => by
    have hy : 2 * (fac x).card < n := by rw [card_fac x hx]; exact hx
    rw [gammaF_succ] at hq
    obtain ⟨⟨o,h⟩, ho, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have hhs := hills_spec hN ho
    have hpr := hills_primitive hN ho
    obtain ⟨hz, hol, -⟩ := hills_mem_spec ho
    have hbyh := bits_hill (· ∈ fac x) p N false hby ho
    have hbxh := bits_hill (· ∈ x) p N true hbx ho
    have hWN := wsum_mtn (fac x) p N hby
    have hU' : ∀ j, j ≤ E - o → wsum (fac x) (p + (o : Fin n)) j ≤ 0 := by
      intro j hj
      rw [wsum_shift, hWN o (by omega), hz]
      have := hU (o + j) (by omega)
      simpa using this
    have hE0' : hY (fac x) (p + (o : Fin n) + ((E - o : ℕ) : Fin n)) = 0 := by
      rw [add_assoc, ← Nat.cast_add, show o + (E - o) = E by omega]; exact hE0
    have hEo : h.length ≤ E - o := by omega
    by_cases hmov : hY (fac x) (p + (o : Fin n) + (peak h : Fin n)) = 0
    · rcases List.mem_cons.mp hq' with rfl | hq'
      ·
        exfalso
        apply hmv
        have hx0 : p + (o : Fin n) ∈ x := by
          have := (hbxh 0 (List.length_pos_iff.mpr hhs.2)).mpr (dyck_head hhs.1 hhs.2)
          simpa using this
        have := root_mv x (fac x) p o h hhs.1 hhs.2 hpr hx0 hmov
        convert this using 2
        simp only [absA, Gl.shift, List.map_map, Function.comp_def]
      · obtain ⟨oE, hE', hq''⟩ := List.mem_flatMap.mp hq'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq''
        rw [absA_shift, absA_shift] at hmv ⊢
        rw [absB_shift, absB_shift]
        simp only [children, List.mem_append, List.mem_map, List.mem_singleton] at hE'
        rcases hE' with (⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩) | rfl
        ·
          obtain ⟨k, hk, hkH, ha, hb⟩ := up_pair (l := h) hab
          have hA0 := lastUp_spec h hk (by omega : k ≤ maxH h)
          have hA1 := lastUp_spec h (by omega : 1 ≤ k+1) hkH
          have hW := wsum_mtn (fac x) (p + (o : Fin n)) h hbyh
          have hP := peak_spec h
          simp only [ha, hb] at hr hmv ⊢
          have hlen : (seg h (lastUp h k + 1) (lastUp h (k+1))).length =
              lastUp h (k+1) - (lastUp h k + 1) := length_seg' h (by omega)
          exact ind x hx f _ _ (bulge_dyck h hk hkH)
            (bits_seg (· ∈ fac x) _ h false hbyh _ _) (bits_seg (· ∈ x) _ h true hbxh _ _)
            (peak h - (lastUp h k + 1)) (by rw [hlen]; omega)
            (by rw [add_assoc, ← Nat.cast_add, show lastUp h k + 1 + (peak h - (lastUp h k + 1)) =
                peak h by omega]; exact hmov)
            (by
              intro j hj
              rw [wsum_shift, hW _ (by omega), hW _ (by omega), hA0.2.2.1]
              have := lastUp_floor h hk (by omega : k ≤ maxH h) (t := lastUp h k + 1 + j)
                (by omega) (by omega)
              omega)
            r hr hmv
        ·
          obtain ⟨k, hk, hkH, ha, hb⟩ := down_pair (l := h) hab
          simp only [ha, hb] at hr hmv ⊢
          obtain ⟨o', w, hw, q3, hq3, rfl⟩ :=
            gammaF_hill_dec (dent_dyck h hhs.1.1 hk hkH) f r hr
          obtain ⟨g, hg, hgA, hgB⟩ := copy_dent (y := fac x) (hy := hy) (s := p + (o : Fin n))
            (h := h) (hh := hhs.1) (hne := hhs.2) (hpr := hpr) (hbits := hbyh) (hmov := hmov)
            (E := E - o) (hE := hEo) (hE0 := hE0') (hU := hU') hk hkH hw q3 hq3
          refine ⟨g, hg, ?_, ?_⟩
          · rw [hgA, absA_shift, absA]; congr 1; funext a; push_cast; ring
          · rw [hgB, absB_shift, absB]; congr 1; funext a; push_cast; ring
        ·
          simp only at hr ⊢
          have hH := maxH_pos hhs.1 hhs.2
          have hd : (dns h).headD 0 = lastDown h (maxH h) := by unfold dns; exact down_head h hH
          rw [hd] at hr
          obtain ⟨o', w, hw, q3, hq3, rfl⟩ :=
            gammaF_hill_dec (top_dyck h hhs.1.1 hH) f r hr
          obtain ⟨g, hg, hgA, hgB⟩ := copy_top (y := fac x) (hy := hy) (s := p + (o : Fin n))
            (h := h) (hh := hhs.1) (hne := hhs.2) (hbits := hbyh) (hmov := hmov) hw q3 hq3
          refine ⟨g, hg, ?_, ?_⟩
          · rw [hgA, absA_shift, absA]; congr 1; funext a; push_cast; ring
          · rw [hgB, absB_shift, absB]; congr 1; funext a; push_cast; ring
    ·
      have h0 : (0, h) ∈ hills h := by
        have := hill_of_zeros h (o := 0) (e := h.length) (List.length_pos_iff.mpr hhs.2) le_rfl
          (by simp) (by rw [hAt_length]; exact hhs.1.1)
          (fun t h1 h2 => by have := hpr t h1 h2; omega)
        simpa [seg] using this
      have hq3 : q' ∈ gamma h := by
        have : q'.shift 0 ∈ gammaF (f+1) h := by
          rw [gammaF_succ]
          exact List.mem_flatMap.mpr ⟨(0,h), h0, List.mem_map.mpr ⟨q', hq', rfl⟩⟩
        rw [shift_zero] at this
        exact mem_gamma_of_gammaF hhs.1 this
      obtain ⟨g, hg, hgA, hgB⟩ := copy_mtn (fac x) hy (p + (o : Fin n)) h hhs.1 hhs.2 hpr hbyh
        (Nat.pos_of_ne_zero hmov) (E - o) hEo hE0' hU' q' hq3
      exact ⟨g, hg, by rw [hgA, absA_shift, absA], by rw [hgB, absB_shift, absB]⟩
end MMN.N8Copy
namespace MMN.N8Copy
open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem wsum_fac_le (x : Finset (Fin n)) (hx : 2 * x.card < n) (p : Fin n) :
    ∀ j : ℕ, wsum (fac x) p j ≤ (hY x p : ℤ) - hY x (p + (j : Fin n))
  | 0 => by simp [wsum_zero]
  | j+1 => by
    have ih := wsum_fac_le x hx p j
    rw [wsum_succ, cast_succ_add, hY_succ x hx]
    by_cases h1 : p + (j : Fin n) ∈ x
    · have h2 : p + (j : Fin n) ∉ fac x := Finset.disjoint_left.mp (disjoint_fac x hx) h1
      simp only [if_pos h1, sgn, if_neg h2]; push_cast; omega
    · rw [if_neg h1]
      by_cases h2 : p + (j : Fin n) ∈ fac x
      · have := (mem_fac_iff_hY_pos x hx _ h1).mp h2
        simp only [sgn, if_pos h2]; omega
      · simp only [sgn, if_neg h2]; omega
theorem fU_cons (D : List Bool) (Ds : List (List Bool)) :
    fU (D :: Ds) = false :: (D.map not ++ fU Ds) := by simp [fU]
theorem getD_cons_app (D L : List Bool) {i : ℕ} (hi : i < D.length) :
    (false :: (D ++ L)).getD (1 + i) false = D.getD i false := by
  rw [show 1 + i = i + 1 by omega, List.getD_cons_succ, getD_app_lt D L hi]
theorem getD_cons_app' (D L : List Bool) (i : ℕ) :
    (false :: (D ++ L)).getD (D.length + 1 + i) false = L.getD i false := by
  rw [show D.length + 1 + i = (D.length + i) + 1 by omega, List.getD_cons_succ,
    getD_app_ge D L (by omega), show D.length + i - D.length = i by omega]
theorem scan_ind (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    ∀ (Ds : List (List Bool)), (∀ D ∈ Ds, IsDyck D) → ∀ c : Fin n,
    (∀ i < (xU Ds).length, (c + (i : Fin n) ∈ x ↔ (xU Ds).getD i false = true)) →
    (∀ i < (fU Ds).length, (c + (i : Fin n) ∈ fac x ↔ (fU Ds).getD i false = true)) →
    ∀ pr ∈ scanGliders Ds c, ¬ Mv x (fac x) pr.1 →
      ∃ g ∈ gliders (fac x), g.A = pr.1 ∧ g.B = pr.2
  | [], _, c, _, _, pr, hpr, _ => by simp [scanGliders] at hpr
  | D :: Ds, hD, c, hbx, hby, pr, hpr, hmv => by
    have hD0 := hD D (by simp)
    have hlx : (xU (D :: Ds)).length = D.length + 1 + (xU Ds).length := by
      rw [xU_cons]; simp; omega
    have hly : (fU (D :: Ds)).length = D.length + 1 + (fU Ds).length := by
      rw [fU_cons]; simp; omega
    simp only [scanGliders, List.mem_append, List.mem_map] at hpr
    rcases hpr with ⟨q, hq, rfl⟩ | hpr
    ·
      have hc : c ∉ x ∧ c ∉ fac x := by
        have h1 := hbx 0 (by omega); have h2 := hby 0 (by omega)
        rw [xU_cons] at h1; rw [fU_cons] at h2
        simp only [Nat.cast_zero, add_zero, List.getD_cons_zero] at h1 h2
        exact ⟨fun h => by simpa using h1.mp h, fun h => by simpa using h2.mp h⟩
      have hx0 : hY x c = 0 := by
        by_contra hne
        exact hc.2 ((mem_fac_iff_hY_pos x hx c hc.1).mpr (by omega))
      have hx1 : hY x (c + 1) = 0 := by rw [hY_succ x hx, if_neg hc.1, hx0]
      have hy : 2 * (fac x).card < n := by rw [card_fac x hx]; exact hx
      obtain ⟨z, hz⟩ := hY_zero_exists (fac x) hy
      set E := D.length + (z - (c + 1 + (D.length : Fin n))).val with hEdef
      have hE0 : hY (fac x) (c + 1 + (E : Fin n)) = 0 := by
        rw [hEdef, Nat.cast_add, Fin.cast_val_eq_self, ← add_assoc]; simpa using hz
      have hres := ind x hx (D.length + 1) D (c + 1) hD0
        (fun i hi => by
          have := hby (1 + i) (by omega)
          rw [fU_cons, getD_cons_app _ _ (by simpa using hi)] at this
          rw [show c + 1 + (i : Fin n) = c + ((1 + i : ℕ) : Fin n) by push_cast; ring, this]
          simp [List.getD_eq_getElem?_getD, hi])
        (fun i hi => by
          have := hbx (1 + i) (by omega)
          rw [xU_cons, getD_cons_app _ _ hi] at this
          rw [show c + 1 + (i : Fin n) = c + ((1 + i : ℕ) : Fin n) by push_cast; ring, this])
        E (by omega) hE0
        (fun j _ => by have := wsum_fac_le x hx (c + 1) j; rw [hx1] at this; omega)
        q hq
      have heA : absA (c + 1) q = q.A.map (fun a : ℕ => c + ((1 + a : ℕ) : Fin n)) := by
        simp only [absA]; apply List.map_congr_left; intro a _; push_cast; ring
      have heB : absB (c + 1) q = q.B.map (fun b : ℕ => c + ((1 + b : ℕ) : Fin n)) := by
        simp only [absB]; apply List.map_congr_left; intro a _; push_cast; ring
      rw [heA, heB] at hres
      exact hres hmv
    ·
      refine scan_ind x hx Ds (fun E hE => hD E (by simp [hE])) _ (fun i hi => ?_) (fun i hi => ?_)
        pr hpr hmv
      · have := hbx (D.length + 1 + i) (by omega)
        rw [xU_cons, getD_cons_app'] at this
        rw [← this]; push_cast; ring_nf
      · have := hby ((D.map not).length + 1 + i) (by simp; omega)
        rw [fU_cons, getD_cons_app'] at this
        rw [← this, List.length_map]; push_cast; ring_nf
theorem stationary_glider (x : Finset (Fin n)) (hx : 2 * x.card < n) (g : GlV n)
    (hg : g ∈ gliders x) (hmv : ¬ Mv x (fac x) g.A) :
    ∃ g' ∈ gliders (fac x), g'.A = g.A ∧ g'.B = g.B := by
  set c := cut0 x
  obtain ⟨Ds, -, hD, hword, hfac⟩ := cut_exists x hx c (cut0_spec x hx).1 (cut0_spec x hx).2
  have hgl : (gliders x).map (fun g => (g.A, g.B)) = atCut ((word x).rotate c.val) c := by
    simp [gliders, atCut, List.map_flatMap, List.map_map, Function.comp_def, c]
  have hmem : (g.A, g.B) ∈ scanGliders Ds c := by
    rw [← atCut_xU Ds hD, ← hword, ← hgl]
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  have hlx : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hly : (fU Ds).length = n := by rw [← hfac]; simp [word]
  exact scan_ind x hx Ds hD c
    (fun i hi => by rw [← hword, word_rotate_getD x c i (by omega)]; simp)
    (fun i hi => by rw [← hfac, word_rotate_getD (fac x) c i (by omega)]; simp)
    _ hmem hmv
theorem minimum_stationary_copy (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st)
    (hm : ¬ (st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0))
    (hb : ¬ (st ∉ x ∧ hY (fac x) st = 0)) : SlowBlock (fac x) (v1 x) st := by
  obtain ⟨g, hg, hsp, hA, hB⟩ := hs
  have hmv : ¬ Mv x (fac x) g.A := by
    rintro ⟨hne, h0, h1⟩
    apply hm
    have ha : 0 < v1 x := by
      rcases Nat.eq_zero_or_pos (v1 x) with h | h
      · rw [hA, h] at hne; simp at hne
      · exact h
    rw [hA, getD_map_range _ ha, Nat.cast_zero, add_zero] at h0
    rw [hA, List.length_map, List.length_range, getD_map_range _ (by omega),
      show st + ((v1 x - 1 : ℕ) : Fin n) + 1 = st + (v1 x : Fin n) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring] at h1
    exact ⟨h0, h1⟩
  obtain ⟨g', hg', hA', hB'⟩ := stationary_glider x hx g hg hmv
  exact ⟨g', hg', by rw [GlV.speed, hA', ← GlV.speed, hsp], by rw [hA', hA], by rw [hB', hB]⟩
end MMN.N8Copy
namespace MMN.N8Step
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem minimum_moving (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st) (hn : st ∈ x)
    (h0 : hY (fac x) (st + (v1 x : Fin n)) = 0) :
    SlowBlock (fac x) (v1 x) (st + (v1 x : Fin n)) ∧
      (¬ SlowBlock x (v1 x) (st + ((2 * v1 x : ℕ) : Fin n)) →
        OpenBlock (v1 x) (st + (v1 x : Fin n)) (fac x)) := by
  exact minimum_moving' x hx hpos st hs hn h0
theorem minimum_stationary_base (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st) (hi : st ∉ x)
    (h0 : hY (fac x) st = 0) : SlowBlock (fac x) (v1 x) st := by
  exact stationary_base x hx (v1 x) st hs hi h0
theorem minimum_stationary_copy (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st)
    (hm : ¬ (st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0))
    (hb : ¬ (st ∉ x ∧ hY (fac x) st = 0)) : SlowBlock (fac x) (v1 x) st := by
  exact MMN.N8Copy.minimum_stationary_copy x hx hpos st hs hm hb
theorem minimum_forward (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card) :
    MinimumForward x := by
  intro st hs
  by_cases hm : st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0
  · exact Or.inr (minimum_moving x hx hpos st hs hm.1 hm.2)
  · left
    by_cases hb : st ∉ x ∧ hY (fac x) st = 0
    · exact minimum_stationary_base x hx hpos st hs hb.1 hb.2
    · exact minimum_stationary_copy x hx hpos st hs hm hb
end MMN.N8Step
namespace MMN.Flip
open KneserFactor KneserW Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem minimum_forward_images_OPEN (x : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (h2 : 2 ≤ nu x) (hq : 0 < Q 1 (word x))
    (_hu : ¬ UniformRuns (v1 x) x) : MinimumForward x := by
  have hpos : 0 < x.card := by have := nu_le_card x; omega
  exact MMN.N8Step.minimum_forward x (by omega) hpos
theorem nonuniform_unexposed_residual_OPEN (x : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (h2 : 2 ≤ nu x) (hq : 0 < Q 1 (word x))
    (hu : ¬ UniformRuns (v1 x) x) (st : Fin n)
    (hst : SlowRightmost x (v1 x) st)
    (hm : ¬ OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x))
    (_hc : ¬ StationaryCertificate x (v1 x) st) :
    SlowRightmost (fac x) (v1 x) st := by
  have hpos : 0 < x.card := by have := nu_le_card x; omega
  have hs := slowStep_of_minimumForward x (by omega) hpos
    (minimum_forward_images_OPEN x hn h2 hq hu)
  exact (slowStep_iff_unexposed_stays x (by omega)).mp hs st hst hm
theorem nonuniform_unexposed_stays_OPEN (x : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (h2 : 2 ≤ nu x) (hq : 0 < Q 1 (word x))
    (hu : ¬ UniformRuns (v1 x) x) (st : Fin n)
    (hst : SlowRightmost x (v1 x) st)
    (hm : ¬ OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x)) :
    SlowRightmost (fac x) (v1 x) st := by
  by_cases hc : StationaryCertificate x (v1 x) st
  · exact stationary_of_certificate (by omega) (v1_pos x) hc
  · exact nonuniform_unexposed_residual_OPEN x hn h2 hq hu st hst hm hc
theorem nonuniform_slowRightmost_step_OPEN (x : Finset (Fin n))
    (hn : 2*x.card+3 ≤ n) (h2 : 2 ≤ nu x) (hq : 0 < Q 1 (word x))
    (hu : ¬ UniformRuns (v1 x) x) : SlowStep x := by
  apply (slowStep_iff_unexposed_stays x (by omega)).mpr
  exact fun st hst hm => nonuniform_unexposed_stays_OPEN x hn h2 hq hu st hst hm
theorem flip_vertex {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) (x : Finset (Fin n))
    (hx : x.card = k) (p : Fin n) (h2 : 2 ≤ nu x) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) := by
  have hxroom : 2*x.card < n := by omega
  by_cases hu : UniformRuns (v1 x) x
  · exact flip_vertex_of_uniformRuns x (by omega) hxroom hu p
  by_cases hq : Q 1 (word x) = 0
  · exact flip_vertex_of_Q_one_zero x (by omega) hxroom hq p
  have hqpos : 0 < Q 1 (word x) := Nat.pos_of_ne_zero hq
  apply flip_vertex_of_slowSteps x hxroom (by omega) ?_ p
  intro t
  apply nonuniform_slowRightmost_step_OPEN (fac^[t] x)
    (by rw [card_iterate_fac x hxroom, hx]; exact hn)
    (by simpa only [nu_iterate_fac x hxroom] using h2)
    (by simpa only [Q_iterate_fac x hxroom] using hqpos)
  rw [v1_iterate_fac x hxroom, uniformRuns_iterate_iff x hxroom]
  exact hu
end MMN.Flip
namespace MMN.Final
theorem flipVertex : FlipVertex := by
  intro n _ k hk hn x hx p h2
  exact MMN.Flip.flip_vertex hk hn x hx p h2
end MMN.Final
namespace MMN.N8Step
open KneserW KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem minimum_stay (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (st : Fin n) (hs : SlowBlock x (v1 x) st)
    (hm : ¬ (st ∈ x ∧ hY (fac x) (st + (v1 x : Fin n)) = 0)) :
    SlowBlock (fac x) (v1 x) st := by
  by_cases hb : st ∉ x ∧ hY (fac x) st = 0
  · exact minimum_stationary_base x hx hpos st hs hb.1 hb.2
  · exact minimum_stationary_copy x hx hpos st hs hm hb
theorem minimum_predecessor (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) (t : Fin n) (ht : SlowBlock (fac x) (v1 x) t) :
    ∃ s, SlowBlock x (v1 x) s ∧ (t = s ∨ t = s + (v1 x : Fin n)) :=
  MMN.Flip.minimumForward_predecessor x hx hpos (minimum_forward x hx hpos) t ht
end MMN.N8Step
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step
theorem n8In : N8In :=
  ⟨fun _ _ y hy a ha t h0 h1 hz => baseMountain_slowBlock y hy a ha t h0 h1 hz,
   fun _ _ x hx hpos st hs hn h0 => minimum_moving' x hx hpos st hs hn h0,
   fun _ _ x hx hpos st hs hm => minimum_stay x hx hpos st hs hm,
   fun _ _ x hx hpos t ht => minimum_predecessor x hx hpos t ht⟩
theorem O23 : MMN.Final.O2 ∧ MMN.Final.O3 := O23_of n8In
end MMN.O23
namespace MMN.Final
end MMN.Final
namespace MMN.Final
theorem kneser_hamiltonian :
    ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian :=
  kneser_ham flipVertex MMN.O23.O23.1 MMN.O23.O23.2
end MMN.Final
theorem H1_dev : ∀ n k : ℕ, 1 ≤ k → 2 * k + 3 ≤ n → (KneserFactor.kneser n k).IsHamiltonian :=
  MMN.Final.kneser_hamiltonian
#print axioms H1_dev
