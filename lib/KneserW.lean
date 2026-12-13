import Mathlib

/-!
# The soliton content of the Kneser cycle factor is invariant

Reference: T. Merino, T. Mütze, Namrata, "Kneser graphs are Hamiltonian", arXiv:2212.03918,
Sec. 3 (the multiset `W(x)`, Lemma VW) and Sec. 4 (Lemma Vx-invariant). This file gives a direct
proof of the invariance, without gliders, by the box-ball "erase every 10" argument.

A vertex `x` of `K(n,k)` (`n > 2k`) is a cyclic bit word. Cut it at its unmatched zeros: up to
rotation `x = 0 D₁ 0 D₂ ⋯ 0 D_M` with Dyck words `D_m` (`xU Ds`), and the factor map complements
every matched bit, so `f x = 0 D̄₁ 0 D̄₂ ⋯ 0 D̄_M` (`fU Ds`). `rc` deletes every cyclic occurrence of
`10`; `Q s y` counts the ones left after `s` rounds. Main result `Q_fU`: `Q s (f x) = Q s x` for
all `s`. (`Q s x` is the number of matched pairs whose hill has height `> s`; the multiset `W(x)` is
the conjugate partition of the sequence of these numbers.)
-/

namespace KneserW

open List

/-- Delete every occurrence of `10` (the occurrences are pairwise disjoint). -/
def r10 : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | true :: false :: t => r10 t
  | true :: true :: t => true :: r10 (true :: t)
  | false :: b :: t => false :: r10 (b :: t)
termination_by l => l.length

/-- Delete every occurrence of `01`. -/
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

/-- The two shifted identities between deleting `10` and deleting `01`. -/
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

/-- Separation: no occurrence of `10` across the boundary of `u ++ v`. -/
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

/-- Cyclic deletion of every occurrence of `10` (including the one across the end). -/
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

/-- Number of ones left after `s` rounds of cyclic `10`-deletion. -/
def Q (s : ℕ) (y : List Bool) : ℕ := (rc^[s] y).count true

theorem Q_isRotated (s : ℕ) : ∀ {y y' : List Bool}, y ~r y' → Q s y = Q s y' := by
  induction s with
  | zero => intro y y' h; exact h.perm.count_eq true
  | succ s ih =>
    intro y y' h
    simp only [Q, Function.iterate_succ_apply]
    exact ih (rc_isRotated h)

/-! ## Dyck words -/

/-- Height: number of ones minus number of zeros. -/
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

/-! ## The two cut forms and the commutation `rc ∘ f ≅ f ∘ rc` -/

/-- `0 D₁ 0 D₂ ⋯ 0 D_M`. -/
def xU (Ds : List (List Bool)) : List Bool := (Ds.map (false :: ·)).flatten

/-- `0 D̄₁ 0 D̄₂ ⋯ 0 D̄_M`, the image under the cycle factor. -/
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

/-- **Invariance of the soliton content**: for `x = 0 D₁ ⋯ 0 D_M` and `f x = 0 D̄₁ ⋯ 0 D̄_M`, the
number of ones left after `s` rounds of cyclic `10`-deletion is the same for all `s`. -/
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

/-- Block additivity: `Q s x` is the sum over the blocks. -/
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
