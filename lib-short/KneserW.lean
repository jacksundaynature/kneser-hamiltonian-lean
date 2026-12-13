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
@[simp] theorem r10_nil : r10 [] = [] := r10.eq_1
@[simp] theorem r10_single (a : Bool) : r10 [a] = [a] := r10.eq_2 a
@[simp] theorem r10_tf (t : List Bool) : r10 (true :: false :: t) = r10 t := r10.eq_3 t
@[simp] theorem r10_tt (t : List Bool) : r10 (true :: true :: t) = true :: r10 (true :: t) := r10.eq_4 t
@[simp] theorem r10_f (t : List Bool) : r10 (false :: t) = false :: r10 t := by cases t <;> simp [r10]
@[simp] theorem r01_nil : r01 [] = [] := r01.eq_1
@[simp] theorem r01_ft (t : List Bool) : r01 (false :: true :: t) = r01 t := r01.eq_3 t
@[simp] theorem r01_ff (t : List Bool) : r01 (false :: false :: t) = false :: r01 (false :: t) := r01.eq_4 t
@[simp] theorem r01_t (t : List Bool) : r01 (true :: t) = true :: r01 t := by cases t <;> simp [r01]
theorem compl_r10 : ∀ l : List Bool, (r10 l).map not = r01 (l.map not)
  | [] => by simp
  | [a] => by cases a <;> simp [r01]
  | true :: false :: t => by simp [compl_r10 t]
  | true :: true :: t => by simp [compl_r10 (true :: t)]
  | false :: b :: t => by simp [compl_r10 (b :: t)]
termination_by l => l.length
theorem r10_r01 : ∀ m : List Bool,
    r10 m = r01 (false :: (m ++ [true])) ∧ r10 (true :: m) = r01 (m ++ [true])
  | [] => by simp [r01]
  | b :: m => by cases b <;> simp [r10_r01 m]
def Sep (u v : List Bool) : Prop := u.getLast? ≠ some true ∨ v.head? ≠ some false
theorem r10_append : ∀ u v : List Bool, Sep u v → r10 (u ++ v) = r10 u ++ r10 v
  | [], v, _ => by simp
  | [a], v, h => by cases a <;> rcases v with _ | ⟨_ | _, t⟩ <;> simp_all [Sep]
  | true :: false :: t, v, h => by
      simp [r10_append t v (by grind [Sep])]
  | true :: true :: t, v, h => by
      simpa using r10_append (true :: t) v (by grind [Sep])
  | false :: b :: t, v, h => by
      simpa using r10_append (b :: t) v (by grind [Sep])
termination_by u => u.length
def rc (y : List Bool) : List Bool :=
  if y.getLast? = some true ∧ y.head? = some false then r10 y.tail.dropLast else r10 y
theorem rc_of_not (y : List Bool) (h : y.getLast? ≠ some true) : rc y = r10 y := by simp [rc, h]
theorem rc_of_head (y : List Bool) (h : y.head? ≠ some false) : rc y = r10 y := by
  simp [rc, h]
theorem rc_wrap (m : List Bool) : rc (false :: (m ++ [true])) = r10 m := by grind [rc]
theorem rc_end_false (m : List Bool) : rc (m ++ [false]) = r10 (m ++ [false]) :=
  rc_of_not _ (by simp)
theorem isRotated_cons_concat (a : Bool) (l : List Bool) : (a :: l) ~r (l ++ [a]) := ⟨1, by simp⟩
theorem rc_rotate_one (a : Bool) (t : List Bool) : rc (t ++ [a]) ~r rc (a :: t) := by
  rcases List.eq_nil_or_concat t with rfl | ⟨L, b, rfl⟩
  · rfl
  simp only [List.concat_eq_append]
  cases a with
  | true =>
    rcases L with _ | ⟨_ | _, L⟩
    · cases b
      · rw [show rc ([] ++ [false] ++ [true]) = [] by simpa using rc_wrap [], rc_of_head _ (by simp)]; simp [List.IsRotated.refl]
      · rfl
    · rw [show rc (false :: L ++ [b] ++ [true]) = r10 (L ++ [b]) by simpa using rc_wrap (L ++ [b]), rc_of_head _ (by simp)]
      simp [List.IsRotated.refl]
    · rw [rc_of_head _ (by simp), rc_of_head _ (by simp), show true :: L ++ [b] ++ [true] = true :: (L ++ [b]) ++ [true] by simp,
        r10_append _ [true] (Or.inr (by simp)), r10_single, cons_append, r10_tt]
      exact (isRotated_cons_concat _ _).symm
  | false =>
    rw [rc_end_false]
    cases b
    · rw [show L ++ [false] ++ [false] = (L ++ [false]) ++ [false] from rfl, r10_append _ [false] (Or.inl (by simp)), r10_single,
        show rc (false :: (L ++ [false])) = false :: r10 (L ++ [false]) by simpa using rc_end_false (false :: L)]
      exact (isRotated_cons_concat _ _).symm
    · rw [append_assoc, singleton_append, r10_append L [true, false] (Or.inr (by simp)), r10_tf, r10_nil, append_nil, rc_wrap]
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
theorem rc_isRotated {y y' : List Bool} (h : y ~r y') : rc y ~r rc y' := let ⟨n, e⟩ := h; e ▸ (rc_rotate y n).symm
def Q (s : ℕ) (y : List Bool) : ℕ := (rc^[s] y).count true
theorem Q_isRotated (s : ℕ) : ∀ {y y' : List Bool}, y ~r y' → Q s y = Q s y' := by
  induction s with
  | zero => exact fun h => h.perm.count_eq true
  | succ s ih => exact fun h => ih (rc_isRotated h)
def ht : List Bool → ℤ
  | [] => 0
  | a :: l => (if a then 1 else -1) + ht l
@[simp] theorem ht_nil : ht [] = 0 := rfl
@[simp] theorem ht_cons (a : Bool) (l : List Bool) : ht (a :: l) = (if a then 1 else -1) + ht l := rfl
theorem ht_append (u v : List Bool) : ht (u ++ v) = ht u + ht v := by induction u <;> simp [*]; ring
def IsDyck (D : List Bool) : Prop := ht D = 0 ∧ ∀ i, 0 ≤ ht (D.take i)
theorem ht_r10 : ∀ l : List Bool, ht (r10 l) = ht l
  | [] => by simp
  | [a] => by simp
  | true :: false :: t => by simp [ht_r10 t]
  | true :: true :: t => by simp [ht_r10 (true :: t)]
  | false :: b :: t => by simp [ht_r10 (b :: t)]
termination_by l => l.length
theorem prefix_r10 : ∀ (l : List Bool) (h : ℤ), (∀ i, 0 ≤ h + ht (l.take i)) →
    ∀ i, 0 ≤ h + ht ((r10 l).take i)
  | [], h, H => by simpa using H
  | [a], h, H => by simpa using H
  | true :: false :: t, h, H => by
      simpa using prefix_r10 t h fun i => by simpa using H (i + 2)
  | true :: true :: t, h, H => by
      rintro (_ | i)
      · simpa using H 0
      · simpa [add_assoc] using prefix_r10 (true :: t) (h + 1) (fun j => by simpa [add_assoc] using H (j + 1)) i
  | false :: b :: t, h, H => by
      rintro (_ | i)
      · simpa using H 0
      · simpa [add_assoc] using prefix_r10 (b :: t) (h + -1) (fun j => by simpa [add_assoc] using H (j + 1)) i
termination_by l => l.length
theorem IsDyck.del {D : List Bool} (hD : IsDyck D) : IsDyck (r10 D) := ⟨(ht_r10 D).trans hD.1, fun i => by simpa using prefix_r10 D 0 (by simpa using hD.2) i⟩
theorem IsDyck.iterate_r10 {D : List Bool} (hD : IsDyck D) : ∀ s, IsDyck (r10^[s] D)
  | 0 => hD
  | s + 1 => by rw [Function.iterate_succ_apply']; exact (hD.iterate_r10 s).del
theorem IsDyck.shape {D : List Bool} (hD : IsDyck D) (hne : D ≠ []) :
    ∃ m, D = true :: (m ++ [false]) := by
  obtain ⟨a, E, rfl⟩ := exists_cons_of_ne_nil hne
  rcases eq_nil_or_concat E with rfl | ⟨m, b, rfl⟩
  · cases a <;> simp [IsDyck] at hD
  have := hD.2 (m.length + 1)
  have := hD.2 1
  have := hD.1
  cases a <;> cases b <;> simp [ht_append] at * <;> linarith
theorem IsDyck.getLast {D : List Bool} (hD : IsDyck D) : (false :: D).getLast? = some false := by
  by_cases hne : D = []
  · simp [hne]
  obtain ⟨m, rfl⟩ := hD.shape hne
  grind
def xU (Ds : List (List Bool)) : List Bool := (Ds.map (false :: ·)).flatten
def fU (Ds : List (List Bool)) : List Bool := (Ds.map fun D => false :: D.map not).flatten
theorem r10_flatten : ∀ Us : List (List Bool), (∀ U ∈ Us, U.getLast? = some false) →
    r10 Us.flatten = (Us.map r10).flatten
  | [], _ => by simp
  | U :: Us, h => by simp [r10_append U _ (Or.inl (by simp [h U])), r10_flatten Us (by simp_all)]
theorem getLast_flatten : ∀ Us : List (List Bool), Us ≠ [] → (∀ U ∈ Us, U.getLast? = some false) →
    Us.flatten.getLast? = some false
  | [], h, _ => (h rfl).elim
  | [U], _, h => by simpa using h U
  | U :: V :: Us, _, h => by
      rw [flatten_cons, getLast?_append, getLast_flatten (V :: Us) (by simp) (by simp_all)]
      rfl
theorem unit_r10 {D : List Bool} (hD : IsDyck D) :
    r10 (D.map not ++ [false]) = false :: (r10 D).map not := by
  rcases eq_or_ne D [] with rfl | hne
  · simp
  obtain ⟨m, rfl⟩ := hD.shape hne
  have := r10_append (false :: m.map not) [true, false] (Or.inr (by simp))
  simp_all [(r10_r01 (m.map not)).1, compl_r10]
theorem rc_xU (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D) :
    rc (xU Ds) = xU (Ds.map r10) := by
  have hl : ∀ U ∈ Ds.map (false :: ·), U.getLast? = some false := forall_mem_map.2 fun D h => (hD D h).getLast
  rw [xU, rc_of_not _ (by simp [getLast_flatten _ (by simpa using hne) hl]),
    r10_flatten _ hl, xU, map_map, map_map]
  congr 1
  simp
theorem fU_isRotated (Ds : List (List Bool)) (hne : Ds ≠ []) :
    fU Ds ~r ((Ds.map fun D => D.map not ++ [false]).flatten) := by
  have key : ∀ Es : List (List Bool), (Es.map fun D => false :: D.map not).flatten ++ [false] =
      false :: (Es.map fun D => D.map not ++ [false]).flatten := by
    intro Es; induction Es <;> simp [*]
  obtain ⟨D, Es, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨1, by simp [fU, key]⟩
theorem rc_fU (Ds : List (List Bool)) (hne : Ds ≠ []) (hD : ∀ D ∈ Ds, IsDyck D) :
    rc (fU Ds) ~r fU (Ds.map r10) := by
  refine (rc_isRotated (fU_isRotated Ds hne)).trans ?_
  have hl : ∀ U ∈ Ds.map (fun D => D.map not ++ [false]), U.getLast? = some false := by simp
  rw [rc_of_not _ (by simp [getLast_flatten _ (by simpa using hne) hl]), r10_flatten _ hl, fU, map_map, map_map]
  exact (map_congr_left fun D h => unit_r10 (hD D h)) ▸ .refl _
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
    have := (hD D (mem_cons_self ..)).1; rw [hb] at this
    simp_all [fU, xU, count_cons]; omega
theorem Q_fU (s : ℕ) : ∀ Ds : List (List Bool), Ds ≠ [] → (∀ D ∈ Ds, IsDyck D) →
    Q s (fU Ds) = Q s (xU Ds) := by
  induction s with
  | zero => exact fun Ds _ hD => count_fU Ds hD
  | succ s ih =>
    intro Ds hne hD
    exact (Q_isRotated s (rc_fU Ds hne hD)).trans ((ih _ (by simpa using hne) (by simp_all [IsDyck.del])).trans (by rw [← rc_xU Ds hne hD]; rfl))
theorem Q_xU (s : ℕ) : ∀ Ds : List (List Bool), Ds ≠ [] → (∀ D ∈ Ds, IsDyck D) →
    Q s (xU Ds) = (Ds.map fun D => (r10^[s] D).count true).sum := by
  intro Ds hne hD
  have hit : ∀ j, rc^[j] (xU Ds) = xU (Ds.map (r10^[j])) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, rc_xU _ (by simpa using hne) (forall_mem_map.2 fun E h => (hD E h).iterate_r10 j), map_map]
      congr 1
      exact map_congr_left fun D _ => by simp [Function.iterate_succ_apply']
  rw [Q, hit, xU, count_flatten, map_map, map_map]
  rfl
end KneserW
