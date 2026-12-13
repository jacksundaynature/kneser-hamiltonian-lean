import MMNGliderSpeed

namespace MMN.Glider
open KneserW

/-- Deleting peaks lowers every positive upper height bound, provided the endpoint
is strictly below that bound. This statement also allows non-Dyck inputs. -/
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

#print axioms iterate_r10_empty
end MMN.Glider
