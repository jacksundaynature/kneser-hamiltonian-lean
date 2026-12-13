import MMNGliderSpeed
namespace MMN.Glider
open KneserW
theorem r10_upper : ∀ (D : List Bool) (H : ℤ), 0 ≤ H → ht D < H →
    (∀ t, ht (D.take t) ≤ H) → ∀ t, ht ((r10 D).take t) ≤ max 0 (H-1)
  | [], H, hH, he, hb, t => by simp <;> omega
  | [b], H, hH, he, hb, t => by cases b <;> cases t <;> simp at * <;> omega
  | true::false::D, H, hH, he, hb, t => by
    simpa using r10_upper D H hH (by simpa using he) (fun u => by simpa using hb (u+2)) t
  | true::true::D, H, hH, he, hb, t => by
    have h2 := hb 2
    simp at h2
    cases t with
    | zero => simp
    | succ t =>
      have := r10_upper (true::D) (H-1) (by omega) (by simp at he ⊢; omega)
        (fun u => by have := hb (u+1); simp at this ⊢; omega) t
      simp; omega
  | false::D, H, hH, he, hb, t => by
    cases t with
    | zero => simp
    | succ t =>
      have := r10_upper D (H+1) (by omega) (by simp at he; omega)
        (fun u => by have := hb (u+1); simp at this; omega) t
      simp; omega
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
  | zero => by_contra hd; have := maxH_pos hD hd; omega
  | succ N ih =>
    rw [Function.iterate_succ_apply]
    exact ih (r10 D) hD.del (r10_maxH_le D hD N hN)
end MMN.Glider
