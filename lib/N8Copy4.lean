import N8Copy3
import N8Good2

/-! N8 step, S4b part 4: a primitive Dyck word of `y` starting at carry 0 is a base hill of `y`;
all of its recursive gliders are gliders of `y` (general form of S2a). -/

namespace MMN.N8Copy

open KneserW KneserFactor MMN.Glider MMN.N8Step Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- The gliders of an infix hill are gliders of the enclosing word. -/
theorem infix_gamma (P w S : List Bool) (hP : IsDyck P) (hw : IsDyck w) (hne : w ≠ [])
    (hpr : ∀ t, 0 < t → t < w.length → 0 < hAt w t) (q : Gl) (hq : q ∈ gamma w) :
    q.shift P.length ∈ gamma (P ++ w ++ S) := by
  have hh := infix_hill P w S hP hw hne hpr
  have hl := hills_length_le hh
  unfold gamma at hq ⊢
  rw [gammaF_fuel _ ((P ++ w ++ S).length + 1) w hw (by omega) (by omega)] at hq
  exact gammaF_hill_sub hh hw hpr _ q hq

/-- Scan of the blocks: a primitive hill after a prefix with nonpositive suffix heights. -/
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
    · -- the hill lies in a later block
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
    · -- the hill starts inside `D`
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
