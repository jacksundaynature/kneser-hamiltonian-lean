import MMNGliderGeometry
import MMNGliderLists

namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing

@[simp] theorem shift_length_A (o : ℕ) (g : Gl) : (g.shift o).A.length = g.A.length := by
  simp [Gl.shift]
@[simp] theorem shift_length_B (o : ℕ) (g : Gl) : (g.shift o).B.length = g.B.length := by
  simp [Gl.shift]
@[simp] theorem shift_speed (o : ℕ) (g : Gl) : (g.shift o).speed = g.speed := by
  simp [Gl.speed]

/-- Length equality does not require a Dyck hypothesis or a fuel bound. -/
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

/-- Positivity is preserved down the recursion, at every fuel value. -/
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

/-- T7.1: the statement from the work order, unchanged. -/
theorem gamma_wf (D : List Bool) (hD : IsDyck D) :
    ∀ g ∈ gamma D, g.A.length = g.B.length ∧ 1 ≤ g.A.length := by
  intro g hg
  exact ⟨gammaF_length_eq _ _ g hg, gammaF_pos _ _ hD g hg⟩

theorem cut0_spec {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    cut0 x ∉ x ∧ cut0 x ∉ fac x := by
  classical
  have hex := MMN.exists_unmatched x hx
  simpa [cut0, dif_pos hex] using Classical.choose_spec hex

#print axioms gammaF_length_eq
#print axioms gammaF_pos
#print axioms gamma_wf
#print axioms cut0_spec

end MMN.Glider
