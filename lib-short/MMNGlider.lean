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
theorem gammaF_wf (fuel : ℕ) (D : List Bool) (hD : IsDyck D) :
    ∀ g ∈ gammaF fuel D, g.A.length = g.B.length ∧ 1 ≤ g.A.length := by
  induction fuel generalizing D with
  | zero => simp [gammaF]
  | succ fuel ih =>
    intro g hg
    simp only [gammaF, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨⟨o,h⟩, ho, g', hg', rfl⟩ := hg
    have hh := hills_spec hD ho
    have hH := maxH_pos hh.1 hh.2
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hg'
    rcases hg' with rfl | ((⟨⟨a,b⟩, hab, q, hq, rfl⟩ | ⟨⟨a,b⟩, hab, q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · simpa [Gl.shift] using hH
    · obtain ⟨k, hk, hkH, rfl, rfl⟩ := up_pair hab
      simpa [Gl.shift] using ih _ (bulge_dyck h hk hkH) q hq
    · obtain ⟨k, hk, hkH, rfl, rfl⟩ := down_pair hab
      simpa [Gl.shift] using ih _ (dent_dyck h hh.1.1 hk hkH) q hq
    · rw [down_head h hH] at hq
      simpa [Gl.shift] using ih _ (top_dyck h hh.1.1 hH) q hq
theorem cut0_spec {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    cut0 x ∉ x ∧ cut0 x ∉ fac x := by
  classical
  have hex := MMN.exists_unmatched x hx
  simpa [cut0, dif_pos hex] using Classical.choose_spec hex
end MMN.Glider
