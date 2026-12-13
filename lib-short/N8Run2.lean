import N8Run
namespace MMN.N8Step
open KneserW KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem v1_eq_vmin' (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : v1 x = vmin x := MMN.Flip.v1_eq_vmin x hx hpos
theorem v1_pos' (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card) : 0 < v1 x := by
  obtain ⟨g,hg,he⟩ := MMN.Flip.vmin_attained x hx hpos
  exact v1_eq_vmin' x hx hpos ▸ he ▸ (gliders_wf x hx g hg).2
theorem v1_le_speed (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (g : GlV n) (hg : g ∈ gliders x) : v1 x ≤ g.speed := by
  rw [v1_eq_vmin' x hx hpos]; exact vmin_le x hx g hg
def placeAt (c : Fin n) (o : ℕ) (g : Gl) : GlV n :=
  ⟨g.A.map (fun j => c + ((o + j : ℕ) : Fin n)), g.B.map (fun j => c + ((o + j : ℕ) : Fin n))⟩
theorem placeAt_mem {x : Finset (Fin n)} {Ds : List (List Bool)}
    (hword : (word x).rotate (cut0 x).val = xU Ds) {oD : ℕ × List Bool}
    (hoD : oD ∈ blocks (xU Ds)) {g : Gl} (hg : g ∈ gamma oD.2) :
    placeAt (cut0 x) oD.1 g ∈ gliders x := by
  simp only [gliders]
  exact List.mem_flatMap.mpr ⟨oD, by rw [hword]; exact hoD, List.mem_map.mpr ⟨g, hg, rfl⟩⟩
theorem cut0_blocks_good (x : Finset (Fin n)) (hx : 2 * x.card < n) (hpos : 0 < x.card)
    (Ds : List (List Bool)) (hD : ∀ D ∈ Ds, IsDyck D)
    (hword : (word x).rotate (cut0 x).val = xU Ds) : ∀ D ∈ Ds, IsDyck D ∧ Good (v1 x) D := by
  intro D hDm
  refine ⟨hD D hDm, ?_⟩
  have hD' : D ∈ (blocks (xU Ds)).map Prod.snd := by rw [blocks_xU_words Ds hD]; exact hDm
  obtain ⟨oD, hoD, rfl⟩ := List.mem_map.mp hD'
  refine good_of_speed (v1 x) (v1_pos' x hx hpos) _ _ le_rfl (hD _ hDm) fun g hg => ?_
  simpa [GlV.speed, Gl.speed, placeAt] using v1_le_speed x hx hpos _ (placeAt_mem hword hoD hg)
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
  obtain ⟨h2, h3⟩ := hb j hj
  obtain ⟨h4, h5⟩ := hf j hj
  rw [rotate_bit x c _ hword (i - j) (by omega), show c + ((i - j : ℕ) : Fin n) = p - (j : Fin n) by
    rw [Nat.cast_sub h2, ← hci]; ring] at h3
  rw [rotate_bit (fac x) c _ hfac (i + 1 + j) (by omega), show c + ((i + 1 + j : ℕ) : Fin n) =
    p + ((1 + j : ℕ) : Fin n) by rw [← hci]; push_cast; ring] at h5
  exact ⟨by simpa using h3, by simpa using h5⟩
end MMN.N8Step
