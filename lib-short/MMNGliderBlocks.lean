import MMNGliderPrimitive
import MMNGlider
namespace MMN.Glider
open KneserW KneserFactor Fin.CommRing
theorem isSep_iff (L : List Bool) (t : ℕ) :
    isSep L t = true ↔ ∀ u, u ≤ t → hAt L (t+1) < hAt L u := by
  simp [isSep, Nat.lt_add_one_iff]
theorem no_sep_floor (L : List Bool) (a b : ℕ) (ha : isSep L a = true)
    (hn : ∀ t, a < t → t < b → isSep L t ≠ true) :
    ∀ t, a+1 ≤ t → t ≤ b → hAt L (a+1) ≤ hAt L t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro hat htb
    rcases hat.eq_or_lt with rfl | hat
    · rfl
    have := hn (t-1) (by omega) (by omega)
    rw [Ne, isSep_iff, Nat.sub_add_cancel (by omega)] at this
    push_neg at this
    obtain ⟨u, hu, hut⟩ := this
    by_cases hua : u ≤ a
    · have := (isSep_iff L a).1 ha u hua; omega
    · have := ih u (by omega) (by omega) (by omega); omega
theorem blocks_dyck (L : List Bool) (hmin : ∀ t, ht L ≤ hAt L t) :
    ∀ oD ∈ blocks L, IsDyck oD.2 := by
  intro oD hoD
  let ss := (List.range L.length).filter (isSep L) ++ [L.length]
  have hss : ss.Pairwise (· < ·) := List.pairwise_append.2
    ⟨List.pairwise_lt_range.filter _, by simp, fun a ha b hb => by simp at ha hb; omega⟩
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := List.mem_map.1 hoD
  dsimp only
  have hab' := zip_tail_lt hss hab
  have hm := List.of_mem_zip hab
  have ha := hm.1
  have hb := List.mem_of_mem_tail hm.2
  simp at ha hb
  have has : isSep L a = true := by rcases ha with h | h; exact h.2; omega
  have hfloor := no_sep_floor L a b has fun t h1 h2 hs =>
    no_between_zip_tail hss hab (by simp [ss, hs]; omega) ⟨h1, h2⟩
  have hge := hfloor b (by omega) le_rfl
  refine dyck_seg L (by omega) ?_ hfloor
  rcases hb with ⟨hbl, hbs⟩ | rfl
  · have := (isSep_iff L b).1 hbs (a+1) (by omega)
    have := hAt_step L b hbl false
    split at this <;> omega
  · have := hmin (a+1); rw [hAt_length] at hge ⊢; omega
theorem cut_blocks_dyck {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) :
    ∀ oD ∈ blocks ((word x).rotate (cut0 x).val), IsDyck oD.2 := by
  have hc := cut0_spec x hx
  obtain ⟨Ds,hne,hD,hword,_⟩ := MMN.cut_exists x hx (cut0 x) hc.1 hc.2
  rw [hword]
  exact blocks_dyck _ (MMN.ht_take_xU Ds hD)
theorem gliders_wf {n : ℕ} [NeZero n] (x : Finset (Fin n)) (hx : 2*x.card < n) :
    ∀ g ∈ gliders x, g.A.length = g.B.length ∧ 1 ≤ g.A.length := by
  intro g hg
  simp only [gliders, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨oD,hoD,q,hq,rfl⟩ := hg
  simpa only [List.length_map] using gammaF_wf _ _ (cut_blocks_dyck x hx oD hoD) q hq
end MMN.Glider
