import O23Partner
namespace MMN.O23
open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Final Finset Fin.CommRing
variable {n : ℕ} [NeZero n]
def W10 (z : Finset (Fin n)) : Prop :=
  ∃ r u c t, pat5 0 z r u 1 c [true, false] t
theorem hit_good0 (z : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (hpos : 0 < z.card)
    (hv : v1 z = 1) (P0 : List ℕ)
    (hP : psiX z = P0 ∨ (Succ z.card (psiX z) P0 ∧ V23 z)) (hW : psiX z ≠ P0 → ¬ W10 z)
    (hz : Pat 1 0 z ∨ Pat 5 0 z ∨ Pat 6 0 z ∨ Pat 7 0 z ∨ Pat 8 0 z) : Good0 0 P0 z := by
  have hvv : vv z 1 = 1 := by
    rw [vv_one_of_nonempty z (by omega) (Finset.card_pos.mp hpos)]; exact hv
  have hV : psiX z ≠ P0 → V23 z := fun hne => (hP.resolve_left hne).2
  have fin : ∀ w : Finset (Fin n), PLT (psiX z) (psiX w) →
      (psiX z ≠ P0 → Gap2 z.card (psiX z) (psiX w)) → PLT P0 (psiX w) := by
    intro w h1 h2
    rcases hP with rfl | ⟨hs, -⟩
    · exact h1
    obtain ⟨r, hr, h3, h4⟩ := h2 fun h => List.lt_irrefl P0 (h ▸ hs.1 : PLT P0 P0)
    rcases lt_trichotomy P0 (psiX w) with h | rfl | h
    · exact h
    · exact (hs.2 r hr ⟨h3, h4⟩).elim
    · exact (hs.2 r hr ⟨h3, List.lt_trans h4 h⟩).elim
  rcases hz with h | h | h | h | h
  · obtain ⟨w, r, u, hx, hy⟩ := rule_exists 1 false 0 z hn h
    have hp := part1 0 z w hn r u hx hy
    exact ⟨1, Or.inl rfl, w, ⟨r, u, hx, hy⟩, fin w hp.1 (hp.2 ∘ hV)⟩
  · obtain ⟨w, hw⟩ := rule_exists 5 false 0 z hn h
    refine ⟨5, by omega, w, hw, ?_⟩
    obtain ⟨r, u, a, c, w', t, hx, hy⟩ := hw
    obtain rfl : a = 1 := by have := hx.2.2.2.2.2.2.2.1; omega
    have hp := part5 0 z w hn r u 1 c w' t hx hy
    exact fin w hp.1 fun hne => hp.2 ⟨rfl, hV hne, by rintro rfl; exact hW hne ⟨r, u, c, t, hx⟩⟩
  all_goals obtain ⟨w, hw⟩ := rule_exists _ false 0 z hn h
            have hg := part678 _ (by omega) 0 z w hn hw
            exact ⟨_, by omega, w, hw, fin w (by obtain ⟨_, _, h1, h2⟩ := hg; exact List.lt_trans h1 h2) fun _ => hg⟩
theorem hit_pair (z : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (hz : Pat 9 0 z ∨ W10 z)
    (hV : V23 z) (hS : S1 z (sw 0 z) 0) : 2 ≤ cnt1 z ∧ ∀ s z'' L, s ≠ 0 → Rm z s →
      PState z z'' s → cnt1 z = 2 → cnt1 z'' = 2 → Train z'' L → False := by
  have hz2 : 2 * z.card < n := by omega
  rcases hz with ⟨r, u, c, e, hr, hu, hs9, ⟨j, hj1, hj2, hjp⟩, -, -⟩ |
    ⟨r, u, c, t, hr, hu, -, hs5, ⟨j, hj1, hj2, hjp⟩, -⟩
  · obtain rfl : j = u.length := by omega
    have h := partner_core z hz2 r (dk u) (F e) (c + 2) (by
      rw [hs9]
      simp only [F, List.replicate_add, List.append_assoc]
      simp [List.replicate_succ']
      rw [← List.replicate_succ', List.replicate_succ]) (by simpa [dk_length] using hjp) hS
    refine ⟨h.1, fun s z'' L h1 h2 h3 h4 h5 h6 => hu.2 (List.length_eq_zero_iff.mp ?_)⟩
    have := h.2 s z'' L h1 h2 h3 h4 h5 h6
    simp only [dk_length] at this
    omega
  · obtain rfl : j = u.length := by omega
    have hs' : (sym z).rotate r =
        dk u ++ ([.one, .zero] ++ F c ++ [.free, .one, .zero, .free] ++ t) := by
      rw [hs5]; simp [O, Z, dk]
    have h := partner_core z hz2 r (dk u) t c hs' (by simpa [dk_length] using hjp) hS
    refine ⟨h.1, fun s z'' L h1 h2 h3 h4 h5 h6 => ?_⟩
    have := h.2 s z'' L h1 h2 h3 h4 h5 h6
    simp only [dk_length] at this
    obtain rfl : u = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : t = [] := List.length_eq_zero_iff.mp (by omega)
    have hQ : ∀ s, Q s (MMN.word z) = (1 - s) + (1 - s) := fun s => by
      rw [Q_of_symbols z r _ (by simpa using hs') (good_append _ _ (good_append _ _ good_ten
        (good_F c)) ((good_free_cons _).mpr (good_append _ _ good_ten good_free))) (by simp) s]
      simp
    have h3 := hV.1
    have : nuV z = Q 0 (MMN.word z) - Q 1 (MMN.word z) := rfl
    rw [hQ, hQ] at this
    omega
theorem hit_self_false (z : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (hv : v1 z = 1)
    (hS : S1 z (sw 0 z) 0) (hz : Pat 4 0 z ∨ Pat 9 0 z) (hc : cnt1 (sw 0 z) = 2) (L : Fin n)
    (hT : Train (sw 0 z) L) : False := by
  have hz2 : 2 * z.card < n := by omega
  have hn5 : 5 ≤ n := by have := Finset.card_pos.mpr ⟨0, hS.1⟩; omega
  have hvv : vv z 1 = 1 := by
    rw [vv_one_of_nonempty z hz2 ⟨0, hS.1⟩]; exact hv
  have h3 : symAt z ((3 : ℕ) : Fin n) = .free := by
    rcases hz with ⟨r, a, c, t, hr, -, hs, ⟨j, hj1, hj2, hjp⟩, -, hav, -, -⟩ |
      ⟨r, u, c, e, hr, hu, hs, ⟨j, hj1, hj2, hjp⟩, -, -⟩
    · obtain rfl : a = 1 := by omega
      obtain rfl : j = 0 := by omega
      have hs' : (sym z).rotate r = [.one, .zero, .free] ++ ([.free, .free] ++ F c ++ t) := by
        rw [hs]; simp only [O, Z, Nat.sub_self, List.replicate_zero, List.append_nil,
          show F 3 = [.free, .free, .free] from rfl, List.append_assoc, List.cons_append,
          List.nil_append]
      simpa using sym_read_app z r 0 _ _ hs' hjp 3 0 (by simp) (by simp)
    · obtain rfl : j = u.length := by omega
      have hF : F c ++ F 3 = [.free, .free] ++ F (c + 1) := by
        simp only [F, ← List.replicate_add]
        rw [show c + 3 = 2 + (c + 1) by omega, List.replicate_add]; rfl
      have hs' : (sym z).rotate r = (dk u ++ [.one, .zero, .free]) ++
          ([.free] ++ F (c + 1) ++ [.one, .zero] ++ F e ++ [.free]) := by
        rw [hs]
        simp only [List.append_assoc]
        rw [← List.append_assoc (F c) (F 3), hF]
        simp
      simpa using sym_read_app z r u.length _ _ hs' hjp 3 0 (by simp [dk]) (by simp)
  have h3' := free_of_symAt h3
  simp only [Nat.cast_ofNat] at h3'
  obtain ⟨a0, a0f, a3, a3f, hB1⟩ := sw_zero_facts z hz2 hn5 hS h3'.1 h3'.2
  obtain ⟨hbL, hbR, hor⟩ := hT
  have nL : L ≠ 1 := by
    rintro rfl
    rw [show (1 : Fin n) + 2 = 3 by ring] at hor
    rcases hor with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩
    exacts [a3 h, a3f h]
  have nR : L + 2 ≠ 1 := by
    intro h
    rw [show L + 1 = 0 by rw [show L + 1 = L + 2 - 1 by ring, h]; ring] at hor
    rcases hor with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩
    exacts [a0f h, a0 h]
  have := cnt1_three (sw 0 z) (by rwa [card_sw]) L (L + 2) 1 hbL hbR hB1
    (by simpa using shift_ne hn5 L 0 2 (by omega) (by omega) (by omega)) nL nR
  omega
end MMN.O23
