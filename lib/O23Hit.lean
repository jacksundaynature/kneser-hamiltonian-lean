import O23Partner

/-! # O2/O3, part H: the vertex `z` where the tracked block is open at `p = 0`

`z` shows the χ-pattern `1 0 -` at `0`, so it lies in some `X_i`, `2 ≤ i ≤ 9` (coverage, T10.5).
We read off what each case gives (paper, proof of Theorem 41, cases (a)–(c)). The exclusions
(`X₉`, and `X₅` with `w = 1 0`) use the number of speed-1 gliders and, when there are two, a train
of the pushed orbit (paper: Lemma 29 + Lemma 30). Model: `o23_check.py` (part H). -/

namespace MMN.O23

open KneserFactor KneserW MMN.N8Step MMN.Part MMN.Rules MMN.Final Finset Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- `z ∈ X₅` with `a = 1` and `w = 1 0` (the case without the `⊞ 1` of eq. (part5)). -/
def W10 (z : Finset (Fin n)) : Prop :=
  ∃ r u c t, pat5 0 z r u 1 c [true, false] t

theorem plt_irrefl (A : List ℕ) : ¬ PLT A A := List.lt_irrefl A

theorem plt_trans {A B C : List ℕ} (h1 : PLT A B) (h2 : PLT B C) : PLT A C :=
  List.lt_trans h1 h2

theorem plt_of_gap2 {k : ℕ} {A B : List ℕ} (h : Gap2 k A B) : PLT A B := by
  obtain ⟨r, -, h1, h2⟩ := h
  exact plt_trans h1 h2

theorem succ_gap {k : ℕ} {A P B : List ℕ} (hs : Succ k A P) (hg : Gap2 k A B) : PLT P B := by
  obtain ⟨r, hr, h1, h2⟩ := hg
  have htr : PLT P B ∨ P = B ∨ PLT B P := by
    rcases lt_trichotomy P B with h | h | h <;> simp_all [PLT]
  rcases htr with h | rfl | h
  · exact h
  · exact (hs.2 r hr ⟨h1, h2⟩).elim
  · exact (hs.2 r hr ⟨h1, plt_trans h2 h⟩).elim

/-- H2. The direct increases at `z`, for a reference partition `P0`.
(b): `P0 = ψ(z)`; (a): `ψ(z) ⋖ P0` and `V23 z`; in case (a) the pattern `W10` is excluded. -/
theorem hit_good0 (z : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (hpos : 0 < z.card)
    (hv : v1 z = 1) (P0 : List ℕ)
    (hP : psiX z = P0 ∨ (Succ z.card (psiX z) P0 ∧ V23 z)) (hW : psiX z ≠ P0 → ¬ W10 z)
    (hz : Pat 1 0 z ∨ Pat 5 0 z ∨ Pat 6 0 z ∨ Pat 7 0 z ∨ Pat 8 0 z) : Good0 0 P0 z := by
  have hvv : vv z 1 = 1 := by
    rw [vv_one_of_nonempty z (by omega) (Finset.card_pos.mp hpos)]; exact hv
  have hV : psiX z ≠ P0 → V23 z := fun hne => by
    rcases hP with h | ⟨-, h⟩
    · exact (hne h).elim
    · exact h
  have fin : ∀ w : Finset (Fin n), PLT (psiX z) (psiX w) → (psiX z ≠ P0 → Gap2 z.card (psiX z) (psiX w)) →
      PLT P0 (psiX w) := by
    intro w h1 h2
    rcases hP with h | ⟨hs, -⟩
    · exact h ▸ h1
    · exact succ_gap hs (h2 (fun h => plt_irrefl _ (h ▸ hs.1)))
  rcases hz with h | h | h | h | h
  · obtain ⟨w, hw⟩ := rule_exists 1 false 0 z hn h
    refine ⟨1, Or.inl rfl, w, hw, ?_⟩
    obtain ⟨r, u, hx, hy⟩ := hw
    have hp := part1 0 z w hn r u hx hy
    exact fin w hp.1 (fun hne => hp.2 (hV hne))
  · obtain ⟨w, hw⟩ := rule_exists 5 false 0 z hn h
    refine ⟨5, by omega, w, hw, ?_⟩
    obtain ⟨r, u, a, c, w', t, hx, hy⟩ := hw
    have hp := part5 0 z w hn r u a c w' t hx hy
    refine fin w hp.1 (fun hne => hp.2 ⟨by have := hx.2.2.2.2.2.2.2.1; omega, hV hne, ?_⟩)
    rintro rfl
    have ha : a = 1 := by have := hx.2.2.2.2.2.2.2.1; omega
    subst ha
    exact hW hne ⟨r, u, c, t, hx⟩
  · obtain ⟨w, hw⟩ := rule_exists 6 false 0 z hn h
    exact ⟨6, by omega, w, hw, fin w (plt_of_gap2 (part678 6 (by omega) 0 z w hn hw))
      (fun _ => part678 6 (by omega) 0 z w hn hw)⟩
  · obtain ⟨w, hw⟩ := rule_exists 7 false 0 z hn h
    exact ⟨7, by omega, w, hw, fin w (plt_of_gap2 (part678 7 (by omega) 0 z w hn hw))
      (fun _ => part678 7 (by omega) 0 z w hn hw)⟩
  · obtain ⟨w, hw⟩ := rule_exists 8 false 0 z hn h
    exact ⟨8, by omega, w, hw, fin w (plt_of_gap2 (part678 8 (by omega) 0 z w hn hw))
      (fun _ => part678 8 (by omega) 0 z w hn hw)⟩

/-- `X₁` excludes `W10` (the rule sets are disjoint). -/
theorem not_w10_of_pat1 (z : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (h : Pat 1 0 z) :
    ¬ W10 z := by
  rintro ⟨r, u, c, t, h5⟩
  have := MMN.Disj.dom_disjoint 1 5 0 z hn h ⟨r, u, 1, c, [true, false], t, h5⟩
  omega

/-- H3. Patterns `X₉` and `W10` have two speed-1 gliders. -/
theorem cnt1_two (z : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (hS : S1 z (sw 0 z) 0)
    (hz : Pat 9 0 z ∨ W10 z) : 2 ≤ cnt1 z := by
  have hz2 : 2 * z.card < n := by omega
  obtain ⟨h0, h1, h2, h2f, -⟩ := hS
  have hB0 := (slow_open z hz2 0 h0 h1 h2 h2f).2
  -- the second, isolated `1 0` at offset `k`
  have fin : ∀ r m k : ℕ, ∀ A B : List Sym, (sym z).rotate r = A ++ ([.free, .one, .zero] ++ B) →
      ((r + m : ℕ) : Fin n) = 0 → m + (k - 1) = A.length → 1 ≤ k → k < n → 2 ≤ cnt1 z := by
    intro r m k A B hs hm hk hk1 hkn
    have g0 := sym_read_app z r m A _ hs hm (k - 1) 0 (by omega) (by simp)
    have g1 := sym_read_app z r m A _ hs hm k 1 (by omega) (by simp)
    have g2 := sym_read_app z r m A _ hs hm (k + 1) 2 (by omega) (by simp)
    simp only [List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2
    have ek : ((k - 1 : ℕ) : Fin n) = (k : Fin n) - 1 := by
      rw [Nat.cast_sub hk1]; simp
    rw [ek] at g0
    push_cast at g2
    have hb := slow_after_free z hz2 (k : Fin n) (free_of_symAt g0).1 (free_of_symAt g0).2
      (one_of_symAt g1) (zero_of_symAt g2).1
    refine cnt1_two_blocks z hz2 0 (k : Fin n) hB0 hb (fun h => ?_)
    have := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt hkn] at this
    omega
  have hlen : ∀ r : ℕ, ((sym z).rotate r).length = n := fun r => by simp
  rcases hz with ⟨r, u, c, e, hr, hu, hs, ⟨j, hj1, hj2, hjp⟩, -, -⟩ | ⟨r, u, c, t, hr, hu, -, hs,
    ⟨j, hj1, hj2, hjp⟩, -⟩
  · have hj : j = u.length := by omega
    subst hj
    have hs' : (sym z).rotate r = (dk u ++ [.one, .zero] ++ F c ++ [.free, .free]) ++
        ([.free, .one, .zero] ++ (F e ++ [.free])) := by
      rw [hs]; simp only [show F 3 = [.free, .free, .free] from rfl, List.append_assoc,
        List.cons_append, List.nil_append]
    have hl := hlen r
    rw [hs'] at hl
    simp [F] at hl
    exact fin r u.length (5 + c) _ _ hs' hjp (by simp [F, dk]; omega) (by omega) (by simp [dk] at hl; omega)
  · have hj : j = u.length := by omega
    subst hj
    have hs' : (sym z).rotate r = (dk u ++ [.one, .zero] ++ F c) ++
        ([.free, .one, .zero] ++ ([.free] ++ t)) := by
      rw [hs]; simp only [O, Z, Nat.sub_self, List.replicate_zero, List.append_nil,
        show dk [true, false] = [.one, .zero] from rfl, List.append_assoc, List.cons_append,
        List.nil_append]
    have hl := hlen r
    rw [hs'] at hl
    simp [F] at hl
    exact fin r u.length (3 + c) _ _ hs' hjp (by simp [F, dk]; omega) (by omega) (by simp [dk] at hl; omega)

/-- H4 (case (a), two speed-1 gliders). The partner's pushed orbit has a train; at `z ∈ X₉ ∪ W10`
the partner is the other open block, and pushing it leaves two non-adjacent blocks, unless `z` is
`1 0 -^{c+1} 1 0 -` (only two gliders), which `V23 z` excludes. Model: `check_partner.py`. -/
theorem hit_partner_false (hN : N8In) (z z'' : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n)
    (hz : Pat 9 0 z ∨ W10 z) (hV : V23 z) (hS : S1 z (sw 0 z) 0) (s : Fin n) (hs : s ≠ 0)
    (hRs : Rm z s) (hP : PState z z'' s) (hcz : cnt1 z = 2) (hc : cnt1 z'' = 2)
    (hcard : z''.card = z.card) (L : Fin n) (hT : Train z'' L) : False := by
  have hz2 : 2 * z.card < n := by omega
  rcases hz with ⟨r, u, c, e, hr, hu, hs9, ⟨j, hj1, hj2, hjp⟩, -, -⟩ |
    ⟨r, u, c, t, hr, hu, -, hs5, ⟨j, hj1, hj2, hjp⟩, -⟩
  · have hj : j = u.length := by omega
    subst hj
    have hs' : (sym z).rotate r =
        dk u ++ ([.one, .zero] ++ F (c + 2) ++ [.free, .one, .zero, .free] ++ F e) := by
      rw [hs9]
      simp only [F, List.replicate_add, List.append_assoc]
      simp [List.replicate_succ']
      rw [← List.replicate_succ', List.replicate_succ]
    have h := partner_core z z'' hz2 r (dk u) (F e) (c + 2) hs' (by simpa [dk_length] using hjp)
      hS s hs hRs hP hcz hc L hT
    simp only [dk_length] at h
    exact hu.2 (List.length_eq_zero_iff.mp (by omega))
  · have hj : j = u.length := by omega
    subst hj
    have hs' : (sym z).rotate r =
        dk u ++ ([.one, .zero] ++ F c ++ [.free, .one, .zero, .free] ++ t) := by
      rw [hs5]; simp [O, Z, dk]
    have h := partner_core z z'' hz2 r (dk u) t c hs' (by simpa [dk_length] using hjp)
      hS s hs hRs hP hcz hc L hT
    simp only [dk_length] at h
    have hu0 : u = [] := List.length_eq_zero_iff.mp (by omega)
    have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst hu0 ht0
    have hg : Good ([Sym.one, .zero] ++ F c ++ [.free, .one, .zero, .free]) :=
      good_append _ _ (good_append _ _ good_ten (good_F c)) ((good_free_cons _).mpr
        (good_append _ _ good_ten good_free))
    have hs'' : (sym z).rotate r = [Sym.one, .zero] ++ F c ++ [.free, .one, .zero, .free] := by
      simpa using hs'
    have hQ : ∀ s, Q s (MMN.word z) = (1 - s) + (1 - s) := fun s => by
      rw [Q_of_symbols z r _ hs'' hg (by simp) s]
      simp
    have h3 := hV.1
    have : nuV z = Q 0 (MMN.word z) - Q 1 (MMN.word z) := rfl
    rw [hQ, hQ] at this
    omega

/-- H5 (rule 9, the pushed block itself). At `z ∈ X₄ ∪ X₉` with the pushed block at `0`, the
pushed vertex has no train. -/
theorem hit_self_false (z : Finset (Fin n)) (hn : 2 * z.card + 3 ≤ n) (hv : v1 z = 1)
    (hS : S1 z (sw 0 z) 0) (hz : Pat 4 0 z ∨ Pat 9 0 z) (hc : cnt1 (sw 0 z) = 2) (L : Fin n)
    (hT : Train (sw 0 z) L) : False := by
  have hz2 : 2 * z.card < n := by omega
  have hpos : 0 < z.card := Finset.card_pos.mpr ⟨0, hS.1⟩
  have hn5 : 5 ≤ n := by omega
  have hvv : vv z 1 = 1 := by
    rw [vv_one_of_nonempty z hz2 ⟨0, hS.1⟩]; exact hv
  -- position `3` is free in `z`
  have h3 : symAt z ((3 : ℕ) : Fin n) = .free := by
    rcases hz with ⟨r, a, c, t, hr, -, hs, ⟨j, hj1, hj2, hjp⟩, -, hav, -, -⟩ |
      ⟨r, u, c, e, hr, hu, hs, ⟨j, hj1, hj2, hjp⟩, -, -⟩
    · have ha : a = 1 := by omega
      subst ha
      have hj : j = 0 := by omega
      subst hj
      have hs' : (sym z).rotate r = [.one, .zero, .free] ++ ([.free, .free] ++ F c ++ t) := by
        rw [hs]; simp only [O, Z, Nat.sub_self, List.replicate_zero, List.append_nil,
          show F 3 = [.free, .free, .free] from rfl, List.append_assoc, List.cons_append,
          List.nil_append]
      have := sym_read_app z r 0 _ _ hs' hjp 3 0 (by simp) (by simp)
      simpa using this
    · have hj : j = u.length := by omega
      subst hj
      have hF : F c ++ F 3 = [.free, .free] ++ F (c + 1) := by
        simp only [F, ← List.replicate_add]
        rw [show c + 3 = 2 + (c + 1) by omega, List.replicate_add]; rfl
      have hs' : (sym z).rotate r = (dk u ++ [.one, .zero, .free]) ++
          ([.free] ++ F (c + 1) ++ [.one, .zero] ++ F e ++ [.free]) := by
        rw [hs]
        simp only [List.append_assoc]
        rw [← List.append_assoc (F c) (F 3), hF]
        simp
      have := sym_read_app z r u.length _ _ hs' hjp 3 0 (by simp [dk]) (by simp)
      simpa using this
  have h3' := free_of_symAt h3
  simp only [Nat.cast_ofNat] at h3'
  obtain ⟨a0, a0f, a3, a3f, hB1⟩ := sw_zero_facts z hz2 hn5 hS h3'.1 h3'.2
  obtain ⟨hbL, hbR, hor⟩ := hT
  have hz' : 2 * (sw 0 z).card < n := by rw [card_sw]; exact hz2
  have nL : L ≠ 1 := by
    rintro rfl
    rw [show (1 : Fin n) + 2 = 3 by ring] at hor
    rcases hor with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩
    · exact a3 h
    · exact a3f h
  have nR : L + 2 ≠ 1 := by
    intro h
    have e : L + 1 = 0 := by rw [show L + 1 = L + 2 - 1 by ring, h]; ring
    rw [e] at hor
    rcases hor with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩
    · exact a0f h
    · exact a0 h
  have := cnt1_three (sw 0 z) hz' L (L + 2) 1 hbL hbR hB1
    (by simpa using shift_ne hn5 L 0 2 (by omega) (by omega) (by omega)) nL nR
  omega

end MMN.O23
