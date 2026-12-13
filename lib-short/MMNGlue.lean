import KneserG
import KneserFactor
namespace MMN
open Equiv KneserDev
section Quads
variable {α : Type*} [Fintype α] [DecidableEq α]
theorem quad_step (G : SimpleGraph α) (τ : Perm α) (hτ : ∀ z, G.Adj z (τ z)) (a b c d : α)
    (hab : τ a = b) (hcd : τ c = d) (hns : ¬ τ.SameCycle a c)
    (hQ : (G.Adj a d ∧ G.Adj c b) ∨ (G.Adj a c ∧ G.Adj b d)) :
    ∃ τ' : Perm α, (∀ z, G.Adj z (τ' z)) ∧ (∀ u, u ≠ a → u ≠ c → PEdge τ' u (τ u)) ∧
      (∀ u v, τ.SameCycle u v → τ'.SameCycle u v) ∧ τ'.SameCycle a c := by
  rcases hQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨τ * swap a c, fun z => ?_, fun u hu1 hu2 => .inl (by simp [swap_apply_of_ne_of_ne hu1 hu2]),
      sameCycle_mul_swap_of_sameCycle τ a c hns, sameCycle_mul_swap τ a c hns c (.inr (.refl _ _))⟩
    rw [Perm.mul_apply, swap_apply_def]; split_ifs <;> subst_vars <;> simp_all
  · classical
    obtain ⟨ρ, hρout, hρin, hρadj, hρcyc⟩ := reverseOn G τ hτ {z | τ.SameCycle c z} (by simp)
    have haS : ¬ τ.SameCycle c a := fun h => hns h.symm
    have hdS : τ.SameCycle c d := ⟨1, by simp [hcd]⟩
    have hρa : ρ a = b := by rw [hρout a (by simpa), hab]
    have hρd : ρ d = c := by rw [← hcd]; exact hρin c (by simp [Perm.SameCycle.refl])
    have hns' : ¬ ρ.SameCycle a d := by rw [hρcyc]; exact fun h => haS (hdS.trans h.symm)
    refine ⟨ρ * swap a d, fun z => ?_, fun u hu1 hu2 => ?_, fun u v h => sameCycle_mul_swap_of_sameCycle ρ a d hns' u v ((hρcyc u v).mpr h),
      sameCycle_mul_swap ρ a d hns' c (.inr (by rw [hρcyc]; exact hdS.symm))⟩
    · rw [Perm.mul_apply, swap_apply_def]; split_ifs <;> subst_vars <;> simp_all [G.adj_comm]
    · by_cases huS : τ.SameCycle c u
      · have hτu : τ.SameCycle c (τ u) := huS.trans ⟨1, by simp⟩
        right
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by rintro rfl; exact haS hτu) (by rintro e; exact hu2 (τ.injective (e.trans hcd.symm))), hρin u (by simpa)]
      · left
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne hu1 (by rintro rfl; exact huS hdS), hρout u (by simpa)]
def Q4 (G : SimpleGraph α) (x x' y y' : α) : Prop :=
  (G.Adj x y' ∧ G.Adj y x') ∨ (G.Adj x y ∧ G.Adj x' y')
theorem quads_claim (G : SimpleGraph α) (σ : Perm α) (hσ2 : ∀ z, σ (σ z) ≠ z) :
    ∀ (qs : List (α × α)) (τ : Perm α), (∀ z, G.Adj z (τ z)) →
      (qs.flatMap fun q => [q.1, q.2]).Nodup →
      (∀ q ∈ qs, Q4 G q.1 (σ q.1) q.2 (σ q.2)) →
      (∀ q ∈ qs, PEdge τ q.1 (σ q.1) ∧ PEdge τ q.2 (σ q.2)) →
      (∀ a b, Relation.EqvGen (fun u v => τ.SameCycle u v ∨ (u, v) ∈ qs) a b) →
      ∃ τ' : Perm α, (∀ a b, τ'.SameCycle a b) ∧ ∀ z, G.Adj z (τ' z) := by
  intro qs
  induction qs with
  | nil => exact fun τ hτ _ _ _ hconn => ⟨τ, fun a b => (Perm.SameCycle.equivalence τ).eqvGen_iff.1 ((hconn a b).mono (by simp)), hτ⟩
  | cons p rest ih =>
    obtain ⟨x, y⟩ := p
    intro τ hτ hnd hq hpe hconn
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap] at hnd
    suffices ∃ τ' : Perm α, (∀ z, G.Adj z (τ' z)) ∧ (∀ t, t ≠ x → t ≠ y → PEdge τ t (σ t) → PEdge τ' t (σ t)) ∧
        (∀ u v, τ.SameCycle u v → τ'.SameCycle u v) ∧ τ'.SameCycle x y by
      obtain ⟨τ', h1, h2, h3, h4⟩ := this
      obtain ⟨hx, hy, hnd⟩ := hnd
      refine ih τ' h1 hnd (fun q h => hq q (.tail _ h)) (fun q h => ?_) fun a b => (hconn a b).mono fun u v h => ?_
      · have := hpe q (.tail _ h)
        exact ⟨h2 _ (fun e => hx (.inr ⟨q, h, by simp [e]⟩)) (fun e => hy ⟨q, h, by simp [e]⟩) this.1,
          h2 _ (fun e => hx (.inr ⟨q, h, by simp [e]⟩)) (fun e => hy ⟨q, h, by simp [e]⟩) this.2⟩
      · simp only [List.mem_cons, Prod.mk.injEq] at h
        rcases h with h | ⟨rfl, rfl⟩ | h
        exacts [.inl (h3 _ _ h), .inl h4, .inr h]
    by_cases hs : τ.SameCycle x y
    · exact ⟨τ, hτ, fun _ _ _ => id, fun _ _ => id, hs⟩
    have orient : ∀ z, PEdge τ z (σ z) → ∃ a b, τ a = b ∧ IsArc σ z a b ∧ τ.SameCycle z a := by
      rintro z (h | h)
      exacts [⟨z, _, h, .inl ⟨rfl, rfl⟩, .refl _ _⟩, ⟨_, z, h, .inr ⟨rfl, rfl⟩, Perm.SameCycle.symm ⟨1, by simpa using h⟩⟩]
    obtain ⟨a, b, hab, habx, hxa⟩ := orient x (hpe _ (.head _)).1
    obtain ⟨c, d, hcd, hcdy, hyc⟩ := orient y (hpe _ (.head _)).2
    have hQ := hq _ (.head _)
    obtain ⟨τ', hτ', hedge, hcyc, hac⟩ := quad_step G τ hτ a b c d hab hcd (fun h => hs ((hxa.trans h).trans hyc.symm)) (by
      unfold Q4 at hQ
      rcases habx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcdy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [G.adj_comm] at hQ ⊢ <;> tauto)
    refine ⟨τ', hτ', ?_, hcyc, (hcyc _ _ hxa).trans (hac.trans (hcyc _ _ hyc.symm))⟩
    unfold IsArc at habx hcdy
    rintro t htx hty (h | h)
    · have := hedge t (by rintro rfl; rcases habx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact htx rfl; exact hσ2 _ (h.symm.trans hab)])
        (by rintro rfl; rcases hcdy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hty rfl; exact hσ2 _ (h.symm.trans hcd)])
      rwa [h] at this
    · have := hedge (σ t) (by intro e; rcases habx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hσ2 t (by rw [e, ← hab, ← e, h]); exact htx (σ.injective e)])
        (by intro e; rcases hcdy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hσ2 t (by rw [e, ← hcd, ← e, h]); exact hty (σ.injective e)])
      rw [h] at this; exact this.symm
theorem isHamiltonian_of_quads (G : SimpleGraph α) (h3 : 3 ≤ Fintype.card α) (σ : Perm α)
    (hσ : ∀ z, G.Adj z (σ z)) (hσ2 : ∀ z, σ (σ z) ≠ z) (qs : List (α × α))
    (hnd : (qs.flatMap fun q => [q.1, q.2]).Nodup)
    (hq : ∀ q ∈ qs, Q4 G q.1 (σ q.1) q.2 (σ q.2))
    (hconn : ∀ a b, Relation.EqvGen (fun u v => σ.SameCycle u v ∨ (u, v) ∈ qs) a b) :
    G.IsHamiltonian := by
  obtain ⟨τ, hτ, hadj⟩ := quads_claim G σ hσ2 qs σ hσ hnd hq
    (fun q _ => ⟨Or.inl rfl, Or.inl rfl⟩) hconn
  exact isHamiltonian_of_perm G τ hτ hadj h3
end Quads
section Join
theorem join_conn {α : Type*} (σ : Perm α) (s : ℕ → α) (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (hper : ∀ i, s (i + n) = s i) (hσ : ∀ i, σ (s i) = s (i + k)) (r : ℕ) (R : α → α → Prop)
    (hR : ∀ u v, σ.SameCycle u v → R u v)
    (hpair : ∀ j, j + 1 < Nat.gcd n k → R (s (r + j)) (s (r + j + k + 1))) :
    ∀ i, Relation.EqvGen R (s i) (s r) := by
  have it : ∀ d, (∀ i, Relation.EqvGen R (s i) (s (i + d))) → ∀ i m, Relation.EqvGen R (s i) (s (i + m * d)) := by
    intro d h i m; induction m with
    | zero => simpa using .refl _
    | succ m ih => exact ih.trans _ _ _ (by rw [Nat.succ_mul, ← add_assoc]; exact h _)
  set g := Nat.gcd n k
  have hg := it g fun i => by
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k n)) hkn)
    have := it k (fun i => .rel _ _ (hR _ _ ⟨1, by simp [hσ]⟩)) i m
    rwa [show i + m * k = i + g + k * m / n * n by
      have := Nat.div_add_mod' (k * m) n; rw [Nat.gcd_comm] at hm; rw [mul_comm m k]; omega,
      ← Nat.cast_id (k * m / n), Function.Periodic.nat_mul hper] at this
  have hcls : ∀ c, c < g → Relation.EqvGen R (s (r + c)) (s r) := by
    intro c; induction c with
    | zero => exact fun _ => .refl _
    | succ c ih =>
      intro hc
      obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right n k
      have := hg (r + (c + 1)) k'
      rw [show r + (c + 1) + k' * g = r + c + k + 1 by rw [hk']; ring] at this
      exact this.trans _ _ _ ((Relation.EqvGen.rel _ _ (hpair c hc)).symm.trans _ _ _ (ih (by omega)))
  intro i
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have := hg i r
  rw [show i + r * g = r + (i + r * g - r) % g + (i + r * g - r) / g * g by
    have := Nat.div_add_mod' (i + r * g - r) g; have : r ≤ r * g := Nat.le_mul_of_pos_right r hg0; omega] at this
  exact this.trans _ _ _ ((hg _ _).symm.trans _ _ _ (hcls _ (Nat.mod_lt _ hg0)))
open KneserFactor Fin.CommRing
def sBlock (n k i : ℕ) [NeZero n] : Finset (Fin n) :=
  (Finset.range k).image fun t => ((i + t : ℕ) : Fin n)
variable {n : ℕ} [NeZero n]
theorem natCast_add_eq_iff {i t m : ℕ} (ht : t < n) (hm : m < n) :
    ((i + t : ℕ) : Fin n) = ((i + m : ℕ) : Fin n) ↔ t = m := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natCast] at h'
    have : t % n = m % n := Nat.ModEq.add_left_cancel' i h'
    rwa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hm] at this
  · rintro rfl; rfl
theorem mem_sBlock {k i m : ℕ} (hk : k ≤ n) (hm : m < n) :
    ((i + m : ℕ) : Fin n) ∈ sBlock n k i ↔ m < k := by
  simp only [sBlock, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, h⟩
    rwa [← (natCast_add_eq_iff (by omega) hm).mp h]
  · intro h; exact ⟨m, h, rfl⟩
theorem card_sBlock {k : ℕ} (i : ℕ) (hk : k ≤ n) : (sBlock n k i).card = k := by
  rw [sBlock, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  exact (natCast_add_eq_iff (by omega) (by omega)).mp h
theorem sBlock_add_n (k i : ℕ) : sBlock n k (i + n) = sBlock n k i := by
  simp only [sBlock]
  congr 1; funext t
  rw [show i + n + t = i + t + n by ring, Nat.cast_add (R := Fin n), Fin.natCast_self, add_zero]
theorem disjoint_sBlock {k : ℕ} (a : ℕ) (hn : 2 * k + 1 ≤ n) :
    Disjoint (sBlock n k a) (sBlock n k (a + k + 1)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨t', ht', h⟩ := Finset.mem_image.mp hz'
  simp only [Finset.mem_range] at ht ht'
  rw [show a + k + 1 + t' = a + (k + 1 + t') by ring] at h
  have := (natCast_add_eq_iff (by omega) (by omega)).mp h
  omega
theorem cast_shift (i t e : ℕ) : ((i + t : ℕ) : Fin n) + ((e : ℕ) : Fin n) = ((i + (t + e) : ℕ) : Fin n) := by
  push_cast; ring
theorem fac_sBlock {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) (i : ℕ) :
    fac (sBlock n k i) = sBlock n k (i + k) := by
  classical
  have hw : ∀ t, t < k → ∀ d, d ≤ 2 * (k - t) →
      wsum (sBlock n k i) ((i + t : ℕ) : Fin n) d = if d ≤ k - t then (d : ℤ) else 2 * (k - t : ℕ) - d := by
    intro t ht d
    induction d with
    | zero => simp [wsum_zero]
    | succ d ih =>
      intro hd
      rw [wsum_succ, ih (by omega), sgn, cast_shift]; simp only [mem_sBlock (by omega : k ≤ n) (by omega : t + d < n)]
      split_ifs <;> push_cast <;> omega
  refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by
    rw [card_fac _ (by rwa [card_sBlock i (by omega)]), card_sBlock _ (by omega), card_sBlock _ (by omega)])
  simp only [fac, Finset.mem_image] at hz
  obtain ⟨j, hj, rfl⟩ := hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
  simp only [Finset.mem_range] at ht
  rw [mate, ret_eq_of _ _ (2 * (k - t)) (by omega) (by rw [hw t ht _ le_rfl]; split_ifs <;> push_cast <;> omega)
    (fun d _ _ => by rw [hw t ht d (by omega)]; split_ifs <;> push_cast <;> omega), cast_shift,
    show i + (t + (2 * (k - t) - 1)) = i + k + (k - 1 - t) by omega, mem_sBlock (by omega) (by omega)]
  omega
theorem fac_fac_ne (x : Finset (Fin n)) (hk : 1 ≤ x.card) (hn : 2 * x.card < n) : fac (fac x) ≠ x := by
  classical
  have hm : ∀ {y : Finset (Fin n)} {p}, p ∈ y → p + 1 ∉ y → p + 1 ∈ fac y := fun h h' =>
    Finset.mem_image.mpr ⟨_, h, by
      rw [mate, ret_eq_of _ _ 2 (by omega) (by simp [wsum, Finset.sum_range_succ, sgn, h, h'])
        (fun t _ _ => by rw [show t = 1 by omega]; simp [wsum, sgn, h])]; simp⟩
  have hAc : (x ∪ fac x).card < n := by have := Finset.card_union_le x (fac x); rw [card_fac x hn] at this; omega
  set A := x ∪ fac x
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < x.card)
  have hex : ∃ m, j + ((m : ℕ) : Fin n) ∉ A := by
    by_contra h; push_neg at h
    have := Finset.card_le_card (fun z _ => by simpa using h (z - j).val : Finset.univ ⊆ A)
    simp at this; omega
  have hs := Nat.find_spec hex
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => by rw [h] at hs; simp [A, hj] at hs : Nat.find hex ≠ 0)
  have hp := Nat.find_min hex (hm' ▸ Nat.lt_succ_self m)
  rw [hm', Nat.cast_succ, ← add_assoc] at hs
  simp only [A, Finset.mem_union, not_or, not_not] at hs hp
  intro heq
  exact hs.1 (heq ▸ hm (not_not.1 fun h => hp ⟨fun h' => hs.2 (hm h' hs.1), h⟩) hs.2)
end Join
section Interface
open KneserFactor
abbrev V (n k : ℕ) := {s : Finset (Fin n) // s.card = k}
def sv (n k : ℕ) [NeZero n] (hk : k ≤ n) (i : ℕ) : V n k := ⟨sBlock n k i, card_sBlock i hk⟩
variable {n : ℕ} [NeZero n]
theorem kneser_adj_of_disjoint {k : ℕ} (hk : 1 ≤ k) {a b : V n k} (h : Disjoint a.1 b.1) :
    (KneserFactor.kneser n k).Adj a b := by
  simp only [KneserFactor.kneser, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, Or.inl h⟩
  rw [e] at h; have := b.2; simp [disjoint_self.mp h] at this; omega
theorem kneser_ham_of_connectors {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    (σ : Perm (V n k)) (hσf : ∀ s, (σ s).1 = fac s.1) (U : List (V n k × V n k))
    (hU : ∀ q ∈ U, Disjoint q.1.1 (fac q.2.1) ∧ Disjoint q.2.1 (fac q.1.1)) (r : ℕ)
    (hnd : ((U ++ (List.range (Nat.gcd n k - 1)).map fun j =>
        (sv n k (by omega) (r + j), sv n k (by omega) (r + j + k + 1))).flatMap
        fun q => [q.1, q.2]).Nodup)
    (hconn : ∀ v, ∃ i, Relation.EqvGen (fun a b => σ.SameCycle a b ∨ (a, b) ∈ U) v (sv n k (by omega) i)) :
    (KneserFactor.kneser n k).IsHamiltonian := by
  classical
  have hkn : k ≤ n := by omega
  set S := (List.range (Nat.gcd n k - 1)).map fun j =>
    (sv n k hkn (r + j), sv n k hkn (r + j + k + 1))
  have hσs : ∀ i, σ (sv n k hkn i) = sv n k hkn (i + k) :=
    fun i => Subtype.ext (by rw [hσf]; exact fac_sBlock hk (by omega) i)
  have hadj : ∀ z, (KneserFactor.kneser n k).Adj z (σ z) := fun z =>
    kneser_adj_of_disjoint hk (by rw [hσf]; exact disjoint_fac z.1 (by rw [z.2]; omega))
  have hσ2 : ∀ z, σ (σ z) ≠ z := fun z e => fac_fac_ne z.1 (by rw [z.2]; exact hk) (by rw [z.2]; omega)
    (by have := congrArg Subtype.val e; rwa [hσf, hσf] at this)
  have h3 := Finset.card_le_univ ({sv n k hkn 0, σ (sv n k hkn 0), σ (σ (sv n k hkn 0))} : Finset (V n k))
  rw [Finset.card_insert_of_notMem (by simp [(hadj _).ne, (hσ2 _).symm]), Finset.card_pair (hadj _).ne] at h3
  refine MMN.isHamiltonian_of_quads _ h3 σ hadj hσ2 (U ++ S) hnd (fun q hq => ?_) ?_
  · rcases List.mem_append.mp hq with hq | hq
    · exact .inl ⟨kneser_adj_of_disjoint hk (by rw [hσf]; exact (hU q hq).1),
        kneser_adj_of_disjoint hk (by rw [hσf]; exact (hU q hq).2)⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      refine .inr ⟨kneser_adj_of_disjoint hk (disjoint_sBlock _ hn), ?_⟩
      rw [hσs, hσs]
      apply kneser_adj_of_disjoint hk
      simpa [sv, show r + j + k + 1 + k = r + j + k + k + 1 by ring] using disjoint_sBlock (n := n) (k := k) (r + j + k) hn
  · have hjoin := join_conn σ (sv n k hkn) n k hk (by omega) (fun i => Subtype.ext (sBlock_add_n k i)) hσs r
      (fun u v => σ.SameCycle u v ∨ (u, v) ∈ U ++ S) (fun u v h => .inl h)
      (fun j hj => .inr (List.mem_append_right _ (List.mem_map.mpr ⟨j, by simp; omega, rfl⟩)))
    have hto : ∀ v, Relation.EqvGen (fun u v => σ.SameCycle u v ∨ (u, v) ∈ U ++ S) v (sv n k hkn r) := fun v => by
      obtain ⟨i, hi⟩ := hconn v
      exact (hi.mono fun u w h => h.imp_right (List.mem_append_left _)).trans _ _ _ (hjoin i)
    exact fun a b => (hto a).trans _ _ _ (hto b).symm
end Interface
end MMN
