import KneserG
import KneserFactor

/-!
# Gluing interface for `K(n,k)`, `n ≥ 2k+3`, and Lemma join

Reference: T. Merino, T. Mütze, Namrata, "Kneser graphs are Hamiltonian", arXiv:2212.03918, Sec. 5
(Lemma connector, Lemma join, proof of Theorem 1).

* `quad_step`, `isHamiltonian_of_quads`: a 2-factor `σ` glued along vertex-disjoint pairs `(x, y)`,
  each spanning a 4-cycle with the factor edges `{x, σx}`, `{y, σy}`, crossed (`x ~ σy`, `y ~ σx`)
  or parallel (`x ~ y`, `σx ~ σy`), becomes a Hamilton cycle when cycles plus pairs are connected.
* `sBlock n k i = {i, …, i+k-1}` (the vertices `s_i` of [MMN]), `fac_sBlock`: `f(s_i) = s_{i+k}`,
  `join_conn`: the pairs `(s_{r+j}, s_{r+j+k+1})`, `j + 1 < gcd(n,k)`, connect all `s_i`.
* `kneser_ham_of_connectors`: the fixed interface for the rest of the proof of `H1`.
-/

namespace MMN

open Equiv KneserDev

section Quads

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- One gluing step along the 4-cycle `a → b`, `c → d` of the current 2-factor `τ`. -/
theorem quad_step (G : SimpleGraph α) (τ : Perm α) (hτ : ∀ z, G.Adj z (τ z)) (a b c d : α)
    (hab : τ a = b) (hcd : τ c = d) (hns : ¬ τ.SameCycle a c)
    (hQ : (G.Adj a d ∧ G.Adj c b) ∨ (G.Adj a c ∧ G.Adj b d)) :
    ∃ τ' : Perm α, (∀ z, G.Adj z (τ' z)) ∧ (∀ u, u ≠ a → u ≠ c → PEdge τ' u (τ u)) ∧
      (∀ u v, τ.SameCycle u v → τ'.SameCycle u v) ∧ τ'.SameCycle a c := by
  have hac : a ≠ c := fun e => hns (e ▸ Perm.SameCycle.refl τ a)
  rcases hQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨τ * swap a c, fun z => ?_, fun u hu1 hu2 => ?_, fun u v h => ?_, ?_⟩
    · by_cases hz1 : z = a
      · subst hz1; simp [swap_apply_left, hcd, h1]
      by_cases hz2 : z = c
      · subst hz2; simp [swap_apply_right, hab, h2]
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hz1 hz2]; exact hτ z
    · left; simp [swap_apply_of_ne_of_ne hu1 hu2]
    · exact sameCycle_mul_swap_of_sameCycle τ a c hns u v h
    · exact sameCycle_mul_swap τ a c hns c (Or.inr (Perm.SameCycle.refl τ c))
  · classical
    let S := Finset.univ.filter fun z => τ.SameCycle c z
    have hS : ∀ z, z ∈ S ↔ τ z ∈ S := fun z => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Perm.sameCycle_apply_right.symm
    obtain ⟨ρ, hρout, hρin, hρadj, hρcyc⟩ := reverseOn G τ hτ S hS
    have hcS : c ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact Perm.SameCycle.refl τ c
    have haS : a ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => hns h.symm
    have hdS : d ∈ S := hcd ▸ (hS c).mp hcS
    have hρa : ρ a = b := by rw [hρout a haS, hab]
    have hρd : ρ d = c := by rw [← hcd]; exact hρin c hcS
    have had : a ≠ d := fun e => haS (e ▸ hdS)
    have hns' : ¬ ρ.SameCycle a d := by
      rw [hρcyc, ← hcd]; exact fun h => hns (Perm.sameCycle_apply_right.mp h)
    refine ⟨ρ * swap a d, fun z => ?_, fun u hu1 hu2 => ?_, fun u v h => ?_, ?_⟩
    · by_cases hz1 : z = a
      · subst hz1; simp [swap_apply_left, hρd, h1]
      by_cases hz2 : z = d
      · subst hz2; simp only [Perm.mul_apply, swap_apply_right, hρa]; exact h2.symm
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hz1 hz2]; exact hρadj z
    · by_cases huS : u ∈ S
      · right
        have hτu : τ u ∈ S := (hS u).mp huS
        have h1' : τ u ≠ a := fun e => haS (e ▸ hτu)
        have h2' : τ u ≠ d := fun e => hu2 (τ.injective (e.trans hcd.symm))
        simp only [Perm.mul_apply, swap_apply_of_ne_of_ne h1' h2']
        exact hρin u huS
      · left
        have h2' : u ≠ d := fun e => huS (e ▸ hdS)
        simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hu1 h2']
        exact hρout u huS
    · exact sameCycle_mul_swap_of_sameCycle ρ a d hns' u v ((hρcyc u v).mpr h)
    · refine sameCycle_mul_swap ρ a d hns' c (Or.inr ?_)
      rw [hρcyc, ← hcd]; exact Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl τ c)

/-- The 4-cycle condition for the factor edges `{x, x'}`, `{y, y'}`. -/
def Q4 (G : SimpleGraph α) (x x' y y' : α) : Prop :=
  (G.Adj x y' ∧ G.Adj y x') ∨ (G.Adj x y ∧ G.Adj x' y')

theorem Q4.swap1 {G : SimpleGraph α} {x x' y y' : α} (h : Q4 G x x' y y') : Q4 G x' x y y' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2.symm, h1⟩
  · exact Or.inl ⟨h2, h1.symm⟩

theorem Q4.swap2 {G : SimpleGraph α} {x x' y y' : α} (h : Q4 G x x' y y') : Q4 G x x' y' y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2.symm⟩
  · exact Or.inl ⟨h1, h2.symm⟩

theorem Q4.step {G : SimpleGraph α} {a b c d : α} (h : Q4 G a b c d) :
    (G.Adj a d ∧ G.Adj c b) ∨ (G.Adj a c ∧ G.Adj b d) := h

/-- The undirected edge `{t, σ t}` differs from `{a, b}`. -/
def EdgeNe (σ : Perm α) (t a b : α) : Prop := ¬ ((t = a ∧ σ t = b) ∨ (t = b ∧ σ t = a))

theorem quads_claim (G : SimpleGraph α) (σ : Perm α) (hσ2 : ∀ z, σ (σ z) ≠ z) :
    ∀ (qs : List (α × α)) (τ : Perm α), (∀ z, G.Adj z (τ z)) →
      (qs.flatMap fun q => [q.1, q.2]).Nodup →
      (∀ q ∈ qs, Q4 G q.1 (σ q.1) q.2 (σ q.2)) →
      (∀ q ∈ qs, PEdge τ q.1 (σ q.1) ∧ PEdge τ q.2 (σ q.2)) →
      (∀ a b, Relation.EqvGen (fun u v => τ.SameCycle u v ∨ (u, v) ∈ qs) a b) →
      ∃ τ' : Perm α, (∀ a b, τ'.SameCycle a b) ∧ ∀ z, G.Adj z (τ' z) := by
  intro qs
  induction qs with
  | nil =>
    intro τ hτ _ _ _ hconn
    refine ⟨τ, fun a b => ?_, hτ⟩
    induction hconn a b with
    | rel u v h => simpa using h
    | refl u => exact Perm.SameCycle.refl τ u
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  | cons p rest ih =>
    obtain ⟨x, y⟩ := p
    intro τ hτ hnd hq hpe hconn
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.mem_flatMap] at hnd
    obtain ⟨hx, hy, hnd⟩ := hnd
    have hxr : ∀ q ∈ rest, q.1 ≠ x ∧ q.2 ≠ x := fun q hq =>
      ⟨fun e => hx (Or.inr ⟨q, hq, by simp [e]⟩), fun e => hx (Or.inr ⟨q, hq, by simp [e]⟩)⟩
    have hyr : ∀ q ∈ rest, q.1 ≠ y ∧ q.2 ≠ y := fun q hq =>
      ⟨fun e => hy ⟨q, hq, by simp [e]⟩, fun e => hy ⟨q, hq, by simp [e]⟩⟩
    have hq' : ∀ q ∈ rest, Q4 G q.1 (σ q.1) q.2 (σ q.2) := fun q h => hq q (List.mem_cons_of_mem _ h)
    -- edges of the remaining tails differ from {x, σx} and {y, σy}
    have hne : ∀ t z : α, t ≠ z → ∀ a b, ((a = z ∧ b = σ z) ∨ (a = σ z ∧ b = z)) → EdgeNe σ t a b := by
      intro t z htz a b hab h
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact htz (h1.trans ha)
      · exact hσ2 z (by rw [← hb, ← h1, h2, ha])
      · exact hσ2 z (by rw [← ha, ← h1, h2, hb])
      · exact htz (h1.trans hb)
    by_cases hs : τ.SameCycle x y
    · refine ih τ hτ hnd hq' (fun q h => hpe q (List.mem_cons_of_mem _ h)) fun a b => ?_
      induction hconn a b with
      | rel u v h =>
        rcases h with h | h
        · exact Relation.EqvGen.rel _ _ (Or.inl h)
        · rcases List.mem_cons.mp h with h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact Relation.EqvGen.rel _ _ (Or.inl hs)
          · exact Relation.EqvGen.rel _ _ (Or.inr h)
      | refl u => exact Relation.EqvGen.refl u
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
    · -- orient the two edges along τ
      have hQ := hq (x, y) (List.mem_cons_self ..)
      obtain ⟨hpx, hpy⟩ := hpe (x, y) (List.mem_cons_self ..)
      have orient : ∀ z : α, PEdge τ z (σ z) →
          ∃ a b, τ a = b ∧ ((a = z ∧ b = σ z) ∨ (a = σ z ∧ b = z)) := by
        intro z h
        rcases h with h | h
        · exact ⟨z, σ z, h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨σ z, z, h, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨a, b, hab, habx⟩ := orient x hpx
      obtain ⟨c, d, hcd, hcdy⟩ := orient y hpy
      have hQ' : Q4 G a b c d := by
        rcases habx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcdy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hQ
        · exact hQ.swap2
        · exact hQ.swap1
        · exact hQ.swap1.swap2
      have hxa : τ.SameCycle x a := by
        rcases habx with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simpa [ha] using Perm.SameCycle.refl τ x
        · have h' : τ (σ x) = x := by rw [← ha, hab, hb]
          rw [ha]; exact Perm.SameCycle.symm (⟨1, by simpa using h'⟩ : τ.SameCycle (σ x) x)
      have hyc : τ.SameCycle y c := by
        rcases hcdy with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simpa [ha] using Perm.SameCycle.refl τ y
        · have h' : τ (σ y) = y := by rw [← ha, hcd, hb]
          rw [ha]; exact Perm.SameCycle.symm (⟨1, by simpa using h'⟩ : τ.SameCycle (σ y) y)
      have hns : ¬ τ.SameCycle a c := fun h => hs ((hxa.trans h).trans hyc.symm)
      obtain ⟨τ', hτ', hedge, hcyc, hac⟩ := quad_step G τ hτ a b c d hab hcd hns hQ'.step
      have keep : ∀ t, EdgeNe σ t a b → EdgeNe σ t c d → PEdge τ t (σ t) → PEdge τ' t (σ t) := by
        intro t h1 h2 h
        rcases h with h | h
        · have := hedge t (fun e => h1 (Or.inl ⟨e, by rw [← h, e, hab]⟩))
            (fun e => h2 (Or.inl ⟨e, by rw [← h, e, hcd]⟩))
          rwa [h] at this
        · have := hedge (σ t) (fun e => h1 (Or.inr ⟨by rw [← h, e, hab], e⟩))
            (fun e => h2 (Or.inr ⟨by rw [← h, e, hcd], e⟩))
          rw [h] at this; exact this.symm
      refine ih τ' hτ' hnd hq' (fun q h => ?_) fun u v => ?_
      · obtain ⟨h1, h2⟩ := hpe q (List.mem_cons_of_mem _ h)
        refine ⟨keep _ (hne _ x (hxr q h).1 a b habx) (hne _ y (hyr q h).1 c d hcdy) h1,
          keep _ (hne _ x (hxr q h).2 a b habx) (hne _ y (hyr q h).2 c d hcdy) h2⟩
      · induction hconn u v with
        | rel u v h =>
          rcases h with h | h
          · exact Relation.EqvGen.rel _ _ (Or.inl (hcyc u v h))
          · rcases List.mem_cons.mp h with h | h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact Relation.EqvGen.rel _ _
                (Or.inl (((hcyc _ _ hxa).trans hac).trans (hcyc _ _ hyc.symm)))
            · exact Relation.EqvGen.rel _ _ (Or.inr h)
        | refl u => exact Relation.EqvGen.refl u
        | symm u v _ ih => exact ih.symm
        | trans u v w _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- Gluing along vertex-disjoint 4-cycles, crossed or parallel. -/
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

/-! ## Lemma join -/

section Join

/-- Connectivity of the vertices `s_i` (generic form of [MMN, Lemma join]). -/
theorem join_conn {α : Type*} (σ : Perm α) (s : ℕ → α) (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (hper : ∀ i, s (i + n) = s i) (hσ : ∀ i, σ (s i) = s (i + k)) (r : ℕ) (R : α → α → Prop)
    (hR : ∀ u v, σ.SameCycle u v → R u v)
    (hpair : ∀ j, j + 1 < Nat.gcd n k → R (s (r + j)) (s (r + j + k + 1))) :
    ∀ i, Relation.EqvGen R (s i) (s r) := by
  set g := Nat.gcd n k with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgk : g ∣ k := Nat.gcd_dvd_right n k
  have hper' : ∀ i q, s (i + n * q) = s i := by
    intro i q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  have hmk : ∀ i m, Relation.EqvGen R (s i) (s (i + m * k)) := by
    intro i m; induction m with
    | zero => simpa using Relation.EqvGen.refl _
    | succ m ih =>
      refine ih.trans _ _ _ (Relation.EqvGen.rel _ _ (hR _ _ ⟨1, ?_⟩))
      rw [zpow_one, hσ, Nat.succ_mul, add_assoc]
  have hstep : ∀ i, Relation.EqvGen R (s i) (s (i + g)) := by
    intro i
    have hlt : Nat.gcd k n < n := by
      rw [Nat.gcd_comm]; exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hgk) hkn
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hlt
    have := hmk i m
    rw [show i + m * k = i + g + n * (k * m / n) by
      have := Nat.div_add_mod (k * m) n
      rw [Nat.gcd_comm] at hm; rw [← hg] at hm
      rw [mul_comm m k]; omega, hper'] at this
    exact this
  have hmg : ∀ i t, Relation.EqvGen R (s i) (s (i + t * g)) := by
    intro i t; induction t with
    | zero => simpa using Relation.EqvGen.refl _
    | succ t ih => exact ih.trans _ _ _ (by rw [Nat.succ_mul, ← add_assoc]; exact hstep _)
  have hcls : ∀ c, c < g → Relation.EqvGen R (s (r + c)) (s r) := by
    intro c; induction c with
    | zero => intro; simpa using Relation.EqvGen.refl _
    | succ c ih =>
      intro hc
      obtain ⟨k', hk'⟩ := hgk
      have h1 : Relation.EqvGen R (s (r + c)) (s (r + c + k + 1)) := Relation.EqvGen.rel _ _ (hpair c hc)
      have h2 : Relation.EqvGen R (s (r + (c + 1))) (s (r + c + k + 1)) := by
        have := hmg (r + (c + 1)) k'
        rwa [show r + (c + 1) + k' * g = r + c + k + 1 by rw [hk']; ring] at this
      exact h2.trans _ _ _ (h1.symm.trans _ _ _ (ih (by omega)))
  intro i
  have hD : i + g * r = r + (i + g * r - r) % g + (i + g * r - r) / g * g := by
    have := Nat.mod_add_div (i + g * r - r) g
    have hr : r ≤ i + g * r := le_trans (Nat.le_mul_of_pos_left r hg0) (Nat.le_add_left _ _)
    rw [mul_comm ((i + g * r - r) / g) g]; omega
  have e1 : Relation.EqvGen R (s i) (s (i + g * r)) := by
    have := hmg i r; rwa [mul_comm r g] at this
  rw [hD] at e1
  exact e1.trans _ _ _ ((hmg _ _).symm.trans _ _ _ (hcls _ (Nat.mod_lt _ hg0)))

open KneserFactor Fin.CommRing

/-- The vertex `s_i = {i, i+1, …, i+k-1}` (positions mod `n`). -/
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

/-- `f(s_i) = s_{i+k}`. -/
theorem fac_sBlock {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) (i : ℕ) :
    fac (sBlock n k i) = sBlock n k (i + k) := by
  classical
  set x := sBlock n k i with hx
  have hxc : x.card = k := card_sBlock i (by omega)
  have hsgn : ∀ t e, t + e < n → sgn x ((i + t : ℕ) + (e : Fin n)) = if t + e < k then 1 else -1 := by
    intro t e hte
    have hm := mem_sBlock (n := n) (k := k) (i := i) (by omega) hte
    rw [cast_shift]; unfold sgn
    by_cases h : t + e < k
    · rw [if_pos (hm.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hm.mp h')), if_neg h]
  have hw : ∀ t, t < k → ∀ d, d ≤ 2 * (k - t) →
      wsum x ((i + t : ℕ) : Fin n) d = if d ≤ k - t then (d : ℤ) else 2 * (k - t : ℕ) - d := by
    intro t ht d
    induction d with
    | zero => intro; simp [wsum_zero]
    | succ d ih =>
      intro hd
      rw [wsum_succ, ih (by omega), hsgn t d (by omega)]
      split_ifs <;> push_cast <;> omega
  have hret : ∀ t, t < k → ret x ((i + t : ℕ) : Fin n) = 2 * (k - t) := by
    intro t ht
    apply ret_eq_of x _ _ (by omega)
    · rw [hw t ht _ le_rfl]; split_ifs <;> push_cast <;> omega
    · intro d hd1 hd2
      rw [hw t ht d (by omega)]; split_ifs <;> push_cast <;> omega
  have hsub : fac x ⊆ sBlock n k (i + k) := by
    intro z hz
    simp only [fac, Finset.mem_image] at hz
    obtain ⟨j, hj, rfl⟩ := hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_range] at ht
    rw [mate, hret t ht, cast_shift, show i + (t + (2 * (k - t) - 1)) = i + k + (k - 1 - t) by omega,
      mem_sBlock (by omega) (by omega)]
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [card_fac x (by omega), hxc, card_sBlock _ (by omega)])

/-- `f(f x) ≠ x` (part of [MMN, Lemma 2.1]). -/
theorem fac_fac_ne (x : Finset (Fin n)) (hk : 1 ≤ x.card) (hn : 2 * x.card < n) : fac (fac x) ≠ x := by
  classical
  set A := x ∪ fac x with hA
  have hfc : (fac x).card = x.card := card_fac x hn
  have hAc : A.card < n := by
    have := Finset.card_union_le x (fac x); rw [← hA] at this; omega
  obtain ⟨j, hj⟩ : ∃ j, j ∈ A := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < x.card)
    exact ⟨j, Finset.mem_union_left _ hj⟩
  -- a position outside `A` right after a position in `A`
  have hex : ∃ m, j + ((m : ℕ) : Fin n) ∉ A := by
    by_contra h
    push_neg at h
    have : (Finset.univ : Finset (Fin n)) ⊆ A := by
      intro z _
      have := h ((z - j).val)
      simpa using this
    have := Finset.card_le_card this
    simp at this; omega
  let m := Nat.find hex
  have hm : j + ((m : ℕ) : Fin n) ∉ A := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h; apply hm; rw [h]; simpa using hj
  have hprev : j + ((m - 1 : ℕ) : Fin n) ∈ A := by
    by_contra h; exact Nat.find_min hex (by omega : m - 1 < m) h
  set p := j + ((m - 1 : ℕ) : Fin n)
  have hp1 : j + ((m : ℕ) : Fin n) = p + 1 := by
    simp only [p]; rw [show m = (m - 1) + 1 by omega]; push_cast; ring
  rw [hp1] at hm
  have hq : p + 1 ∉ x := fun h => hm (Finset.mem_union_left _ h)
  have hq' : p + 1 ∉ fac x := fun h => hm (Finset.mem_union_right _ h)
  have hpf : p ∈ fac x := by
    rcases Finset.mem_union.mp hprev with h | h
    · exfalso; apply hq'
      have : ret x p = 2 := by
        apply ret_eq_of x _ _ (by omega)
        · rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, wsum_succ, wsum_succ, wsum_zero]
          simp [sgn, h, hq]
        · intro t h1 h2
          rw [show t = 0 + 1 by omega, wsum_succ, wsum_zero]; simp [sgn, h]
      exact Finset.mem_image.mpr ⟨p, h, by rw [mate, this]; simp⟩
    · exact h
  have hfx : 2 * (fac x).card < n := by rw [hfc]; exact hn
  have hret : ret (fac x) p = 2 := by
    apply ret_eq_of (fac x) _ _ (by omega)
    · rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, wsum_succ, wsum_succ, wsum_zero]
      simp [sgn, hpf, hq']
    · intro t h1 h2
      rw [show t = 0 + 1 by omega, wsum_succ, wsum_zero]; simp [sgn, hpf]
  intro heq
  apply hq
  rw [← heq]
  exact Finset.mem_image.mpr ⟨p, hpf, by rw [mate, hret]; simp⟩

end Join

/-! ## The interface for `H1` -/

section Interface

open KneserFactor

abbrev V (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- `s_i` as a vertex of `K(n,k)`. -/
def sv (n k : ℕ) [NeZero n] (hk : k ≤ n) (i : ℕ) : V n k := ⟨sBlock n k i, card_sBlock i hk⟩

variable {n : ℕ} [NeZero n]

theorem kneser_adj_of_disjoint {k : ℕ} (hk : 1 ≤ k) {a b : V n k} (h : Disjoint a.1 b.1) :
    (KneserFactor.kneser n k).Adj a b := by
  simp only [KneserFactor.kneser, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, Or.inl h⟩
  rw [e] at h
  have := disjoint_self.mp h
  have h2 := b.2; rw [this] at h2; simp at h2; omega

/-- **Interface for `H1`.** If a list `U` of connectors (cross-disjointness as in [MMN, Lemma
connector]) together with the pairs `S_r` of Lemma join is vertex-disjoint, and every vertex is
joined to some `s_i` through factor cycles and connectors, then `K(n,k)` is Hamiltonian. -/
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
    (sv n k hkn (r + j), sv n k hkn (r + j + k + 1)) with hS
  have hσs : ∀ i, σ (sv n k hkn i) = sv n k hkn (i + k) :=
    fun i => Subtype.ext (by rw [hσf]; exact fac_sBlock hk (by omega) i)
  have hadj : ∀ z, (KneserFactor.kneser n k).Adj z (σ z) := fun z =>
    kneser_adj_of_disjoint hk (by rw [hσf]; exact disjoint_fac z.1 (by rw [z.2]; omega))
  have hσ2 : ∀ z, σ (σ z) ≠ z := fun z e => by
    have := congrArg Subtype.val e
    rw [hσf, hσf] at this
    exact fac_fac_ne z.1 (by rw [z.2]; exact hk) (by rw [z.2]; omega) this
  have h3 : 3 ≤ Fintype.card (V n k) := by
    have hd := hσ2 (sv n k hkn 0)
    by_contra hlt
    push_neg at hlt
    -- three distinct vertices z, σ z, σ σ z
    set z := sv n k hkn 0
    have h1 : z ≠ σ z := (hadj z).ne
    have h2 : σ z ≠ σ (σ z) := (hadj (σ z)).ne
    have : ({z, σ z, σ (σ z)} : Finset (V n k)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h2]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1, fun e => hd e.symm⟩
    have := Finset.card_le_univ ({z, σ z, σ (σ z)} : Finset (V n k)); omega
  refine MMN.isHamiltonian_of_quads _ h3 σ hadj hσ2 (U ++ S) hnd (fun q hq => ?_) ?_
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨h1, h2⟩ := hU q hq
      exact Or.inl ⟨kneser_adj_of_disjoint hk (by rw [hσf]; exact h1),
        kneser_adj_of_disjoint hk (by rw [hσf]; exact h2)⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
      refine Or.inr ⟨kneser_adj_of_disjoint hk (disjoint_sBlock _ hn), ?_⟩
      rw [hσs, hσs]
      apply kneser_adj_of_disjoint hk
      have := disjoint_sBlock (n := n) (k := k) (r + j + k) hn
      simpa [sv, show r + j + k + 1 + k = r + j + k + k + 1 by ring] using this
  · -- every vertex is connected to `s_r`
    have hjoin := join_conn σ (sv n k hkn) n k hk (by omega)
      (fun i => Subtype.ext (sBlock_add_n k i)) hσs r
      (fun u v => σ.SameCycle u v ∨ (u, v) ∈ U ++ S) (fun u v h => Or.inl h)
      (fun j hj => Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨j, by simp; omega, rfl⟩)))
    have hto : ∀ v, Relation.EqvGen (fun u v => σ.SameCycle u v ∨ (u, v) ∈ U ++ S) v (sv n k hkn r) := by
      intro v
      obtain ⟨i, hi⟩ := hconn v
      refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.mono (fun u w h => ?_) _ _ hi) (hjoin i)
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append_left _ h)
    intro a b
    exact (hto a).trans _ _ _ (hto b).symm

end Interface

end MMN
