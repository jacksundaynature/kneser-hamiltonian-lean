import Mathlib

namespace KneserDev

def kneser (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

open SimpleGraph

/-- A Hamiltonian cycle given as a duplicate-free list of all vertices, consecutive entries
adjacent and the last adjacent to the first. -/
theorem isHamiltonian_of_list {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (u : α) (l : List α) (hnd : (u :: l).Nodup) (hall : ∀ x, x ∈ u :: l)
    (hchain : (u :: l).IsChain G.Adj) (hlen : 2 ≤ l.length)
    (hclose : G.Adj ((u :: l).getLast (List.cons_ne_nil u l)) u) : G.IsHamiltonian := by
  intro _
  let q : G.Walk u ((u :: l).getLast (List.cons_ne_nil u l)) :=
    Walk.ofSupport (u :: l) (List.cons_ne_nil u l) hchain
  have hqs : q.support = u :: l := Walk.support_ofSupport _ _
  have hql : q.length = l.length := by
    rw [show q.length = (u :: l).length - 1 from Walk.length_ofSupport _ _]; simp
  have hqp : q.IsPath := Walk.isPath_def _ |>.mpr (by rw [hqs]; exact hnd)
  have hcard : Fintype.card α = l.length + 1 := by
    have h1 : (u :: l).toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr (by simpa using hall)
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1, Finset.card_univ] at h2
    simpa using h2
  refine ⟨_, Walk.cons hclose q, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by simp [hql, hcard]⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [hql]; omega⟩
  rw [Walk.tail_cons]
  simpa using hqp

/-- A complete graph on at least three vertices is Hamiltonian. -/
theorem isHamiltonian_top {α : Type*} [Fintype α] [DecidableEq α] (h3 : 3 ≤ Fintype.card α) :
    (⊤ : SimpleGraph α).IsHamiltonian := by
  obtain ⟨L, hL⟩ : ∃ L : List α, L = Finset.univ.toList := ⟨_, rfl⟩
  have hnd : L.Nodup := hL ▸ Finset.nodup_toList _
  have hmem : ∀ x, x ∈ L := fun x => by simp [hL]
  have hlen : L.length = Fintype.card α := by simp [hL]
  match L, hnd, hmem, hlen with
  | [], _, _, h => simp at h; omega
  | u :: l, hnd, hmem, hlen =>
    refine isHamiltonian_of_list ⊤ u l hnd hmem ?_ (by simp at hlen; omega) ?_
    · exact List.Pairwise.isChain hnd
    · simp only [top_adj]
      intro h
      have hl : l ≠ [] := by rintro rfl; simp at hlen; omega
      rw [List.getLast_cons hl] at h
      exact (List.nodup_cons.mp hnd).1 (h ▸ List.getLast_mem hl)

/-- `K(n, 1)` is Hamiltonian for `n ≥ 3`: it is the complete graph on `n` vertices. -/
theorem kneser_one (n : ℕ) (hn : 3 ≤ n) : (kneser n 1).IsHamiltonian := by
  have hle : (⊤ : SimpleGraph {s : Finset (Fin n) // s.card = 1}) ≤ kneser n 1 := by
    intro s t hst
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp t.2
    have hne : s ≠ t := hst
    have hab : a ≠ b := by
      rintro rfl; exact hne (Subtype.ext (ha.trans hb.symm))
    simp only [kneser, fromRel_adj]
    refine ⟨hne, Or.inl ?_⟩
    rw [ha, hb]; simpa using hab
  refine IsHamiltonian.mono hle (isHamiltonian_top ?_)
  rw [Fintype.card_finset_len]; simpa using hn

/-- A Hamiltonian cycle given as an injective map from `Fin (N + 3)` onto the vertices. -/
theorem isHamiltonian_of_fin {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (N : ℕ) (g : Fin (N + 3) → α) (hinj : Function.Injective g)
    (hcard : Fintype.card α = N + 3) (hadj : ∀ i : Fin (N + 3), G.Adj (g i) (g (i + 1))) :
    G.IsHamiltonian := by
  have hsurj : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [hcard]⟩).2
  have hL : List.ofFn g = g 0 :: List.ofFn (fun i : Fin (N + 2) => g i.succ) := List.ofFn_succ
  refine isHamiltonian_of_list G (g 0) (List.ofFn fun i : Fin (N + 2) => g i.succ) ?_ ?_ ?_
    (by simp) ?_
  · rw [← hL]; exact List.nodup_ofFn.mpr hinj
  · intro x; rw [← hL, List.mem_ofFn]; exact hsurj x
  · rw [← hL, List.isChain_ofFn]
    intro i hi
    have := hadj ⟨i, by omega⟩
    convert this using 2
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt hi]
  · have := hadj (Fin.last (N + 2))
    convert this using 1
    · rw [List.getLast_cons (by simp), List.getLast_ofFn]; rfl
    · congr 1; ext; simp [Fin.val_add]

/-- Bit masks: the Kneser graph is Hamiltonian if a list of masks of the right weight,
without repetition and of full length, has disjoint consecutive entries (cyclically). -/
theorem kneser_of_masks (n k : ℕ) (u : ℕ) (l : List ℕ) (h3 : 2 ≤ l.length)
    (hnd : (u :: l).Nodup) (hlen : (u :: l).length = n.choose k)
    (hall : ∀ m ∈ u :: l, m < 2 ^ n ∧
      (Finset.univ.filter fun j : Fin n => m.testBit j).card = k)
    (hchain : (u :: l).IsChain fun a b => a &&& b = 0)
    (hclose : (u :: l).getLast (List.cons_ne_nil u l) &&& u = 0) :
    (kneser n k).IsHamiltonian := by
  set L := u :: l with hLdef
  obtain ⟨N, hN⟩ : ∃ N, L.length = N + 3 := ⟨L.length - 3, by simp [hLdef]; omega⟩
  have hmem : ∀ i : Fin (N + 3), L[i.1]'(by omega) ∈ L := fun i => List.getElem_mem _
  let S : ℕ → Finset (Fin n) := fun m => Finset.univ.filter fun j : Fin n => m.testBit j
  let g : Fin (N + 3) → {s : Finset (Fin n) // s.card = k} := fun i =>
    ⟨S (L[i.1]'(by omega)), (hall _ (hmem i)).2⟩
  have hS : ∀ a b, a < 2 ^ n → b < 2 ^ n → S a = S b → a = b := by
    intro a b ha hb hab
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · have := congrArg (fun s => (⟨j, hj⟩ : Fin n) ∈ s) hab
      simpa [S] using this
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right two_pos (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right two_pos (by omega)))]
  have hdisj : ∀ a b, a &&& b = 0 → Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro j hja hjb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hja hjb
    have := Nat.testBit_land a b j
    rw [hab, hja, hjb] at this
    simp at this
  have hadj : ∀ a b (ha : a ∈ L) (hb : b ∈ L), a &&& b = 0 →
      (kneser n k).Adj ⟨S a, (hall a ha).2⟩ ⟨S b, (hall b hb).2⟩ := by
    intro a b ha hb hab
    simp only [kneser, fromRel_adj, ne_eq, Subtype.mk.injEq]
    refine ⟨fun h => ?_, Or.inl (hdisj a b hab)⟩
    have hab' := hS a b (hall a ha).1 (hall b hb).1 h
    subst hab'
    have hk : (S a).card = k := (hall a ha).2
    have hk0 : S a = ∅ := by simpa using hdisj a a hab
    rw [hk0, Finset.card_empty] at hk
    subst hk
    simp only [Nat.choose_zero_right] at hlen
    omega
  have hginj : Function.Injective g := by
    intro i j hij
    have h1 := congrArg Subtype.val hij
    have h2 := hS _ _ (hall _ (hmem i)).1 (hall _ (hmem j)).1 h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h2)
  have key : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a = b → L[a] = L[b] := by
    rintro _ _ _ _ rfl; rfl
  refine isHamiltonian_of_fin _ N g hginj ?_ ?_
  · rw [Fintype.card_finset_len, Fintype.card_fin, ← hlen, hN]
  · intro i
    refine hadj _ _ (hmem i) (hmem (i + 1)) ?_
    by_cases hi : i.1 + 1 < N + 3
    · have e : (i + 1).1 = i.1 + 1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hi]
      rw [key (i + 1).1 (i.1 + 1) (by omega) (by omega) e]
      exact List.isChain_iff_getElem.mp hchain i.1 (by omega)
    · have e1 : (i + 1).1 = 0 := by
        have : i.1 = N + 2 := by omega
        simp [Fin.val_add, this]
      have e2 : i.1 = L.length - 1 := by omega
      rw [key (i + 1).1 0 (by omega) (by omega) e1, key i.1 (L.length - 1) (by omega) (by omega) e2,
        ← List.getLast_eq_getElem]
      exact hclose


open Equiv

/-- Bridge: a permutation whose orbits are all of `α` (a single cycle) and which moves every vertex
to a neighbour gives a Hamiltonian cycle. -/
theorem isHamiltonian_of_perm {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (σ : Perm α) (hσ : ∀ x y, σ.SameCycle x y) (hadj : ∀ x, G.Adj x (σ x))
    (h3 : 3 ≤ Fintype.card α) : G.IsHamiltonian := by
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card α = N + 3 := ⟨Fintype.card α - 3, by omega⟩
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x0⟩ := hne
  have hsupp : ∀ y, y ∈ σ.support := fun y => Perm.mem_support.mpr (hadj y).ne.symm
  have hcyc : (σ.cycleOf x0).support = Finset.univ := by
    ext y; simp only [Finset.mem_univ, iff_true]
    exact Perm.mem_support_cycleOf_iff.mpr ⟨hσ x0 y, hsupp x0⟩
  have hcard : (σ.cycleOf x0).support.card = N + 3 := by rw [hcyc, Finset.card_univ, hN]
  let g : Fin (N + 3) → α := fun i => (σ ^ i.1) x0
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨i, hi, hiy⟩ := (hσ x0 y).exists_pow_eq_of_mem_support (hsupp x0)
    exact ⟨⟨i, hcard ▸ hi⟩, hiy⟩
  have hinj : Function.Injective g :=
    ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, by simp [hN]⟩).1
  refine isHamiltonian_of_fin G N g hinj hN fun i => ?_
  have key : g (i + 1) = σ (g i) := by
    simp only [g]
    rw [← Perm.mul_apply, ← pow_succ',
      ← Perm.pow_mod_card_support_cycleOf_self_apply σ (i.1 + 1) x0, hcard, Fin.val_add]
    simp
  rw [key]; exact hadj _

/-- Gluing: if `x` and `y` lie in different cycles of `σ`, then in `σ * swap x y` the cycle of `x`
contains `y` and every element formerly in the cycle of `x` or of `y`. -/
theorem sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (x y : α)
    (h : ¬ σ.SameCycle x y) (z : α) (hz : σ.SameCycle x z ∨ σ.SameCycle y z) :
    (σ * swap x y).SameCycle x z := by
  set τ := σ * swap x y with hτdef
  have hxy : x ≠ y := fun e => h (e ▸ Perm.SameCycle.refl σ x)
  have hτx : τ x = σ y := by simp [τ, swap_apply_left]
  have hτy : τ y = σ x := by simp [τ, swap_apply_right]
  have hτz : ∀ z, z ≠ x → z ≠ y → τ z = σ z := fun z h1 h2 => by
    simp [τ, swap_apply_of_ne_of_ne h1 h2]
  have step : ∀ z, τ.SameCycle x z → τ.SameCycle x (τ z) := fun z hz =>
    Perm.sameCycle_apply_right.mpr hz
  have hσy : τ.SameCycle x (σ y) := hτx ▸ step x (Perm.SameCycle.refl τ x)
  have orbY : ∀ i, τ.SameCycle x ((σ ^ (i + 1)) y) := by
    intro i
    induction i with
    | zero => simpa using hσy
    | succ i ih =>
      set z := (σ ^ (i + 1)) y with hzdef
      have hzx : z ≠ x := fun e =>
        h (Perm.SameCycle.symm ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩)
      rw [pow_succ', Perm.mul_apply, ← hzdef]
      by_cases hzy : z = y
      · rw [hzy]; exact hσy
      · rw [← hτz z hzx hzy]; exact step z ih
  have hyS : τ.SameCycle x y := by
    obtain ⟨i, hi, -, hiy⟩ := Perm.SameCycle.exists_pow_eq σ (Perm.SameCycle.refl σ y)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← hiy]; exact orbY j
  have hσx : τ.SameCycle x (σ x) := hτy ▸ step y hyS
  have orbX : ∀ i, τ.SameCycle x ((σ ^ (i + 1)) x) := by
    intro i
    induction i with
    | zero => simpa using hσx
    | succ i ih =>
      set z := (σ ^ (i + 1)) x with hzdef
      have hzy : z ≠ y := fun e => h ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩
      rw [pow_succ', Perm.mul_apply, ← hzdef]
      by_cases hzx : z = x
      · rw [hzx]; exact hσx
      · rw [← hτz z hzx hzy]; exact step z ih
  rcases hz with hz | hz
  · obtain ⟨i, hi, -, hiz⟩ := Perm.SameCycle.exists_pow_eq σ hz
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← hiz]; exact orbX j
  · obtain ⟨i, hi, -, hiz⟩ := Perm.SameCycle.exists_pow_eq σ hz
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← hiz]; exact orbY j

/-- Gluing never splits a cycle: `σ`-cycles stay inside `(σ * swap x y)`-cycles. -/
theorem sameCycle_mul_swap_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α)
    (x y : α) (h : ¬ σ.SameCycle x y) (a b : α) (hab : σ.SameCycle a b) :
    (σ * swap x y).SameCycle a b := by
  by_cases ha : σ.SameCycle x a ∨ σ.SameCycle y a
  · have h1 := sameCycle_mul_swap σ x y h a ha
    have h2 := sameCycle_mul_swap σ x y h b (ha.imp (·.trans hab) (·.trans hab))
    exact h1.symm.trans h2
  · simp only [not_or] at ha
    have hj : ∀ j : ℕ, ((σ * swap x y) ^ j) a = (σ ^ j) a := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hx : (σ ^ j) a ≠ x := fun e =>
          ha.1 (Perm.SameCycle.symm ⟨((j : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩)
        have hy : (σ ^ j) a ≠ y := fun e =>
          ha.2 (Perm.SameCycle.symm ⟨((j : ℕ) : ℤ), by rw [zpow_natCast]; exact e⟩)
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply, Perm.mul_apply,
          swap_apply_of_ne_of_ne hx hy]
    obtain ⟨i, -, -, hi⟩ := Perm.SameCycle.exists_pow_eq σ hab
    exact ⟨((i : ℕ) : ℤ), by rw [zpow_natCast, hj, hi]⟩

/-- Gluing a cycle factor along pairwise disjoint pairs. `σ` is a 2-factor (`z ~ σ z`); each pair
`(x, y)` comes with the cross edges `x ~ σ y`, `y ~ σ x` (a 4-cycle `x, σ x, y, σ y` or
`x, σ y, …`); if the cycles together with the pairs are connected, one cycle covers everything. -/
theorem glue {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    ∀ (ps : List (α × α)) (σ : Perm α), (∀ z, G.Adj z (σ z)) →
      (ps.flatMap fun p => [p.1, p.2]).Nodup →
      (∀ p ∈ ps, G.Adj p.1 (σ p.2) ∧ G.Adj p.2 (σ p.1)) →
      (∀ a b, Relation.EqvGen (fun u v => σ.SameCycle u v ∨ (u, v) ∈ ps) a b) →
      ∃ τ : Perm α, (∀ a b, τ.SameCycle a b) ∧ ∀ z, G.Adj z (τ z) := by
  intro ps
  induction ps with
  | nil =>
    intro σ hσ _ _ hconn
    refine ⟨σ, fun a b => ?_, hσ⟩
    induction hconn a b with
    | rel u v h => simpa using h
    | refl u => exact Perm.SameCycle.refl σ u
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  | cons p rest ih =>
    obtain ⟨x, y⟩ := p
    intro σ hσ hnd hcross hconn
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.mem_flatMap] at hnd
    obtain ⟨hx, hy, hnd⟩ := hnd
    have hxr : ∀ q ∈ rest, q.1 ≠ x ∧ q.2 ≠ x := fun q hq =>
      ⟨fun e => hx (Or.inr ⟨q, hq, by simp [e]⟩), fun e => hx (Or.inr ⟨q, hq, by simp [e]⟩)⟩
    have hyr : ∀ q ∈ rest, q.1 ≠ y ∧ q.2 ≠ y := fun q hq =>
      ⟨fun e => hy ⟨q, hq, by simp [e]⟩, fun e => hy ⟨q, hq, by simp [e]⟩⟩
    have hxy : x ≠ y := fun e => hx (Or.inl e)
    by_cases hs : σ.SameCycle x y
    · refine ih σ hσ hnd (fun q hq => hcross q (List.mem_cons_of_mem _ hq)) fun a b => ?_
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
    · set σ' := σ * swap x y with hσ'
      have hσ'x : σ' x = σ y := by simp [σ', swap_apply_left]
      have hσ'y : σ' y = σ x := by simp [σ', swap_apply_right]
      have hσ'z : ∀ z, z ≠ x → z ≠ y → σ' z = σ z := fun z h1 h2 => by
        simp [σ', swap_apply_of_ne_of_ne h1 h2]
      have hc := hcross (x, y) (List.mem_cons_self ..)
      refine ih σ' ?_ hnd ?_ ?_
      · intro z
        by_cases h1 : z = x
        · subst h1; rw [hσ'x]; exact hc.1
        by_cases h2 : z = y
        · subst h2; rw [hσ'y]; exact hc.2
        rw [hσ'z z h1 h2]; exact hσ z
      · intro q hq
        have := hcross q (List.mem_cons_of_mem _ hq)
        rw [hσ'z q.2 (hxr q hq).2 (hyr q hq).2, hσ'z q.1 (hxr q hq).1 (hyr q hq).1]
        exact this
      · intro a b
        induction hconn a b with
        | rel u v h =>
          rcases h with h | h
          · exact Relation.EqvGen.rel _ _
              (Or.inl (sameCycle_mul_swap_of_sameCycle σ x y hs u v h))
          · rcases List.mem_cons.mp h with h | h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact Relation.EqvGen.rel _ _
                (Or.inl (sameCycle_mul_swap σ _ _ hs _ (Or.inr (Perm.SameCycle.refl σ _))))
            · exact Relation.EqvGen.rel _ _ (Or.inr h)
        | refl u => exact Relation.EqvGen.refl u
        | symm u v _ ih => exact ih.symm
        | trans u v w _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- The gluing theorem in Hamiltonian form. -/
theorem isHamiltonian_of_glue {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (h3 : 3 ≤ Fintype.card α) (σ : Perm α) (hσ : ∀ z, G.Adj z (σ z)) (ps : List (α × α))
    (hnd : (ps.flatMap fun p => [p.1, p.2]).Nodup)
    (hcross : ∀ p ∈ ps, G.Adj p.1 (σ p.2) ∧ G.Adj p.2 (σ p.1))
    (hconn : ∀ a b, Relation.EqvGen (fun u v => σ.SameCycle u v ∨ (u, v) ∈ ps) a b) :
    G.IsHamiltonian := by
  obtain ⟨τ, hτ, hadj⟩ := glue G ps σ hσ hnd hcross hconn
  exact isHamiltonian_of_perm G τ hτ hadj h3


/-- Converse bridge: a Hamiltonian graph on at least three vertices has a cyclic permutation moving
every vertex to a neighbour. -/
theorem exists_perm_of_isHamiltonian {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hG : G.IsHamiltonian) (h3 : 3 ≤ Fintype.card α) :
    ∃ σ : Perm α, (∀ x y, σ.SameCycle x y) ∧ ∀ x, G.Adj x (σ x) := by
  obtain ⟨a, p, hp⟩ := hG (by omega)
  have hlen : p.length = Fintype.card α := hp.length_eq
  set N := Fintype.card α with hN
  let φ' : Fin N → α := fun i => p.getVert i.1
  have hinj : Function.Injective φ' := by
    intro i j hij
    have := hp.isCycle.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
    exact Fin.ext this
  have hbij : Function.Bijective φ' :=
    (Fintype.bijective_iff_injective_and_card φ').mpr ⟨hinj, by simp [hN]⟩
  let φ : Fin N ≃ α := Equiv.ofBijective φ' hbij
  let σ : Perm α := (φ.symm.trans (finRotate N)).trans φ
  have hσ : ∀ i : Fin N, σ (φ i) = φ (finRotate N i) := by intro i; simp [σ]
  have hrot : ∀ i : Fin N, (finRotate N i).1 = (i.1 + 1) % N := by
    intro i
    have : NeZero N := ⟨by omega⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega)]
  have hpow : ∀ j : ℕ, (σ ^ j) (φ ⟨0, by omega⟩) = φ ⟨j % N, Nat.mod_lt _ (by omega)⟩ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, hσ]
      congr 1; ext; rw [hrot]; simp [Nat.add_mod]
  have hall : ∀ y, σ.SameCycle (φ ⟨0, by omega⟩) y := by
    intro y
    obtain ⟨i, rfl⟩ := φ.surjective y
    refine ⟨((i.1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, hpow]; congr 1; ext; simp [Nat.mod_eq_of_lt i.2]
  refine ⟨σ, fun x y => (hall x).symm.trans (hall y), fun x => ?_⟩
  obtain ⟨i, rfl⟩ := φ.surjective x
  rw [hσ]
  have e := hrot i
  simp only [φ, Equiv.ofBijective_apply, φ']
  rw [e]
  by_cases hi : i.1 + 1 < N
  · rw [Nat.mod_eq_of_lt hi]; exact p.adj_getVert_succ (by omega)
  · have h0 : (i.1 + 1) % N = 0 := by rw [show i.1 + 1 = N by omega]; exact Nat.mod_self N
    rw [h0, Walk.getVert_zero]
    have h := p.adj_getVert_succ (i := i.1) (by omega)
    have h1 : p.getVert (i.1 + 1) = a := by
      rw [show i.1 + 1 = p.length by omega, Walk.getVert_length]
    rwa [h1] at h


/-- Two disjoint pairs of `k`-sets are related by a permutation of the ground set. -/
theorem exists_perm_map_pair (n k : ℕ) (a b u v : Finset (Fin n)) (ha : a.card = k)
    (hb : b.card = k) (hu : u.card = k) (hv : v.card = k) (hab : Disjoint a b)
    (huv : Disjoint u v) : ∃ π : Perm (Fin n), a.map π.toEmbedding = u ∧ b.map π.toEmbedding = v := by
  let c : Finset (Fin n) → Finset (Fin n) → Fin n → Fin 3 := fun s t i =>
    if i ∈ s then 0 else if i ∈ t then 1 else 2
  have hfib : ∀ (s t : Finset (Fin n)), s.card = k → t.card = k → Disjoint s t →
      ∀ j : Fin 3, Fintype.card {i // c s t i = j} =
        if j = 0 then k else if j = 1 then k else n - 2 * k := by
    intro s t hs ht hst j
    rw [Fintype.card_subtype]
    fin_cases j
    · have : Finset.univ.filter (fun i => c s t i = 0) = s := by
        ext i; by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [c, h1, h2]
      simp [this, hs]
    · have : Finset.univ.filter (fun i => c s t i = 1) = t := by
        ext i; by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [c, h1, h2]
        exact Finset.disjoint_left.mp hst h1 h2
      simp [this, ht]
    · have : Finset.univ.filter (fun i => c s t i = 2) = (s ∪ t)ᶜ := by
        ext i; by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [c, h1, h2]
      show (Finset.univ.filter fun i => c s t i = 2).card = n - 2 * k
      rw [this, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hst, hs, ht]
      omega
  have e : ∀ j : Fin 3, {i // c a b i = j} ≃ {i // c u v i = j} := fun j =>
    Fintype.equivOfCardEq (by rw [hfib a b ha hb hab, hfib u v hu hv huv])
  let π : Perm (Fin n) := Equiv.ofFiberEquiv e
  have hπ : ∀ i, c u v (π i) = c a b i := fun i => Equiv.ofFiberEquiv_map e i
  have h0 : ∀ (s t : Finset (Fin n)) i, i ∈ s ↔ c s t i = 0 := by
    intro s t i; by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [c, h1, h2]
  have h1 : ∀ (s t : Finset (Fin n)), Disjoint s t → ∀ i, i ∈ t ↔ c s t i = 1 := by
    intro s t hst i
    by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [c, h1, h2]
    exact Finset.disjoint_left.mp hst h1 h2
  refine ⟨π, ?_, ?_⟩
  · ext j
    rw [Finset.mem_map_equiv, h0 a b, h0 u v, ← hπ, Equiv.apply_symm_apply]
  · ext j
    rw [Finset.mem_map_equiv, h1 a b hab, h1 u v huv, ← hπ, Equiv.apply_symm_apply]


/-- A permutation of the ground set acts on `K(n, k)` by an automorphism. -/
theorem kneser_adj_map (n k : ℕ) (π : Perm (Fin n)) (x y : {s : Finset (Fin n) // s.card = k}) :
    (kneser n k).Adj ⟨x.1.map π.toEmbedding, by simp [x.2]⟩ ⟨y.1.map π.toEmbedding, by simp [y.2]⟩ ↔
      (kneser n k).Adj x y := by
  simp only [kneser, fromRel_adj, ne_eq, Subtype.mk.injEq, Finset.map_inj, Finset.disjoint_map]
  rw [Subtype.ext_iff]

/-- Kneser graphs are arc-transitive, so a Hamiltonian cycle can be routed through any arc. -/
theorem kneser_ham_through_arc (n k : ℕ) (hG : (kneser n k).IsHamiltonian)
    (h3 : 3 ≤ Fintype.card {s : Finset (Fin n) // s.card = k})
    (u v : {s : Finset (Fin n) // s.card = k}) (huv : (kneser n k).Adj u v) :
    ∃ σ : Perm {s : Finset (Fin n) // s.card = k}, (∀ x y, σ.SameCycle x y) ∧
      (∀ x, (kneser n k).Adj x (σ x)) ∧ σ u = v := by
  obtain ⟨σ0, hc, hadj⟩ := exists_perm_of_isHamiltonian _ hG h3
  have hdisj : ∀ x y : {s : Finset (Fin n) // s.card = k}, (kneser n k).Adj x y →
      Disjoint x.1 y.1 := by
    intro x y h
    simp only [kneser, fromRel_adj] at h
    rcases h.2 with h | h
    · exact h
    · exact h.symm
  obtain ⟨π, h1, h2⟩ := exists_perm_map_pair n k u.1 (σ0 u).1 u.1 v.1 u.2 (σ0 u).2 u.2 v.2
    (hdisj _ _ (hadj u)) (hdisj _ _ huv)
  let ψ : Perm {s : Finset (Fin n) // s.card = k} :=
    { toFun := fun s => ⟨s.1.map π.toEmbedding, by simp [s.2]⟩
      invFun := fun s => ⟨s.1.map π.symm.toEmbedding, by simp [s.2]⟩
      left_inv := fun s => by ext1; simp [Finset.map_map]
      right_inv := fun s => by ext1; simp [Finset.map_map] }
  have hψ : ∀ x y, (kneser n k).Adj (ψ x) (ψ y) ↔ (kneser n k).Adj x y :=
    fun x y => kneser_adj_map n k π x y
  have hψu : ψ u = u := Subtype.ext h1
  have hψu' : ψ⁻¹ u = u := by rw [Perm.inv_eq_iff_eq, hψu]
  refine ⟨ψ * σ0 * ψ⁻¹, fun x y => Perm.sameCycle_conj.mpr (hc _ _), fun x => ?_, ?_⟩
  · have := (hψ (ψ⁻¹ x) (σ0 (ψ⁻¹ x))).mpr (hadj _)
    simpa using this
  · simp only [Perm.mul_apply, hψu']
    exact Subtype.ext h2


/-! ## Part B of the G interface -/

/-- Hamiltonicity transfers along graph isomorphisms. -/
theorem isHamiltonian_of_iso {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) (hG : G.IsHamiltonian) :
    H.IsHamiltonian := by
  intro h
  obtain ⟨a, p, hp⟩ := hG (by rwa [Fintype.card_congr e.toEquiv])
  exact ⟨_, p.map e.toHom, hp.map e.bijective⟩

/-- Reversing a 2-factor on a union `S` of its cycles keeps a 2-factor with the same cycles. -/
theorem reverseOn {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (σ : Perm α)
    (hσ : ∀ z, G.Adj z (σ z)) (S : Finset α) (hS : ∀ z, z ∈ S ↔ σ z ∈ S) :
    ∃ τ : Perm α, (∀ z, z ∉ S → τ z = σ z) ∧ (∀ z, z ∈ S → τ (σ z) = z) ∧
      (∀ z, G.Adj z (τ z)) ∧ ∀ a b, τ.SameCycle a b ↔ σ.SameCycle a b := by
  have hS' : ∀ z, z ∈ S ↔ σ.symm z ∈ S := fun z => by
    rw [hS (σ.symm z), Equiv.apply_symm_apply]
  let τ : Perm α :=
    { toFun := fun z => if z ∈ S then σ.symm z else σ z
      invFun := fun z => if z ∈ S then σ z else σ.symm z
      left_inv := fun z => by
        by_cases hz : z ∈ S
        · simp [hz, (hS' z).mp hz]
        · have : σ z ∉ S := fun h => hz ((hS z).mpr h)
          simp [hz, this]
      right_inv := fun z => by
        by_cases hz : z ∈ S
        · simp [hz, (hS z).mp hz]
        · have : σ.symm z ∉ S := fun h => hz ((hS' z).mpr h)
          simp [hz, this] }
  have hτ : ∀ z, τ z = if z ∈ S then σ.symm z else σ z := fun z => rfl
  have hin : ∀ j : ℕ, ∀ a ∈ S, (τ ^ j) a = (σ⁻¹ ^ j) a ∧ (σ⁻¹ ^ j) a ∈ S := by
    intro j; induction j with
    | zero => intro a ha; simp [ha]
    | succ j ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a ha
      rw [pow_succ', Perm.mul_apply, h1, hτ, if_pos h2, pow_succ', Perm.mul_apply]
      exact ⟨rfl, (hS' _).mp h2⟩
  have hout : ∀ j : ℕ, ∀ a ∉ S, (τ ^ j) a = (σ ^ j) a ∧ (σ ^ j) a ∉ S := by
    intro j; induction j with
    | zero => intro a ha; simp [ha]
    | succ j ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := ih a ha
      rw [pow_succ', Perm.mul_apply, h1, hτ, if_neg h2, pow_succ', Perm.mul_apply]
      exact ⟨rfl, fun h => h2 ((hS _).mpr h)⟩
  refine ⟨τ, fun z hz => by rw [hτ, if_neg hz], fun z hz => ?_, fun z => ?_, fun a b => ?_⟩
  · rw [hτ, if_pos ((hS z).mp hz)]; simp
  · rw [hτ]; split_ifs
    · have := hσ (σ.symm z); rw [Equiv.apply_symm_apply] at this; exact this.symm
    · exact hσ z
  · constructor
    · intro h
      obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
      by_cases ha : a ∈ S
      · rw [(hin j a ha).1] at hj
        exact (Perm.sameCycle_inv.mp ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, hj]⟩)
      · rw [(hout j a ha).1] at hj
        exact ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, hj]⟩
    · intro h
      by_cases ha : a ∈ S
      · obtain ⟨j, hj⟩ := (Perm.sameCycle_inv.mpr h).exists_nat_pow_eq
        exact ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, (hin j a ha).1, hj]⟩
      · obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
        exact ⟨((j : ℕ) : ℤ), by rw [zpow_natCast, (hout j a ha).1, hj]⟩

/-- Parallel gluing ("inserting" the cycle of `y` into the cycle of `x`). -/
theorem glue_parallel {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (σ : Perm α)
    (hσ : ∀ z, G.Adj z (σ z)) (x y : α) (hxy : ¬ σ.SameCycle x y) (h1 : G.Adj x y)
    (h2 : G.Adj (σ x) (σ y)) :
    ∃ τ : Perm α, (∀ z, G.Adj z (τ z)) ∧ τ.SameCycle x y ∧
      (∀ a b, σ.SameCycle a b → τ.SameCycle a b) ∧
      (∀ z, ¬ σ.SameCycle y z → z ≠ x → τ z = σ z) := by
  classical
  let S := Finset.univ.filter fun z => σ.SameCycle y z
  have hS : ∀ z, z ∈ S ↔ σ z ∈ S := fun z => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Perm.sameCycle_apply_right.symm
  obtain ⟨ρ, hρout, hρin, hρadj, hρcyc⟩ := reverseOn G σ hσ S hS
  have hyS : y ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact Perm.SameCycle.refl σ y
  have hxS : x ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => hxy h.symm
  have hρσy : ρ (σ y) = y := hρin y hyS
  have hρx : ρ x = σ x := hρout x hxS
  have hns : ¬ ρ.SameCycle x (σ y) := by
    rw [hρcyc]; exact fun h => hxy (Perm.sameCycle_apply_right.mp h)
  have hxne : x ≠ σ y := fun e => hxS (e ▸ (hS y).mp hyS)
  refine ⟨ρ * swap x (σ y), fun z => ?_, ?_, fun a b hab => ?_, fun z hz hzx => ?_⟩
  · by_cases hz1 : z = x
    · subst hz1; simp [swap_apply_left, hρσy, h1]
    by_cases hz2 : z = σ y
    · subst hz2; simp only [Perm.mul_apply, swap_apply_right, hρx]; exact h2.symm
    · simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hz1 hz2]; exact hρadj z
  · exact sameCycle_mul_swap ρ x (σ y) hns y
      (Or.inr ((hρcyc _ _).mpr (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl σ y))))
  · exact sameCycle_mul_swap_of_sameCycle ρ x (σ y) hns a b ((hρcyc a b).mpr hab)
  · have hzS : z ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hz
    have hz2 : z ≠ σ y := fun e => hzS (e ▸ (hS y).mp hyS)
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hzx hz2]
    exact hρout z hzS

/-- The Kneser graph on the `a`-subsets of a ground set `S ⊆ Fin m` is `K(|S|, a)`. -/
theorem kneserOn_iso (m a : ℕ) (S : Finset (Fin m)) :
    Nonempty ((SimpleGraph.fromRel fun s t : {s : Finset (Fin m) // s ⊆ S ∧ s.card = a} =>
      Disjoint s.1 t.1) ≃g kneser S.card a) := by
  classical
  let e : S ≃ Fin S.card := S.equivFin
  let emb : Fin S.card ↪ Fin m := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hemb : ∀ i, emb i ∈ S := fun i => (e.symm i).2
  let φ : {s : Finset (Fin m) // s ⊆ S ∧ s.card = a} ≃ {t : Finset (Fin S.card) // t.card = a} :=
    { toFun := fun s => ⟨(s.1.subtype (· ∈ S)).map e.toEmbedding, by
        rw [Finset.card_map, Finset.card_subtype, Finset.filter_true_of_mem s.2.1, s.2.2]⟩
      invFun := fun t => ⟨t.1.map emb, fun z hz => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz; exact hemb i, by rw [Finset.card_map, t.2]⟩
      left_inv := fun s => by
        ext z
        simp only [Finset.mem_map, Finset.mem_subtype, emb, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨i, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
        · intro hz
          exact ⟨e ⟨z, s.2.1 hz⟩, ⟨⟨z, s.2.1 hz⟩, hz, rfl⟩, by simp⟩
      right_inv := fun t => by
        ext i
        simp only [Finset.mem_map, Finset.mem_subtype, emb, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨w, ⟨j, hj, hjw⟩, rfl⟩
          have : w = e.symm j := Subtype.ext hjw.symm
          subst this; simpa using hj
        · intro hi
          exact ⟨e.symm i, ⟨i, hi, rfl⟩, by simp⟩ }
  refine ⟨⟨φ, fun {s t} => ?_⟩⟩
  simp only [kneser, SimpleGraph.fromRel_adj, ne_eq, φ, Equiv.coe_fn_mk, Subtype.mk.injEq,
    Finset.disjoint_map]
  have hinj : ∀ u v : {s : Finset (Fin m) // s ⊆ S ∧ s.card = a},
      Disjoint (u.1.subtype (· ∈ S)) (v.1.subtype (· ∈ S)) ↔ Disjoint u.1 v.1 := by
    intro u v
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h z hu hv
      exact h (Finset.mem_subtype.mpr (show (⟨z, u.2.1 hu⟩ : S).1 ∈ u.1 from hu))
        (Finset.mem_subtype.mpr (show (⟨z, u.2.1 hu⟩ : S).1 ∈ v.1 from hv))
    · intro h w hu hv
      exact h (Finset.mem_subtype.mp hu) (Finset.mem_subtype.mp hv)
  rw [hinj s t, hinj t s]
  have hne : (s.1.subtype (· ∈ S)).map e.toEmbedding = (t.1.subtype (· ∈ S)).map e.toEmbedding ↔
      s = t := by
    exact ⟨fun h => φ.injective (Subtype.ext h), fun h => h ▸ rfl⟩
  rw [hne]

/-! ## Gluing along a flipping `2ℓ`-cycle ([MNW, Lemma 3]) -/

theorem zpow_mem_of_iff {α : Type*} (τ : Perm α) (U : Set α) (hU : ∀ z, z ∈ U ↔ τ z ∈ U) :
    ∀ (m : ℤ) (z : α), z ∈ U → (τ ^ m) z ∈ U := by
  intro m
  induction m using Int.induction_on with
  | zero => intro z hz; simpa using hz
  | succ m ih =>
    intro z hz; rw [zpow_add_one, Perm.mul_apply]; exact ih _ ((hU z).mp hz)
  | pred m ih =>
    intro z hz; rw [zpow_sub_one, Perm.mul_apply]
    exact ih _ ((hU _).mpr (by simpa using hz))

theorem not_sameCycle_of_iff {α : Type*} (τ : Perm α) (U : Set α) (hU : ∀ z, z ∈ U ↔ τ z ∈ U)
    {a b : α} (ha : a ∈ U) (hb : b ∉ U) : ¬ τ.SameCycle a b := by
  rintro ⟨m, hm⟩; exact hb (hm ▸ zpow_mem_of_iff τ U hU m a ha)

/-- Successive swaps `τ * swap q₀ q₁ * swap q₀ q₂ * ⋯` (invariant form). -/
theorem chain_glue {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (ρ : Perm α)
    (q0 : α) : ∀ (R : List α) (τ : Perm α) (qm : α) (U : Set α),
    (∀ z, z ≠ q0 → G.Adj z (τ z)) → τ q0 = ρ qm → qm ∈ U → q0 ∈ U →
    (∀ z, z ∈ U ↔ τ z ∈ U) → (∀ z, z ∈ U ↔ ρ z ∈ U) → (∀ z ∈ U, τ.SameCycle q0 z) →
    (∀ a b, ρ.SameCycle a b → τ.SameCycle a b) → (∀ z, z ∉ U → τ z = ρ z) →
    (∀ q ∈ R, q ∉ U) → R.Pairwise (fun a b => ¬ ρ.SameCycle a b) →
    (qm :: R).IsChain (fun a b => G.Adj b (ρ a)) →
    ∃ τ' : Perm α, (∀ z, z ≠ q0 → G.Adj z (τ' z)) ∧ τ' q0 = ρ ((qm :: R).getLast (by simp)) ∧
      (∀ z, (z ∈ U ∨ ∃ q ∈ R, ρ.SameCycle q z) → τ'.SameCycle q0 z) ∧
      (∀ a b, ρ.SameCycle a b → τ'.SameCycle a b) ∧
      (∀ z, z ≠ q0 → z ∉ R → τ' z = τ z) := by
  intro R
  induction R with
  | nil =>
    intro τ qm U h1 h2 _ _ _ _ h5 h6 _ _ _ _
    exact ⟨τ, h1, by simpa using h2, fun z hz => by simpa using h5 z (by simpa using hz), h6,
      fun _ _ _ => rfl⟩
  | cons q R ih =>
    intro τ qm U h1 h2 hqm hq0 hU hUρ h5 h6 h7 hR hpw hch
    rw [List.isChain_cons_cons] at hch
    rw [List.pairwise_cons] at hpw
    have hqU : q ∉ U := hR q (by simp)
    have hqq0 : q ≠ q0 := fun e => hqU (e ▸ hq0)
    have hns : ¬ τ.SameCycle q0 q := not_sameCycle_of_iff τ U hU hq0 hqU
    set τ' := τ * swap q0 q
    set U' : Set α := U ∪ {z | ρ.SameCycle q z}
    have hτ'0 : τ' q0 = ρ q := by simp [τ', swap_apply_left, h7 q hqU]
    have hτ'q : τ' q = ρ qm := by simp [τ', swap_apply_right, h2]
    have hτ'z : ∀ z, z ≠ q0 → z ≠ q → τ' z = τ z := fun z h1 h2 => by
      simp [τ', swap_apply_of_ne_of_ne h1 h2]
    have hρq : ∀ z, ρ.SameCycle q z ↔ ρ.SameCycle q (ρ z) := fun z =>
      Perm.sameCycle_apply_right.symm
    obtain ⟨τ'', r1, r2, r3, r4, r5⟩ := ih τ' q U'
      (fun z hz => by
        by_cases hzq : z = q
        · subst hzq; rw [hτ'q]; exact hch.1
        · rw [hτ'z z hz hzq]; exact h1 z hz)
      hτ'0 (Or.inr (Perm.SameCycle.refl _ _)) (Or.inl hq0)
      (fun z => by
        by_cases hz0 : z = q0
        · subst hz0; rw [hτ'0]
          exact ⟨fun _ => Or.inr (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)),
            fun _ => Or.inl hq0⟩
        by_cases hzq : z = q
        · subst hzq; rw [hτ'q]
          exact ⟨fun _ => Or.inl ((hUρ qm).mp hqm), fun _ => Or.inr (Perm.SameCycle.refl _ _)⟩
        rw [hτ'z z hz0 hzq]
        by_cases hzU : z ∈ U
        · exact ⟨fun _ => Or.inl ((hU z).mp hzU), fun _ => Or.inl hzU⟩
        · rw [h7 z hzU]
          have h' : ρ z ∉ U := fun h => hzU ((hUρ z).mpr h)
          simp only [U', Set.mem_union, Set.mem_setOf_eq]
          rw [← hρq z]; simp [hzU, h'])
      (fun z => by
        simp only [U', Set.mem_union, Set.mem_setOf_eq]
        rw [← hUρ z, ← hρq z])
      (fun z hz => by
        rcases hz with hz | hz
        · exact sameCycle_mul_swap τ q0 q hns z (Or.inl (h5 z hz))
        · exact sameCycle_mul_swap τ q0 q hns z (Or.inr (h6 _ _ hz)))
      (fun a b hab => sameCycle_mul_swap_of_sameCycle τ q0 q hns a b (h6 a b hab))
      (fun z hz => by
        simp only [U', Set.mem_union, Set.mem_setOf_eq, not_or] at hz
        have hz0 : z ≠ q0 := fun e => hz.1 (e ▸ hq0)
        have hzq : z ≠ q := fun e => hz.2 (e ▸ Perm.SameCycle.refl _ _)
        rw [hτ'z z hz0 hzq, h7 z hz.1])
      (fun q' hq' => by
        simp only [U', Set.mem_union, Set.mem_setOf_eq, not_or]
        exact ⟨hR q' (by simp [hq']), hpw.1 q' hq'⟩)
      hpw.2 hch.2
    refine ⟨τ'', r1, by simpa using r2, fun z hz => r3 z ?_, r4, fun z hz0 hzR => ?_⟩
    · rcases hz with hz | ⟨q', hq', hz⟩
      · exact Or.inl (Or.inl hz)
      · simp only [List.mem_cons] at hq'
        rcases hq' with rfl | hq'
        · exact Or.inl (Or.inr hz)
        · exact Or.inr ⟨q', hq', hz⟩
    · simp only [List.mem_cons, not_or] at hzR
      rw [r5 z hz0 hzR.2, hτ'z z hz0 hzR.1]

/-- Gluing `ℓ` cycles of a 2-factor along a flipping `2ℓ`-cycle
`(q₀, p₀, q₁, p₁, …, q_{ℓ-1}, p_{ℓ-1})`: each `{q_j, p_j}` is an edge of the factor (in either
direction), the `q_j` lie on distinct cycles, and `p_j ~ q_{j+1}`, `p_{ℓ-1} ~ q₀` in `G`. -/
theorem glue_flip {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (σ : Perm α)
    (hσ : ∀ z, G.Adj z (σ z)) (q0 p0 : α) (L : List (α × α))
    (hedge : ∀ e ∈ (q0, p0) :: L, σ e.1 = e.2 ∨ σ e.2 = e.1)
    (hdist : (((q0, p0) :: L).map Prod.fst).Pairwise (fun a b => ¬ σ.SameCycle a b))
    (hchain : ((q0, p0) :: L).IsChain (fun e f => G.Adj f.1 e.2))
    (hclose : G.Adj q0 (((q0, p0) :: L).getLast (by simp)).2) :
    ∃ τ : Perm α, (∀ z, G.Adj z (τ z)) ∧ (∀ e ∈ L, τ.SameCycle q0 e.1) ∧
      (∀ a b, σ.SameCycle a b → τ.SameCycle a b) ∧
      (∀ z, (∀ e ∈ (q0, p0) :: L, ¬ σ.SameCycle e.1 z) → τ z = σ z) ∧
      (∀ z, (∀ e ∈ (q0, p0) :: L, ¬ ((z = e.1 ∧ σ z = e.2) ∨ (z = e.2 ∧ σ z = e.1))) →
        τ z = σ z ∨ τ (σ z) = z) := by
  classical
  set M := (q0, p0) :: L with hMdef
  have hsymm : Std.Symm (fun a b : α => ¬ σ.SameCycle a b) := ⟨fun a b h h' => h h'.symm⟩
  have hnd : (M.map Prod.fst).Nodup :=
    hdist.imp fun {a b} h (e : a = b) => h (e ▸ Perm.SameCycle.refl σ a)
  have hinj : ∀ e ∈ M, ∀ f ∈ M, σ.SameCycle e.1 f.1 → e = f := by
    intro e he f hf h
    by_contra hne
    have h1 : e.1 ≠ f.1 := fun h1 => hne (List.inj_on_of_nodup_map hnd he hf h1)
    exact hdist.forall (List.mem_map_of_mem he) (List.mem_map_of_mem hf) h1 h
  -- reverse the cycles that are traversed backwards
  let S : Finset α := Finset.univ.filter fun z => ∃ e ∈ M, σ e.1 ≠ e.2 ∧ σ.SameCycle e.1 z
  have hS : ∀ z, z ∈ S ↔ σ z ∈ S := fun z => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, he, h1, Perm.sameCycle_apply_right.mpr h2⟩
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, he, h1, Perm.sameCycle_apply_right.mp h2⟩
  obtain ⟨ρ, hρout, hρin, hρadj, hρcyc⟩ := reverseOn G σ hσ S hS
  have hmemS : ∀ e ∈ M, e.1 ∈ S ↔ σ e.1 ≠ e.2 := by
    intro e he
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, h1, h2⟩
      have := hinj f hf e he h2; subst this; exact h1
    · intro h; exact ⟨e, he, h, Perm.SameCycle.refl _ _⟩
  have hρq : ∀ e ∈ M, ρ e.1 = e.2 := by
    intro e he
    by_cases h : σ e.1 = e.2
    · rw [hρout _ (fun hm => ((hmemS e he).mp hm) h), h]
    · have hs : σ e.2 = e.1 := (hedge e he).resolve_left h
      have h2 : e.2 ∈ S := by rw [hS, hs]; exact (hmemS e he).mpr h
      rw [← hs]; exact hρin _ h2
  have hdistρ : (M.map Prod.fst).Pairwise (fun a b => ¬ ρ.SameCycle a b) :=
    hdist.imp fun {a b} h h' => h ((hρcyc a b).mp h')
  rw [hMdef, List.map_cons, List.pairwise_cons] at hdistρ
  have hchρ : (q0 :: L.map Prod.fst).IsChain (fun a b => G.Adj b (ρ a)) := by
    have : (M.map Prod.fst).IsChain (fun a b => G.Adj b (ρ a)) := by
      rw [List.isChain_map]
      exact hchain.imp_of_mem_imp fun e f he _ h => by rw [hρq e he]; exact h
    simpa [M] using this
  obtain ⟨τ, r1, r2, r3, r4, r5⟩ := chain_glue G ρ q0 (L.map Prod.fst) ρ q0
    {z | ρ.SameCycle q0 z} (fun z _ => hρadj z) rfl (Perm.SameCycle.refl _ _)
    (Perm.SameCycle.refl _ _) (fun z => Perm.sameCycle_apply_right.symm)
    (fun z => Perm.sameCycle_apply_right.symm) (fun z hz => hz) (fun a b h => h)
    (fun z _ => rfl) (fun q hq => hdistρ.1 q hq) hdistρ.2 hchρ
  have hlast : ρ ((q0 :: L.map Prod.fst).getLast (by simp)) = (M.getLast (by simp)).2 := by
    have : (q0 :: L.map Prod.fst).getLast (by simp) = (M.getLast (by simp)).1 := by
      simp only [M]
      rw [← List.getLast_map (f := Prod.fst) (by simp)]; rfl
    rw [this]; exact hρq _ (List.getLast_mem _)
  refine ⟨τ, fun z => ?_, fun e he => ?_, fun a b h => r4 a b ((hρcyc a b).mpr h), fun z hz => ?_,
    fun z hz => ?_⟩
  · by_cases hz : z = q0
    · subst hz; rw [r2, hlast]; exact hclose
    · exact r1 z hz
  · exact r3 e.1 (Or.inr ⟨e.1, List.mem_map_of_mem he, Perm.SameCycle.refl _ _⟩)
  · -- outside the glued cycles nothing changes
    have hz0 : z ≠ q0 := fun h => hz (q0, p0) (by simp [M]) (h ▸ Perm.SameCycle.refl _ _)
    have hzL : z ∉ L.map Prod.fst := fun h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact hz e (by simp [M, he]) (Perm.SameCycle.refl _ _)
    have hzS : z ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro e he _ h; exact hz e he h
    rw [r5 z hz0 hzL, hρout z hzS]
  · -- every factor edge except the shared ones survives (possibly reversed)
    by_cases hzS : z ∈ S
    · right
      have hσz : σ z ∈ S := (hS z).mp hzS
      have hne : ∀ e ∈ M, σ z ≠ e.1 := by
        intro e he h
        have hb : σ e.1 ≠ e.2 := (hmemS e he).mp (h ▸ hσz)
        have hs : σ e.2 = e.1 := (hedge e he).resolve_left hb
        have : z = e.2 := σ.injective (hs ▸ h)
        exact hz e he (Or.inr ⟨this, h⟩)
      have h0 : σ z ≠ q0 := hne (q0, p0) (by simp [M])
      have hL : σ z ∉ L.map Prod.fst := fun h => by
        obtain ⟨e, he, h'⟩ := List.mem_map.mp h
        exact hne e (by simp [M, he]) h'.symm
      rw [r5 _ h0 hL]; exact hρin z hzS
    · left
      have hne : ∀ e ∈ M, z ≠ e.1 := by
        intro e he h
        have hf : σ e.1 = e.2 := by
          by_contra hb; exact hzS (h ▸ (hmemS e he).mpr hb)
        exact hz e he (Or.inl ⟨h, h ▸ hf⟩)
      have h0 : z ≠ q0 := hne (q0, p0) (by simp [M])
      have hL : z ∉ L.map Prod.fst := fun h => by
        obtain ⟨e, he, h'⟩ := List.mem_map.mp h
        exact hne e (by simp [M, he]) h'.symm
      rw [r5 _ h0 hL, hρout z hzS]

/-! ## Lemma 3 of [MNW]: a conflict-free spanning tree of flippable tuples gives a Hamilton cycle

Generic form: `σ` is a 2-factor whose cycles are labelled by `r : α → ι`; an "arc" is a tail `t`
(the edge `{t, σ t}`); a tuple is a list of tails on distinct cycles together with a flipping cycle. -/

theorem zpow_agree {α : Type*} (τ τ' : Perm α) (R : Set α) (hR : ∀ z, z ∈ R ↔ τ z ∈ R)
    (h : ∀ z ∈ R, τ' z = τ z) : ∀ (m : ℤ), ∀ a ∈ R, (τ' ^ m) a = (τ ^ m) a := by
  have hinv : ∀ z ∈ R, τ'⁻¹ z = τ⁻¹ z := by
    intro z hz
    have h1 : τ⁻¹ z ∈ R := (hR _).mpr (by simpa using hz)
    rw [Perm.inv_eq_iff_eq, h _ h1]; simp
  intro m
  induction m using Int.induction_on with
  | zero => intro a _; rfl
  | succ m ih =>
    intro a ha
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, h a ha, ih _ ((hR a).mp ha)]
  | pred m ih =>
    intro a ha
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, hinv a ha,
      ih _ ((hR _).mpr (by simpa using ha))]

theorem sameCycle_agree {α : Type*} (τ τ' : Perm α) (R : Set α) (hR : ∀ z, z ∈ R ↔ τ z ∈ R)
    (h : ∀ z ∈ R, τ' z = τ z) (a b : α) (ha : a ∈ R) : τ'.SameCycle a b ↔ τ.SameCycle a b := by
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [← zpow_agree τ τ' R hR h m a ha]; exact hm⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [zpow_agree τ τ' R hR h m a ha]; exact hm⟩

theorem inv_of_agree_compl {α : Type*} (τ τ' : Perm α) (R : Set α) (hR : ∀ z, z ∈ R ↔ τ z ∈ R)
    (h : ∀ z, z ∉ R → τ' z = τ z) : ∀ z, z ∈ R ↔ τ' z ∈ R := by
  intro z
  by_cases hz : z ∈ R
  · refine ⟨fun _ => ?_, fun _ => hz⟩
    by_contra hy
    have h1 : τ⁻¹ (τ' z) ∉ R := fun h' => hy (by simpa using (hR _).mp h')
    have h2 : τ' (τ⁻¹ (τ' z)) = τ' z := by rw [h _ h1]; simp
    have h3 := τ'.injective h2; rw [h3] at h1; exact h1 hz
  · rw [h z hz]; exact ⟨fun h' => absurd h' hz, fun h' => absurd ((hR z).mpr h') hz⟩

/-- An undirected edge of the 2-factor `τ`. -/
def PEdge {α : Type*} (τ : Perm α) (a b : α) : Prop := τ a = b ∨ τ b = a

/-- `{a, b}` is the factor edge `{t, σ t}`. -/
def IsArc {α : Type*} (σ : Perm α) (t a b : α) : Prop := (a = t ∧ b = σ t) ∨ (a = σ t ∧ b = t)

/-- A flippable tuple: tails `ts` of `σ`-arcs and a flipping cycle `(q₀, p₀, …)` through them. -/
def Flippable {α : Type*} (G : SimpleGraph α) (σ : Perm α) (ts : List α) : Prop :=
  ∃ (q0 p0 : α) (L : List (α × α)),
    List.Forall₂ (fun e t => IsArc σ t e.1 e.2) ((q0, p0) :: L) ts ∧
    ((q0, p0) :: L).IsChain (fun e f => G.Adj f.1 e.2) ∧
    G.Adj q0 (((q0, p0) :: L).getLast (by simp)).2

/-- Spanning trees of the flippability hypergraph ([MNW, Sec. 3]), with tuples as lists of tails. -/
inductive SpanTree {α ι : Type*} [DecidableEq ι] (r : α → ι) : Finset ι → List (List α) → Prop
  | single (x : ι) : SpanTree r {x} []
  | join (ts : List α) (parts : List (Finset ι × List (List α))) :
      (∀ p ∈ parts, SpanTree r p.1 p.2) →
      parts.Pairwise (fun p q => Disjoint p.1 q.1) →
      List.Forall₂ (fun t p => r t ∈ p.1) ts parts →
      SpanTree r (parts.foldr (fun p X => p.1 ∪ X) ∅) (ts :: parts.flatMap Prod.snd)

theorem IsArc.symm {α : Type*} {σ : Perm α} {t a b : α} (h : IsArc σ t a b) : IsArc σ t b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

theorem PEdge.symm {α : Type*} {τ : Perm α} {a b : α} (h : PEdge τ a b) : PEdge τ b a :=
  Or.symm h

theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil => by simp
  | _, _, .cons (a := a) (b := b) h hl => by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨a, by simp, h⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_exists_left hl c hc; exact ⟨a', by simp [ha'], h'⟩

theorem forall₂_exists_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil => by simp
  | _, _, .cons (a := a) (b := b) h hl => by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨b, by simp, h⟩
    · obtain ⟨b', hb', h'⟩ := forall₂_exists_right hl c hc; exact ⟨b', by simp [hb'], h'⟩

theorem forall₂_pairwise {α β : Type*} {R : α → β → Prop} {P : β → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₂.Pairwise P →
      l₁.Pairwise (fun a a' => ∃ b b', R a b ∧ R a' b' ∧ P b b')
  | _, _, .nil, _ => List.Pairwise.nil
  | _, _, .cons (a := a) (b := b) h hl, hp => by
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun a' ha' => ?_, forall₂_pairwise hl hp.2⟩
    obtain ⟨b', hb', h'⟩ := forall₂_exists_right hl a' ha'
    exact ⟨b, b', h, h', hp.1 b' hb'⟩

section Lemma3

variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]

/-- The statement proved for every spanning tree, by induction. -/
def GlueClaim (G : SimpleGraph α) (σ : Perm α) (r : α → ι) (X : Finset ι)
    (T : List (List α)) : Prop :=
  (∀ ts ∈ T, Flippable G σ ts) → T.flatten.Nodup →
  ∀ τ : Perm α, (∀ z, G.Adj z (τ z)) → (∀ a, r a ∈ X → ∀ b, τ.SameCycle a b ↔ r a = r b) →
  (∀ t ∈ T.flatten, PEdge τ t (σ t)) →
  ∃ τ' : Perm α, (∀ z, G.Adj z (τ' z)) ∧ (∀ a b, r a ∈ X → r b ∈ X → τ'.SameCycle a b) ∧
    (∀ z, r z ∉ X → τ' z = τ z) ∧ (∀ z, r z ∈ X ↔ r (τ' z) ∈ X) ∧
    (∀ a b, PEdge τ a b → (∀ t ∈ T.flatten, ¬ IsArc σ t a b) → PEdge τ' a b)

theorem mem_foldr_union (parts : List (Finset ι × List (List α))) (i : ι) :
    i ∈ parts.foldr (fun p X => p.1 ∪ X) ∅ ↔ ∃ p ∈ parts, i ∈ p.1 := by
  induction parts with
  | nil => simp
  | cons q qs ih => simp [ih]

theorem spanTree_tails {r : α → ι} {X : Finset ι} {T : List (List α)} (h : SpanTree r X T) :
    ∀ t ∈ T.flatten, r t ∈ X := by
  induction h with
  | single x => simp
  | join ts parts _ _ hf ih =>
    intro t ht
    rw [mem_foldr_union]
    simp only [List.flatten_cons, List.mem_append, List.mem_flatten, List.mem_flatMap] at ht
    rcases ht with ht | ⟨l, ⟨p, hp, hl⟩, ht⟩
    · obtain ⟨p, hp, h⟩ := forall₂_exists_right hf t ht; exact ⟨p, hp, h⟩
    · exact ⟨p, hp, ih p hp t (List.mem_flatten.mpr ⟨l, hl, ht⟩)⟩

/-- Regions of disjoint label sets are disjoint; a region given by `H1` is invariant. -/
theorem inv_of_H1 (τ : Perm α) (r : α → ι) (X : Finset ι)
    (h : ∀ a, r a ∈ X → ∀ b, τ.SameCycle a b ↔ r a = r b) : ∀ z, r z ∈ X ↔ r (τ z) ∈ X := by
  intro z
  constructor
  · intro hz
    have := (h z hz (τ z)).mp (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _))
    rw [← this]; exact hz
  · intro hz
    have := (h (τ z) hz z).mp (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl _ _))
    rw [this] at hz; exact hz

theorem process_parts (G : SimpleGraph α) (σ : Perm α) (r : α → ι) (hr : ∀ z, r (σ z) = r z) :
    ∀ (ps : List (Finset ι × List (List α))), (∀ p ∈ ps, GlueClaim G σ r p.1 p.2) →
    (∀ p ∈ ps, ∀ t ∈ p.2.flatten, r t ∈ p.1) →
    ps.Pairwise (fun p q => Disjoint p.1 q.1) →
    (∀ p ∈ ps, ∀ ts ∈ p.2, Flippable G σ ts) → (∀ p ∈ ps, p.2.flatten.Nodup) →
    ∀ τ : Perm α, (∀ z, G.Adj z (τ z)) →
    (∀ p ∈ ps, ∀ a, r a ∈ p.1 → ∀ b, τ.SameCycle a b ↔ r a = r b) →
    (∀ p ∈ ps, ∀ t ∈ p.2.flatten, PEdge τ t (σ t)) →
    ∃ τ' : Perm α, (∀ z, G.Adj z (τ' z)) ∧
      (∀ p ∈ ps, ∀ a b, r a ∈ p.1 → r b ∈ p.1 → τ'.SameCycle a b) ∧
      (∀ p ∈ ps, ∀ z, r z ∈ p.1 ↔ r (τ' z) ∈ p.1) ∧
      (∀ z, (∀ p ∈ ps, r z ∉ p.1) → τ' z = τ z) ∧
      (∀ a b, PEdge τ a b → (∀ p ∈ ps, ∀ t ∈ p.2.flatten, ¬ IsArc σ t a b) → PEdge τ' a b) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _ _ _ τ hτ _ _
    exact ⟨τ, hτ, by simp, by simp, fun _ _ => rfl, fun _ _ h _ => h⟩
  | cons p ps ih =>
    intro hIH htl hdisj hfl hnd τ hτ hH1 hH2
    rw [List.pairwise_cons] at hdisj
    obtain ⟨τ1, a1, b1, c1, d1, e1⟩ := hIH p (by simp) (hfl p (by simp)) (hnd p (by simp)) τ hτ
      (hH1 p (by simp)) (hH2 p (by simp))
    -- the other parts are untouched
    have hout : ∀ q ∈ ps, ∀ z, r z ∈ q.1 → r z ∉ p.1 := fun q hq z hz hp =>
      Finset.disjoint_left.mp (hdisj.1 q hq) hp hz
    obtain ⟨τ2, a2, b2, c2, d2, e2⟩ := ih (fun q hq => hIH q (by simp [hq]))
      (fun q hq => htl q (by simp [hq])) hdisj.2 (fun q hq => hfl q (by simp [hq]))
      (fun q hq => hnd q (by simp [hq])) τ1 a1
      (fun q hq a ha b => by
        rw [sameCycle_agree τ τ1 {z | r z ∈ q.1}
          (inv_of_H1 τ r q.1 (hH1 q (by simp [hq])))
          (fun z hz => c1 z (hout q hq z hz)) a b ha]
        exact hH1 q (by simp [hq]) a ha b)
      (fun q hq t ht => by
        have h1 := htl q (by simp [hq]) t ht
        have h2 : r (σ t) ∈ q.1 := by rw [hr]; exact h1
        have := hH2 q (by simp [hq]) t ht
        rw [PEdge, c1 t (hout q hq t h1), c1 (σ t) (hout q hq _ h2)]; exact this)
    have hp2 : ∀ z, r z ∈ p.1 → τ2 z = τ1 z := fun z hz =>
      d2 z (fun q hq hq' => hout q hq z hq' hz)
    refine ⟨τ2, a2, fun q hq a b ha hb => ?_, fun q hq z => ?_, fun z hz => ?_, fun a b h hn => ?_⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [sameCycle_agree τ1 τ2 {z | r z ∈ q.1} d1 hp2 a b ha]; exact b1 a b ha hb
      · exact b2 q hq a b ha hb
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · by_cases hz : r z ∈ q.1
        · rw [hp2 z hz]; exact d1 z
        · refine ⟨fun h => absurd h hz, fun h => ?_⟩
          by_cases hz' : ∃ q' ∈ ps, r z ∈ q'.1
          · obtain ⟨q', hq', hz'⟩ := hz'
            exact absurd h (hout q' hq' _ ((c2 q' hq' z).mp hz'))
          · push_neg at hz'
            rw [d2 z hz'] at h; exact absurd ((d1 z).mpr h) hz
      · exact c2 q hq z
    · rw [d2 z (fun q hq => hz q (by simp [hq])), c1 z (hz p (by simp))]
    · exact e2 a b (e1 a b h (fun t ht => hn p (by simp) t ht))
        (fun q hq t ht => hn q (by simp [hq]) t ht)

theorem arc_ne_of_ne (σ : Perm α) (hσ2 : ∀ z, σ (σ z) ≠ z) {t t' : α} (h : t ≠ t') :
    ¬ IsArc σ t' t (σ t) := by
  rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
  · exact h h1
  · exact hσ2 t' (by rw [← h1, ← h2])

theorem forall₂_mem {β γ : Type*} {R : β → γ → Prop} :
    ∀ {l₁ : List β} {l₂ : List γ}, List.Forall₂ R l₁ l₂ →
      List.Forall₂ (fun a b => R a b ∧ b ∈ l₂) l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons h hl => .cons ⟨h, by simp⟩ ((forall₂_mem hl).imp fun _ _ h' => ⟨h'.1, by simp [h'.2]⟩)

theorem flatten_flatMap_snd (parts : List (Finset ι × List (List α))) :
    (parts.flatMap Prod.snd).flatten = parts.flatMap (fun p => p.2.flatten) := by
  induction parts with
  | nil => rfl
  | cons p ps ih => simp [List.flatMap_cons, List.flatten_append, ih]

theorem spanTree_claim (G : SimpleGraph α) (σ : Perm α) (r : α → ι) (hr : ∀ z, r (σ z) = r z)
    (hσ2 : ∀ z, σ (σ z) ≠ z) {X : Finset ι} {T : List (List α)} (h : SpanTree r X T) :
    GlueClaim G σ r X T := by
  induction h with
  | single x =>
    intro _ _ τ hτ hH1 _
    refine ⟨τ, hτ, fun a b ha hb => ?_, fun _ _ => rfl, inv_of_H1 τ r {x} hH1, fun _ _ h _ => h⟩
    simp only [Finset.mem_singleton] at ha hb
    exact (hH1 a (by simp [ha]) b).mpr (ha.trans hb.symm)
  | join ts parts hparts hpw hf ih =>
    intro hflip hnd τ hτ hH1 hH2
    set X := parts.foldr (fun p X => p.1 ∪ X) ∅ with hX
    have hmemX : ∀ i, i ∈ X ↔ ∃ p ∈ parts, i ∈ p.1 := mem_foldr_union parts
    have htl : ∀ p ∈ parts, ∀ t ∈ p.2.flatten, r t ∈ p.1 := fun p hp => spanTree_tails (hparts p hp)
    simp only [List.flatten_cons] at hnd hH2
    rw [List.nodup_append] at hnd
    have hnd2 := hnd.2.1
    rw [flatten_flatMap_snd, List.nodup_flatMap] at hnd2
    have hpart_tail : ∀ p ∈ parts, ∀ t ∈ p.2.flatten, t ∈ (parts.flatMap Prod.snd).flatten := by
      intro p hp t ht; rw [flatten_flatMap_snd]; exact List.mem_flatMap.mpr ⟨p, hp, ht⟩
    obtain ⟨τ1, a1, b1, c1, d1, e1⟩ := process_parts G σ r hr parts
      (fun p hp => ih p hp) htl hpw
      (fun p hp ts' hts' => hflip ts' (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, hts'⟩)))
      (fun p hp => hnd2.1 p hp) τ hτ
      (fun p hp a ha b => hH1 a ((hmemX _).mpr ⟨p, hp, ha⟩) b)
      (fun p hp t ht => hH2 t (List.mem_append_right _ (hpart_tail p hp t ht)))
    -- the flipping cycle of `ts`
    obtain ⟨q0, p0, L, hF, hch, hcl⟩ := hflip ts (by simp)
    set M := (q0, p0) :: L with hM
    have hregM : ∀ e ∈ M, ∃ t ∈ ts, IsArc σ t e.1 e.2 := fun e he => forall₂_exists_right hF e he
    have hr1 : ∀ (t : α) (e : α × α), IsArc σ t e.1 e.2 → r e.1 = r t := by
      rintro t e (⟨h1, _⟩ | ⟨h1, _⟩) <;> simp [h1, hr]
    -- the arcs of `ts` survive the gluing of the parts
    have hkeep : ∀ t ∈ ts, PEdge τ1 t (σ t) := by
      intro t ht
      refine e1 t (σ t) (hH2 t (List.mem_append_left _ ht)) (fun p hp t' ht' => ?_)
      exact arc_ne_of_ne σ hσ2 (hnd.2.2 t ht t' (hpart_tail p hp t' ht'))
    have hedge : ∀ e ∈ M, τ1 e.1 = e.2 ∨ τ1 e.2 = e.1 := by
      intro e he
      obtain ⟨t, ht, ha⟩ := hregM e he
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hkeep t ht
      · exact (hkeep t ht).symm
    -- pieces of `ts` are in distinct parts, hence on distinct cycles of `τ1`
    have hf' : List.Forall₂ (fun t p => r t ∈ p.1 ∧ p ∈ parts) ts parts := forall₂_mem hf
    have hpw1 := forall₂_pairwise hf' hpw
    have hpw2 := forall₂_pairwise hF hpw1
    have hdist : (M.map Prod.fst).Pairwise (fun a b => ¬ τ1.SameCycle a b) := by
      rw [List.pairwise_map]
      refine hpw2.imp fun {e f} ⟨t, t', ht, ht', p, q, ⟨hp, hpm⟩, ⟨hq, _⟩, hd⟩ => ?_
      have he : r e.1 ∈ p.1 := by rw [hr1 t e ht]; exact hp
      have hf2 : r f.1 ∉ p.1 := fun h' =>
        Finset.disjoint_left.mp hd h' (by rw [hr1 t' f ht']; exact hq)
      exact not_sameCycle_of_iff τ1 {z | r z ∈ p.1} (c1 p hpm) he hf2
    obtain ⟨τ2, g1, g2, g3, g4, g5⟩ := glue_flip G τ1 a1 q0 p0 L hedge hdist hch hcl
    -- the region of `X` is invariant
    have hinvX : ∀ z, r z ∈ X ↔ r (τ z) ∈ X := inv_of_H1 τ r X hH1
    have hτ1out : ∀ z, r z ∉ X → τ1 z = τ z := fun z hz =>
      d1 z (fun p hp h' => hz ((hmemX _).mpr ⟨p, hp, h'⟩))
    have hinvX1 : ∀ z, r z ∈ X ↔ r (τ1 z) ∈ X :=
      inv_of_agree_compl τ τ1 {z | r z ∈ X} hinvX hτ1out
    have hτ2out : ∀ z, r z ∉ X → τ2 z = τ1 z := by
      intro z hz
      apply g4
      intro e he hs
      obtain ⟨t, ht, ha⟩ := hregM e he
      obtain ⟨p, hp, hpt⟩ := forall₂_exists_right hf t ht
      have : r e.1 ∈ X := (hmemX _).mpr ⟨p, hp, by rw [hr1 t e ha]; exact hpt⟩
      exact not_sameCycle_of_iff τ1 {z | r z ∈ X} hinvX1 this hz hs
    have hq0 : ∀ a, r a ∈ X → τ2.SameCycle q0 a := by
      intro a ha
      obtain ⟨p, hp, hap⟩ := (hmemX _).mp ha
      obtain ⟨t, ht, htp⟩ := forall₂_exists_left hf p hp
      obtain ⟨e, he, hte⟩ := forall₂_exists_left hF t ht
      have hep : r e.1 ∈ p.1 := by rw [hr1 t e hte]; exact htp
      have h1 : τ2.SameCycle e.1 a := g3 _ _ (b1 p hp e.1 a hep hap)
      have h2 : τ2.SameCycle q0 e.1 := by
        rw [hM, List.mem_cons] at he
        rcases he with rfl | he
        · exact Perm.SameCycle.refl _ _
        · exact g2 e he
      exact h2.trans h1
    refine ⟨τ2, g1, fun a b ha hb => (hq0 a ha).symm.trans (hq0 b hb),
      fun z hz => by rw [hτ2out z hz, hτ1out z hz],
      inv_of_agree_compl τ1 τ2 {z | r z ∈ X} hinvX1 hτ2out, fun a b hab hn => ?_⟩
    simp only [List.flatten_cons, List.mem_append] at hn
    have hab1 : PEdge τ1 a b := e1 a b hab (fun p hp t ht => hn t (Or.inr (hpart_tail p hp t ht)))
    have hnotM : ∀ z w, (z = a ∧ w = b) ∨ (z = b ∧ w = a) →
        ∀ e ∈ M, ¬ ((z = e.1 ∧ w = e.2) ∨ (z = e.2 ∧ w = e.1)) := by
      rintro z w hzw e he hze
      obtain ⟨t, ht, ha⟩ := hregM e he
      apply hn t (Or.inl ht)
      rcases hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hze with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ha
      · rw [h1, h2]; exact ha.symm
      · rw [h1, h2]; exact ha.symm
      · rw [h1, h2]; exact ha
    rcases hab1 with h | h
    · rcases g5 a (fun e he => by rw [h]; exact hnotM a b (Or.inl ⟨rfl, rfl⟩) e he) with h' | h'
      · left; rw [h', h]
      · right; rw [h] at h'; exact h'
    · rcases g5 b (fun e he => by rw [h]; exact hnotM b a (Or.inr ⟨rfl, rfl⟩) e he) with h' | h'
      · right; rw [h', h]
      · left; rw [h] at h'; exact h'

/-- Lemma 3 of [MNW] (generic form): a spanning tree of flippable tuples whose tails are pairwise
distinct glues the 2-factor into a Hamilton cycle. -/
theorem isHamiltonian_of_spanTree (G : SimpleGraph α) (σ : Perm α) (hσ : ∀ z, G.Adj z (σ z))
    (h3 : 3 ≤ Fintype.card α) (r : α → ι) (hr : ∀ a b, σ.SameCycle a b ↔ r a = r b)
    (hσ2 : ∀ z, σ (σ z) ≠ z) (X : Finset ι) (hX : ∀ a, r a ∈ X) (T : List (List α))
    (hT : SpanTree r X T) (hfl : ∀ ts ∈ T, Flippable G σ ts) (hnd : T.flatten.Nodup) :
    G.IsHamiltonian := by
  have hrσ : ∀ z, r (σ z) = r z := fun z =>
    ((hr z (σ z)).mp (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _))).symm
  obtain ⟨τ, h1, h2, -, -, -⟩ := spanTree_claim G σ r hrσ hσ2 hT hfl hnd σ hσ
    (fun a _ b => hr a b) (fun t _ => Or.inl rfl)
  exact isHamiltonian_of_perm G τ (fun a b => h2 a b (hX a) (hX b)) h1 h3

end Lemma3

end KneserDev
