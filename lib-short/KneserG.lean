import Mathlib
namespace KneserDev
def kneser (n k : ℕ) : SimpleGraph {s : Finset (Fin n) // s.card = k} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1
open SimpleGraph
theorem isHamiltonian_of_list {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (u : α) (l : List α) (hnd : (u :: l).Nodup) (hall : ∀ x, x ∈ u :: l)
    (hchain : (u :: l).IsChain G.Adj) (hlen : 2 ≤ l.length)
    (hclose : G.Adj ((u :: l).getLast (List.cons_ne_nil u l)) u) : G.IsHamiltonian := by
  intro _
  let q : G.Walk u ((u :: l).getLast (List.cons_ne_nil u l)) :=
    Walk.ofSupport (u :: l) (List.cons_ne_nil u l) hchain
  have hqs : q.support = u :: l := Walk.support_ofSupport _ _
  have hql : q.length = l.length := by grind
  have hqp : q.IsPath := Walk.isPath_def _ |>.mpr (by rw [hqs]; exact hnd)
  have hcard : Fintype.card α = l.length + 1 := by
    have h1 : (u :: l).toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr (by simpa using hall)
    have h2 := List.toFinset_card_of_nodup hnd
    grind
  refine ⟨_, Walk.cons hclose q, ?_⟩
  simp_all [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, hql, hcard, Walk.isCycle_iff_isPath_tail_and_le_length, Walk.tail_cons]
theorem isHamiltonian_of_fin {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (N : ℕ) (g : Fin (N + 3) → α) (hinj : Function.Injective g)
    (hcard : Fintype.card α = N + 3) (hadj : ∀ i : Fin (N + 3), G.Adj (g i) (g (i + 1))) :
    G.IsHamiltonian := by
  have hL : List.ofFn g = g 0 :: List.ofFn (fun i : Fin (N + 2) => g i.succ) := List.ofFn_succ
  refine isHamiltonian_of_list G (g 0) _ (hL ▸ List.nodup_ofFn.mpr hinj) (fun x => ?_) ?_ (by simp) ?_
  · rw [← hL, List.mem_ofFn]
    exact ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [hcard]⟩).2 x
  · rw [← hL, List.isChain_ofFn]
    intro i hi
    convert hadj ⟨i, by omega⟩ using 2
    ext; simp [Fin.val_add, Nat.mod_eq_of_lt hi]
  · convert hadj (Fin.last (N + 2)) using 1
    · grind
    simp
open Equiv
theorem isHamiltonian_of_perm {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (σ : Perm α) (hσ : ∀ x y, σ.SameCycle x y) (hadj : ∀ x, G.Adj x (σ x))
    (h3 : 3 ≤ Fintype.card α) : G.IsHamiltonian := by
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card α = N + 3 := ⟨_, (Nat.sub_add_cancel h3).symm⟩
  obtain ⟨x0⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hsupp : ∀ y, y ∈ σ.support := fun y => Perm.mem_support.mpr (hadj y).ne.symm
  have hcard : (σ.cycleOf x0).support.card = N + 3 := by
    rw [← hN, ← Finset.card_univ]; congr; ext y; simpa using Perm.mem_support_cycleOf_iff.2 ⟨hσ x0 y, hsupp x0⟩
  refine isHamiltonian_of_fin G N (fun i => (σ ^ i.1) x0) ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun y => ?_, by simp [hN]⟩).1 hN fun i => ?_
  · obtain ⟨i, hi, hiy⟩ := (hσ x0 y).exists_pow_eq_of_mem_support (hsupp x0)
    exact ⟨⟨i, hcard ▸ hi⟩, hiy⟩
  · have := Perm.pow_mod_card_support_cycleOf_self_apply σ (i.1 + 1) x0
    simp_all [hcard, Fin.val_add, this, pow_succ']
theorem sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (x y : α)
    (h : ¬ σ.SameCycle x y) (z : α) (hz : σ.SameCycle x z ∨ σ.SameCycle y z) :
    (σ * swap x y).SameCycle x z := by
  set τ := σ * swap x y
  have orb : ∀ w, (w = x ∨ w = y) → τ.SameCycle x (σ w) → ∀ i, τ.SameCycle x ((σ ^ (i + 1)) w) := by
    intro w hw hσw i
    induction i with
    | zero => simpa using hσw
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hzw : (σ ^ (i + 1)) w = w
      · rwa [hzw]
      · have h1 : (σ ^ (i + 1)) w ≠ x := by
          rintro e; rcases hw with rfl | rfl
          · exact hzw e
          · exact h (.symm ⟨(i + 1 : ℕ), by rw [zpow_natCast]; exact e⟩)
        have h2 : (σ ^ (i + 1)) w ≠ y := by
          rintro e; rcases hw with rfl | rfl
          · exact h ⟨(i + 1 : ℕ), by rw [zpow_natCast]; exact e⟩
          · exact hzw e
        simpa [τ, swap_apply_of_ne_of_ne h1 h2] using Perm.sameCycle_apply_right.mpr ih
  have hp : ∀ w, (w = x ∨ w = y) → τ.SameCycle x (σ w) → ∀ v, σ.SameCycle w v → τ.SameCycle x v := by
    intro w hw hσw v hv
    obtain ⟨i, hi, -, rfl⟩ := hv.exists_pow_eq
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact orb w hw hσw j
  have hyS := hp y (.inr rfl) ⟨1, by simp [τ]⟩ y (.refl _ _)
  rcases hz with hz | hz
  · exact hp x (.inl rfl) (hyS.trans ⟨1, by simp [τ]⟩) z hz
  · exact hp y (.inr rfl) ⟨1, by simp [τ]⟩ z hz
theorem sameCycle_mul_swap_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α)
    (x y : α) (h : ¬ σ.SameCycle x y) (a b : α) (hab : σ.SameCycle a b) :
    (σ * swap x y).SameCycle a b := by
  by_cases ha : σ.SameCycle x a ∨ σ.SameCycle y a
  · exact (sameCycle_mul_swap σ x y h a ha).symm.trans (sameCycle_mul_swap σ x y h b (ha.imp (·.trans hab) (·.trans hab)))
  · have hj : ∀ j : ℕ, ((σ * swap x y) ^ j) a = (σ ^ j) a := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply, Perm.mul_apply,
          swap_apply_of_ne_of_ne (fun e => ha (.inl (.symm ⟨j, by simpa using e⟩))) (fun e => ha (.inr (.symm ⟨j, by simpa using e⟩)))]
    obtain ⟨i, -, -, hi⟩ := hab.exists_pow_eq
    exact ⟨i, by simp [hj, hi]⟩
theorem reverseOn {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (σ : Perm α)
    (hσ : ∀ z, G.Adj z (σ z)) (S : Finset α) (hS : ∀ z, z ∈ S ↔ σ z ∈ S) :
    ∃ τ : Perm α, (∀ z, z ∉ S → τ z = σ z) ∧ (∀ z, z ∈ S → τ (σ z) = z) ∧
      (∀ z, G.Adj z (τ z)) ∧ ∀ a b, τ.SameCycle a b ↔ σ.SameCycle a b := by
  have hS' : ∀ z, z ∈ S ↔ σ.symm z ∈ S := fun z => by
    rw [hS (σ.symm z), Equiv.apply_symm_apply]
  let τ : Perm α :=
    { toFun := fun z => if z ∈ S then σ.symm z else σ z
      invFun := fun z => if z ∈ S then σ z else σ.symm z
      left_inv := fun z => by by_cases hz : z ∈ S <;> simp [hz, ← hS', ← hS]
      right_inv := fun z => by by_cases hz : z ∈ S <;> simp [hz, ← hS', ← hS] }
  have hτ : ∀ z, τ z = if z ∈ S then σ.symm z else σ z := fun z => rfl
  have key : ∀ f g : Perm α, (∀ z, g.SameCycle z (f z)) → ∀ a b, f.SameCycle a b → g.SameCycle a b := by
    intro f g hfg a b h
    obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction j with
    | zero => exact .refl _ _
    | succ j ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (hfg _)
  refine ⟨τ, fun z hz => if_neg hz, fun z hz => by simp [hτ, (hS z).mp hz], fun z => ?_, fun a b => ⟨key τ σ (fun z => ?_) a b, key σ τ (fun z => ?_) a b⟩⟩
  · rw [hτ]; split_ifs
    · simpa using (hσ (σ.symm z)).symm
    · exact hσ z
  · rw [hτ]; split_ifs
    · exact ⟨-1, by simp [Perm.inv_def]⟩
    · exact ⟨1, by simp⟩
  · by_cases hz : z ∈ S
    · exact Perm.SameCycle.symm ⟨1, by simp [hτ, (hS z).1 hz]⟩
    · exact ⟨1, by simp [hτ, hz]⟩
def PEdge {α : Type*} (τ : Perm α) (a b : α) : Prop := τ a = b ∨ τ b = a
def IsArc {α : Type*} (σ : Perm α) (t a b : α) : Prop := (a = t ∧ b = σ t) ∨ (a = σ t ∧ b = t)
theorem IsArc.symm {α : Type*} {σ : Perm α} {t a b : α} (h : IsArc σ t a b) : IsArc σ t b a := by unfold IsArc at *; tauto
theorem PEdge.symm {α : Type*} {τ : Perm α} {a b : α} (h : PEdge τ a b) : PEdge τ b a :=
  Or.symm h
end KneserDev
