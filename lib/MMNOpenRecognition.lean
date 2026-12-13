import MMNOpenCut
import MMNSlowCandidates

/-! An open mountain is an actual rightmost glider, at every positive speed.
This supplies the entire membership part of the advancing branch. -/
namespace MMN.Flip
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem OpenBlock.length_lt {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) : 2*a < n := by
  have hb : Bump x a st := ⟨h.1,h.2.1⟩
  have hm : ∀ j < 2*a, st+(j : Fin n) ∈ x ∨ st+(j : Fin n) ∈ fac x := by
    intro j hj
    by_cases hj' : j < a
    · exact Or.inl (h.1 j hj')
    · have hh := hb.zeros_mem_fac (j-a) (by omega)
      rw [Nat.add_sub_cancel' (by omega : a ≤ j)] at hh
      exact Or.inr hh
  by_contra hn
  have hj : (2*a)%n < 2*a := (Nat.mod_lt _ (NeZero.pos n)).trans_le (by omega)
  have hh := hm ((2*a)%n) hj
  have hc : (((2*a)%n : ℕ) : Fin n) = ((2*a : ℕ) : Fin n) := by
    apply Fin.ext
    simp only [Fin.val_natCast, Nat.mod_mod]
  rw [hc] at hh
  exact hh.elim h.2.2.1 h.2.2.2

/-- Rotating at the exposed endpoint places the mountain at the end of the word. -/
theorem OpenBlock.cut_suffix {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) :
    mountain a <:+ (word x).rotate (st+((2*a : ℕ) : Fin n)).val := by
  classical
  let c : Fin n := st+((2*a : ℕ) : Fin n)
  let L := (word x).rotate c.val
  have hl : L.length = n := by simp [L, word]
  have hn := h.length_lt
  have he : ∀ j : ℕ, c+((n-2*a+j : ℕ) : Fin n) = st+(j : Fin n) := by
    intro j
    dsimp [c]
    rw [add_assoc, ← Nat.cast_add]
    have hh : 2*a+(n-2*a+j) = n+j := by omega
    rw [hh, Nat.cast_add, Fin.natCast_self, zero_add]
  have hd : L.drop (n-2*a) = mountain a := by
    apply List.ext_getElem
    · simp only [List.length_drop, hl, mountain_length]; omega
    · intro j hj hj'
      have hj2 : j < 2*a := by simpa only [mountain_length] using hj'
      have hh := word_rotate_getD x c (n-2*a+j) (by omega)
      rw [he] at hh
      have hdrop : (L.drop (n-2*a)).getD j false = L.getD (n-2*a+j) false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hbits : decide (st+(j : Fin n) ∈ x) = decide (j<a) := by
        by_cases hja : j<a
        · simp [h.1 j hja, hja]
        · have hh := h.2.1 (j-a) (by omega)
          rw [Nat.add_sub_cancel' (by omega : a ≤ j)] at hh
          simp [hh, hja]
      have hgd : (L.drop (n-2*a)).getD j false = (mountain a).getD j false := by
        rw [hdrop, show L = (word x).rotate c.val from rfl, hh, hbits, mountain_bit a j hj2]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hj', Option.getD_some] using hgd
  refine ⟨L.take (n-2*a),?_⟩
  rw [← hd, List.take_append_drop]

/-- Recognition has no minimum-speed assumption: every exposed mountain is a glider. -/
theorem OpenBlock.slowBlock {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) (hx : 2*x.card < n) (ha : 0 < a) : SlowBlock x a st := by
  classical
  let c : Fin n := st+((2*a : ℕ) : Fin n)
  obtain ⟨Ds,hne,hD,hword,hfac⟩ := cut_exists x hx c h.2.2.1 h.2.2.2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hM : mountain a <:+ xU Ds := by rw [← hword]; exact h.cut_suffix
  have hmatched : (fU Ds).getD ((xU Ds).length-1) false = true := by
    rw [hlen, ← hfac, word_rotate_getD _ c _ (by have := NeZero.pos n; omega)]
    apply decide_eq_true
    have hb : Bump x a st := ⟨h.1,h.2.1⟩
    have hm := hb.zeros_mem_fac (a-1) (by omega)
    convert hm using 1
    have hn := h.length_lt
    have he : c+((n-1 : ℕ) : Fin n) = st+((a+(a-1) : ℕ) : Fin n) := by
      dsimp [c]
      rw [add_assoc, ← Nat.cast_add]
      have hh : 2*a+(n-1) = n+(a+(a-1)) := by omega
      rw [hh, Nat.cast_add, Fin.natCast_self, zero_add]
    exact he
  have hm := mountain_suffix_atCut Ds hne hD a ha c hM hmatched
  rw [hlen] at hm
  have he : ∀ j : ℕ, c+((n-2*a+j : ℕ) : Fin n) = st+(j : Fin n) := by
    intro j
    dsimp [c]
    rw [add_assoc, ← Nat.cast_add]
    have hh : 2*a+(n-2*a+j) = n+j := by have := h.length_lt; omega
    rw [hh, Nat.cast_add, Fin.natCast_self, zero_add]
  have heB : ∀ j : ℕ, c+((n-2*a+a+j : ℕ) : Fin n) = st+((a+j : ℕ) : Fin n) := by
    intro j; simpa only [Nat.add_assoc] using he (a+j)
  simp only [he, heB] at hm
  rw [← hword] at hm
  have hperm := gliders_cut_indep x hx c h.2.2.1 h.2.2.2
  have hm' := hperm.mem_iff.mp hm
  obtain ⟨g,hg,hgAB⟩ := List.mem_map.mp hm'
  have hp := Prod.mk.inj hgAB
  refine ⟨g,hg,?_,hp.1,hp.2⟩
  simp only [GlV.speed, hp.1, List.length_map, List.length_range]

theorem OpenBlock.slowRightmost {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) (hx : 2*x.card < n) (ha : 0 < a) : SlowRightmost x a st :=
  (h.slowBlock hx ha).rightmost_of_unmatched hx ha h.2.2.1 h.2.2.2

/-- Full advancing-branch conclusion from the three explicit local bit checks. -/
theorem advancing_branch_of_local_zeros {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hx : 2*x.card < n) (ha : 0 < a) (hb : Bump x a st)
    (hC : ∀ j < a, st+((2*a+j : ℕ) : Fin n) ∉ fac x)
    (he : st+((3*a : ℕ) : Fin n) ∉ fac x)
    (hef : st+((3*a : ℕ) : Fin n) ∉ fac (fac x)) :
    SlowRightmost (fac x) a (st+(a : Fin n)) ∧
      OpenBlock a (st+(a : Fin n)) (fac x) := by
  have ho := moving_open_of_local_zeros hb hC he hef
  exact ⟨ho.slowRightmost (by rw [card_fac x hx]; exact hx) ha,ho⟩

/-- Either exposed candidate already gives the complete local transition.
Only transitions with both candidate mountains unexposed require dynamics. -/
theorem slow_transition_of_exposed_candidate (x : Finset (Fin n))
    (hx : 2*x.card < n) (a : ℕ) (ha : 0 < a) (st : Fin n)
    (ho : OpenBlock a st (fac x) ∨ OpenBlock a (st+(a : Fin n)) (fac x)) :
    SlowRightmost (fac x) a st ∨
      (SlowRightmost (fac x) a (st+(a : Fin n)) ∧
        OpenBlock a (st+(a : Fin n)) (fac x)) := by
  have hy : 2*(fac x).card < n := by rw [card_fac x hx]; exact hx
  rcases ho with ho | ho
  · exact Or.inl (ho.slowRightmost hy ha)
  · exact Or.inr ⟨ho.slowRightmost hy ha,ho⟩

/-- Exact reduction: if the advanced candidate is not exposed, the glider stays. -/
theorem slowStep_iff_unexposed_stays (x : Finset (Fin n)) (hx : 2*x.card < n) :
    SlowStep x ↔ ∀ st, SlowRightmost x (v1 x) st →
      ¬ OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x) →
      SlowRightmost (fac x) (v1 x) st := by
  constructor
  · intro hs st hst hm
    rcases hs st hst with hs | hs
    · exact hs
    · exact (hm hs.2).elim
  · intro hc st hst
    by_cases hm : OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x)
    · exact slow_transition_of_exposed_candidate x hx (v1 x) (v1_pos x) st (Or.inr hm)
    exact Or.inl (hc st hst hm)

#print axioms OpenBlock.length_lt
#print axioms OpenBlock.cut_suffix
#print axioms OpenBlock.slowBlock
#print axioms OpenBlock.slowRightmost
#print axioms advancing_branch_of_local_zeros
#print axioms slow_transition_of_exposed_candidate
#print axioms slowStep_iff_unexposed_stays
end MMN.Flip
