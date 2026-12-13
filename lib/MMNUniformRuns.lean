import MMNBump

/-! A proved nonunit sector: every one-run has the same length `a`, and every
following zero-run has length at least `a`. The whole configuration translates
by `a`; an unmatched zero supplies an open member of the moving train. -/
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- A cover by consecutive `1^a 0^a` blocks. No glider membership is assumed. -/
def UniformRuns (a : ℕ) (x : Finset (Fin n)) : Prop :=
  ∀ p ∈ x, ∃ st j, j < a ∧ p = st + (j : Fin n) ∧ Bump x a st

theorem UniformRuns.fac {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) : fac x = translate x (a : Fin n) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨st,j,hj,rfl,hb⟩ := h i hi
    rw [hb.mate j hj]
    have hm := (mem_translate x (st + ((a-1-j : ℕ) : Fin n)) (a : Fin n)).mpr
      (hb.1 (a-1-j) (by omega))
    convert hm using 1 <;> push_cast <;> ring
  · intro hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨st,j,hj,rfl,hb⟩ := h i hi
    have hm := hb.zeros_mem_fac j hj
    convert hm using 1 <;> push_cast <;> ring

theorem UniformRuns.translate {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) (q : Fin n) : UniformRuns a (translate x q) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨st,j,hj,rfl,hb⟩ := h i hi
  refine ⟨st+q,j,hj,by abel,?_,?_⟩
  · intro r hr
    simpa only [show st+q+(r : Fin n) = (st+(r : Fin n))+q by abel,
      mem_translate] using hb.1 r hr
  · intro r hr
    simpa only [show st+q+((a+r : ℕ) : Fin n) =
      (st+((a+r : ℕ) : Fin n))+q by abel, mem_translate] using hb.2 r hr

theorem UniformRuns.iterate {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) (t : ℕ) : UniformRuns a (KneserFactor.fac^[t] x) := by
  rw [iterate_fac_of_translate h.fac]
  exact h.translate _

/-- If the next block starts immediately, the cover identifies that precise start. -/
theorem UniformRuns.next {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) (ha : 0 < a) {st : Fin n} (hb : Bump x a st)
    (hm : st + ((2*a : ℕ) : Fin n) ∈ x) :
    Bump x a (st + ((2*a : ℕ) : Fin n)) := by
  obtain ⟨q,j,hj,he,hq⟩ := h _ hm
  have hz : j = 0 := by
    by_contra hn
    have hp := hq.1 (j-1) (by omega)
    have hneg := hb.2 (a-1) (by omega)
    apply hneg
    have heq : st + ((a+(a-1) : ℕ) : Fin n) = q + ((j-1 : ℕ) : Fin n) := by
      apply add_right_cancel (b := (1 : Fin n))
      calc
        st + ((a+(a-1) : ℕ) : Fin n) + 1 =
            st + ((a+(a-1)+1 : ℕ) : Fin n) := by push_cast; ring
        _ = st + ((2*a : ℕ) : Fin n) := by congr 2; omega
        _ = q + (j : Fin n) := he
        _ = q + ((j-1+1 : ℕ) : Fin n) := by congr 2; omega
        _ = q + ((j-1 : ℕ) : Fin n) + 1 := by push_cast; ring
    rwa [heq]
  simp only [hz, Nat.cast_zero, add_zero] at he
  rw [he]
  exact hq

/-- A train of uniform blocks must end, since it cannot cover an unmatched position. -/
theorem UniformRuns.exists_open {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) (ha : 0 < a) (hx : 0 < x.card)
    (hn : 2*x.card < n) : ∃ st, OpenBlock a st x := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hx
  obtain ⟨st,j,hj,he,hb⟩ := h p hp
  have hopen : ∀ q, Bump x a q → q + ((2*a : ℕ) : Fin n) ∉ x → OpenBlock a q x := by
    intro q hq hgap
    refine ⟨hq.1,hq.2,hgap,?_⟩
    rw [h.fac, show q+((2*a : ℕ) : Fin n) = (q+(a : Fin n))+(a : Fin n) by
      push_cast; ring, mem_translate]
    simpa only [Nat.add_zero] using hq.2 0 ha
  by_contra hno
  have hnext : ∀ q, Bump x a q → Bump x a (q+((2*a : ℕ) : Fin n)) := by
    intro q hq
    apply h.next ha hq
    by_contra hg
    exact hno ⟨q,hopen q hq hg⟩
  have hall : ∀ r : ℕ, Bump x a (st+((r*(2*a) : ℕ) : Fin n)) := by
    intro r
    induction r with
    | zero => simpa using hb
    | succ r ih => simpa only [Nat.succ_mul, Nat.cast_add, add_assoc] using hnext _ ih
  obtain ⟨c,hcx,hcf⟩ := MMN.exists_unmatched x hn
  obtain ⟨r,hr,i,hi,hc⟩ := positive_blocks_cover (2*a) (by omega) st c 0
  simp only [zero_add] at hc
  by_cases hia : i < a
  · exact hcx (hc ▸ (hall r).1 i hia)
  · have hm := (hall r).zeros_mem_fac (i-a) (by omega)
    rw [Nat.add_sub_cancel' (by omega : a ≤ i)] at hm
    exact hcf (hc ▸ hm)

/-- An unconditional advancing track for uniform runs, including every speed `a > 1`. -/
theorem advancingTrack_of_uniformRuns {x : Finset (Fin n)} {a : ℕ}
    (h : UniformRuns a x) (ha : 0 < a) (hx : 0 < x.card)
    (hn : 2*x.card < n) : AdvancingTrack x a := by
  obtain ⟨st,ho⟩ := h.exists_open ha hx hn
  exact advancingTrack_of_translate h.fac ho

/-- The unchanged T8 conclusion on the uniform minimum-speed sector. -/
theorem flip_vertex_of_uniformRuns (x : Finset (Fin n)) (hx : 0 < x.card)
    (hn : 2*x.card < n) (h : UniformRuns (v1 x) x) (p : Fin n) :
    ∃ t, chiPat p (v1 x) (fac^[t] x) :=
  flip_vertex_of_advancingTrack x (advancingTrack_of_uniformRuns h (v1_pos x) hx hn) p

#print axioms UniformRuns.fac
#print axioms UniformRuns.translate
#print axioms UniformRuns.iterate
#print axioms UniformRuns.next
#print axioms UniformRuns.exists_open
#print axioms advancingTrack_of_uniformRuns
#print axioms flip_vertex_of_uniformRuns
end MMN.Flip
