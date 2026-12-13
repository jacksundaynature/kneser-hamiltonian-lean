import MMNOpenCut
import MMNSlowCandidates
namespace MMN.Flip
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem OpenBlock.length_lt {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) : 2*a < n := by
  by_contra hn
  have hc : (((2*a)%n : ℕ) : Fin n) = ((2*a : ℕ) : Fin n) := Fin.ext (by simp only [Fin.val_natCast, Nat.mod_mod])
  have := Nat.mod_lt (2*a) (NeZero.pos n)
  by_cases hj : (2*a)%n < a
  · exact h.2.2.1 (hc ▸ h.1 _ hj)
  · have hh := Bump.zeros_mem_fac ⟨h.1,h.2.1⟩ ((2*a)%n-a) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at hh
    exact h.2.2.2 (hc ▸ hh)
theorem openBlock_shift {a : ℕ} (st : Fin n) (hn : 2*a < n) (j : ℕ) :
    st+((2*a : ℕ) : Fin n)+((n-2*a+j : ℕ) : Fin n) = st+(j : Fin n) := by
  rw [add_assoc, ← Nat.cast_add, show 2*a+(n-2*a+j) = n+j by omega]; simp
theorem OpenBlock.cut_suffix {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) :
    mountain a <:+ (word x).rotate (st+((2*a : ℕ) : Fin n)).val := by
  have hn := h.length_lt
  suffices hd : ((word x).rotate (st+((2*a : ℕ) : Fin n)).val).drop (n-2*a) = mountain a from ⟨_, hd ▸ List.take_append_drop _ _⟩
  refine List.ext_getElem (by simp [word]; omega) fun j hj hj' => ?_
  have hj2 : j < 2*a := by simpa using hj'
  have hh := word_rotate_getD x (st+((2*a : ℕ) : Fin n)) (n-2*a+j) (by omega)
  rw [openBlock_shift st hn] at hh
  have hbits : decide (st+(j : Fin n) ∈ x) = decide (j<a) := by
    by_cases hja : j<a
    · simp [h.1 j hja, hja]
    · have hh := h.2.1 (j-a) (by omega)
      aesop
  have := mountain_bit a j hj2
  grind
theorem OpenBlock.slowBlock {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) (hx : 2*x.card < n) (ha : 0 < a) : SlowBlock x a st := by
  have hn := h.length_lt
  obtain ⟨Ds,hne,hD,hword,hfac⟩ := cut_exists x hx (st+((2*a : ℕ) : Fin n)) h.2.2.1 h.2.2.2
  have hlen : (xU Ds).length = n := by rw [← hword]; simp [word]
  have hm := mountain_suffix_atCut Ds hne hD a ha (st+((2*a : ℕ) : Fin n)) (hword ▸ h.cut_suffix) (by
    rw [hlen, ← hfac, word_rotate_getD _ _ _ (by omega), show n-1 = n-2*a+(a+(a-1)) by omega, openBlock_shift st hn]
    exact decide_eq_true (Bump.zeros_mem_fac ⟨h.1,h.2.1⟩ (a-1) (by omega)))
  rw [hlen] at hm
  simp only [Nat.add_assoc, openBlock_shift st hn] at hm
  rw [← hword] at hm
  obtain ⟨g,hg,hgAB⟩ := List.mem_map.mp ((gliders_cut_indep x hx _ h.2.2.1 h.2.2.2).mem_iff.mp hm)
  obtain ⟨h1, h2⟩ := Prod.mk.inj hgAB
  exact ⟨g,hg,by simp [GlV.speed, h1],h1,h2⟩
theorem OpenBlock.slowRightmost {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) (hx : 2*x.card < n) (ha : 0 < a) : SlowRightmost x a st :=
  (h.slowBlock hx ha).rightmost_of_unmatched hx ha h.2.2.1 h.2.2.2
end MMN.Flip
