import MMNSlowReduction
import MMNBump

/-! Local facts that do not assume the unresolved tracking bijection. -/
namespace MMN.Flip
open KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- Distinct gliders cannot share a position. -/
theorem glider_eq_of_shared_position (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g h : GlV n) (hg : g ∈ gliders x) (hh : h ∈ gliders x) (p : Fin n)
    (hgp : p ∈ g.A ++ g.B) (hhp : p ∈ h.A ++ h.B) : g = h := by
  classical
  by_contra hne
  have hpair := (List.nodup_flatMap.mp (gliders_partition x hx).1).2
  letI : Std.Symm (fun g h : GlV n => List.Disjoint (g.A ++ g.B) (h.A ++ h.B)) :=
    ⟨fun _ _ h => h.symm⟩
  have hd := hpair.forall hg hh hne
  exact List.disjoint_left.mp hd hgp hhp

/-- The two proposed starts overlap, so the N7 partition makes them exclusive. -/
theorem slow_candidates_exclusive (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a : ℕ) (ha : 0 < a) (st : Fin n) :
    ¬ (SlowBlock x a st ∧ SlowBlock x a (st+(a : Fin n))) := by
  rintro ⟨⟨g,hg,hgs,hgA,hgB⟩,⟨h,hh,hhs,hhA,hhB⟩⟩
  have hpB : st+(a : Fin n) ∈ g.B := by
    rw [hgB]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr ha,by simp⟩
  have hpA : st+(a : Fin n) ∈ h.A := by
    rw [hhA]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr ha,by simp⟩
  have he := glider_eq_of_shared_position x hx g h hg hh (st+(a : Fin n))
    (List.mem_append_right _ hpB) (List.mem_append_left _ hpA)
  have hd := (List.nodup_flatMap.mp (gliders_partition x hx).1).1 g hg
  rw [← he] at hpA
  exact List.disjoint_left.mp hd.disjoint hpA hpB

/-- Given a non-inverted old block, only the new zero half and the exposed
endpoint remain to be checked for an advance. The new one half is the old B. -/
theorem moving_open_of_local_zeros {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hb : Bump x a st)
    (hC : ∀ j < a, st + ((2*a+j : ℕ) : Fin n) ∉ fac x)
    (he : st + ((3*a : ℕ) : Fin n) ∉ fac x)
    (hef : st + ((3*a : ℕ) : Fin n) ∉ fac (fac x)) :
    OpenBlock a (st+(a : Fin n)) (fac x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    simpa only [add_assoc, ← Nat.cast_add] using hb.zeros_mem_fac j hj
  · intro j hj
    convert hC j hj using 1 <;> push_cast <;> ring
  · convert he using 1 <;> push_cast <;> ring
  · convert hef using 1 <;> push_cast <;> ring

/-- An unmatched endpoint immediately excludes a following glider. -/
theorem SlowBlock.rightmost_of_unmatched {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hx : 2*x.card < n) (ha : 0 < a)
    (he : st + ((2*a : ℕ) : Fin n) ∉ x)
    (hef : st + ((2*a : ℕ) : Fin n) ∉ fac x) : SlowRightmost x a st := by
  refine ⟨hs,?_⟩
  intro hnext
  have hm := hnext.matched hx 0 (by omega)
  simp only [Nat.cast_zero, add_zero] at hm
  exact hm.elim he hef

#print axioms glider_eq_of_shared_position
#print axioms slow_candidates_exclusive
#print axioms moving_open_of_local_zeros
#print axioms SlowBlock.rightmost_of_unmatched
end MMN.Flip
