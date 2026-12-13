import MMNSlowReduction
import MMNBump
namespace MMN.Flip
open KneserFactor MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem glider_eq_of_shared_position (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g h : GlV n) (hg : g ∈ gliders x) (hh : h ∈ gliders x) (p : Fin n)
    (hgp : p ∈ g.A ++ g.B) (hhp : p ∈ h.A ++ h.B) : g = h := by
  by_contra hne
  letI : Std.Symm (fun g h : GlV n => List.Disjoint (g.A ++ g.B) (h.A ++ h.B)) := ⟨fun _ _ h => h.symm⟩
  exact List.disjoint_left.mp ((List.nodup_flatMap.mp (gliders_partition x hx).1).2.forall hg hh hne) hgp hhp
theorem slow_candidates_exclusive (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a : ℕ) (ha : 0 < a) (st : Fin n) :
    ¬ (SlowBlock x a st ∧ SlowBlock x a (st+(a : Fin n))) := by
  rintro ⟨⟨g, hg, -, -, hgB⟩, ⟨h, hh, -, hhA, -⟩⟩
  have hpB : st + (a : Fin n) ∈ g.B := hgB ▸ List.mem_map.mpr ⟨0, List.mem_range.mpr ha, by simp⟩
  have hpA : st + (a : Fin n) ∈ h.A := hhA ▸ List.mem_map.mpr ⟨0, List.mem_range.mpr ha, by simp⟩
  obtain rfl := glider_eq_of_shared_position x hx g h hg hh _ (List.mem_append_right _ hpB) (List.mem_append_left _ hpA)
  exact List.disjoint_left.mp ((List.nodup_flatMap.mp (gliders_partition x hx).1).1 g hg).disjoint hpA hpB
theorem SlowBlock.rightmost_of_unmatched {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hx : 2*x.card < n) (ha : 0 < a)
    (he : st + ((2*a : ℕ) : Fin n) ∉ x)
    (hef : st + ((2*a : ℕ) : Fin n) ∉ fac x) : SlowRightmost x a st :=
  ⟨hs, fun h => by have := h.matched hx 0 (by omega); grind⟩
end MMN.Flip
