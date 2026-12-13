import MMNGliderAll
import MMNUnitSpeed
namespace MMN.Flip
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
private theorem positive_fold_min (xs : List ℕ) (hne : xs ≠ [])
    (hpos : ∀ a ∈ xs, 0 < a) :
    xs.foldr (fun a b => if b = 0 then a else min a b) 0 ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases he : xs = []
    · simp [he]
    grind
theorem vmin_attained (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : ∃ g ∈ gliders x, g.speed = vmin x :=
  List.mem_map.mp (positive_fold_min _ (fun he => by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    simp at he; simpa [he] using (gliders_partition x hx).2 p |>.mpr (.inl hp)) (by simp; exact fun g hg => (gliders_wf x hx g hg).2))
private theorem range_filter_lt_length (N m : ℕ) :
    ((List.range N).filter fun s => decide (s < m)).length = min N m := by
  induction N with
  | zero => simp
  | succ N ih => by_cases h : N < m <;> simp [List.range_succ, List.filter_singleton, h, ih] <;> omega
theorem v1_eq_vmin (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : v1 x = vmin x := by
  obtain ⟨g, hg, he⟩ := vmin_attained x hx hpos
  have hh : ∀ s, Q s (word x) - Q (s + 1) (word x) = nu x ↔ s < vmin x := fun s => by
    rw [nu, ← gliders_VW x hx 0, List.filter_eq_self.mpr, ← gliders_VW x hx s, List.length_filter_eq_length_iff]
    · exact ⟨fun h => he ▸ by simpa using h g hg, fun h q hq => by simpa using h.trans_le (vmin_le x hx q hq)⟩
    · exact fun g hg => decide_eq_true (gliders_wf x hx g hg).2
  have : vmin x ≤ n := he ▸ by simpa only [GlV.speed, Fintype.card_fin] using
    ((List.nodup_flatMap.mp (gliders_partition x hx).1).1 g hg).of_append_left.length_le_card
  simp_all [v1, hh, range_filter_lt_length]
def SlowBlock (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ∃ g ∈ gliders x, g.speed = a ∧
    g.A = (List.range a).map (fun j : ℕ => st + (j : Fin n)) ∧
    g.B = (List.range a).map (fun j => st + ((a + j : ℕ) : Fin n))
def SlowRightmost (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  SlowBlock x a st ∧ ¬ SlowBlock x a (st + ((2 * a : ℕ) : Fin n))
theorem SlowBlock.matched {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hx : 2 * x.card < n) (j : ℕ) (hj : j < 2 * a) :
    st + (j : Fin n) ∈ x ∨ st + (j : Fin n) ∈ fac x := by
  obtain ⟨g, hg, _, hA, hB⟩ := hs
  refine (gliders_partition x hx).2 _ |>.mp (List.mem_flatMap.mpr ⟨g, hg, ?_⟩)
  rw [hA, hB, List.mem_append, List.mem_map, List.mem_map]
  by_cases hja : j < a
  · grind
  · exact .inr ⟨j - a, List.mem_range.mpr (by omega), by rw [Nat.add_sub_cancel' (by omega)]⟩
theorem exists_slowRightmost (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : ∃ st, SlowRightmost x (v1 x) st := by
  obtain ⟨g, hg, he⟩ := vmin_attained x hx hpos
  obtain ⟨st, hA, hB⟩ := gliders_clean x hx g hg he
  have hv : g.speed = v1 x := he.trans (v1_eq_vmin x hx hpos).symm
  have hs : SlowBlock x (v1 x) st :=
    ⟨g, hg, hv, by simpa [hv, ← List.map_eq_flatMap, Function.comp_def] using hA, hv ▸ hB⟩
  by_contra h
  have hall : ∀ r : ℕ, SlowBlock x (v1 x) (st + ((r * (2 * v1 x) : ℕ) : Fin n)) := fun r => by
    induction r with
    | zero => simpa using hs
    | succ r ih => simpa only [Nat.succ_mul, Nat.cast_add, add_assoc] using not_not.1 fun hn => h ⟨_, ih, hn⟩
  obtain ⟨p, hp, hpf⟩ := MMN.exists_unmatched x hx
  obtain ⟨r, _, j, hj, he'⟩ := positive_blocks_cover (2 * v1 x) (by have := v1_pos x; omega) st p 0
  simp only [zero_add] at he'
  exact (he' ▸ (hall r).matched hx j hj).elim hp hpf
end MMN.Flip
