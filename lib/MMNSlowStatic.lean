import MMNGliderAll
import MMNUnitSpeed

/-! The bridge from the proved N7 partition to the fixed N8 minimum speed,
and existence of a rightmost minimum-speed glider. -/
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
    · subst xs; simp
    · have ht := ih he (fun b hb => hpos b (by simp [hb]))
      have hp := hpos _ (List.mem_cons_of_mem a ht)
      rw [List.foldr_cons, if_neg (by omega)]
      rcases le_total a (xs.foldr (fun a b => if b = 0 then a else min a b) 0) with h | h
      · rw [Nat.min_eq_left h]; exact List.mem_cons_self
      · rw [Nat.min_eq_right h]; exact List.mem_cons_of_mem a ht

theorem gliders_nonempty (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : gliders x ≠ [] := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
  have hm := (gliders_partition x hx).2 p |>.mpr (Or.inl hp)
  intro he
  simp [he] at hm

theorem vmin_attained (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : ∃ g ∈ gliders x, g.speed = vmin x := by
  have hn : (gliders x).map GlV.speed ≠ [] := by
    simpa using gliders_nonempty x hx hpos
  have hp : ∀ a ∈ (gliders x).map GlV.speed, 0 < a := by
    intro a ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
    exact (gliders_wf x hx g hg).2
  exact List.mem_map.mp (positive_fold_min _ hn hp)

theorem glider_speed_le_n (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (g : GlV n) (hg : g ∈ gliders x) : g.speed ≤ n := by
  have hd := (List.nodup_flatMap.mp (gliders_partition x hx).1).1 g hg
  simpa only [GlV.speed, Fintype.card_fin] using hd.of_append_left.length_le_card

theorem gliders_length_eq_nu (x : Finset (Fin n)) (hx : 2 * x.card < n) :
    (gliders x).length = nu x := by
  have hf : (gliders x).filter (fun g => decide (0 < g.speed)) = gliders x := by
    apply List.filter_eq_self.mpr
    intro g hg
    exact decide_eq_true (gliders_wf x hx g hg).2
  simpa only [hf, nu] using gliders_VW x hx 0

private theorem range_filter_lt_length (N m : ℕ) :
    ((List.range N).filter fun s => decide (s < m)).length = min N m := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.filter_append, List.length_append,
      List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all <;> omega

/-- The Q-based speed in the fixed statement is the minimum N7 glider speed. -/
theorem v1_eq_vmin (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : v1 x = vmin x := by
  obtain ⟨g,hg,he⟩ := vmin_attained x hx hpos
  have hbound : vmin x ≤ n := he ▸ glider_speed_le_n x hx g hg
  have hh : ∀ s, Q s (word x) - Q (s + 1) (word x) = nu x ↔ s < vmin x := by
    intro s
    rw [← gliders_VW x hx s, ← gliders_length_eq_nu x hx,
      List.length_filter_eq_length_iff]
    constructor
    · intro h
      have hs := h g hg
      simpa only [decide_eq_true_eq, he] using hs
    · intro h q hq
      exact decide_eq_true (h.trans_le (vmin_le x hx q hq))
  simp only [v1, hh]
  rw [range_filter_lt_length, Nat.min_eq_right hbound]

/-- A glider whose two lists are consecutive runs of length `a`. Its orientation
is intentionally not specified: trapped gliders may be inverted. -/
def SlowBlock (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  ∃ g ∈ gliders x, g.speed = a ∧
    g.A = (List.range a).map (fun j : ℕ => st + (j : Fin n)) ∧
    g.B = (List.range a).map (fun j => st + ((a + j : ℕ) : Fin n))

/-- The last glider in a train of such consecutive blocks. -/
def SlowRightmost (x : Finset (Fin n)) (a : ℕ) (st : Fin n) : Prop :=
  SlowBlock x a st ∧ ¬ SlowBlock x a (st + ((2 * a : ℕ) : Fin n))

theorem SlowBlock.matched {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (hs : SlowBlock x a st) (hx : 2 * x.card < n) (j : ℕ) (hj : j < 2 * a) :
    st + (j : Fin n) ∈ x ∨ st + (j : Fin n) ∈ fac x := by
  obtain ⟨g,hg,_,hA,hB⟩ := hs
  apply (gliders_partition x hx).2 _ |>.mp
  apply List.mem_flatMap.mpr
  refine ⟨g,hg,?_⟩
  by_cases hja : j < a
  · apply List.mem_append_left
    rw [hA]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hja,rfl⟩
  · apply List.mem_append_right
    rw [hB]
    refine List.mem_map.mpr ⟨j-a,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_cancel' (by omega : a ≤ j)]

theorem exists_slowBlock (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : ∃ st, SlowBlock x (v1 x) st := by
  obtain ⟨g,hg,he⟩ := vmin_attained x hx hpos
  obtain ⟨st,hA,hB⟩ := gliders_clean x hx g hg he
  have hv : g.speed = v1 x := he.trans (v1_eq_vmin x hx hpos).symm
  refine ⟨st,g,hg,hv,?_,?_⟩
  · change g.A = ((List.range g.speed).flatMap (fun j : ℕ => [(j : Fin n)])).map
      (fun j => st + j) at hA
    simpa only [hv, ← List.map_eq_flatMap, List.map_map, Function.comp_def] using hA
  · simpa only [hv] using hB

/-- A train cannot fill the circle, because at least one position is unmatched. -/
theorem exists_slowRightmost (x : Finset (Fin n)) (hx : 2 * x.card < n)
    (hpos : 0 < x.card) : ∃ st, SlowRightmost x (v1 x) st := by
  classical
  obtain ⟨st,hs⟩ := exists_slowBlock x hx hpos
  let a := v1 x
  have ha : 0 < a := v1_pos x
  by_contra h
  have hnext : ∀ q, SlowBlock x a q → SlowBlock x a (q + ((2*a : ℕ) : Fin n)) := by
    intro q hq
    by_contra hn
    exact h ⟨q,hq,hn⟩
  have hall : ∀ r : ℕ, SlowBlock x a (st + ((r * (2*a) : ℕ) : Fin n)) := by
    intro r
    induction r with
    | zero => simpa using hs
    | succ r ih => simpa only [Nat.succ_mul, Nat.cast_add, add_assoc] using hnext _ ih
  obtain ⟨p,hp,hpf⟩ := MMN.exists_unmatched x hx
  obtain ⟨r,_,j,hj,he⟩ := positive_blocks_cover (2*a) (by omega) st p 0
  have hm := (hall r).matched hx j hj
  simp only [zero_add] at he
  rw [← he] at hm
  exact hm.elim hp hpf

#print axioms vmin_attained
#print axioms glider_speed_le_n
#print axioms gliders_length_eq_nu
#print axioms v1_eq_vmin
#print axioms SlowBlock.matched
#print axioms exists_slowBlock
#print axioms exists_slowRightmost
end MMN.Flip
