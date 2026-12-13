import MMNGlobalCorrespondence

/-! Minimum-speed tracking reduced to forward existence. Exact speed counts
supply predecessors, which exclude a newly appearing successor in a train. -/
namespace MMN.Flip
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]

def blockGlider (a : ℕ) (st : Fin n) : GlV n :=
  ⟨(List.range a).map (fun j : ℕ => st+(j : Fin n)),
   (List.range a).map (fun j => st+((a+j : ℕ) : Fin n))⟩

@[simp] theorem blockGlider_speed (a : ℕ) (st : Fin n) :
    (blockGlider a st).speed = a := by simp [blockGlider,GlV.speed]

theorem slowBlock_iff_blockGlider (x : Finset (Fin n)) (a : ℕ) (st : Fin n) :
    SlowBlock x a st ↔ blockGlider a st ∈ gliders x := by
  constructor
  · rintro ⟨g,hg,_,hA,hB⟩
    have he : g = blockGlider a st := by cases g; simp_all [blockGlider]
    exact he ▸ hg
  · intro h
    exact ⟨_,h,blockGlider_speed a st,rfl,rfl⟩

theorem minimum_glider_as_block (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hpos : 0 < x.card) (g : GlV n) (hg : g ∈ gliders x)
    (ha : g.speed = v1 x) : ∃ st, g = blockGlider (v1 x) st := by
  obtain ⟨st,hA,hB⟩ := gliders_clean x hx g hg (ha.trans (v1_eq_vmin x hx hpos))
  rw [ha] at hA hB
  change g.A = ((List.range (v1 x)).flatMap (fun j : ℕ => [(j : Fin n)])).map
    (fun j => st+j) at hA
  simp only [← List.map_eq_flatMap, List.map_map, Function.comp_def] at hA
  refine ⟨st,?_⟩
  cases g
  simp_all [blockGlider]

theorem blockGlider_A_injective (a : ℕ) (ha : 0 < a) :
    Function.Injective (fun st : Fin n => (blockGlider a st).A) := by
  intro s t he
  have hh := congrArg (fun L : List (Fin n) => L[0]?) he
  simpa [blockGlider,List.getElem?_map,List.getElem?_range,ha] using hh

theorem blockGlider_B (a : ℕ) (st : Fin n) :
    (blockGlider a st).B = (blockGlider a (st+(a : Fin n))).A := by
  simp [blockGlider,Nat.cast_add,add_assoc]

theorem blockGlider_image_iff (a : ℕ) (ha : 0 < a) (s t : Fin n) :
    GliderImage (blockGlider a s) (blockGlider a t) ↔
      t = s ∨ t = s+(a : Fin n) := by
  constructor
  · rintro (he | he)
    · exact Or.inl (blockGlider_A_injective a ha (congrArg GlV.A he))
    · rw [blockGlider_B] at he
      exact Or.inr (blockGlider_A_injective a ha he)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (blockGlider_B a s).symm

/-- The only dynamic input: images exist for every minimum-speed glider.
A moving image of a rightmost old glider must additionally be exposed.
Neither bijectivity nor rightmostness of the image is assumed. -/
def MinimumForward (x : Finset (Fin n)) : Prop :=
  ∀ st, SlowBlock x (v1 x) st →
    SlowBlock (fac x) (v1 x) st ∨
      (SlowBlock (fac x) (v1 x) (st+(v1 x : Fin n)) ∧
        (¬ SlowBlock x (v1 x) (st+((2*v1 x : ℕ) : Fin n)) →
          OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x)))

/-- The bare existence part of the dynamic input, expressed on N7 gliders. -/
theorem minimumForward_images (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hpos : 0 < x.card) (hf : MinimumForward x) :
    ∀ g ∈ speedGliders x (v1 x),
      ∃ h ∈ speedGliders (fac x) (v1 x), GliderImage g h := by
  intro g hg
  obtain ⟨hgm,hga⟩ := (mem_speedGliders x (v1 x) g).mp hg
  obtain ⟨s,rfl⟩ := minimum_glider_as_block x hx hpos g hgm hga
  have hs := (slowBlock_iff_blockGlider x (v1 x) s).mpr hgm
  rcases hf s hs with h | ⟨h,_⟩
  · exact ⟨_,(mem_speedGliders _ _ _).mpr
      ⟨(slowBlock_iff_blockGlider _ _ _).mp h,blockGlider_speed _ _⟩,Or.inl rfl⟩
  · exact ⟨_,(mem_speedGliders _ _ _).mpr
      ⟨(slowBlock_iff_blockGlider _ _ _).mp h,blockGlider_speed _ _⟩,
      (blockGlider_image_iff _ (v1_pos x) _ _).mpr (Or.inr rfl)⟩

/-- No new minimum glider can appear without one of the two possible predecessors. -/
theorem minimumForward_predecessor (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hpos : 0 < x.card) (hf : MinimumForward x) (t : Fin n)
    (ht : SlowBlock (fac x) (v1 x) t) :
    ∃ s, SlowBlock x (v1 x) s ∧ (t = s ∨ t = s+(v1 x : Fin n)) := by
  have hm : blockGlider (v1 x) t ∈ speedGliders (fac x) (v1 x) :=
    (mem_speedGliders _ _ _).mpr
      ⟨(slowBlock_iff_blockGlider _ _ _).mp ht,blockGlider_speed _ _⟩
  obtain ⟨g,hg,hr⟩ := speedGliders_predecessor x hx (v1 x) (v1_pos x)
    (minimumForward_images x hx hpos hf) _ hm
  obtain ⟨hgm,hga⟩ := (mem_speedGliders _ _ _).mp hg
  obtain ⟨s,rfl⟩ := minimum_glider_as_block x hx hpos g hgm hga
  exact ⟨s,(slowBlock_iff_blockGlider _ _ _).mpr hgm,
    (blockGlider_image_iff _ (v1_pos x) _ _).mp hr⟩

/-- A stationary rightmost image cannot acquire a following minimum-speed glider.
This needs predecessor coverage, not a separate cyclic-order theorem. -/
theorem stationary_rightmost_of_minimumForward (x : Finset (Fin n))
    (hx : 2*x.card < n) (hpos : 0 < x.card) (hf : MinimumForward x)
    (st : Fin n) (hs : SlowRightmost x (v1 x) st)
    (ht : SlowBlock (fac x) (v1 x) st) : SlowRightmost (fac x) (v1 x) st := by
  refine ⟨ht,?_⟩
  intro hn
  obtain ⟨q,hq,he | he⟩ := minimumForward_predecessor x hx hpos hf _ hn
  · exact hs.2 (he.symm ▸ hq)
  · have hqeq : st+(v1 x : Fin n) = q := by
      apply add_right_cancel (b := (v1 x : Fin n))
      calc
        (st+(v1 x : Fin n))+(v1 x : Fin n) = st+((2*v1 x : ℕ) : Fin n) := by push_cast; ring
        _ = q+(v1 x : Fin n) := he
    exact slow_candidates_exclusive x hx (v1 x) (v1_pos x) st ⟨hs.1,hqeq.symm ▸ hq⟩

/-- The full local rule follows from forward existence and exposure alone. -/
theorem slowStep_of_minimumForward (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hpos : 0 < x.card) (hf : MinimumForward x) : SlowStep x := by
  intro st hs
  rcases hf st hs.1 with ht | ⟨ht,ho⟩
  · exact Or.inl (stationary_rightmost_of_minimumForward x hx hpos hf st hs ht)
  · have hopen := ho hs.2
    exact Or.inr ⟨hopen.slowRightmost (by rw [card_fac x hx]; exact hx) (v1_pos x),hopen⟩

#print axioms slowBlock_iff_blockGlider
#print axioms minimum_glider_as_block
#print axioms blockGlider_A_injective
#print axioms blockGlider_image_iff
#print axioms minimumForward_images
#print axioms minimumForward_predecessor
#print axioms stationary_rightmost_of_minimumForward
#print axioms slowStep_of_minimumForward
end MMN.Flip
