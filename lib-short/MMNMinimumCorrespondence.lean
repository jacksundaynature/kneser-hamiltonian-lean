import MMNGlobalCorrespondence
namespace MMN.Flip
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
def blockGlider (a : ℕ) (st : Fin n) : GlV n :=
  ⟨(List.range a).map (fun j : ℕ => st+(j : Fin n)),
   (List.range a).map (fun j => st+((a+j : ℕ) : Fin n))⟩
@[simp] theorem blockGlider_speed (a : ℕ) (st : Fin n) :
    (blockGlider a st).speed = a := by simp [blockGlider,GlV.speed]
theorem slowBlock_iff_blockGlider (x : Finset (Fin n)) (a : ℕ) (st : Fin n) :
    SlowBlock x a st ↔ blockGlider a st ∈ gliders x := ⟨fun ⟨⟨A,B⟩,hg,_,hA,hB⟩ => by simp_all [blockGlider], fun h => ⟨_,h,blockGlider_speed a st,rfl,rfl⟩⟩
theorem minimum_glider_as_block (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hpos : 0 < x.card) (g : GlV n) (hg : g ∈ speedGliders x (v1 x)) :
    ∃ st, g = blockGlider (v1 x) st := by
  simp at hg
  obtain ⟨st,hA,hB⟩ := gliders_clean x hx g hg.1 (hg.2.trans (v1_eq_vmin x hx hpos))
  rw [hg.2] at hA hB
  exact ⟨st, by cases g; simp_all [blockGlider, ← List.map_eq_flatMap, Function.comp_def]⟩
theorem blockGlider_image_iff (a : ℕ) (ha : 0 < a) (s t : Fin n) :
    GliderImage (blockGlider a s) (blockGlider a t) ↔
      t = s ∨ t = s+(a : Fin n) := by
  have : Function.Injective (fun st : Fin n => (blockGlider a st).A) := by
    intro s t he
    have hh := congrArg (fun L : List (Fin n) => L[0]?) he
    simp_all [blockGlider, ha]
  rw [GliderImage, show (blockGlider a s).B = (blockGlider a (s+(a : Fin n))).A by simp [blockGlider,Nat.cast_add,add_assoc]]
  aesop
theorem mem_sg {x : Finset (Fin n)} {a : ℕ} {s : Fin n} :
    blockGlider a s ∈ speedGliders x a ↔ SlowBlock x a s := by
  simp [slowBlock_iff_blockGlider]
def MinimumForward (x : Finset (Fin n)) : Prop :=
  ∀ st, SlowBlock x (v1 x) st →
    SlowBlock (fac x) (v1 x) st ∨
      (SlowBlock (fac x) (v1 x) (st+(v1 x : Fin n)) ∧
        (¬ SlowBlock x (v1 x) (st+((2*v1 x : ℕ) : Fin n)) →
          OpenBlock (v1 x) (st+(v1 x : Fin n)) (fac x)))
theorem minimumForward_predecessor (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hpos : 0 < x.card) (hf : MinimumForward x) (t : Fin n)
    (ht : SlowBlock (fac x) (v1 x) t) :
    ∃ s, SlowBlock x (v1 x) s ∧ (t = s ∨ t = s+(v1 x : Fin n)) := by
  obtain ⟨g,hg,hr⟩ := speedGliders_predecessor x hx (v1 x) (v1_pos x)
    (fun g hg => by
      obtain ⟨s,rfl⟩ := minimum_glider_as_block x hx hpos g hg
      rcases hf s (mem_sg.1 hg) with h | ⟨h,_⟩ <;> exact ⟨_, mem_sg.2 h, by simp [blockGlider_image_iff _ (v1_pos x)]⟩) _ (mem_sg.2 ht)
  obtain ⟨s,rfl⟩ := minimum_glider_as_block x hx hpos g hg
  exact ⟨s, mem_sg.1 hg, (blockGlider_image_iff _ (v1_pos x) _ _).mp hr⟩
theorem slowStep_of_minimumForward (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hpos : 0 < x.card) (hf : MinimumForward x) : SlowStep x := fun st hs => (hf st hs.1).imp (fun ht => ⟨ht, fun hn => by
    obtain ⟨q,hq,he | he⟩ := minimumForward_predecessor x hx hpos hf _ hn
    · exact hs.2 (he.symm ▸ hq)
    · push_cast at he
      exact slow_candidates_exclusive x hx (v1 x) (v1_pos x) st ⟨hs.1, (show st+(v1 x : Fin n) = q by linear_combination he) ▸ hq⟩⟩) fun ⟨_,ho⟩ => ⟨(ho hs.2).slowRightmost (by rwa [card_fac x hx]) (v1_pos x), ho hs.2⟩
end MMN.Flip
