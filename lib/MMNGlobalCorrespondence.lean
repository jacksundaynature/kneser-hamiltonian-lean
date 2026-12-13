import MMNOpenRecognition

/-! The algebraic part of one-step tracking. Existence of images is a separate
hypothesis; uniqueness, injectivity, and surjectivity are proved here. -/
namespace MMN.Flip
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- Lists are geometric, not bit-labelled: a stationary glider keeps both lists. -/
def GliderImage (g h : GlV n) : Prop := h = g ∨ h.A = g.B

theorem glider_B_nonempty (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g : GlV n) (hg : g ∈ gliders x) : g.B ≠ [] := by
  have hw := gliders_wf x hx g hg
  intro he
  rw [he] at hw
  simp only [List.length_nil] at hw
  omega

theorem gliders_nodup (x : Finset (Fin n)) (hx : 2*x.card < n) :
    (gliders x).Nodup := by
  have hp := (List.nodup_flatMap.mp (gliders_partition x hx).1).2
  apply hp.imp_of_mem
  intro g h hg hh hd he
  subst h
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (glider_B_nonempty x hx g hg)
  exact List.disjoint_left.mp hd (List.mem_append_right _ hp) (List.mem_append_right _ hp)

/-- An image always contains the old right-hand list. -/
theorem GliderImage.contains_B {g h : GlV n} (hr : GliderImage g h)
    {p : Fin n} (hp : p ∈ g.B) : p ∈ h.A ++ h.B := by
  rcases hr with rfl | hr
  · exact List.mem_append_right _ hp
  · exact List.mem_append_left _ (hr.symm ▸ hp)

/-- The partition proves uniqueness without a movement or capture theorem. -/
theorem gliderImage_unique (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g : GlV n) (hne : g.B ≠ []) (h j : GlV n)
    (hh : h ∈ gliders x) (hj : j ∈ gliders x)
    (hr : GliderImage g h) (hs : GliderImage g j) : h = j := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hne
  exact glider_eq_of_shared_position x hx h j hh hj p
    (hr.contains_B hp) (hs.contains_B hp)

/-- Two old gliders cannot have the same image, even at different speeds. -/
theorem gliderImage_injective (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g j h : GlV n) (hg : g ∈ gliders x) (hj : j ∈ gliders x)
    (hr : GliderImage g h) (hs : GliderImage j h) : g = j := by
  rcases hr with hr | hr
  · subst h
    rcases hs with hs | hs
    · exact hs
    · obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (glider_B_nonempty x hx j hj)
      exact glider_eq_of_shared_position x hx g j hg hj p
        (List.mem_append_left _ (hs.symm ▸ hp)) (List.mem_append_right _ hp)
  · rcases hs with hs | hs
    · subst h
      obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (glider_B_nonempty x hx g hg)
      exact glider_eq_of_shared_position x hx g j hg hj p
        (List.mem_append_right _ hp) (List.mem_append_left _ (hr.symm ▸ hp))
    · obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (glider_B_nonempty x hx g hg)
      have he : g.B = j.B := hr.symm.trans hs
      exact glider_eq_of_shared_position x hx g j hg hj p
        (List.mem_append_right _ hp) (List.mem_append_right _ (he ▸ hp))

/-- A reusable finite-list argument; it does not presume surjectivity. -/
theorem list_relation_bijection {α β : Type*} (xs : List α) (ys : List β)
    (hxs : xs.Nodup) (hys : ys.Nodup) (hlen : xs.length = ys.length)
    (R : α → β → Prop)
    (hinj : ∀ g ∈ xs, ∀ j ∈ xs, ∀ h, R g h → R j h → g = j)
    (hex : ∀ g ∈ xs, ∃ h ∈ ys, R g h) :
    ∃ F : {g // g ∈ xs} → {h // h ∈ ys},
      Function.Bijective F ∧ ∀ g, R g.val (F g).val := by
  classical
  let F : {g // g ∈ xs} → {h // h ∈ ys} := fun g =>
    ⟨Classical.choose (hex g.val g.property), (Classical.choose_spec (hex g.val g.property)).1⟩
  have hF : ∀ g, R g.val (F g).val := fun g =>
    (Classical.choose_spec (hex g.val g.property)).2
  have hI : Function.Injective F := by
    intro g j he
    apply Subtype.ext
    apply hinj g.val g.property j.val j.property (F g).val (hF g)
    rw [he]
    exact hF j
  have hc : Fintype.card {g // g ∈ xs} = Fintype.card {h // h ∈ ys} := by
    rw [Fintype.card_of_subtype xs.toFinset (fun _ => List.mem_toFinset),
      Fintype.card_of_subtype ys.toFinset (fun _ => List.mem_toFinset),
      List.toFinset_card_of_nodup hxs, List.toFinset_card_of_nodup hys]
    exact hlen
  exact ⟨F,(Fintype.bijective_iff_injective_and_card F).mpr ⟨hI,hc⟩,hF⟩

/-- Once every glider has an image, bijectivity follows from N7 and Q invariance. -/
theorem gliderImage_bijection (x : Finset (Fin n)) (hx : 2*x.card < n)
    (hex : ∀ g ∈ gliders x, ∃ h ∈ gliders (fac x), GliderImage g h) :
    ∃ F : {g // g ∈ gliders x} → {h // h ∈ gliders (fac x)},
      Function.Bijective F ∧ ∀ g, GliderImage g.val (F g).val := by
  have hy : 2*(fac x).card < n := by rw [card_fac x hx]; exact hx
  refine list_relation_bijection _ _ (gliders_nodup x hx) (gliders_nodup _ hy)
    ?_ GliderImage ?_ hex
  · rw [gliders_length_eq_nu x hx,gliders_length_eq_nu _ hy]
    simp only [nu, Q_word_fac x hx]
  · intro g hg j hj h hr hs
    exact gliderImage_injective x hx g j h hg hj hr hs

noncomputable def speedGliders (x : Finset (Fin n)) (a : ℕ) : List (GlV n) := by
  classical
  exact (gliders x).filter (fun g => decide (g.speed = a))

@[simp] theorem mem_speedGliders (x : Finset (Fin n)) (a : ℕ) (g : GlV n) :
    g ∈ speedGliders x a ↔ g ∈ gliders x ∧ g.speed = a := by
  classical
  simp [speedGliders]

private theorem exact_speed_count (gs : List (GlV n)) (a : ℕ) (ha : 0 < a) :
    (gs.filter (fun g => decide (g.speed = a))).length =
      (gs.filter (fun g => decide (a-1 < g.speed))).length -
      (gs.filter (fun g => decide (a < g.speed))).length := by
  have hc : (gs.filter (fun g => decide (a-1 < g.speed))).length =
      (gs.filter (fun g => decide (g.speed = a))).length +
      (gs.filter (fun g => decide (a < g.speed))).length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      by_cases he : g.speed = a
      · have hl : a-1 < g.speed := by omega
        have hn : ¬ a < g.speed := by omega
        simp [he,hl,hn,ih,show a-1<a from by omega]
        omega
      · by_cases hl : a < g.speed
        · have hl' : a-1 < g.speed := by omega
          simp [he,hl,hl',ih,Nat.add_assoc]
        · have hl' : ¬ a-1 < g.speed := by omega
          simp [he,hl,hl',ih]
  omega

/-- Each exact speed multiplicity is invariant; no dynamic bijection is assumed. -/
theorem speedGliders_length_fac (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a : ℕ) (ha : 0 < a) : (speedGliders x a).length = (speedGliders (fac x) a).length := by
  have hy : 2*(fac x).card < n := by rw [card_fac x hx]; exact hx
  unfold speedGliders
  rw [exact_speed_count _ a ha,exact_speed_count _ a ha,
    gliders_VW x hx (a-1),gliders_VW x hx a,
    gliders_VW (fac x) hy (a-1),gliders_VW (fac x) hy a]
  simp only [Q_word_fac x hx]

/-- Forward existence restricted to one speed already supplies all predecessors. -/
theorem speedGliders_predecessor (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a : ℕ) (ha : 0 < a)
    (hex : ∀ g ∈ speedGliders x a,
      ∃ h ∈ speedGliders (fac x) a, GliderImage g h)
    (h : GlV n) (hh : h ∈ speedGliders (fac x) a) :
    ∃ g ∈ speedGliders x a, GliderImage g h := by
  classical
  have hy : 2*(fac x).card < n := by rw [card_fac x hx]; exact hx
  obtain ⟨F,hF,hR⟩ := list_relation_bijection (speedGliders x a)
    (speedGliders (fac x) a)
    ((gliders_nodup x hx).filter _) ((gliders_nodup _ hy).filter _)
    (speedGliders_length_fac x hx a ha) GliderImage
    (fun g hg j hj h hr hs => gliderImage_injective x hx g j h
      ((mem_speedGliders x a g).mp hg).1 ((mem_speedGliders x a j).mp hj).1 hr hs) hex
  obtain ⟨g,hg⟩ := hF.2 ⟨h,hh⟩
  exact ⟨g.val,g.property,by simpa only [hg] using hR g⟩

#print axioms gliders_nodup
#print axioms gliderImage_unique
#print axioms gliderImage_injective
#print axioms list_relation_bijection
#print axioms gliderImage_bijection
#print axioms speedGliders_length_fac
#print axioms speedGliders_predecessor
end MMN.Flip
