import MMNOpenRecognition
namespace MMN.Flip
open KneserFactor KneserW MMN.Glider Fin.CommRing
variable {n : ℕ} [NeZero n]
def GliderImage (g h : GlV n) : Prop := h = g ∨ h.A = g.B
theorem glider_B_nonempty (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g : GlV n) (hg : g ∈ gliders x) : g.B ≠ [] := by have := gliders_wf x hx g hg; grind
theorem gliders_nodup (x : Finset (Fin n)) (hx : 2*x.card < n) :
    (gliders x).Nodup := (List.nodup_flatMap.mp (gliders_partition x hx).1).2.imp_of_mem fun {g _} hg _ hd he => by
  subst he
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (glider_B_nonempty x hx g hg)
  exact List.disjoint_left.mp hd (List.mem_append_right _ hp) (List.mem_append_right _ hp)
theorem gliderImage_injective (x : Finset (Fin n)) (hx : 2*x.card < n)
    (g j h : GlV n) (hg : g ∈ gliders x) (hj : j ∈ gliders x)
    (hr : GliderImage g h) (hs : GliderImage j h) : g = j := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (glider_B_nonempty x hx g hg)
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (glider_B_nonempty x hx j hj)
  have h1 := glider_eq_of_shared_position x hx g j hg hj p
  have h2 := glider_eq_of_shared_position x hx g j hg hj q
  rcases hr with rfl | hr <;> rcases hs with hs | hs <;> simp_all
noncomputable def speedGliders (x : Finset (Fin n)) (a : ℕ) : List (GlV n) := by
  classical
  exact (gliders x).filter (fun g => decide (g.speed = a))
@[simp] theorem mem_speedGliders (x : Finset (Fin n)) (a : ℕ) (g : GlV n) :
    g ∈ speedGliders x a ↔ g ∈ gliders x ∧ g.speed = a := by simp [speedGliders]
private theorem exact_speed_count (gs : List (GlV n)) (a : ℕ) (ha : 0 < a) :
    (gs.filter (fun g => decide (g.speed = a))).length =
      (gs.filter (fun g => decide (a-1 < g.speed))).length -
      (gs.filter (fun g => decide (a < g.speed))).length := by
  suffices (gs.filter (fun g => decide (a-1 < g.speed))).length = (gs.filter (fun g => decide (g.speed = a))).length + (gs.filter (fun g => decide (a < g.speed))).length by omega
  induction gs <;> grind
theorem speedGliders_length_fac (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a : ℕ) (ha : 0 < a) : (speedGliders x a).length = (speedGliders (fac x) a).length := by
  have hy : 2*(fac x).card < n := by rwa [card_fac x hx]
  simp only [speedGliders, exact_speed_count _ a ha, gliders_VW x hx, gliders_VW _ hy, Q_word_fac x hx]
theorem speedGliders_predecessor (x : Finset (Fin n)) (hx : 2*x.card < n)
    (a : ℕ) (ha : 0 < a)
    (hex : ∀ g ∈ speedGliders x a,
      ∃ h ∈ speedGliders (fac x) a, GliderImage g h)
    (h : GlV n) (hh : h ∈ speedGliders (fac x) a) :
    ∃ g ∈ speedGliders x a, GliderImage g h := by
  classical
  choose F hF hR using hex
  obtain ⟨g, hg, rfl⟩ := Finset.surj_on_of_inj_on_of_card_le (fun g hg => F g (List.mem_toFinset.1 hg))
    (fun g hg => List.mem_toFinset.2 (hF _ _))
    (fun g j hg hj he => gliderImage_injective x hx g j _ ((mem_speedGliders x a g).1 (List.mem_toFinset.1 hg)).1
      ((mem_speedGliders x a j).1 (List.mem_toFinset.1 hj)).1 (hR _ _) (he ▸ hR j _))
    (by
      have hN : ∀ y : Finset (Fin n), 2*y.card < n → (speedGliders y a).Nodup := fun y hy => (gliders_nodup y hy).filter _
      rw [List.toFinset_card_of_nodup (hN _ (by rwa [card_fac x hx])), List.toFinset_card_of_nodup (hN x hx),
        speedGliders_length_fac x hx a ha])
    h (List.mem_toFinset.2 hh)
  grind
end MMN.Flip
