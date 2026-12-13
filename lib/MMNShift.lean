import MMNFlipBase

/-! Spatial translation and exact dynamics when all ones are isolated. -/

namespace MMN.Flip

open KneserFactor Fin.CommRing

variable {n : ℕ} [NeZero n]

def translate (x : Finset (Fin n)) (q : Fin n) : Finset (Fin n) :=
  x.image (fun i => i + q)

@[simp] theorem mem_translate (x : Finset (Fin n)) (i q : Fin n) :
    i + q ∈ translate x q ↔ i ∈ x := by
  simp [translate]

@[simp] theorem translate_zero (x : Finset (Fin n)) : translate x 0 = x := by
  simp [translate]

theorem translate_add (x : Finset (Fin n)) (p q : Fin n) :
    translate (translate x p) q = translate x (p + q) := by
  simp only [translate, Finset.image_image, Function.comp_def, add_assoc]

def Isolated (x : Finset (Fin n)) : Prop := ∀ i ∈ x, i + 1 ∉ x

theorem Isolated.translate {x : Finset (Fin n)} (h : Isolated x) (q : Fin n) :
    Isolated (translate x q) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  simpa [show j + q + 1 = (j + 1) + q by abel] using h j hj

theorem fac_of_isolated {x : Finset (Fin n)} (h : Isolated x) :
    fac x = translate x 1 := by
  classical
  apply Finset.image_congr
  intro i hi
  have hr : ret x i = 2 := by
    apply ret_eq_of x i 2 (by omega)
    · rw [show (2 : ℕ) = 1 + 1 by rfl, wsum_succ, wsum_one x i hi]
      simp [sgn, h i hi]
    · intro t ht ht2
      have : t = 1 := by omega
      rw [this, wsum_one x i hi]
      decide
  simp [mate, hr]

theorem iterate_fac_of_isolated {x : Finset (Fin n)} (h : Isolated x) (t : ℕ) :
    fac^[t] x = translate x (t : Fin n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, fac_of_isolated (h.translate _), translate_add]
    simp

theorem isolated_has_gap {x : Finset (Fin n)} (h : Isolated x)
    (hx : 0 < x.card) (hn : 2 * x.card < n) :
    ∃ i ∈ x, i + 2 ∉ x := by
  classical
  by_contra hnogo
  push Not at hnogo
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hx
  obtain ⟨c, hcx, hcf⟩ := exists_unmatched x hn
  have hm : ∀ r : ℕ, i + ((2 * r : ℕ) : Fin n) ∈ x := by
    intro r
    induction r with
    | zero => simpa using hi
    | succ r ih =>
      have := hnogo _ ih
      convert this using 1 <;> push_cast <;> ring
  let d := (c - i).val
  have he : c = i + ((2 * (d / 2) : ℕ) : Fin n) + ((d % 2 : ℕ) : Fin n) := by
    rw [add_assoc, ← Nat.cast_add, Nat.div_add_mod]
    simp [d]
  have hr : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hr with hr | hr
  · apply hcx
    rw [he, hr]
    simpa using hm (d / 2)
  · apply hcf
    rw [he, hr, fac_of_isolated h]
    simpa using hm (d / 2)

theorem openBlock_one_of_isolated_gap {x : Finset (Fin n)} (h : Isolated x)
    {i : Fin n} (hi : i ∈ x) (hg : i + 2 ∉ x) : OpenBlock 1 i x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have : j = 0 := by omega
    simpa [this] using hi
  · intro j hj
    have : j = 0 := by omega
    simpa [this] using h i hi
  · simpa using hg
  · rw [fac_of_isolated h]
    have he : i + ((2 * 1 : ℕ) : Fin n) = (i + 1) + 1 := by push_cast; ring
    rw [he, mem_translate]
    exact h i hi

theorem openBlock_one_translate {x : Finset (Fin n)} (h : Isolated x)
    {i : Fin n} (hi : i ∈ x) (hg : i + 2 ∉ x) (q : Fin n) :
    OpenBlock 1 (i + q) (translate x q) := by
  apply openBlock_one_of_isolated_gap (h.translate q)
  · exact (mem_translate x i q).mpr hi
  · simpa [show i + q + 2 = (i + 2) + q by abel] using hg

theorem advancingTrack_one_of_isolated {x : Finset (Fin n)} (h : Isolated x)
    (hx : 0 < x.card) (hn : 2 * x.card < n) : AdvancingTrack x 1 := by
  obtain ⟨i, hi, hg⟩ := isolated_has_gap h hx hn
  refine ⟨i, id, rfl, fun t => Or.inr rfl, fun r => ⟨r, le_rfl⟩, ?_⟩
  intro t ht
  simpa only [id_eq, mul_one, iterate_fac_of_isolated h] using
    openBlock_one_translate h hi hg ((t + 1 : ℕ) : Fin n)

end MMN.Flip
