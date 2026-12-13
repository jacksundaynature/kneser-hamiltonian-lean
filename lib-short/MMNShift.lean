import MMNFlipBase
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
    translate (translate x p) q = translate x (p + q) := by grind [translate, Finset.image_image, Function.comp_def, add_assoc]
def Isolated (x : Finset (Fin n)) : Prop := ∀ i ∈ x, i + 1 ∉ x
theorem Isolated.translate {x : Finset (Fin n)} (h : Isolated x) (q : Fin n) :
    Isolated (translate x q) := fun _ hi => by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  simpa [show j + q + 1 = (j + 1) + q by abel] using h j hj
theorem fac_of_isolated {x : Finset (Fin n)} (h : Isolated x) :
    fac x = translate x 1 := by
  refine Finset.image_congr fun i hi => ?_
  have : ret x i = 2 := by
    refine ret_eq_of x i 2 (by omega) ?_ fun t ht ht2 => ?_
    · rw [show (2 : ℕ) = 1 + 1 by rfl, wsum_succ, wsum_one x i hi]; simp [sgn, h i hi]
    · rw [show t = 1 by omega, wsum_one x i hi]; decide
  simp [mate, this]
theorem iterate_fac_of_isolated {x : Finset (Fin n)} (h : Isolated x) (t : ℕ) :
    fac^[t] x = translate x (t : Fin n) := by
  induction t <;> simp_all [Function.iterate_succ_apply', fac_of_isolated (h.translate _), translate_add]
theorem isolated_has_gap {x : Finset (Fin n)} (h : Isolated x)
    (hx : 0 < x.card) (hn : 2 * x.card < n) :
    ∃ i ∈ x, i + 2 ∉ x := by
  by_contra hnogo
  push Not at hnogo
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hx
  obtain ⟨c, hcx, hcf⟩ := exists_unmatched x hn
  have hm : ∀ r : ℕ, i + ((2 * r : ℕ) : Fin n) ∈ x := fun r => by
    induction r with
    | zero => simpa using hi
    | succ r ih => convert hnogo _ ih using 1; push_cast; ring
  have he : c = i + ((2 * ((c - i).val / 2) : ℕ) : Fin n) + (((c - i).val % 2 : ℕ) : Fin n) := by
    rw [add_assoc, ← Nat.cast_add, Nat.div_add_mod]; simp
  rcases Nat.mod_two_eq_zero_or_one (c - i).val with hr | hr <;> rw [hr] at he
  · apply hcx
    rw [he]
    simpa using hm _
  · apply hcf
    rw [he, fac_of_isolated h]
    simpa using hm _
theorem openBlock_one_of_isolated_gap {x : Finset (Fin n)} (h : Isolated x)
    {i : Fin n} (hi : i ∈ x) (hg : i + 2 ∉ x) : OpenBlock 1 i x := ⟨fun j hj => by simp [show j = 0 by omega, hi], fun j hj => by simpa [show j = 0 by omega] using h i hi, by simpa using hg,
  by rw [fac_of_isolated h, show i + ((2 * 1 : ℕ) : Fin n) = (i + 1) + 1 by push_cast; ring, mem_translate]; exact h i hi⟩
theorem openBlock_one_translate {x : Finset (Fin n)} (h : Isolated x)
    {i : Fin n} (hi : i ∈ x) (hg : i + 2 ∉ x) (q : Fin n) :
    OpenBlock 1 (i + q) (translate x q) := openBlock_one_of_isolated_gap (h.translate q) ((mem_translate x i q).mpr hi) (by simpa [show i + q + 2 = (i + 2) + q by abel] using hg)
end MMN.Flip
