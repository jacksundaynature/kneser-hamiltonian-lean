import MMNShift

/-! Translation covariance of the factor map, and rigidly translating tracks. -/
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem wsum_translate (x : Finset (Fin n)) (q i : Fin n) (d : ℕ) :
    wsum (translate x q) (i + q) d = wsum x i d := by
  unfold wsum
  apply Finset.sum_congr rfl
  intro j hj
  simp only [show i + q + (j : Fin n) = (i + (j : Fin n)) + q by abel,
    sgn, mem_translate]

theorem ret_translate (x : Finset (Fin n)) (q i : Fin n) :
    ret (translate x q) (i + q) = ret x i := by
  have he : wsum (translate x q) (i+q) = wsum x i :=
    funext (wsum_translate x q i)
  unfold ret
  split_ifs with ht hx hx
  · apply Nat.find_congr'
    intro d
    rw [wsum_translate]
  · exact False.elim (hx (by simpa only [he] using ht))
  · exact False.elim (ht (by simpa only [he] using hx))
  · rfl

theorem mate_translate (x : Finset (Fin n)) (q i : Fin n) :
    mate (translate x q) (i + q) = mate x i + q := by
  simp only [mate, ret_translate]
  abel

theorem fac_translate (x : Finset (Fin n)) (q : Fin n) :
    fac (translate x q) = translate (fac x) q := by
  classical
  simp only [fac, translate, Finset.image_image, Function.comp_def]
  apply Finset.image_congr
  intro i hi
  exact mate_translate x q i

theorem OpenBlock.translate {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) (q : Fin n) :
    OpenBlock a (st + q) (translate x q) := by
  rcases h with ⟨hA,hB,hc,hcf⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    simpa only [show st + q + (j : Fin n) = (st + (j : Fin n)) + q by abel,
      mem_translate] using hA j hj
  · intro j hj
    simpa only [show st + q + ((a+j : ℕ) : Fin n) =
      (st + ((a+j : ℕ) : Fin n)) + q by abel, mem_translate] using hB j hj
  · simpa only [show st + q + ((2*a : ℕ) : Fin n) =
      (st + ((2*a : ℕ) : Fin n)) + q by abel, mem_translate] using hc
  · simpa only [fac_translate, show st + q + ((2*a : ℕ) : Fin n) =
      (st + ((2*a : ℕ) : Fin n)) + q by abel, mem_translate] using hcf

theorem iterate_fac_of_translate {x : Finset (Fin n)} {a : ℕ}
    (h : fac x = translate x (a : Fin n)) (t : ℕ) :
    fac^[t] x = translate x ((t*a : ℕ) : Fin n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, fac_translate, h, translate_add]
    congr 1
    push_cast
    ring

theorem advancingTrack_of_translate {x : Finset (Fin n)} {a : ℕ}
    (h : fac x = translate x (a : Fin n)) {st : Fin n}
    (ho : OpenBlock a st x) : AdvancingTrack x a := by
  refine ⟨st,id,rfl,fun t => Or.inr rfl,fun r => ⟨r,le_rfl⟩,?_⟩
  intro t ht
  simpa only [id_eq, iterate_fac_of_translate h] using
    ho.translate (((t+1)*a : ℕ) : Fin n)

#print axioms wsum_translate
#print axioms ret_translate
#print axioms mate_translate
#print axioms fac_translate
#print axioms OpenBlock.translate
#print axioms iterate_fac_of_translate
#print axioms advancingTrack_of_translate
end MMN.Flip
