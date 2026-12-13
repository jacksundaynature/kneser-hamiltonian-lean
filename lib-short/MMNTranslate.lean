import MMNShift
namespace MMN.Flip
open KneserFactor Fin.CommRing
variable {n : ℕ} [NeZero n]
theorem wsum_translate (x : Finset (Fin n)) (q i : Fin n) (d : ℕ) :
    wsum (translate x q) (i + q) d = wsum x i d := by simp only [wsum, sgn, add_right_comm _ q, mem_translate]
theorem ret_translate (x : Finset (Fin n)) (q i : Fin n) :
    ret (translate x q) (i + q) = ret x i := by unfold ret; rw [funext (wsum_translate x q i)]
theorem mate_translate (x : Finset (Fin n)) (q i : Fin n) :
    mate (translate x q) (i + q) = mate x i + q := by grind [mate, ret_translate]
theorem fac_translate (x : Finset (Fin n)) (q : Fin n) :
    fac (translate x q) = translate (fac x) q := by
  simp only [fac, translate, Finset.image_image, Function.comp_def]
  exact Finset.image_congr fun i _ => mate_translate x q i
theorem OpenBlock.translate {x : Finset (Fin n)} {a : ℕ} {st : Fin n}
    (h : OpenBlock a st x) (q : Fin n) :
    OpenBlock a (st + q) (translate x q) := by simpa only [OpenBlock, add_right_comm _ q, mem_translate, fac_translate] using h
theorem iterate_fac_of_translate {x : Finset (Fin n)} {a : ℕ}
    (h : fac x = translate x (a : Fin n)) (t : ℕ) :
    fac^[t] x = translate x ((t*a : ℕ) : Fin n) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, fac_translate, h, translate_add]; push_cast; ring_nf
theorem advancingTrack_of_translate {x : Finset (Fin n)} {a : ℕ}
    (h : fac x = translate x (a : Fin n)) {st : Fin n}
    (ho : OpenBlock a st x) : AdvancingTrack x a := ⟨st,id,rfl,fun t => .inr rfl,fun r => ⟨r,le_rfl⟩,fun t _ => by simpa only [id_eq, iterate_fac_of_translate h] using ho.translate (((t+1)*a : ℕ) : Fin n)⟩
end MMN.Flip
