import MMNGliderErasureFrame
namespace MMN.Glider
open KneserW
def Slope (Us : List (List Bool)) : Prop :=
  ∀ (i : ℕ) (hi : i < Us.length), maxH Us[i] + i < Us.length
theorem slope_last_empty (Us : List (List Bool)) (U : List Bool)
    (hU : IsDyck U) (hs : Slope (Us++[U])) : U=[] := by
  have hh := hs Us.length (by simp)
  simp at hh
  by_contra hn
  have := maxH_pos hU hn
  omega
theorem slope_del_init (Us : List (List Bool))
    (hU : ∀ U ∈ Us, IsDyck U) (hs : Slope (Us++[[]])) : Slope (Us.map r10) := by
  intro i hi
  have hi' : i < Us.length := by simpa using hi
  have hb := hs i (by simp; omega)
  simp only [List.length_append, List.length_singleton, List.getElem_append_left hi'] at hb
  have hd := r10_maxH_le Us[i] (hU Us[i] (List.getElem_mem hi')) (Us.length-1-i) (by omega)
  simp only [List.getElem_map, List.length_map]
  omega
theorem count_rise (Us : List (List Bool)) :
    (rise Us).count true = Us.length + (Us.map fun U => U.count true).sum := by
  induction Us with
  | nil => simp [rise]
  | cons U Us ih =>
    simp [rise] at ih ⊢
    omega
theorem count_fall (Vs : List (List Bool)) (hV : ∀ V ∈ Vs, IsDyck V) :
    (fall Vs).count true = (Vs.map fun V => V.count true).sum := by
  induction Vs with
  | nil => simp [fall]
  | cons V Vs ih =>
    have hc' : (V.map not).count true = V.count true := by
      simpa [fU,xU] using count_fU [V] (by simpa using hV V (by simp))
    simp only [fall, List.map_cons, List.flatten_cons, List.count_append, List.sum_cons] at ih ⊢
    rw [hc', ih (fun U hU => hV U (by simp [hU]))]
    simp
@[simp] theorem bq_nil (s : ℕ) : bq s [] = 0 := by simp [bq,iterate_r10_nil]
theorem bq_succ (s : ℕ) (D : List Bool) : bq (s+1) D = bq s (r10 D) := by
  simp only [bq,Function.iterate_succ_apply]
theorem split_last {α : Type*} (xs : List α) (hne : xs ≠ []) :
    ∃ ys a, xs = ys++[a] :=
  ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
theorem bq_frame (s : ℕ) (Us Vs : List (List Bool))
    (hlen : Us.length = Vs.length)
    (hU : ∀ U ∈ Us, IsDyck U) (hV : ∀ V ∈ Vs, IsDyck V)
    (hsU : Slope Us) (hsV : Slope Vs) :
    bq s (rise Us ++ fall Vs) = Us.length-s +
      (Us.map (bq s)).sum + (Vs.map (bq s)).sum := by
  induction s generalizing Us Vs with
  | zero =>
    simp only [bq,Function.iterate_zero, id_eq, Nat.sub_zero, List.count_append]
    rw [count_rise, count_fall Vs hV]
    rfl
  | succ s ih =>
    by_cases hu : Us=[]
    · have hv : Vs=[] := by simpa [hu] using hlen.symm
      simp [hu,hv,rise,fall]
    · obtain ⟨Us',U,rfl⟩ := split_last Us hu
      have hv : Vs ≠ [] := by intro hv; simp [hv] at hlen
      obtain ⟨Vs',V,rfl⟩ := split_last Vs hv
      obtain rfl := slope_last_empty Us' U (hU U (by simp)) hsU
      obtain rfl := slope_last_empty Vs' V (hV V (by simp)) hsV
      have hU' : ∀ U ∈ Us', IsDyck U := fun U h => hU U (by simp [h])
      have hV' : ∀ V ∈ Vs', IsDyck V := fun V h => hV V (by simp [h])
      rw [bq_succ, r10_frame Us' Vs' hU' hV', ih _ _ (by simpa using hlen)
        (by simpa using fun E hE => (hU' E hE).del) (by simpa using fun E hE => (hV' E hE).del)
        (slope_del_init Us' hU' hsU) (slope_del_init Vs' hV' hsV)]
      have he : bq (s+1) = fun D => bq s (r10 D) := funext (bq_succ s)
      simp only [he, List.length_map, List.length_append, List.length_singleton,
        List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, KneserW.r10_nil, bq_nil, add_zero, List.map_map, Function.comp_def]
      congr 2
      omega
end MMN.Glider
