import MMNDisjCoverTools

/-! The exceptional branches of the odd-speed coverage decision. -/
namespace MMN.Disj
open KneserW KneserFactor MMN.Part MMN.Rules Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem dk_last_zero (u : List Bool) (hu : Dp u) : (dk u).getLast? = some .zero := by
  obtain ⟨v,hv⟩ := hu.1.shape hu.2
  rw [hv,dk_cons,dk_append]
  change ((Sym.one :: dk v) ++ [Sym.zero]).getLast? = some Sym.zero
  exact List.getLast?_concat

theorem endsF_terminal (e : ℕ) (u : List Bool) (hu : IsDyck u)
    (he : EndsF (F e ++ dk u)) : u = [] := by
  by_contra hne
  have hl : (F e ++ dk u).getLast? = some .zero := by
    rw [List.getLast?_append,dk_last_zero u ⟨hu,hne⟩]; rfl
  rcases he with he | he
  · simp [he] at hl
  · rw [he] at hl; cases hl

theorem cover_five_shape (p : Fin n) (x : Finset (Fin n)) (r a c : ℕ)
    (u w : List Bool) (t : List Sym) (hn : 2*x.card+3  ≤  n)
    (hr : r<n) (hu : IsDyck u) (ha : 1 ≤ a) (hw : Dp w) (ht : Good t) (htf : EndsF t)
    (hs : (sym x).rotate r = dk u ++ dk (bb a) ++ F c ++ [.free] ++ dk w ++ [.free] ++ t)
    (hp : hits p r u.length (u.length+a)) (hav : a=vv x 1) (hodd : a%2=1)
    (hac : a=1 ∨ c ≤ 1) : ∃ i, 2 ≤ i ∧ i ≤ 9 ∧ Pat i p x := by
  by_cases hE1 : ¬ (a=1 ∧ c=0 ∧ V23 x ∧ u=bb (vv x 2))
  · by_cases hE2 : ¬ (a=1 ∧ V23 x ∧ w=bb (vv x 2)) ∨ (c=0 ∧ w=[true,false])
    · exact ⟨5,by omega,by omega,r,u,a,c,w,t,hr,hu,ha,
        by simpa [dk_bb_pos a ha,List.append_assoc] using hs,hp,hw,htf,hav,hodd,hac,hE1,hE2⟩
    · have hex : a=1 ∧ V23 x ∧ w=bb (vv x 2) := by tauto
      have hnot : ¬ (c=0 ∧ w=[true,false]) := by tauto
      obtain ⟨rfl,hv,rfl⟩ := hex
      let b := vv x 2
      have hb : 1 ≤ b := vv2_pos x (by omega) hv
      have hbc : 2 ≤ b ∨ 1 ≤ c := by
        by_contra hh
        have hb1 : b=1 := by omega
        have hc0 : c=0 := by omega
        exact hnot ⟨hc0,by change bb b = _; rw [hb1]; rfl⟩
      rcases good_leading t ht with ⟨e,v,hvD,htv⟩ | ⟨e,v,T,hvD,hT,htv⟩
      · have hvnil : v=[] := endsF_terminal e v hvD (htv ▸ htf)
        subst v
        simp only [dk_nil,List.append_nil] at htv
        subst t
        have hune : u≠[] := by
          intro hu0
          have hs' : (sym x).rotate r = dk (bb 1) ++ .free :: (F c ++ dk (bb b) ++ F (e+1)) := by
            have heF : F (e+1) = .free :: F e := by simp only [F,List.replicate_succ]
            simpa only [hu0,dk_nil,List.nil_append,b,List.append_assoc,List.cons_append,
              F_cons_append,heF] using hs
          have hn2 := two_hills_nu x r 1 b c (e+1) (by omega) hb hs'
          have := hv.1
          omega
        by_cases h8 : 2 ≤ b ∨ c=1
        · refine ⟨8,by omega,by omega,r,u,c,b,e,hr,⟨hu,hune⟩,hb,?_,hp,hv,rfl,h8⟩
          simpa only [b,show dk (bb 1) = [.one,.zero] by rfl,dk_bb_pos _ hb,
            List.append_assoc,List.cons_append,List.nil_append,List.append_nil,F_cons_append,F_snoc] using hs
        · have hb1 : b=1 := by omega
          have hc : 2 ≤ c := by omega
          have hv3 : 1<vv x 3 := by have := hv.2; change b < vv x 3 at this; omega
          refine ⟨9,by omega,by omega,r,u,c-2,e,hr,⟨hu,hune⟩,?_,hp,hv.1,hv3⟩
          have hcF : F c ++ [.free] = F (c-2) ++ F 3 := by
            rw [← F_add]; simp only [F,← List.replicate_succ']; congr 1; omega
          have hs' := hs
          change (sym x).rotate r = dk u ++ dk (bb 1) ++ F c ++ [.free] ++ dk (bb b) ++ [.free] ++ F e at hs'
          rw [hb1] at hs'
          have heF : [.free] ++ F e = F e ++ [.free] := by simpa using (F_snoc e).symm
          have hs'' : (sym x).rotate r = dk u ++ [.one,.zero] ++
              (F c ++ [.free]) ++ [.one,.zero] ++ ([.free] ++ F e) := by
            simpa only [show dk (bb 1) = [.one,.zero] by rfl,List.append_assoc] using hs'
          rw [hcF,heF] at hs''
          simpa only [List.append_assoc] using hs''
      · obtain ⟨j,hj0,hj,hpj⟩ := hp
        have hj : j=u.length := by omega
        subst j
        let s := (r+u.length)%n
        have hs' : (sym x).rotate s = [.one,.zero] ++ F c ++ [.free] ++ O b ++ Z b ++
            F e ++ [.free] ++ dk v ++ [.free] ++ (T ++ dk u) := by
          have hrot := rotate_after_prefix x r (dk u) _
            (by simpa only [List.append_assoc] using hs)
          simpa [s,dk_length,htv,Tail,dk_bb,b,O,Z,List.append_assoc,F_cons_append] using hrot
        refine ⟨7,by omega,by omega,s,c,b,e,v,T++dk u,Nat.mod_lt _ (Nat.pos_of_neZero n),hs',?_,hvD,hv,rfl,hbc⟩
        exact ⟨0,le_rfl,by omega,by simpa [s,Nat.add_zero,fin_cast_mod] using hpj⟩
  · have hex : a=1 ∧ c=0 ∧ V23 x ∧ u=bb (vv x 2) := by tauto
    obtain ⟨rfl,rfl,hv,rfl⟩ := hex
    have hb : 1 ≤ vv x 2 := vv2_pos x (by omega) hv
    refine ⟨6,by omega,by omega,r,vv x 2,w,t,hr,hb,?_,?_,hw,htf,hv,rfl⟩
    · simpa only [show dk (bb 1) = [.one,.zero] by rfl,dk_bb_pos _ hb,F,List.replicate_zero,
        List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using hs
    · simpa [bb,two_mul] using hp

end MMN.Disj
