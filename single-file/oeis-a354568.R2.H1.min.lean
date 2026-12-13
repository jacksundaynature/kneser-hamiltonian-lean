import OMAReductions.R_oeis_a354568_R2
namespace ak
open List
def aX:List Bool→List Bool
  | [] => []
  | [a] => [a]
  | true::false::t=>aX t
  | true::true::t=>true::aX (true::t)
  | false::b::t=>false::aX (b::t)
termination_by l=>l.length
def kM:List Bool→List Bool
  | [] => []
  | [a] => [a]
  | false::true::t=>kM t
  | false::false::t=>false::kM (false::t)
  | true::b::t=>true::kM (b::t)
termination_by l=>l.length
@[simp] theorem jO:aX [] = [] :=by simp [aX]
@[simp] theorem M3 (a:Bool) :aX [a] = [a] :=by simp [aX]
@[simp] theorem qC (t:List Bool) :aX (true::false::t) =aX t:=by simp [aX]
@[simp] theorem gq (t:List Bool) :aX (true::true::t) =true::aX (true::t) :=by
  simp [aX]
@[simp] theorem nJ (t:List Bool) :aX (false::t) =false::aX t:=by
  cases t with
  | nil=>simp [aX]
  | cons b t=>simp [aX]
@[simp] theorem QZ:kM [] = [] :=by simp [kM]
@[simp] theorem Q0 (t:List Bool) :kM (false::true::t) =kM t:=by simp [kM]
@[simp] theorem Q1 (t:List Bool) :kM (false::false::t) =false::kM (false::t) :=by
  simp [kM]
@[simp] theorem M4 (t:List Bool) :kM (true::t) =true::kM t:=by
  cases t with
  | nil=>simp [kM]
  | cons b t=>simp [kM]
theorem po: ∀l:List Bool,(aX l).map not=kM (l.map not)
  | [] =>by simp
  | [a] =>by cases a<;>simp [kM]
  | true::false::t=>by simp [po t]
  | true::true::t=>by
      have:=po (true::t)
      simp only [gq,map_cons,Bool.not_true] at this ⊢
      rw [this];simp
  | false::b::t=>by
      have:=po (b::t)
      simp only [nJ,map_cons,Bool.not_false,M4] at this ⊢
      rw [this]
termination_by l=>l.length
theorem yB: ∀m:List Bool,
    aX m=kM (false:: (m++ [true])) ∧aX (true::m) =kM (m++ [true])
  | [] =>by simp [kM]
  | false::m=>by
      obtain ⟨h1,-⟩ :=yB m
      refine ⟨?_,?_⟩
      ·simp [h1]
      ·simp [h1]
  | true::m=>by
      obtain ⟨-,h2⟩ :=yB m
      refine ⟨?_,?_⟩
      ·simp [h2]
      ·rw [gq,h2];simp
def Sep (u v:List Bool) :Prop:=u.getLast? ≠some true∨v.head? ≠some false
theorem dU: ∀u v:List Bool,Sep u v→aX (u++v) =aX u++aX v
  | [],v,_=>by simp
  | [a],v,h=>by
      cases a with
      | false=>simp
      | true=>
        cases v with
        | nil=>simp
        | cons b t=>
          cases b with
          | false=>simp [Sep] at h
          | true=>simp
  | true::false::t,v,h=>by
      have h' :Sep t v:=by
        rcases h with h | h
        · cases t with
          | nil=>left;simp
          | cons c t=>left;simpa [List.getLast?_cons_cons] using h
        ·right;exact h
      simp [dU t v h']
  | true::true::t,v,h=>by
      have h' :Sep (true::t) v:=by
        rcases h with h | h
        ·left;simpa [List.getLast?_cons_cons] using h
        ·right;exact h
      have:=dU (true::t) v h'
      simp only [cons_append,gq] at this ⊢
      rw [this]
  | false::b::t,v,h=>by
      have h' :Sep (b::t) v:=by
        rcases h with h | h
        ·left;simpa [List.getLast?_cons_cons] using h
        ·right;exact h
      have:=dU (b::t) v h'
      simp only [cons_append,nJ] at this ⊢
      rw [this]
termination_by u=>u.length
def rc (y:List Bool) :List Bool:=
  if y.getLast? =some true∧y.head? =some false then aX y.tail.dropLast else aX y
theorem jl (y:List Bool) (h:y.getLast? ≠some true) :rc y=aX y:=by
  simp [rc,h]
theorem jP (y:List Bool) (h:y.head? ≠some false) :rc y=aX y:=by
  simp [rc,h]
theorem yC (m:List Bool) :rc (false:: (m++ [true])) =aX m:=by
  have h1: (false:: (m++ [true])).getLast? =some true:=by
    rw [←List.cons_append,List.getLast?_append];simp
  rw [rc,if_pos ⟨h1,by simp⟩]
  simp
theorem oe (m:List Bool) :rc (m++ [false]) =aX (m++ [false]) :=
  jl _ (by simp)
theorem kN (a:Bool) (l:List Bool) : (a::l) ~r (l++ [a]) :=
  ⟨1,by simp⟩
theorem Ap (a:Bool) (t:List Bool) :rc (t++ [a]) ~r rc (a::t) :=by
  rcases List.eq_nil_or_concat t with rfl | ⟨L,b,rfl⟩
  ·exact List.IsRotated.refl _
  simp only [List.concat_eq_append]
  cases a with
  | true=>
    cases L with
    | nil=>
      cases b with
      | true=>exact List.IsRotated.refl _
      | false=>
        have e1:rc ([] ++ [false] ++ [true]) = [] :=by
          have:=yC [];simpa using this
        have e2:rc (true:: ([] ++ [false])) = [] :=by
          rw [jP _ (by simp)];simp
        rw [e1,e2]
    | cons c L=>
      cases c with
      | false=>
        have e1:rc (false::L++ [b] ++ [true]) =aX (L++ [b]) :=by
          have:=yC (L++ [b]);simpa using this
        have e2:rc (true:: (false::L++ [b])) =aX (L++ [b]) :=by
          rw [jP _ (by simp)];simp
        rw [e1,e2]
      | true=>
        have e1:rc (true::L++ [b] ++ [true]) =aX (true:: (L++ [b])) ++ [true] :=by
          rw [jP _ (by simp)]
          have:=dU (true:: (L++ [b])) [true] (Or.inr (by simp))
          simpa using this
        have e2:rc (true:: (true::L++ [b])) =true::aX (true:: (L++ [b])) :=by
          rw [jP _ (by simp)];simp
        rw [e1,e2];exact (kN _ _).symm
  | false=>
    cases b with
    | true=>
      have e1:rc (L++ [true] ++ [false]) =aX L:=by
        rw [oe]
        have:=dU L [true,false] (Or.inr (by simp))
        simpa using this
      have e2:rc (false:: (L++ [true])) =aX L:=yC L
      rw [e1,e2]
    | false=>
      have e1:rc (L++ [false] ++ [false]) =aX (L++ [false]) ++ [false] :=by
        rw [oe]
        have:=dU (L++ [false]) [false] (Or.inl (by simp))
        simpa using this
      have e2:rc (false:: (L++ [false])) =false::aX (L++ [false]) :=by
        have:=oe (false::L);simpa using this
      rw [e1,e2];exact (kN _ _).symm
theorem zC (y:List Bool) : ∀n,rc (y.rotate n) ~r rc y
  | 0=>by simp only [rotate_zero];exact List.IsRotated.refl _
  | n +1=>by
      have ih:=zC y n
      rw [←List.rotate_rotate]
      refine List.IsRotated.trans ?_ ih
      generalize y.rotate n=z
      cases z with
      | nil=>exact List.IsRotated.refl _
      | cons a t=>simpa using Ap a t
theorem tA {y y' :List Bool} (h:y ~r y') :rc y ~r rc y' :=by
  obtain ⟨n,rfl⟩ :=h
  exact (zC y n).symm
def Q (s:ℕ) (y:List Bool) :ℕ:= (rc^[s] y).count true
theorem ct (s:ℕ) : ∀ {y y' :List Bool},y ~r y' →Q s y=Q s y' :=by
  induction s with
  | zero=>intro y y' h;exact h.perm.count_eq true
  | succ s ih=>
    intro y y' h
    simp only [Q,Function.iterate_succ_apply]
    exact ih (tA h)
def ht:List Bool→ℤ
  | [] =>0
  | a::l=> (if a then 1 else-1) +ht l
@[simp] theorem qD:ht [] =0:=rfl
@[simp] theorem c3 (a:Bool) (l:List Bool) :ht (a::l) = (if a then 1 else-1) +ht l:=rfl
theorem bB (u v:List Bool) :ht (u++v) =ht u+ht v:=by
  induction u with
  | nil=>simp
  | cons a u ih=>simp [ih];ring
def ah (D:List Bool) :Prop:=ht D=0∧ ∀i,0≤ht (D.take i)
theorem wX: ∀l:List Bool,ht (aX l) =ht l
  | [] =>by simp
  | [a] =>by simp
  | true::false::t=>by simp [wX t]
  | true::true::t=>by
      have:=wX (true::t)
      rw [gq,c3,this];simp
  | false::b::t=>by
      have:=wX (b::t)
      rw [nJ,c3,this];simp
termination_by l=>l.length
theorem nK: ∀ (l:List Bool) (h:ℤ),(∀i,0≤h+ht (l.take i)) →
    ∀i,0≤h+ht ((aX l).take i)
  | [],h,H=>by simpa using H
  | [a],h,H=>by simpa using H
  | true::false::t,h,H=>by
      rw [qC]
      refine nK t h fun i=> ?_
      have:=H (i+2);simpa using this
  | true::true::t,h,H=>by
      intro i
      rw [gq]
      cases i with
      | zero=>simpa using H 0
      | succ i=>
        have:=nK (true::t) (h+1) (fun j=>by
          have:=H (j+1);simp only [take_succ_cons,c3] at this;simp at this ⊢;linarith) i
        simp only [take_succ_cons,c3,if_true];linarith
  | false::b::t,h,H=>by
      intro i
      rw [nJ]
      cases i with
      | zero=>simpa using H 0
      | succ i=>
        have:=nK (b::t) (h-1) (fun j=>by
          have:=H (j+1);simp only [take_succ_cons,c3] at this;simp at this ⊢;linarith) i
        simp only [take_succ_cons,c3];simp;linarith
termination_by l=>l.length
theorem ah.del {D:List Bool} (hD:ah D) :ah (aX D) :=
  ⟨by rw [wX];exact hD.1,fun i=>by simpa using nK D 0 (by simpa using hD.2) i⟩
theorem ah.iY {D:List Bool} (hD:ah D) : ∀s,ah (aX^[s] D)
  | 0=>hD
  | s+1=>by rw [Function.iterate_succ_apply'];exact (hD.iY s).del
theorem ah.shape {D:List Bool} (hD:ah D) (ax:D≠ []) :
    ∃m,D=true:: (m++ [false]) :=by
  obtain ⟨a,E,rfl⟩ :=List.exists_cons_of_ne_nil ax
  have ha:a=true:=by
    have:=hD.2 1;cases a<;>simp at this ⊢
  subst ha
  rcases List.eq_nil_or_concat E with rfl | ⟨m,b,rfl⟩
  ·have:=hD.1;simp at this
  simp only [List.concat_eq_append] at*
  · refine ⟨m,?_⟩
    cases b with
    | false=>rfl
    | true=>
      have h1:=hD.1
      have h2:=hD.2 (m.length+1)
      rw [←cons_append,bB] at h1
      have: (true:: (m++ [true])).take (m.length+1) =true::m:=by
        rw [take_succ_cons,take_left' rfl]
      rw [this] at h2
      exfalso;simp at h1 h2;linarith
theorem ah.getLast {D:List Bool} (hD:ah D) : (false::D).getLast? =some false:=by
  rcases eq_or_ne D [] with rfl | ax
  ·simp
  · obtain ⟨m,rfl⟩ :=hD.shape ax
    rw [show false::true:: (m++ [false]) = (false::true::m) ++ [false] from rfl,
      List.getLast?_append]
    simp
def xU (Ds:List (List Bool)) :List Bool:= (Ds.map (false:: ·)).flatten
def fU (Ds:List (List Bool)) :List Bool:= (Ds.map fun D=>false::D.map not).flatten
theorem mq: ∀Us:List (List Bool),(∀U∈Us,U.getLast? =some false) →
    aX Us.flatten= (Us.map aX).flatten
  | [],_=>by simp
  | U ::Us,h=>by
      rw [flatten_cons,dU U _ (Or.inl (by rw [h U (mem_cons_self ..)];simp)),
        mq Us (fun V hV=>h V (mem_cons_of_mem _ hV))]
      simp
theorem getLast_flatten: ∀Us:List (List Bool),Us≠ [] → (∀U∈Us,U.getLast? =some false) →
    Us.flatten.getLast? =some false
  | [],h,_=> (h rfl).elim
  | [U],_,h=>by simpa using h U (mem_cons_self ..)
  | U ::V::Us,_,h=>by
      rw [flatten_cons,getLast?_append,
        getLast_flatten (V::Us) (by simp) (fun W hW=>h W (mem_cons_of_mem _ hW))]
      rfl
theorem BA {D:List Bool} (hD:ah D) :
    aX (D.map not++ [false]) =false:: (aX D).map not:=by
  rcases eq_or_ne D [] with rfl | ax
  ·simp
  obtain ⟨m,rfl⟩ :=hD.shape ax
  have e: (true:: (m++ [false])).map not++ [false] = (false::m.map not) ++ [true,false] :=by
    simp
  rw [e,dU _ _ (Or.inr (by simp)),nJ,(yB (m.map not)).1,po]
  simp
theorem Ji (Ds:List (List Bool)) (ax:Ds≠ []) (hD: ∀D∈Ds,ah D) :
    rc (xU Ds) =xU (Ds.map aX) :=by
  have hl: ∀U∈Ds.map (false:: ·),U.getLast? =some false:=by
    intro U hU
    obtain ⟨D,mD,rfl⟩ :=List.mem_map.mp hU
    exact (hD D mD).getLast
  rw [xU,jl _ (by rw [getLast_flatten _ (by simpa using ax) hl];simp),
    mq _ hl,xU,map_map,map_map]
  congr 1
  apply map_congr_left
  intro D _
  simp
theorem BB (Ds:List (List Bool)) (ax:Ds≠ []) :
    fU Ds ~r ((Ds.map fun D=>D.map not++ [false]).flatten) :=by
  have key: ∀Es:List (List Bool),
      (Es.map fun D=>false::D.map not).flatten++ [false] =
        false:: (Es.map fun D=>D.map not++ [false]).flatten:=by
    intro Es
    induction Es with
    | nil=>simp
    | cons E Es ih=>simp [ih]
  obtain ⟨D,Es,rfl⟩ :=List.exists_cons_of_ne_nil ax
  refine ⟨1,?_⟩
  have:fU (D::Es) =false:: (D.map not++ (Es.map fun D=>false::D.map not).flatten) :=by
    simp [fU]
  rw [this,rotate_cons_succ,rotate_zero,append_assoc,key]
  simp
theorem M5 (Ds:List (List Bool)) (ax:Ds≠ []) (hD: ∀D∈Ds,ah D) :
    rc (fU Ds) ~r fU (Ds.map aX) :=by
  have hl: ∀U∈Ds.map (fun D=>D.map not++ [false]),U.getLast? =some false:=by
    intro U hU
    obtain ⟨D,-,rfl⟩ :=List.mem_map.mp hU
    simp
  refine (tA (BB Ds ax)).trans ?_
  rw [jl _ (by rw [getLast_flatten _ (by simpa using ax) hl];simp),mq _ hl,
    fU,map_map,map_map]
  have : ∀D∈Ds,(aX∘fun D=>D.map not++ [false]) D=
      ((fun D=>false::D.map not) ∘aX) D:=fun D mD=>BA (hD D mD)
  rw [map_congr_left this]
theorem BC (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D) :
    (fU Ds).count true= (xU Ds).count true:=by
  have hc: ∀D:List Bool,(D.map not).count true=D.count false:=by
    intro D;induction D with
    | nil=>rfl
    | cons a D ih=>cases a<;>simp [count_cons,ih]
  have hb: ∀D:List Bool,ht D= (D.count true:ℤ) -D.count false:=by
    intro D;induction D with
    | nil=>simp
    | cons a D ih=>cases a<;>simp [count_cons,ih] <;>ring
  induction Ds with
  | nil=>rfl
  | cons D Ds ih=>
    have h1:=ih (fun E hE=>hD E (mem_cons_of_mem _ hE))
    have h2:D.count false=D.count true:=by
      have:= (hD D (mem_cons_self ..)).1;rw [hb] at this;omega
    simp only [fU,xU,map_cons,flatten_cons,count_append,count_cons] at h1 ⊢
    rw [h1,hc,h2]
theorem PV (s:ℕ) : ∀Ds:List (List Bool),Ds≠ [] → (∀D∈Ds,ah D) →
    Q s (fU Ds) =Q s (xU Ds) :=by
  induction s with
  | zero=>intro Ds _ hD;exact BC Ds hD
  | succ s ih=>
    intro Ds ax hD
    have mD: ∀D∈Ds.map aX,ah D:=by
      intro D PW
      obtain ⟨E,hE,rfl⟩ :=List.mem_map.mp PW
      exact (hD E hE).del
    have tB:Ds.map aX≠ [] :=by simpa using ax
    simp only [Q,Function.iterate_succ_apply]
    rw [show (rc^[s] (rc (fU Ds))).count true=Q s (rc (fU Ds)) from rfl,
      ct s (M5 Ds ax hD),ih _ tB mD,Ji Ds ax hD]
    rfl
theorem BD (s:ℕ) : ∀Ds:List (List Bool),Ds≠ [] → (∀D∈Ds,ah D) →
    Q s (xU Ds) = (Ds.map fun D=> (aX^[s] D).count true).sum:=by
  intro Ds ax hD
  have Gh: ∀j,rc^[j] (xU Ds) =xU (Ds.map (aX^[j])) :=by
    intro j
    induction j with
    | zero=>simp
    | succ j ih=>
      rw [Function.iterate_succ_apply',ih,Ji _ (by simpa using ax)
        (fun D mD=>by
          obtain ⟨E,hE,rfl⟩ :=List.mem_map.mp mD
          exact (hD E hE).iY j),map_map]
      congr 1
      apply map_congr_left
      intro D _
      simp [Function.iterate_succ_apply']
  rw [Q,Gh,xU,count_flatten,map_map,map_map]
  congr 1
end ak
namespace aa
open List ak
def hsum:List (Bool×Bool) →ℤ
  | [] =>0
  | q::l=> (if q.1 then 1 else if q.2 then-1 else 0) +hsum l
@[simp] theorem Ic:hsum [] =0:=rfl
@[simp] theorem Gi (q:Bool×Bool) (l:List (Bool×Bool)) :
    hsum (q::l) = (if q.1 then 1 else if q.2 then-1 else 0) +hsum l:=rfl
theorem ko (u v:List (Bool×Bool)) :hsum (u++v) =hsum u+hsum v:=by
  induction u with
  | nil=>simp
  | cons q u ih=>simp [ih];ring
structure Bo (L:List (Bool×Bool)) :Prop where
  KB: ∀q∈L,¬ (q.1=true∧q.2=true)
  nonneg: ∀P S,L=P++S→0≤hsum P
  sep: ∀P S,L=P++ (false,false) ::S→hsum P=0
  tot:hsum L=0
theorem DE (aR:List (Bool×Bool)) (hs: ∀q∈aR,(q.1 || q.2) =true)
    (hd: ∀q∈aR,¬ (q.1=true∧q.2=true))
    (hn: ∀P S,aR=P++S→0≤hsum P) (kO:hsum aR=0) :
    ah (aR.map Prod.fst) ∧aR.map Prod.snd= (aR.map Prod.fst).map not:=by
  have KC: ∀q∈aR,q.2= !q.1:=by
    intro q hq
    have h1:=hs q hq;have h2:=hd q hq
    rcases q with ⟨a,b⟩;cases a<;>cases b<;>simp_all
  have Ot: ∀l:List (Bool×Bool),(∀q∈l,q.2= !q.1) →ht (l.map Prod.fst) =hsum l:=by
    intro l hl
    induction l with
    | nil=>rfl
    | cons q l ih=>
      have:=hl q (mem_cons_self ..)
      rcases q with ⟨a,b⟩
      simp only at this;subst this
      cases a<;>simp [ih (fun r hr=>hl r (mem_cons_of_mem _ hr))]
  refine ⟨⟨by rw [Ot aR KC];exact kO,fun i=> ?_⟩,?_⟩
  · rw [←map_take,Ot _ (fun q hq=>KC q (mem_of_mem_take hq))]
    exact hn _ _ (take_append_drop i aR).symm
  · rw [map_map]
    exact map_congr_left (fun q hq=>by simp [KC q hq])
theorem iF {α:Type*} (p:α→Bool) :
    ∀ (l:List α) (r:α) (t:List α),l.dropWhile p=r::t→p r=false
  | [],r,t,h=>by simp at h
  | a::l,r,t,h=>by
    cases wY:p a
    · simp only [dropWhile,wY,cons.injEq] at h
      rw [←h.1];exact wY
    · simp only [dropWhile,wY] at h
      exact iF p l r t h
theorem wZ {r:Bool×Bool} (hr: (r.1 || r.2) =false) :r= (false,false) :=by
  rcases r with ⟨a,b⟩
  cases a<;>cases b<;>simp at hr ⊢
theorem vV: ∀L:List (Bool×Bool),L.head? =some (false,false) →Bo L→
    ∃ Ds:List (List Bool),Ds≠ [] ∧ (∀D∈Ds,ah D) ∧
      L.map Prod.fst=xU Ds∧L.map Prod.snd=fU Ds
  | [],h,_=>by simp at h
  | q::R,h,hL=>by
    simp only [head?_cons,Option.some.injEq] at h
    subst h
    set aR:=R.takeWhile (fun q=>q.1 || q.2) with la
    set R' :=R.dropWhile (fun q=>q.1 || q.2) with Ou
    have hR:R=aR++R' := (takeWhile_append_dropWhile).symm
    have M6: ∀r∈aR,(r.1 || r.2) =true:=fun r hr=>
      List.mem_takeWhile_imp (p:=fun q:Bool×Bool=>q.1 || q.2) hr
    have Gj: (false,false) ::R= ((false,false) ::aR) ++R' :=by rw [hR];rfl
    have fD:hsum aR=0:=by
      rcases jm:R' with _ | ⟨r,w0⟩
      ·have:=hL.tot;rw [Gj,jm] at this;simpa [ko] using this
      · have cW:r= (false,false) :=
          wZ (iF _ R r w0 (by rw [←Ou,jm]))
        have:=hL.sep ((false,false) ::aR) w0 (by rw [Gj,jm,cW])
        simpa using this
    obtain ⟨hD,sG⟩ :=DE aR M6
      (fun r hr=>hL.KB r (by rw [Gj];exact mem_append_left _ (mem_cons_of_mem _ hr)))
      (fun P S e=>by
        have:=hL.nonneg ((false,false) ::P) (S++R') (by rw [Gj,e];simp)
        simpa using this) fD
    rcases jm:R' with _ | ⟨r,w0⟩
    · refine ⟨[aR.map Prod.fst],by simp,by simpa using hD,?_,?_⟩
      ·rw [hR,jm];simp [xU]
      ·rw [hR,jm];simp [fU,sG]
    · have b4: (r::w0).length< ((false,false) ::R).length:=by
        rw [hR,←jm];simp
      have dV: (r::w0).head? =some (false,false) :=by
        have cW:r= (false,false) :=
          wZ (iF _ R r w0 (by rw [←Ou,jm]))
        rw [cW];rfl
      have sH:Bo (r::w0) :=by
        have e: (false,false) ::R= ((false,false) ::aR) ++ (r::w0) :=by rw [Gj,jm]
        refine ⟨fun q hq=>hL.KB q (by rw [e];exact mem_append_right _ hq),fun P S h=> ?_,
          fun P S h=> ?_,?_⟩
        · have:=hL.nonneg (((false,false) ::aR) ++P) S (by rw [e,h,append_assoc])
          rw [ko] at this;simp [fD] at this;exact this
        · have:=hL.sep (((false,false) ::aR) ++P) S (by rw [e,h,append_assoc])
          rw [ko] at this;simp [fD] at this;exact this
        ·have:=hL.tot;rw [e,ko] at this;simp [fD] at this;exact this
      obtain ⟨Ds,ax,pq,h1,h2⟩ :=vV (r::w0) dV sH
      refine ⟨aR.map Prod.fst::Ds,by simp,?_,?_,?_⟩
      · intro D mD
        rcases mem_cons.mp mD with rfl | mD
        ·exact hD
        ·exact pq D mD
      ·rw [hR,jm,map_cons,map_append,h1];simp [xU]
      ·rw [hR,jm,map_cons,map_append,h2,sG];simp [fU]
termination_by L=>L.length
decreasing_by
  simp_wf
  have:=b4
  simp only [length_cons] at this
  omega
end aa
namespace ag
open Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
def dh (x:Finset (Fin n)) (p:Fin n) :ℤ:=if p∈x then 1 else-1
def a8 (x:Finset (Fin n)) (i:Fin n) (d:ℕ) :ℤ:=
  ∑e∈range d,dh x (i+ (e:Fin n))
theorem tC (x:Finset (Fin n)) (p:Fin n) :dh x p=1∨dh x p= -1:=by
  unfold dh;split_ifs<;>simp
theorem ch (x:Finset (Fin n)) (i:Fin n) :a8 x i 0=0:=by simp [a8]
theorem bC (x:Finset (Fin n)) (i:Fin n) (d:ℕ) :
    a8 x i (d+1) =a8 x i d+dh x (i+ (d:Fin n)) :=by
  simp [a8,sum_range_succ]
theorem lW (x:Finset (Fin n)) (i:Fin n) (a b:ℕ) :
    a8 x i (a+b) =a8 x i a+a8 x (i+ (a:Fin n)) b:=by
  simp only [a8,sum_range_add,Nat.cast_add,add_assoc]
theorem lX (x:Finset (Fin n)) (i:Fin n) (hi:i∈x) :a8 x i 1=1:=by
  simp [a8,dh,hi]
theorem mE (x:Finset (Fin n)) (i:Fin n) :
    a8 x i n=2* (x.card:ℤ) -n:=by
  have Ie: ∑e∈range n,dh x (i+ (e:Fin n)) = ∑p:Fin n,dh x p:=by
    refine Finset.sum_bij (fun e _=>i+ (e:Fin n)) (by simp) ?_ ?_ (by simp)
    · intro a ha b hb hab
      have h:=add_left_cancel hab
      have:=congrArg Fin.val h
      simp only [Fin.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)] at this
    · intro p _
      refine ⟨(p-i).val,mem_range.mpr (p-i).isLt,?_⟩
      simp
  rw [a8,Ie]
  simp only [dh]
  rw [Finset.sum_ite]
  simp only [sum_const,smul_eq_mul,mul_one,mul_neg]
  have h1: (univ.filter fun p:Fin n=>p∈x) =x:=by ext;simp
  have h2: (univ.filter fun p:Fin n=>p∉x).card=n-x.card:=by
    rw [filter_not,h1,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  rw [h1,h2]
  have:x.card≤n:=by simpa using card_le_univ x
  simp only [nsmul_eq_mul,mul_one,mul_neg]
  rw [Nat.cast_sub this]
  ring
theorem pu (x:Finset (Fin n)) (i:Fin n) (d:ℕ) :
    a8 x i (d+1) =a8 x i d+1∨a8 x i (d+1) =a8 x i d-1:=by
  rw [bC];rcases tC x (i+ (d:Fin n)) with h | h<;>simp [h,sub_eq_add_neg]
theorem gH (g:ℕ→ℤ) (hg: ∀d,g (d+1) =g d+1∨g (d+1) =g d-1)
    (a b:ℕ) (hab:a≤b) (ha:0<g a) (hb:g b<0) : ∃c,a<c∧c<b∧g c=0:=by
  induction b,hab using Nat.le_induction with
  | base=>omega
  | succ b hab ih=>
    rcases lt_trichotomy (g b) 0 with h | h | h
    ·obtain ⟨c,h1,h2,h3⟩ :=ih h;exact ⟨c,h1,by omega,h3⟩
    · refine ⟨b,?_,by omega,h⟩
      rcases Nat.eq_or_lt_of_le hab with e | e
      ·subst e;omega
      ·exact e
    ·rcases hg b with e | e<;>omega
variable (x:Finset (Fin n))
noncomputable def ret (i:Fin n) :ℕ:=by
  classical
  exact if h: ∃d,1≤d∧a8 x i d=0 then Nat.find h else 0
theorem Ff (hx:2*x.card<n) (i:Fin n) (hi:i∈x) :
    ∃d,1≤d∧a8 x i d=0:=by
  obtain ⟨c,h1,-,h3⟩ :=gH (a8 x i) (pu x i) 1 n
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) (by rw [lX x i hi];norm_num)
    (by rw [mE];omega)
  exact ⟨c,by omega,h3⟩
theorem fY (hx:2*x.card<n) (i:Fin n) (hi:i∈x) :
    2 ≤ret x i∧ret x i<n∧a8 x i (ret x i) =0∧
      ∀d,1≤d→d<ret x i→0<a8 x i d:=by
  classical
  have hex:=Ff x hx i hi
  have hr:ret x i=Nat.find hex:=by simp [ret,hex]
  have w1:=Nat.find_spec hex
  have hO: ∀d,1≤d→d<Nat.find hex→a8 x i d≠0:=fun d h1 h2 h3=>
    Nat.find_min hex h2 ⟨h1,h3⟩
  rw [hr]
  have h1:a8 x i 1=1:=lX x i hi
  have PX:2≤Nat.find hex:=by
    rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · have:Nat.find hex=1:=by omega
      rw [this] at w1;rw [h1] at w1;simp at w1
    ·exact h
  have aH: ∀d,1≤d→d<Nat.find hex→0<a8 x i d:=by
    intro d Gk Jj
    induction d,Gk using Nat.le_induction with
    | base=>rw [h1];norm_num
    | succ d hd ih=>
      have:=ih (by omega)
      have ax:=hO (d+1) (by omega) Jj
      rcases pu x i d with e | e<;>omega
  refine ⟨PX,?_,w1.2,aH⟩
  by_contra BE
  simp only [not_lt] at BE
  have:=aH n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  rcases Nat.eq_or_lt_of_le BE with e | e
  ·rw [←e,mE] at w1;omega
  ·have:=this e;rw [mE] at this;omega
noncomputable def cZ (i:Fin n) :Fin n:=i+ ((ret x i-1:ℕ) :Fin n)
noncomputable def fac:Finset (Fin n) :=by
  classical
  exact x.image (cZ x)
theorem tD (hx:2*x.card<n) (i:Fin n) (hi:i∈x) :cZ x i∉x:=by
  obtain ⟨h2,-,h0,aH⟩ :=fY x hx i hi
  have hp:=aH (ret x i-1) (by omega) (by omega)
  have hs:=bC x i (ret x i-1)
  rw [Nat.sub_add_cancel (by omega:1≤ret x i),h0] at hs
  intro hm
  have:dh x (i+ ((ret x i-1:ℕ) :Fin n)) =1:=by simp [dh,cZ] at hm ⊢;exact hm
  omega
theorem w2 (hx:2*x.card<n) :Set.InjOn (cZ x) x:=by
  intro i hi i' iP h
  obtain ⟨a2,alt,a0,KE⟩ :=fY x hx i hi
  obtain ⟨b2,blt,b0,PY⟩ :=fY x hx i' iP
  simp only [cZ] at h
  have key: ∀ (i i' :Fin n) (hi:i∈x) (iP:i' ∈x),
      i+ ((ret x i-1:ℕ) :Fin n) =i' + ((ret x i' -1:ℕ) :Fin n) →
      ret x i' <ret x i→False:=by
    intro i i' hi iP h b4
    obtain ⟨a2,alt,a0,KE⟩ :=fY x hx i hi
    obtain ⟨b2,blt,b0,PY⟩ :=fY x hx i' iP
    set D:=ret x i
    set D' :=ret x i'
    have hcast: ((D-1:ℕ) :Fin n) = ((D-D' :ℕ) :Fin n) + ((D' -1:ℕ) :Fin n) :=by
      rw [←Nat.cast_add];congr 1;omega
    rw [hcast,←add_assoc] at h
    have M8:i' =i+ ((D-D' :ℕ) :Fin n) := (add_right_cancel h).symm
    have fG:=lW x i (D-D') D'
    rw [Nat.sub_add_cancel b4.le,←M8,a0,b0] at fG
    have:=KE (D-D') (by omega) (by omega)
    omega
  rcases lt_trichotomy (ret x i) (ret x i') with hl | he | hl
  ·exact (key i' i iP hi h.symm hl).elim
  ·rw [he] at h;exact add_right_cancel h
  ·exact (key i i' hi iP h hl).elim
theorem c0 (hx:2*x.card<n) : (fac x).card=x.card:=by
  classical
  simp only [fac]
  exact card_image_of_injOn (w2 x hx)
theorem bJ (hx:2*x.card<n) :Disjoint x (fac x) :=by
  classical
  rw [disjoint_right]
  intro j hj
  simp only [fac,mem_image] at hj
  obtain ⟨i,hi,rfl⟩ :=hj
  exact tD x hx i hi
theorem fP (i:Fin n) (d:ℕ) (hd:1≤d) (h0:a8 x i d=0)
    (aH: ∀t,1≤t→t<d→a8 x i t≠0) :ret x i=d:=by
  classical
  have hex: ∃d,1≤d∧a8 x i d=0:= ⟨d,hd,h0⟩
  have hr:ret x i=Nat.find hex:=by simp [ret,hex]
  rw [hr,Nat.find_eq_iff]
  exact ⟨⟨hd,h0⟩,fun t ht ⟨h1,h2⟩ =>aH t h1 ht h2⟩
theorem ka (hx:2*x.card<n) (i:Fin n) (hi:i∈x) (e:ℕ)
    (he:e<ret x i) (hp:i+ (e:Fin n) ∉x) :i+ (e:Fin n) ∈fac x:=by
  classical
  obtain ⟨r2,Ov,r0,rpos⟩ :=fY x hx i hi
  have KF:1≤e:=by
    rcases Nat.eq_zero_or_pos e with h | h
    ·subst h;simp at hp;exact (hp hi).elim
    ·exact h
  have Jk:0<a8 x i e:=rpos e KF he
  have cx:a8 x i (e+1) =a8 x i e-1:=by
    rw [bC];simp [dh,hp];ring
  set h:=a8 x i (e+1) with hh
  have hS: ((range (e+1)).filter fun t=>a8 x i t=h).Nonempty:=by
    rcases eq_or_lt_of_le (show (0:ℤ) ≤h by omega) with h0 | h0
    ·exact ⟨0,by simp [ch,←h0]⟩
    · obtain ⟨c,-,tE,Q3⟩ :=gH (fun t=>h-a8 x i t)
        (fun t=>by rcases pu x i t with q | q<;>simp only [q] <;>omega) 0 e
        (Nat.zero_le _) (by simp [ch];omega) (by simp;omega)
      exact ⟨c,by simp;constructor<;>omega⟩
  set e' := ((range (e+1)).filter fun t=>a8 x i t=h).max' hS with dy
  have w3:=max'_mem _ hS
  rw [←dy,mem_filter,mem_range] at w3
  have Gm: ∀t,t≤e→a8 x i t=h→t≤e' :=fun t qE j5=>
    le_max' _ t (by simp;exact ⟨by omega,j5⟩)
  have TI:e' <e:=by
    rcases Nat.lt_or_ge e' e with q | q
    ·exact q
    · have:e' =e:=by omega
      rw [this] at w3;omega
  have Gn: ∀t,e' <t→t≤e→h<a8 x i t:=by
    intro t qE j5
    by_contra BE
    simp only [not_lt] at BE
    rcases eq_or_lt_of_le BE with q | q
    ·have:=Gm t j5 q;omega
    · obtain ⟨c,kp,tE,Q3⟩ :=gH (fun s=>h-a8 x i s)
        (fun s=>by rcases pu x i s with q | q<;>rw [q] <;>omega) t e j5
        (by omega) (by omega)
      have:=Gm c (by omega) (by omega)
      omega
  have fG: ∀t,a8 x i (e' +t) =h+a8 x (i+ (e' :Fin n)) t:=by
    intro t;rw [lW,w3.2]
  have hq:i+ (e' :Fin n) ∈x:=by
    have h1:=Gn (e' +1) (by omega) (by omega)
    have h2:=bC x i e'
    rw [w3.2] at h2
    by_contra hc
    have:dh x (i+ (e' :Fin n)) = -1:=by simp [dh,hc]
    omega
  have vW:ret x (i+ (e' :Fin n)) =e+1-e' :=by
    apply fP x _ _ (by omega)
    ·have:=fG (e+1-e');rw [Nat.add_sub_cancel' (by omega)] at this;omega
    · intro t qE j5
      have:=fG t
      have:=Gn (e' +t) (by omega) (by omega)
      omega
  simp only [fac,mem_image]
  refine ⟨i+ (e' :Fin n),hq,?_⟩
  simp only [cZ,vW,add_assoc,←Nat.cast_add]
  congr 2;omega
theorem tF (hx:2*x.card<n) (i:Fin n) (hi:i∈x) (e:ℕ)
    (he:e<ret x i) :i+ (e:Fin n) ∈fac x↔i+ (e:Fin n) ∉x:=by
  constructor
  ·intro h hm;exact Finset.disjoint_left.mp (bJ x hx) hm h
  ·exact ka x hx i hi e he
def yD (y:Finset (Fin n)) (j:Fin n) (d:ℕ) :ℤ:=
  ∑e∈range d,dh y (j- (e:Fin n))
noncomputable def Ig (y:Finset (Fin n)) (j:Fin n) :ℕ:=by
  classical
  exact if h: ∃d,1≤d∧yD y j d=0 then Nat.find h else 0
noncomputable def Fi (y:Finset (Fin n)) (j:Fin n) :Fin n:=
  j- ((Ig y j-1:ℕ) :Fin n)
theorem w4 (hx:2*x.card<n) (i:Fin n) (hi:i∈x) :
    Fi (fac x) (cZ x i) =i:=by
  classical
  obtain ⟨r2,Ov,r0,rpos⟩ :=fY x hx i hi
  set D:=ret x i with hD
  have hb: ∀d,d≤D→yD (fac x) (cZ x i) d=a8 x i (D-d) :=by
    intro d hd
    induction d with
    | zero=>simp [yD,r0]
    | succ d ih=>
      have ih:=ih (by omega)
      have aH: (cZ x i) - (d:Fin n) =i+ ((D-1-d:ℕ) :Fin n) :=by
        simp only [cZ,←hD]
        rw [sub_eq_iff_eq_add,add_assoc,←Nat.cast_add]
        congr 2;omega
      have hc:=tF x hx i hi (D-1-d) (by omega)
      have hw:=bC x i (D-1-d)
      rw [show D-1-d+1=D-d by omega] at hw
      rw [yD,sum_range_succ,←yD,ih,aH,show D- (d+1) =D-1-d by omega]
      set p:=i+ ((D-1-d:ℕ) :Fin n)
      by_cases hm:p∈x
      · have:p∉fac x:=fun h=> (hc.mp h) hm
        rw [show dh x p=1 from if_pos hm] at hw
        rw [show dh (fac x) p= -1 from if_neg this];omega
      · have:p∈fac x:=hc.mpr hm
        rw [show dh x p= -1 from if_neg hm] at hw
        rw [show dh (fac x) p=1 from if_pos this];omega
  have hex: ∃d,1≤d∧yD (fac x) (cZ x i) d=0:= ⟨D,by omega,by rw [hb D le_rfl];simp [ch]⟩
  have hr:Ig (fac x) (cZ x i) =D:=by
    simp only [Ig,hex,dif_pos]
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega,by rw [hb D le_rfl];simp [ch]⟩,?_⟩
    intro t ht ⟨h1,h2⟩
    rw [hb t (by omega)] at h2
    have:=rpos (D-t) (by omega) (by omega)
    omega
  unfold Fi;rw [hr];unfold cZ;rw [←hD]
  exact add_sub_cancel_right _ _
theorem qF {x x' :Finset (Fin n)} (hx:2*x.card<n) (cD:2*x'.card<n)
    (h:fac x=fac x') :x=x' :=by
  classical
  have key: ∀z:Finset (Fin n),2*z.card<n→z= (fac z).image (Fi (fac z)) :=by
    intro z hz
    ext i
    simp only [mem_image]
    constructor
    · intro hi
      exact ⟨cZ z i,by simp only [fac,mem_image];exact ⟨i,hi,rfl⟩,w4 z hz i hi⟩
    · rintro ⟨j,hj,rfl⟩
      simp only [fac,mem_image] at hj
      obtain ⟨i,hi,rfl⟩ :=hj
      rw [w4 z hz i hi];exact hi
  rw [key x hx,key x' cD,h]
def kneser (n k:ℕ) :SimpleGraph {s:Finset (Fin n) //s.card=k} :=
  SimpleGraph.fromRel fun s t=>Disjoint s.1 t.1
theorem Aq (k:ℕ) (hk:1≤k) (hn:2*k<n) :
    ∃ σ:Equiv.Perm {s:Finset (Fin n) //s.card=k},
      (∀s,(σ s).1=fac s.1) ∧ ∀s,(kneser n k).Adj s (σ s) :=by
  let F: {s:Finset (Fin n) //s.card=k} → {s:Finset (Fin n) //s.card=k} :=
    fun s=> ⟨fac s.1,by rw [c0 s.1 (by rw [s.2];exact hn),s.2]⟩
  have hF:Function.Injective F:=fun s t h=>
    Subtype.ext (qF (by rw [s.2];exact hn) (by rw [t.2];exact hn) (congrArg Subtype.val h))
  have Ie:Function.Bijective F:=hF.bijective_of_finite
  refine ⟨Equiv.ofBijective F Ie,fun s=>rfl,fun s=> ?_⟩
  simp only [kneser,SimpleGraph.fromRel_adj]
  have hd:Disjoint s.1 (fac s.1) :=bJ s.1 (by rw [s.2];exact hn)
  refine ⟨fun h=> ?_,Or.inl hd⟩
  have h' :s.1=fac s.1:=congrArg Subtype.val h
  have:s.1= ∅ :=by
    rw [←h'] at hd;exact disjoint_self.mp hd
  have:=s.2;rw [‹s.1= ∅›] at this;simp at this;omega
end ag
namespace aa
open Finset ag ak Fin.CommRing
variable {n:ℕ} [NeZero n]
def word (x:Finset (Fin n)) :List Bool:=List.ofFn fun j:Fin n=>decide (j∈x)
noncomputable def pt (x:Finset (Fin n)) (c:Fin n) (s:ℕ) :Bool×Bool:=
  (decide (c+ (s:Fin n) ∈x),decide (c+ (s:Fin n) ∈fac x))
noncomputable def i7 (x:Finset (Fin n)) (c:Fin n) :List (Bool×Bool) :=List.ofFn fun t:Fin n=>pt x c t.val
def off (c j:Fin n) :ℕ:= (j-c).val
theorem fT (c j:Fin n) :c+ ((off c j:ℕ) :Fin n) =j:=by
  simp only [off,Fin.cast_val_eq_self];ring
theorem lY {c:Fin n} {s:ℕ} (hs:s<n) :off c (c+ (s:Fin n)) =s:=by
  simp only [off,add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt hs]
theorem og (c j:Fin n) :off c j<n:= (j-c).isLt
section KG
variable (x:Finset (Fin n)) (hx:2*x.card<n) (c:Fin n) (gV:c∉x) (ef:c∉fac x)
include hx gV ef
theorem w5 (i:Fin n) (hi:i∈x) (e:ℕ) (he:e<ret x i) :i+ (e:Fin n) ≠c:=by
  intro h
  by_cases hm:i+ (e:Fin n) ∈x
  ·exact gV (h▸hm)
  ·exact ef (h▸ka x hx i hi e he hm)
theorem Fj (i:Fin n) (hi:i∈x) (e:ℕ) (he:e<ret x i) :
    off c i+e<n∧off c (i+ (e:Fin n)) =off c i+e:=by
  have b4:off c i+e<n:=by
    by_contra lb
    push_neg at lb
    have Q5:=og c i
    have dy:n-off c i<ret x i:=by omega
    apply w5 x hx c gV ef i hi (n-off c i) dy
    rw [show i+ ((n-off c i:ℕ) :Fin n) =c+ ((off c i+ (n-off c i) :ℕ) :Fin n) by
      rw [Nat.cast_add,←add_assoc,fT],Nat.add_sub_cancel' Q5.le,Fin.natCast_self,add_zero]
  refine ⟨b4,?_⟩
  have:i+ (e:Fin n) =c+ ((off c i+e:ℕ) :Fin n) :=by
    rw [Nat.cast_add,←add_assoc,fT]
  rw [this,lY b4]
theorem BG (i:Fin n) (hi:i∈x) :
    off c (cZ x i) =off c i+ (ret x i-1) ∧off c i<off c (cZ x i) :=by
  have h2:= (fY x hx i hi).1
  have:=Fj x hx c gV ef i hi (ret x i-1) (by omega)
  refine ⟨this.2,?_⟩
  rw [cZ,this.2];omega
end KG
def qG (y:Finset (Fin n)) (c:Fin n) (t:ℕ) :ℕ:=
  ((Finset.range t).filter fun s:ℕ=>c+ (s:Fin n) ∈y).card
theorem BH (y:Finset (Fin n)) (c:Fin n) (t:ℕ) :
    qG y c (t+1) =qG y c t+if c+ (t:Fin n) ∈y then 1 else 0:=by
  unfold qG
  rw [Finset.range_add_one,filter_insert]
  split_ifs with h
  ·rw [card_insert_of_notMem (by simp)]
  ·rfl
theorem pv (x:Finset (Fin n)) (hx:2*x.card<n) (c:Fin n) :
    ∀t,t≤n→hsum ((i7 x c).take t) = (qG x c t:ℤ) -qG (fac x) c t
  | 0,_=>by simp [qG]
  | t+1,ht=>by
    have hlen:t< (i7 x c).length:=by simp [i7];omega
    rw [List.take_succ_eq_append_getElem hlen,ko,pv x hx c t (by omega),
      BH,BH]
    have hd: ¬ (c+ (t:Fin n) ∈x∧c+ (t:Fin n) ∈fac x) :=fun h=>
      Finset.disjoint_left.mp (bJ x hx) h.1 h.2
    simp only [i7,List.getElem_ofFn,pt,Gi,Ic,decide_eq_true_eq]
    by_cases h1:c+ (t:Fin n) ∈x
    · have h2:c+ (t:Fin n) ∉fac x:=fun h=>hd ⟨h1,h⟩
      simp [h1,h2];ring
    ·by_cases h2:c+ (t:Fin n) ∈fac x<;>simp [h1,h2] <;>ring
theorem fQ (c:Fin n) (y:Finset (Fin n)) :
    (word y).rotate c.val=List.ofFn fun t:Fin n=>decide (c+ ((t.val:ℕ) :Fin n) ∈y) :=by
  apply List.ext_getElem (by simp [word])
  intro k h1 h2
  have hk:k<n:=by simpa using h2
  simp only [List.getElem_rotate,word,List.getElem_ofFn,List.length_ofFn]
  congr 2
  ext
  simp only [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt hk]
  rw [Nat.add_comm]
section KH
variable (x:Finset (Fin n)) (hx:2*x.card<n) (c:Fin n) (gV:c∉x) (ef:c∉fac x)
include hx gV ef
theorem rD (t:ℕ) (ht:t≤n) :qG (fac x) c t≤qG x c t:=by
  classical
  let D:= (Finset.range t).filter fun s:ℕ=>c+ (s:Fin n) ∈x∧off c (cZ x (c+ (s:Fin n))) <t
  have h1:qG (fac x) c t≤D.card:=by
    apply card_le_card_of_surjOn (fun s:ℕ=>off c (cZ x (c+ (s:Fin n))))
    intro s' aW
    simp only [coe_filter,mem_range,Set.mem_setOf_eq] at aW
    obtain ⟨PZ,P1⟩ :=aW
    obtain ⟨i,hi,Em⟩ : ∃i∈x,cZ x i=c+ (s' :Fin n) :=by
      simpa [fac] using P1
    have Ih:s' <n:=by omega
    have hom:= (BG x hx c gV ef i hi).2
    rw [Em,lY Ih] at hom
    refine ⟨off c i,?_,?_⟩
    · simp only [coe_filter,mem_range,Set.mem_setOf_eq,D,fT]
      refine ⟨by omega,hi,?_⟩
      rw [Em,lY Ih];exact PZ
    ·simp only [fT,Em,lY Ih]
  have h2:D.card≤qG x c t:=card_le_card (fun s hs=>by
    simp only [D,mem_filter] at hs;simp only [qG,mem_filter];exact ⟨hs.1,hs.2.1⟩)
  omega
theorem w6 (t:ℕ) (ht:t≤n)
    (Ii:t=n∨ (c+ (t:Fin n) ∉x∧c+ (t:Fin n) ∉fac x)) :
    qG x c t≤qG (fac x) c t:=by
  classical
  apply card_le_card_of_injOn (fun s:ℕ=>off c (cZ x (c+ (s:Fin n))))
  · intro s hs
    simp only [coe_filter,mem_range,Set.mem_setOf_eq] at hs ⊢
    obtain ⟨ia,qH⟩ :=hs
    have Ow:s<n:=by omega
    have hom:= (BG x hx c gV ef _ qH).1
    rw [lY Ow] at hom
    refine ⟨?_,by rw [fT];exact mem_image_of_mem _ qH⟩
    rcases Ii with rfl | ⟨h1,h2⟩
    ·exact og _ _
    · by_contra lb;push_neg at lb
      have UC:= (fY x hx _ qH).1
      have he:t-s<ret x (c+ (s:Fin n)) :=by omega
      apply w5 x hx c gV ef _ qH (t-s) he |>fun ax=> ?_
      by_cases hm:c+ (s:Fin n) + ((t-s:ℕ) :Fin n) ∈x
      · apply h1
        rwa [show c+ (s:Fin n) + ((t-s:ℕ) :Fin n) =c+ (t:Fin n) by
          rw [add_assoc,←Nat.cast_add,Nat.add_sub_cancel' (by omega)]] at hm
      · have:=ka x hx _ qH (t-s) he hm
        apply h2
        rwa [show c+ (s:Fin n) + ((t-s:ℕ) :Fin n) =c+ (t:Fin n) by
          rw [add_assoc,←Nat.cast_add,Nat.add_sub_cancel' (by omega)]] at this
  · intro s hs s' aW h
    simp only [coe_filter,mem_range,Set.mem_setOf_eq] at hs aW
    have h' :cZ x (c+ (s:Fin n)) =cZ x (c+ (s' :Fin n)) :=by
      rw [←fT c (cZ x _),←fT c (cZ x (c+ (s' :Fin n)))]
      exact congrArg (fun m:ℕ=>c+ (m:Fin n)) h
    have:=w2 x hx hs.2 aW.2 h'
    have:=congrArg (off c) this
    rwa [lY (by omega),lY (by omega)] at this
theorem Na:Bo (i7 x c) :=by
  have hlen: (i7 x c).length=n:=by simp [i7]
  refine ⟨fun q hq=> ?_,fun P S h=> ?_,fun P S h=> ?_,?_⟩
  · obtain ⟨t,rfl⟩ :=List.mem_ofFn.mp hq
    simp only [pt,decide_eq_true_eq]
    exact fun h=>Finset.disjoint_left.mp (bJ x hx) h.1 h.2
  · have hP:P= (i7 x c).take P.length:=by rw [h];simp
    have hl:P.length≤n:=by rw [←hlen,h];simp
    rw [hP,pv x hx c _ hl]
    have:=rD x hx c gV ef P.length hl;omega
  · have hP:P= (i7 x c).take P.length:=by rw [h];simp
    have hl:P.length<n:=by rw [←hlen,h];simp
    have lZ: (i7 x c)[P.length]'(by omega) = (false,false) :=by simp [h]
    simp only [i7,List.getElem_ofFn,pt,Prod.mk.injEq,decide_eq_false_iff_not] at lZ
    rw [hP,pv x hx c _ hl.le]
    have:=rD x hx c gV ef P.length hl.le
    have:=w6 x hx c gV ef P.length hl.le (Or.inr lZ);omega
  · have:i7 x c= (i7 x c).take n:= (List.take_of_length_le (by rw [hlen])).symm
    rw [this,pv x hx c n le_rfl]
    have:=rD x hx c gV ef n le_rfl
    have:=w6 x hx c gV ef n le_rfl (Or.inl rfl);omega
theorem dm: ∃Ds:List (List Bool),Ds≠ [] ∧ (∀D∈Ds,ah D) ∧
    (word x).rotate c.val=xU Ds∧ (word (fac x)).rotate c.val=fU Ds:=by
  have dV: (i7 x c).head? =some (false,false) :=by
    have BI:0<n:=Nat.pos_of_ne_zero (NeZero.ne n)
    rw [List.head?_eq_getElem?,i7,List.getElem?_ofFn]
    simp [BI,pt,gV,ef]
  obtain ⟨Ds,ax,hD,h1,h2⟩ :=vV (i7 x c) dV (Na x hx c gV ef)
  refine ⟨Ds,ax,hD,?_,?_⟩
  ·rw [fQ c,←h1,i7,List.map_ofFn];rfl
  ·rw [fQ c,←h2,i7,List.map_ofFn];rfl
end KH
theorem cI (x:Finset (Fin n)) (hx:2*x.card<n) : ∃c,c∉x∧c∉fac x:=by
  classical
  by_contra h
  push_neg at h
  have: (univ:Finset (Fin n)) ⊆x∪fac x:=fun c _=>by
    by_cases hc:c∈x
    ·exact mem_union_left _ hc
    ·exact mem_union_right _ (h c hc)
  have h1:=card_le_card this
  have h2:=card_union_le x (fac x)
  rw [card_univ,Fintype.card_fin,c0 x hx] at*
  omega
theorem iG (x:Finset (Fin n)) (hx:2*x.card<n) (s:ℕ) :
    Q s (word (fac x)) =Q s (word x) :=by
  obtain ⟨c,gV,ef⟩ :=cI x hx
  obtain ⟨Ds,ax,hD,h1,h2⟩ :=dm x hx c gV ef
  rw [ct s (⟨c.val,rfl⟩ :word (fac x) ~r (word (fac x)).rotate c.val),
    ct s (⟨c.val,rfl⟩ :word x ~r (word x).rotate c.val),h1,h2,PV s Ds ax hD]
end aa
namespace aa
open Finset ag ak Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem cb (D:List Bool) (Ds:List (List Bool)) :xU (D::Ds) =false:: (D++xU Ds) :=by
  simp [xU]
theorem w8: ∀Ds:List (List Bool),(∀D∈Ds,ah D) →ht (xU Ds) = -(Ds.length:ℤ)
  | [],_=>by simp [xU]
  | D::Ds,h=>by
    rw [cb,c3,bB,(h D (by simp)).1,
      w8 Ds (fun E hE=>h E (by simp [hE]))]
    simp
theorem rE: ∀Ds:List (List Bool),(∀D∈Ds,ah D) → ∀o,
    ht (xU Ds) ≤ht ((xU Ds).take o)
  | [],_,o=>by simp [xU]
  | D::Ds,h,o=>by
    have hD:=h D (by simp)
    have sG: ∀E∈Ds,ah E:=fun E hE=>h E (by simp [hE])
    have h0:=w8 Ds sG
    rw [cb]
    rcases o with _ | o
    ·simp only [c3,bB,hD.1,h0,List.take_zero,qD];simp
    · rw [List.take_succ_cons,c3,c3,bB,hD.1,List.take_append,bB]
      have h1:=hD.2 o
      have h2:=rE Ds sG (o-D.length)
      simp only [Bool.false_eq_true,if_false]
      linarith
theorem Fk (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D) (o:ℕ) :
    ht ((xU Ds).drop o) ≤0:=by
  have h:=bB ((xU Ds).take o) ((xU Ds).drop o)
  rw [List.take_append_drop] at h
  have:=rE Ds hD o
  linarith
theorem nM (y:Finset (Fin n)) (c:Fin n) (o:ℕ) : ∀d,o+d≤n→
    a8 y (c+ (o:Fin n)) d=ht ((((word y).rotate c.val).drop o).take d)
  | 0,_=>by simp [ch]
  | d+1,h=>by
    rw [bC,nM y c o d (by omega),List.take_succ,bB,List.getElem?_drop,
      fQ,List.getElem?_ofFn]
    have b4:o+d<n:=by omega
    simp only [b4,dite_true,Option.toList_some,c3,qD,add_zero,dh]
    congr 1
    have:c+ (o:Fin n) + (d:Fin n) =c+ (((o+d:ℕ) :Fin n)) :=by push_cast;ring
    rw [this]
    by_cases hm:c+ (((o+d:ℕ) :Fin n)) ∈y<;>simp [hm]
theorem vX (y:Finset (Fin n)) (hy:2*y.card<n) (c:Fin n)
    (Ds:List (List Bool)) (ax:Ds≠ []) (hD: ∀D∈Ds,ah D)
    (vY: (word y).rotate c.val=xU Ds) :c∉y∧c∉fac y:=by
  have BI:0<n:=Nat.pos_of_ne_zero (NeZero.ne n)
  have ld:c∉y:=by
    have h:=congrArg (fun l=>l[0]?) vY
    obtain ⟨D,UD,rfl⟩ :=List.exists_cons_of_ne_nil ax
    simp only [fQ,List.getElem?_ofFn,cb] at h
    simpa [BI] using h
  refine ⟨ld,fun ef=> ?_⟩
  obtain ⟨i,hi,Em⟩ : ∃i∈y,cZ y i=c:=by simpa [fac] using ef
  obtain ⟨h2,b4,h0,-⟩ :=fY y hy i hi
  have hs:=bC y i (ret y i-1)
  rw [Nat.sub_add_cancel (by omega:1≤ret y i),h0] at hs
  have w9:dh y (i+ ((ret y i-1:ℕ) :Fin n)) = -1:=by
    have:i+ ((ret y i-1:ℕ) :Fin n) =c:=Em
    simp only [dh,this,ld,if_false]
  have Q6:i=c+ ((n- (ret y i-1) :ℕ) :Fin n) :=by
    have:c=i+ ((ret y i-1:ℕ) :Fin n) :=Em.symm
    rw [this,add_assoc,←Nat.cast_add,Nat.add_sub_cancel' (by omega),Fin.natCast_self,add_zero]
  have hw:=nM y c (n- (ret y i-1)) (ret y i-1) (by omega)
  rw [←Q6] at hw
  have hlen: (((word y).rotate c.val).drop (n- (ret y i-1))).length≤ret y i-1:=by
    simp [word];omega
  rw [List.take_of_length_le hlen,vY] at hw
  have:=Fk Ds hD (n- (ret y i-1))
  linarith
def bq (s:ℕ) (D:List Bool) :ℕ:= (aX^[s] D).count true
theorem jO:aX [] = [] :=by simp [aX]
theorem dw: ∀s,aX^[s] [] = []
  | 0=>rfl
  | s+1=>by rw [Function.iterate_succ_apply',dw s,jO]
theorem l0 {D:List Bool} (hD:ah D) (E:List Bool) :Sep D E:=by
  left
  rcases eq_or_ne D [] with rfl | ax
  ·simp
  · obtain ⟨m,rfl⟩ :=hD.shape ax
    rw [←List.cons_append,List.getLast?_append];simp
theorem gI {D E:List Bool} (hD:ah D) (hE:ah E) :ah (D++E) :=by
  refine ⟨by rw [bB,hD.1,hE.1];simp,fun i=> ?_⟩
  rw [List.take_append,bB]
  have:=hD.2 i
  by_cases hi:i≤D.length
  · have:D.take i++E.take (i-D.length) =D.take i:=by
      rw [show i-D.length=0 by omega];simp
    have h2:=hE.2 (i-D.length)
    linarith
  · rw [List.take_of_length_le (by omega),hD.1]
    simpa using hE.2 (i-D.length)
theorem jn {D E:List Bool} (hD:ah D) (hE:ah E) :
    ∀s,aX^[s] (D++E) =aX^[s] D++aX^[s] E
  | 0=>rfl
  | s+1=>by
    rw [Function.iterate_succ_apply',jn hD hE s,
      dU _ _ (l0 (hD.iY s) _),Function.iterate_succ_apply',
      Function.iterate_succ_apply']
theorem zD {D E:List Bool} (hD:ah D) (hE:ah E) (s:ℕ) :
    bq s (D++E) =bq s D+bq s E:=by
  simp [bq,jn hD hE s,List.count_append]
theorem BJ {u:List Bool} (hu:ah u) (ax:u≠ []) :
    aX (true:: (u++ [false])) =true:: (aX u++ [false]) :=by
  obtain ⟨m,hm⟩ :=hu.shape ax
  have h1:true:: (u++ [false]) =true::true:: ((m++ [false]) ++ [false]) :=by
    rw [hm];simp
  rw [h1,gq,show true:: ((m++ [false]) ++ [false]) =u++ [false] by rw [hm];simp,
    dU u [false] (l0 hu _)]
  simp
def fH (u:List Bool) (s:ℕ) :Prop:=s=0∨aX^[s-1] u≠ []
instance (u:List Bool) (s:ℕ) :Decidable (fH u s) :=by unfold fH;infer_instance
theorem BK {u:List Bool} {s:ℕ} (h:aX^[s] u≠ []) :fH u s:=by
  rcases s with _ | s
  ·left;rfl
  · right
    intro h0
    apply h
    simp only [Nat.add_sub_cancel] at h0
    rw [Function.iterate_succ_apply',h0,jO]
theorem oi {u:List Bool} (hu:ah u) : ∀s,fH u s→
    aX^[s] (true:: (u++ [false])) =true:: (aX^[s] u++ [false])
  | 0,_=>rfl
  | s+1,h=>by
    have h' :aX^[s] u≠ [] :=by
      rcases h with h | h
      ·omega
      ·simpa using h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      oi hu s (BK h'),BJ (hu.iY s) h']
theorem oj {u:List Bool} (hu:ah u) :
    ∀s,aX^[s] u= [] →aX^[s+1] (true:: (u++ [false])) = []
  | 0,h=>by
    simp only [Function.iterate_zero,id] at h
    subst h
    simp [jO]
  | s+1,h=>by
    by_cases h' :aX^[s] u= []
    ·rw [Function.iterate_succ_apply',oj hu s h',jO]
    · rw [Function.iterate_succ_apply',oi hu (s+1) (Or.inr (by simpa using h')),h]
      simp [jO]
theorem uM {u:List Bool} (hu:ah u) (s:ℕ) :
    bq s (true:: (u++ [false])) =bq s u+if fH u s then 1 else 0:=by
  by_cases hc:fH u s
  · rw [bq,oi hu s hc,if_pos hc,bq]
    simp [List.count_cons,List.count_append]
  · rw [if_neg hc]
    obtain ⟨s',rfl⟩ : ∃s',s=s' +1:= ⟨s-1,by unfold fH at hc;omega⟩
    have h0:aX^[s'] u= [] :=by unfold fH at hc;push_neg at hc;simpa using hc.2
    rw [bq,oj hu s' h0,bq,Function.iterate_succ_apply',h0,jO]
    simp
end aa
namespace aa.ay
open ak ag Fin.CommRing
def aA (l:List Bool) (t:ℕ) :ℤ:=ht (l.take t)
def aD (l:List Bool) :ℕ:=
  ((List.range (l.length+1)).map fun t=> (aA l t).toNat).foldr max 0
def aI (l:List Bool) :ℕ:=
  ((List.range (l.length+1)).find? fun t=>decide (aA l t= (aD l:ℤ))).getD 0
def aG (l:List Bool) (KI:ℕ) :ℕ:=
  (((List.range (aI l)).filter fun t=>
      l.getD t false&&decide (aA l (t+1) = (KI:ℤ))).getLast?).getD 0
def aq (l:List Bool) (KI:ℕ) :ℕ:=
  (((List.range l.length).filter fun t=>
      decide (aI l≤t) && !(l.getD t true) &&decide (aA l t= (KI:ℤ))).getLast?).getD 0
def aR (l:List Bool) (a b:ℕ) :List Bool:= (l.drop a).take (b-a)
def bY (l:List Bool) :List (ℕ×List Bool) :=
  let zs:= (List.range (l.length+1)).filter fun t=>decide (aA l t=0)
  (zs.zip zs.tail).map fun ab=> (ab.1,aR l ab.1 ab.2)
structure Gl where
  A:List ℕ
  B:List ℕ
deriving DecidableEq,Repr
def Gl.shift (o:ℕ) (g:Gl) :Gl:= ⟨g.A.map (o+ ·),g.B.map (o+ ·)⟩
def Gl.speed (g:Gl) :ℕ:=g.A.length
def bE:ℕ→List Bool→List Gl
  | 0,_=> []
  | c5 +1,l=> (bY l).flatMap fun oh=>
      let h:=oh.2
      let H:=aD h
      let A:= (List.range H).map fun j=>aG h (j+1)
      let B:= (List.range H).reverse.map fun j=>aq h (j+1)
      let Q7:= (A.zip A.tail).flatMap fun ab=>
        (bE c5 (aR h (ab.1+1) ab.2)).map (Gl.shift (ab.1+1))
      let den:= (B.zip B.tail).flatMap fun ab=>
        (bE c5 ((aR h (ab.1+1) ab.2).map not)).map (Gl.shift (ab.1+1))
      let top:= (bE c5 ((aR h (aI h) (B.headD 0)).map not)).map (Gl.shift (aI h))
      (⟨A,B⟩ :: (Q7++den++top)).map (Gl.shift oh.1)
def gamma (D:List Bool) :List Gl:=bE (D.length+1) D
variable {n:ℕ} [NeZero n]
noncomputable def bR (x:Finset (Fin n)) :Fin n:=by
  classical
  exact if h: ∃c,c∉x∧c∉fac x then Classical.choose h else 0
def fK (L:List Bool) (t:ℕ) :Bool:=
  (List.range (t+1)).all fun t' =>decide (aA L (t+1) <aA L t')
def blocks (L:List Bool) :List (ℕ×List Bool) :=
  let s:= (List.range L.length).filter (fK L) ++ [L.length]
  (s.zip s.tail).map fun ab=> (ab.1+1,aR L (ab.1+1) ab.2)
structure dr (n:ℕ) where
  A:List (Fin n)
  B:List (Fin n)
def dr.speed (g:dr n) :ℕ:=g.A.length
noncomputable def aL (x:Finset (Fin n)) :List (dr n) :=
  let c:=bR x
  (blocks ((word x).rotate c.val)).flatMap fun oD=>
    (gamma oD.2).map fun g=>
      ⟨g.A.map fun a=>c+ ((oD.1+a:ℕ) :Fin n),g.B.map fun b=>c+ ((oD.1+b:ℕ) :Fin n)⟩
noncomputable def qj (x:Finset (Fin n)) :ℕ:=
  ((aL x).map dr.speed).foldr (fun a b=>if b=0 then a else min a b) 0
end aa.ay
namespace aa.ay
open ak
@[simp] theorem kH (l:List Bool) :aA l 0=0:=by simp [aA]
@[simp] theorem ca (l:List Bool) :aA l l.length=ht l:=by simp [aA]
theorem dR (l:List Bool) (t:ℕ) (ht:t<l.length) (d:Bool) :
    aA l (t+1) =aA l t+if l.getD t d then 1 else-1:=by
  unfold aA
  rw [List.take_succ_eq_append_getElem ht,ak.bB]
  simp only [ak.c3,ak.qD,add_zero,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,Option.getD_some]
theorem Go (l:List Bool) :ht (l.map not) = -ht l:=by
  induction l with
  | nil=>simp
  | cons a l ih=>cases a<;>simp [ih] <;>omega
theorem ib (l:List Bool) (t:ℕ) :aA (l.map not) t= -aA l t:=by
  simp [aA,←List.map_take,Go]
theorem iZ (l:List Bool) (a b t:ℕ) :
    aA (aR l a b) t=aA l (a+min t (b-a)) -aA l a:=by
  have h:=bB (l.take a) ((l.drop a).take (min t (b-a)))
  rw [←List.take_add] at h
  simpa [aA,aR,List.take_take,Nat.min_comm] using (show
    ht ((l.drop a).take (min t (b-a))) =
      ht (l.take (a+min t (b-a))) -ht (l.take a) by omega)
theorem Gp (l:List Bool) {a b:ℕ} (hab:a≤b) :
    ht (aR l a b) =aA l b-aA l a:=by
  have h:=bB (l.take a) ((l.drop a).take (b-a))
  rw [←List.take_add,Nat.add_sub_of_le hab] at h
  dsimp [aR,aA]
  omega
theorem vZ (l:List Bool) {a b:ℕ} (hab:a≤b)
    (heq:aA l b=aA l a)
    (lb: ∀t,a≤t→t≤b→aA l a≤aA l t) :ah (aR l a b) :=by
  refine ⟨by rw [Gp l hab,heq];omega,?_⟩
  intro t
  change 0≤aA (aR l a b) t
  rw [iZ]
  have:=lb (a+min t (b-a)) (by omega) (by omega)
  omega
theorem tG (l:List Bool) {a b:ℕ} (hab:a≤b)
    (heq:aA l b=aA l a)
    (hle: ∀t,a≤t→t≤b→aA l t≤aA l a) :ah ((aR l a b).map not) :=by
  refine ⟨by rw [Go,Gp l hab,heq];omega,?_⟩
  intro t
  change 0≤aA ((aR l a b).map not) t
  rw [ib,iZ]
  have:=hle (a+min t (b-a)) (by omega) (by omega)
  omega
theorem v3 (l:List Bool) (a b:ℕ) (k:ℤ) (hab:a≤b)
    (hb:b≤l.length) (ha:aA l a<k) (hk:k≤aA l b) :
    ∃t,a≤t∧t<b∧l.getD t false=true∧aA l (t+1) =k:=by
  induction b with
  | zero=>
    have:a=0:=by omega
    subst a
    omega
  | succ b ih=>
    have rF:a≤b:=by
      by_contra h
      have:a=b+1:=by omega
      subst a;omega
    by_cases hh:k≤aA l b
    · obtain ⟨t,h1,h2,h3,h4⟩ :=ih rF (by omega) hh
      exact ⟨t,h1,by omega,h3,h4⟩
    · have hs:=dR l b (by omega) false
      cases he:l.getD b false with
      | false=>simp only [he,Bool.false_eq_true,ite_false] at hs;omega
      | true=>
        simp only [he,ite_true] at hs
        exact ⟨b,rF,by omega,he,by omega⟩
theorem nN (l:List Bool) (a b:ℕ) (k:ℤ) (hab:a≤b)
    (hb:b≤l.length) (ha:k≤aA l a) (hk:aA l b<k) :
    ∃t,a≤t∧t<b∧l.getD t true=false∧aA l t=k:=by
  induction b with
  | zero=>
    have:a=0:=by omega
    subst a
    omega
  | succ b ih=>
    have rF:a≤b:=by
      by_contra h
      have:a=b+1:=by omega
      subst a;omega
    by_cases hh:aA l b<k
    · obtain ⟨t,h1,h2,h3,h4⟩ :=ih rF (by omega) hh
      exact ⟨t,h1,by omega,h3,h4⟩
    · have hs:=dR l b (by omega) true
      cases he:l.getD b true with
      | false=>
        simp only [he,Bool.false_eq_true,ite_false] at hs
        exact ⟨b,rF,by omega,he,by omega⟩
      | true=>simp only [he,ite_true] at hs;omega
private theorem xb (xs:List ℕ) {a:ℕ} (ha:a∈xs) :
    a≤xs.foldr max 0:=by
  induction xs with
  | nil=>simp at ha
  | cons x xs ih=>
    simp only [List.mem_cons] at ha
    simp only [List.foldr_cons]
    rcases ha with rfl | ha
    ·exact Nat.le_max_left _ _
    ·exact (ih ha).trans (Nat.le_max_right _ _)
private theorem rG (xs:List ℕ) :
    xs.foldr max 0=0∨xs.foldr max 0∈xs:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.foldr_cons]
    by_cases h:xs.foldr max 0≤x
    ·right;rw [max_eq_left h];simp
    · rw [max_eq_right (by omega:x≤xs.foldr max 0)]
      rcases ih with h | h
      ·exact Or.inl h
      ·exact Or.inr (List.mem_cons_of_mem _ h)
theorem cP (l:List Bool) {t:ℕ} (ht:t≤l.length) :
    aA l t≤ (aD l:ℤ) :=by
  have h:=xb
    ((List.range (l.length+1)).map fun t=> (aA l t).toNat)
    (List.mem_map.mpr ⟨t,List.mem_range.mpr (by omega),rfl⟩)
  change (aA l t).toNat≤aD l at h
  omega
theorem sI (l:List Bool) :
    ∃t,t≤l.length∧aA l t= (aD l:ℤ) :=by
  rcases rG ((List.range (l.length+1)).map fun t=> (aA l t).toNat) with h | h
  ·exact ⟨0,Nat.zero_le _,by simp [aD,h]⟩
  · obtain ⟨t,ht,he⟩ :=List.mem_map.mp h
    have mF:t≤l.length:=by have:=List.mem_range.mp ht;omega
    by_cases hz:aD l=0
    ·exact ⟨0,Nat.zero_le _,by simp [hz]⟩
    ·exact ⟨t,mF,by change (aA l t).toNat=aD l at he;omega⟩
theorem ba (l:List Bool) :aI l≤l.length∧aA l (aI l) = (aD l:ℤ) :=by
  obtain ⟨t,ht,he⟩ :=sI l
  have hn: (List.range (l.length+1)).find? (fun t=>decide (aA l t= (aD l:ℤ))) ≠none:=by
    intro hn
    have hf:=List.find?_eq_none.mp hn
    have:=hf t (List.mem_range.mpr (by omega))
    simp [he] at this
  cases hf: (List.range (l.length+1)).find? (fun t=>decide (aA l t= (aD l:ℤ))) with
  | none=>exact (hn hf).elim
  | some p=>
    have hp:=List.mem_of_find?_eq_some hf
    have he:=List.find?_some hf
    simp only [List.mem_range] at hp
    simp only [decide_eq_true_eq] at he
    simp [aI,hf,he,Nat.le_of_lt_succ hp]
theorem nr (N:ℕ) (p:ℕ→Bool) (hex: ∃t,t<N∧p t=true) :
    let a:= (((List.range N).filter p).getLast?).getD 0
    a<N∧p a=true∧ ∀t,t<N→p t=true→t≤a:=by
  let xs:= (List.range N).filter p
  have hn:xs≠ [] :=by
    obtain ⟨t,ht,hp⟩ :=hex
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr ht,hp⟩)
  have hm:=List.getLast_mem hn
  have nt:=List.mem_filter.mp hm
  have hs:xs.Pairwise (· ≤ ·) :=List.pairwise_le_range.filter p
  change (xs.getLast?).getD 0<N∧_
  rw [List.getLast?_eq_some_getLast hn]
  simp only [Option.getD_some]
  refine ⟨List.mem_range.mp nt.1,nt.2,?_⟩
  intro t ht hp
  exact hs.rel_getLast (List.mem_filter.mpr ⟨List.mem_range.mpr ht,hp⟩)
end aa.ay
namespace aa.ay
open ak
theorem lf {α:Type*} {xs:List α} {a b:α}
    (h: (a,b) ∈xs.zip xs.tail) :
    ∃i,∃hi:i+1<xs.length,xs[i] =a∧xs[i+1] =b:=by
  obtain ⟨i,hi,he⟩ :=List.mem_iff_getElem.mp h
  have iP:i+1<xs.length:=by
    simp only [List.length_zip,List.length_tail] at hi
    omega
  refine ⟨i,iP,?_⟩
  simpa only [List.getElem_zip,List.getElem_tail,Prod.mk.injEq] using he
theorem d6 {xs:List ℕ} (hs:xs.Pairwise (· < ·)) {a b:ℕ}
    (h: (a,b) ∈xs.zip xs.tail) :a<b:=by
  obtain ⟨i,hi,ha,hb⟩ :=lf h
  have b4:=List.pairwise_iff_getElem.mp hs i (i+1) (by omega) hi (by omega)
  simpa [ha,hb] using b4
theorem bZ {D:List Bool} (hD:ah D) {o:ℕ} {h:List Bool}
    (hh: (o,h) ∈bY D) :ah h∧h≠ [] :=by
  obtain ⟨⟨a,b⟩,hab,he⟩ :=List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  have hm:=List.of_mem_zip hab
  have Gq:=List.mem_filter.mp hm.1
  have vh:=List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have En:aA D a=0:=by simpa using Gq.2
  have Ox:aA D b=0:=by simpa using vh.2
  have nv:b≤D.length:=by have:=List.mem_range.mp vh.1;omega
  have b4:a<b:=d6 (List.pairwise_lt_range.filter _) hab
  have vi:ah (aR D a b) :=vZ D b4.le (by omega)
    (fun t _ _=>by rw [En];exact hD.2 t)
  have ax:aR D a b≠ [] :=by
    intro he
    have hh:=congrArg List.length he
    simp only [aR,List.length_take,List.length_drop,List.length_nil] at hh
    omega
  exact ⟨he.2▸vi,he.2▸ax⟩
theorem cA {D:List Bool} (hD:ah D) (ax:D≠ []) :1≤aD D:=by
  obtain ⟨m,hm⟩ :=hD.shape ax
  have h:=cP D (t:=1) (by rw [hm];simp)
  have he:aA D 1=1:=by rw [hm];simp [aA]
  rw [he] at h
  omega
theorem l3 {l:List Bool} {a b:ℕ}
    (hh: (a,b) ∈ ((List.range (aD l)).map (fun j=>aG l (j+1))).zip
      (((List.range (aD l)).map (fun j=>aG l (j+1))).tail)) :
    ∃k,1≤k∧k+1≤aD l∧a=aG l k∧b=aG l (k+1) :=by
  obtain ⟨i,hi,ha,hb⟩ :=lf hh
  simp only [List.length_map,List.length_range] at hi
  simp only [List.getElem_map,List.getElem_range] at ha hb
  exact ⟨i+1,by omega,by omega,ha.symm,hb.symm⟩
theorem jo {l:List Bool} {a b:ℕ}
    (hh: (a,b) ∈ ((List.range (aD l)).reverse.map (fun j=>aq l (j+1))).zip
      (((List.range (aD l)).reverse.map (fun j=>aq l (j+1))).tail)) :
    ∃k,1≤k∧k+1≤aD l∧a=aq l (k+1) ∧b=aq l k:=by
  obtain ⟨i,hi,ha,hb⟩ :=lf hh
  simp only [List.length_map,List.length_reverse,List.length_range] at hi
  simp only [List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range] at ha hb
  refine ⟨aD l- (i+1),by omega,by omega,?_,?_⟩
  · rw [←ha]
    congr 1
    omega
  · rw [←hb]
    congr 1
    omega
theorem gr (l:List Bool) (hH:1≤aD l) :
    ((List.range (aD l)).reverse.map (fun j=>aq l (j+1))).headD 0=
      aq l (aD l) :=by
  rw [List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp only [List.length_map,List.length_reverse,List.length_range];omega)]
  simp only [Option.getD_some,List.getElem_map,List.getElem_reverse,
    List.length_range,List.getElem_range]
  congr 1
  omega
end aa.ay
namespace aa.ay
open ak
theorem bg (l:List Bool) {k:ℕ} (hk:1≤k) (hH:k≤aD l) :
    aG l k<aI l∧l.getD (aG l k) false=true∧
    aA l (aG l k+1) = (k:ℤ) ∧
    ∀ t,t<aI l→l.getD t false=true→aA l (t+1) = (k:ℤ) →
      t≤aG l k:=by
  have hp:=ba l
  obtain ⟨t,_,ht,hb,he⟩ :=v3 l 0 (aI l) k (Nat.zero_le _) hp.1
    (by simp;omega) (by rw [hp.2];exact_mod_cast hH)
  have hs:=nr (aI l)
    (fun t=>l.getD t false&&decide (aA l (t+1) = (k:ℤ)))
    ⟨t,ht,by simp only [hb,he,decide_true,Bool.and_self]⟩
  change aG l k<aI l∧_ at hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
  exact ⟨hs.1,hs.2.1.1,hs.2.1.2,fun t ht hb he=>hs.2.2 t ht ⟨hb,he⟩⟩
theorem aQ (l:List Bool) (hl:ht l=0) {k:ℕ}
    (hk:1≤k) (hH:k≤aD l) :
    aI l≤aq l k∧aq l k<l.length∧
    l.getD (aq l k) true=false∧aA l (aq l k) = (k:ℤ) ∧
    ∀ t,t<l.length→aI l≤t→l.getD t true=false→
      aA l t= (k:ℤ) →t≤aq l k:=by
  have hp:=ba l
  obtain ⟨t,bl,ht,hb,he⟩ :=nN l (aI l) l.length k hp.1 le_rfl
    (by rw [hp.2];exact_mod_cast hH) (by simp [hl];omega)
  have hs:=nr l.length
    (fun t=>decide (aI l≤t) && !(l.getD t true) &&decide (aA l t= (k:ℤ)))
    ⟨t,ht,by simp only [bl,hb,he,decide_true,Bool.not_false,Bool.and_self]⟩
  change aq l k<l.length∧_ at hs
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hs
  exact ⟨hs.2.1.1.1,hs.1,hs.2.1.1.2,hs.2.1.2,
    fun t ht hp hb he=>hs.2.2 t ht ⟨⟨hp,hb⟩,he⟩⟩
theorem jq (l:List Bool) {k:ℕ} (hk:1≤k) (hH:k≤aD l)
    {t:ℕ} (BL:aG l k+1≤t) (Q8:t≤aI l) :
    (k:ℤ) ≤aA l t:=by
  have hs:=bg l hk hH
  have hp:=ba l
  by_contra h
  obtain ⟨u,Q9,Ra,hb,he⟩ :=v3 l t (aI l) k Q8 hp.1
    (by omega) (by rw [hp.2];exact_mod_cast hH)
  have:=hs.2.2.2 u Ra hb he
  omega
theorem eu (l:List Bool) (hl:ht l=0) {k:ℕ}
    (hk:1≤k) (hH:k≤aD l) {t:ℕ}
    (UE:aq l k+1≤t) (BM:t≤l.length) :
    aA l t< (k:ℤ) :=by
  have hs:=aQ l hl hk hH
  by_contra h
  obtain ⟨u,Q9,Rb,hb,he⟩ :=nN l t l.length k BM le_rfl
    (by omega) (by simp [hl];omega)
  have:=hs.2.2.2.2 u Rb (by omega) hb he
  omega
theorem lg (l:List Bool) {k:ℕ} (hk:1≤k) (hH:k+1≤aD l) :
    aG l k<aG l (k+1) :=by
  have hs:=bg l hk (by omega:k≤aD l)
  have aW:=bg l (by omega:1≤k+1) hH
  have ht:=dR l (aG l k) (by have:= (ba l).1;omega) false
  rw [hs.2.1] at ht
  simp only [ite_true] at ht
  by_contra h
  rcases eq_or_lt_of_le (by omega:aG l (k+1) ≤aG l k) with he | he
  · rw [he] at aW
    have:=aW.2.2.1
    have:=hs.2.2.1
    omega
  · have:=jq l (by omega:1≤k+1) hH
      (by omega:aG l (k+1)+1≤aG l k) (by omega)
    have:=hs.2.2.1
    omega
theorem ic (l:List Bool) (hl:ht l=0) {k:ℕ}
    (hk:1≤k) (hH:k+1≤aD l) :aq l (k+1) <aq l k:=by
  have hs:=aQ l hl hk (by omega:k≤aD l)
  have aW:=aQ l hl (by omega:1≤k+1) hH
  by_contra h
  rcases eq_or_lt_of_le (by omega:aq l k≤aq l (k+1)) with he | he
  · rw [he] at hs
    have:=hs.2.2.2.1
    have:=aW.2.2.2.1
    omega
  · have:=eu l hl hk (by omega:k≤aD l)
      (by omega:aq l k+1≤aq l (k+1)) aW.2.1.le
    have:=aW.2.2.2.1
    omega
theorem rH (l:List Bool) {k:ℕ} (hk:1≤k) (hH:k+1≤aD l) :
    ah (aR l (aG l k+1) (aG l (k+1))) :=by
  have hs:=bg l hk (by omega:k≤aD l)
  have aW:=bg l (by omega:1≤k+1) hH
  have ho:=lg l hk hH
  have ht:=dR l (aG l (k+1)) (by have:= (ba l).1;omega) false
  rw [aW.2.1] at ht
  simp only [ite_true] at ht
  apply vZ l (by omega)
  ·have:=hs.2.2.1;have:=aW.2.2.1;push_cast at*;omega
  · intro t BL Jl
    rw [hs.2.2.1]
    exact jq l hk (by omega) BL (by omega)
theorem pw (l:List Bool) (hl:ht l=0) {k:ℕ}
    (hk:1≤k) (hH:k+1≤aD l) :
    ah ((aR l (aq l (k+1) +1) (aq l k)).map not) :=by
  have hs:=aQ l hl hk (by omega:k≤aD l)
  have aW:=aQ l hl (by omega:1≤k+1) hH
  have ho:=ic l hl hk hH
  have ht:=dR l (aq l (k+1)) aW.2.1 true
  rw [aW.2.2.1] at ht
  simp only [Bool.false_eq_true,ite_false] at ht
  apply tG l (by omega)
  ·have:=hs.2.2.2.1;have:=aW.2.2.2.1;push_cast at*;omega
  · intro t BL Jl
    have:=eu l hl (by omega:1≤k+1) hH BL (by omega)
    have:=aW.2.2.2.1
    push_cast at*;omega
theorem rI (l:List Bool) (hl:ht l=0) (hH:1≤aD l) :
    ah ((aR l (aI l) (aq l (aD l))).map not) :=by
  have hs:=aQ l hl hH le_rfl
  have hp:=ba l
  apply tG l hs.1
  ·rw [hs.2.2.2.1,hp.2]
  · intro t _ ht
    rw [hp.2]
    exact cP l (by omega)
end aa.ay
namespace aa.ay
open ak
theorem lS {xs:List ℕ} (hs:xs.Pairwise (· < ·)) {a b c:ℕ}
    (hab: (a,b) ∈xs.zip xs.tail) (hc:c∈xs) : ¬ (a<c∧c<b) :=by
  obtain ⟨i,hi,ha,hb⟩ :=lf hab
  obtain ⟨j,hj,hc⟩ :=List.mem_iff_getElem.mp hc
  intro h
  have rJ:=List.pairwise_iff_getElem.mp hs
  by_cases Jm:j< i
  · have hh:=rJ j i hj (by omega) Jm
    rw [hc,ha] at hh
    omega
  · by_cases hij:i+1<j
    · have hh:=rJ (i+1) j hi hj hij
      rw [hb,hc] at hh
      omega
    · have he:j=i∨j=i+1:=by omega
      rcases he with rfl | rfl
      ·rw [ha] at hc;omega
      ·rw [hb] at hc;omega
theorem cn {D:List Bool} (hD:ah D) {o:ℕ} {h:List Bool}
    (hh: (o,h) ∈bY D) : ∀t,0<t→t<h.length→0<aA h t:=by
  obtain ⟨⟨a,b⟩,hab,he⟩ :=List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  rw [←he.2]
  intro t ht BM
  have hm:=List.of_mem_zip hab
  have ha:=List.mem_filter.mp hm.1
  have hb:=List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have En:aA D a=0:=by simpa using ha.2
  have Ox:aA D b=0:=by simpa using hb.2
  have nv:b≤D.length:=by have:=List.mem_range.mp hb.1;omega
  have b4:a<b:=d6 (List.pairwise_lt_range.filter _) hab
  have hlen: (aR D a b).length=b-a:=by simp [aR];omega
  rw [hlen] at BM
  rw [iZ,Nat.min_eq_left (by omega),En,sub_zero]
  have J9:=hD.2 (a+t)
  change 0≤aA D (a+t) at J9
  have ax:aA D (a+t) ≠0:=by
    intro hz
    have hm:a+t∈ (List.range (D.length+1)).filter (fun u=>decide (aA D u=0)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simp [hz]⟩
    exact lS (List.pairwise_lt_range.filter _) hab hm ⟨by omega,by omega⟩
  omega
theorem rK (l:List Bool) {t:ℕ} (ht:t<aI l) :
    aA l t≠ (aD l:ℤ) :=by
  have hp:=ba l
  have hn: (List.range (l.length+1)).find? (fun t=>decide (aA l t= (aD l:ℤ))) ≠none:=by
    intro hn
    have:=List.find?_eq_none.mp hn (aI l) (List.mem_range.mpr (by omega))
    simp [hp.2] at this
  cases hf: (List.range (l.length+1)).find? (fun t=>decide (aA l t= (aD l:ℤ))) with
  | none=>exact (hn hf).elim
  | some p=>
    have he:aI l=p:=by simp [aI,hf]
    have lh:= (List.find?_range_eq_some.mp hf).2.2 t (by omega)
    simpa using lh
theorem nO (l:List Bool) (hH:1≤aD l) :
    aG l (aD l) +1=aI l:=by
  have hs:=bg l hH le_rfl
  by_contra h
  have b4:aG l (aD l)+1<aI l:=by omega
  exact rK l b4 hs.2.2.1
theorem nP (l:List Bool) (hl:ah l) (ax:l≠ [])
    (cB: ∀t,0<t→t<l.length→0<aA l t) :aG l 1=0:=by
  have hs:=bg l le_rfl (cA hl ax)
  have hb:aG l 1<l.length:=hs.1.trans_le (ba l).1
  have cx:=dR l (aG l 1) hb false
  rw [hs.2.1] at cx
  have he:=hs.2.2.1
  simp only [ite_true,Nat.cast_one] at cx he
  by_contra hn
  have:=cB (aG l 1) (by omega) hb
  omega
theorem tH (l:List Bool) (hl:ah l) (ax:l≠ []) :
    aq l 1+1=l.length:=by
  have hs:=aQ l hl.1 le_rfl (cA hl ax)
  obtain ⟨m,hm⟩ :=hl.shape ax
  have he:l.getD (l.length-1) true=false:=by
    rw [hm]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append]
  have hlast:l.length-1<l.length:=by rw [hm];simp
  have cx:=dR l (l.length-1) hlast true
  have hlen:l.length-1+1=l.length:=by omega
  rw [he,hlen,ca,hl.1] at cx
  simp only [Bool.false_eq_true,ite_false] at cx
  have nt:=hs.2.2.2.2 (l.length-1) hlast (by omega) he (by simp;omega)
  omega
end aa.ay
namespace aa.ay
open ak ag Fin.CommRing
@[simp] theorem Ka (o:ℕ) (g:Gl) : (g.shift o).A.length=g.A.length:=by
  simp [Gl.shift]
@[simp] theorem Kb (o:ℕ) (g:Gl) : (g.shift o).B.length=g.B.length:=by
  simp [Gl.shift]
@[simp] theorem kq (o:ℕ) (g:Gl) : (g.shift o).speed=g.speed:=by
  simp [Gl.speed]
theorem v5 (c5:ℕ) (D:List Bool) :
    ∀g∈bE c5 D,g.A.length=g.B.length:=by
  induction c5 generalizing D with
  | zero=>simp [bE]
  | succ c5 ih=>
    intro g hg
    simp only [bE,List.mem_flatMap,List.mem_map] at hg
    obtain ⟨oh,_,g',hg',rfl⟩ :=hg
    simp only [List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hg'
    rcases hg' with rfl | ((Ij | Ik) | v7)
    ·simp [Gl.shift]
    · obtain ⟨ab,_,h,hh,rfl⟩ :=Ij
      simpa using ih _ h hh
    · obtain ⟨ab,_,h,hh,rfl⟩ :=Ik
      simpa using ih _ h hh
    · obtain ⟨h,hh,rfl⟩ :=v7
      simpa using ih _ h hh
theorem Fl (c5:ℕ) (D:List Bool) (hD:ah D) :
    ∀g∈bE c5 D,1≤g.A.length:=by
  induction c5 generalizing D with
  | zero=>simp [bE]
  | succ c5 ih=>
    intro g hg
    simp only [bE,List.mem_flatMap,List.mem_map] at hg
    obtain ⟨⟨o,h⟩,ho,g',hg',rfl⟩ :=hg
    have hh:=bZ hD ho
    have hH:=cA hh.1 hh.2
    simp only [List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hg'
    rcases hg' with rfl | ((Ij | Ik) | v7)
    ·simpa [Gl.shift] using hH
    · obtain ⟨⟨a,b⟩,hab,q,hq,rfl⟩ :=Ij
      obtain ⟨k,hk,d8,rfl,rfl⟩ :=l3 hab
      simpa using ih _ (rH h hk d8) q hq
    · obtain ⟨⟨a,b⟩,hab,q,hq,rfl⟩ :=Ik
      obtain ⟨k,hk,d8,rfl,rfl⟩ :=jo hab
      simpa using ih _ (pw h hh.1.1 hk d8) q hq
    · obtain ⟨q,hq,rfl⟩ :=v7
      rw [gr h hH] at hq
      simpa using ih _ (rI h hh.1.1 hH) q hq
theorem Il (D:List Bool) (hD:ah D) :
    ∀g∈gamma D,g.A.length=g.B.length∧1≤g.A.length:=by
  intro g hg
  exact ⟨v5 _ _ g hg,Fl _ _ hD g hg⟩
theorem dP {n:ℕ} [NeZero n] (x:Finset (Fin n)) (hx:2*x.card<n) :
    bR x∉x∧bR x∉fac x:=by
  classical
  have hex:=aa.cI x hx
  simpa [bR,dif_pos hex] using Classical.choose_spec hex
end aa.ay
namespace aa.ay
open ak
def b5 (l:List Bool) :List ℕ:= (List.range (aD l)).map fun j=>aG l (j+1)
def bz (l:List Bool) :List ℕ:= (List.range (aD l)).reverse.map fun j=>aq l (j+1)
def children (l:List Bool) :List (ℕ×List Bool) :=
  ((b5 l).zip (b5 l).tail).map (fun ab=> (ab.1+1,aR l (ab.1+1) ab.2)) ++
  ((bz l).zip (bz l).tail).map (fun ab=> (ab.1+1,(aR l (ab.1+1) ab.2).map not)) ++
  [(aI l,(aR l (aI l) ((bz l).headD 0)).map not)]
def positions (gs:List Gl) :List ℕ:=gs.flatMap fun g=>g.A++g.B
theorem cC (f:ℕ) (D:List Bool) :bE (f+1) D=
    (bY D).flatMap (fun oh=>
      (⟨b5 oh.2,bz oh.2⟩ :: ((children oh.2).flatMap fun oE=>
        (bE f oE.2).map (Gl.shift oE.1))).map (Gl.shift oh.1)) :=by
  simp [bE,children,b5,bz,List.flatMap_append,List.flatMap_map]
theorem c4 (D:List Bool) (hD:ah D) (ax:D≠ []) :
    ∀oE∈children D,ah oE.2:=by
  intro oE ho
  simp only [children,List.mem_append,List.mem_map,List.mem_singleton] at ho
  rcases ho with (ho | ho) | rfl
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ :=ho
    obtain ⟨k,hk,hH,rfl,rfl⟩ :=l3 hab
    exact rH D hk hH
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ :=ho
    obtain ⟨k,hk,hH,rfl,rfl⟩ :=jo hab
    exact pw D hD.1 hk hH
  · dsimp
    rw [show (bz D).headD 0=aq D (aD D) from gr D (cA hD ax)]
    exact rI D hD.1 (cA hD ax)
theorem iH (D:List Bool) (a:ℕ) {b:ℕ} (hb:b≤D.length) :
    (aR D a b).length=b-a:=by
  simp only [aR,List.length_take,List.length_drop]
  omega
theorem dK (D:List Bool) (hD:ah D) (ax:D≠ []) :
    ∀oE∈children D,oE.2.length<D.length:=by
  intro oE ho
  have hlen:0<D.length:=List.length_pos_iff.mpr ax
  simp only [children,List.mem_append,List.mem_map,List.mem_singleton] at ho
  rcases ho with (ho | ho) | rfl
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ :=ho
    simp only [aR,List.length_take,List.length_drop]
    omega
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ :=ho
    simp only [List.length_map,aR,List.length_take,List.length_drop]
    omega
  · dsimp
    have hp:0<aI D:=by
      have hh:=ba D
      have hH:=cA hD ax
      by_contra h
      have hz:aI D=0:=by omega
      rw [hz,kH] at hh
      omega
    simp only [List.length_map,aR,List.length_take,List.length_drop]
    omega
theorem Ar (l:List Bool) {k m:ℕ} (hk:1≤k) (Jn:k< m)
    (hH:m≤aD l) :aG l k<aG l m:=by
  have hs:=bg l hk (by omega:k≤aD l)
  have aW:=bg l (by omega:1≤ m) hH
  have ht:=dR l (aG l k) (by have:= (ba l).1;omega) false
  rw [hs.2.1] at ht
  simp only [ite_true] at ht
  by_contra h
  rcases eq_or_lt_of_le (by omega:aG l m≤aG l k) with he | he
  · rw [he] at aW
    have:=aW.2.2.1;have:=hs.2.2.1;omega
  · have:=jq l (by omega:1≤ m) hH
      (by omega:aG l m+1≤aG l k) (by omega)
    have:=hs.2.2.1
    omega
theorem xc (l:List Bool) (hl:ht l=0) {k m:ℕ}
    (hk:1≤k) (Jn:k< m) (hH:m≤aD l) :aq l m<aq l k:=by
  have hs:=aQ l hl hk (by omega:k≤aD l)
  have aW:=aQ l hl (by omega:1≤ m) hH
  by_contra h
  rcases eq_or_lt_of_le (by omega:aq l k≤aq l m) with he | he
  · rw [he] at hs
    have:=hs.2.2.2.1;have:=aW.2.2.2.1;omega
  · have:=eu l hl hk (by omega:k≤aD l)
      (by omega:aq l k+1≤aq l m) aW.2.1.le
    have:=aW.2.2.2.1
    omega
theorem om (l:List Bool) : (b5 l).Pairwise (· < ·) :=by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [b5,List.length_map,List.length_range] at hi hj
  simp only [b5,List.getElem_map,List.getElem_range]
  exact Ar l (by omega) (by omega) (by omega)
theorem oo (l:List Bool) (hl:ht l=0) : (bz l).Pairwise (· < ·) :=by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [bz,List.length_map,List.length_reverse,List.length_range] at hi hj
  simp only [bz,List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range]
  exact xc l hl (by omega) (by omega) (by omega)
theorem qI (l:List Bool) (hl:ht l=0) : (b5 l++bz l).Pairwise (· < ·) :=by
  rw [List.pairwise_append]
  refine ⟨om l,oo l hl,?_⟩
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ :=List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ :=List.mem_map.mp hb
  simp only [List.mem_range] at hi
  simp only [List.mem_reverse,List.mem_range] at hj
  have ha:=bg l (by omega:1≤ i+1) (by omega:i+1≤aD l)
  have hb:=aQ l hl (by omega:1≤j+1) (by omega:j+1≤aD l)
  omega
theorem BN (l:List Bool) (hH:1≤aD l) :
    (b5 l).head? =some (aG l 1) :=by
  simp only [b5,List.head?_map,List.head?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by simp;omega)]
  simp
theorem BO (l:List Bool) (hH:1≤aD l) :
    (b5 l).getLast? =some (aG l (aD l)) :=by
  simp only [b5,List.getLast?_map,List.getLast?_range]
  rw [if_neg (by omega)]
  simp only [Option.map_some]
  congr 2
  omega
theorem BP (l:List Bool) (hH:1≤aD l) :
    (bz l).getLast? =some (aq l 1) :=by
  simp only [bz,List.getLast?_map,List.getLast?_reverse,List.head?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by simp;omega)]
  simp
end aa.ay
namespace aa.ay
open ak
private theorem fold_max_le (xs:List ℕ) (N:ℕ) (h: ∀a∈xs,a≤N) :
    xs.foldr max 0≤N:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    simp only [List.foldr_cons,max_le_iff]
    exact ⟨h a (by simp),ih (fun b hb=>h b (by simp [hb]))⟩
theorem ew (D:List Bool) (N:ℕ)
    (h: ∀t,t≤D.length→aA D t≤ (N:ℤ)) :aD D≤N:=by
  apply fold_max_le
  intro a ha
  obtain ⟨t,ht,rfl⟩ :=List.mem_map.mp ha
  have hh:=h t (by have:=List.mem_range.mp ht;omega)
  omega
theorem sJ (D:List Bool) {o:ℕ} {h:List Bool} (hh: (o,h) ∈bY D) :
    aD h≤aD D:=by
  obtain ⟨⟨a,b⟩,hab,he⟩ :=List.mem_map.mp hh
  have hm:=List.of_mem_zip hab
  have ha:=List.mem_filter.mp hm.1
  have hb:=List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have En:aA D a=0:=by simpa using ha.2
  have nv:b≤D.length:=by have:=List.mem_range.mp hb.1;omega
  have halt:a<b:=d6 (List.pairwise_lt_range.filter _) hab
  have dy:= (Prod.mk.inj he).2
  rw [←dy]
  apply ew
  intro t _
  rw [iZ,En,sub_zero]
  exact cP D (by omega)
theorem kI (D:List Bool) (hD:ah D) (ax:D≠ [])
    (cB: ∀t,0<t→t<D.length→0<aA D t) :
    ∀oE∈children D,aD oE.2<aD D:=by
  intro oE ho
  have hH:=cA hD ax
  suffices aD oE.2≤aD D-1 by omega
  simp only [children,List.mem_append,List.mem_map,List.mem_singleton] at ho
  rcases ho with (ho | ho) | rfl
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ :=ho
    obtain ⟨k,hk,d8,rfl,rfl⟩ :=l3 hab
    dsimp only
    apply ew
    intro t _
    rw [iZ,(bg D hk (by omega)).2.2.1]
    have ho:=lg D hk d8
    have hb:= (bg D (by omega:1≤k+1) d8).1
    have hp:= (ba D).1
    have hh:=cP D (t:=aG D k+1+min t (aG D (k+1) - (aG D k+1)))
      (by omega)
    omega
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ :=ho
    obtain ⟨k,hk,d8,rfl,rfl⟩ :=jo hab
    dsimp only
    apply ew
    intro t _
    rw [ib,iZ]
    have hs:=aQ D hD.1 (by omega:1≤k+1) d8
    have he:=dR D (aq D (k+1)) hs.2.1 true
    rw [hs.2.2.1] at he
    simp only [Bool.false_eq_true,ite_false] at he
    have tI:=hs.2.2.2.1
    have hh:=hD.2 (aq D (k+1)+1+min t (aq D k- (aq D (k+1)+1)))
    change 0≤aA D _ at hh
    push_cast at tI
    omega
  · dsimp
    rw [show (bz D).headD 0=aq D (aD D) from gr D hH]
    apply ew
    intro t _
    rw [ib,iZ,(ba D).2]
    have hs:=aQ D hD.1 hH le_rfl
    have hp:0<aI D:=by
      by_contra hn
      have hz:aI D=0:=by omega
      have hh:= (ba D).2
      rw [hz,kH] at hh
      omega
    have hh:=cB (aI D+min t (aq D (aD D) -aI D)) (by omega) (by omega)
    omega
theorem xd (c5:ℕ) (D:List Bool) (hD:ah D) :
    ∀g∈bE c5 D,g.speed≤aD D:=by
  induction c5 generalizing D with
  | zero=>simp [bE]
  | succ c5 ih=>
    intro g hg
    rw [cC] at hg
    simp only [List.mem_flatMap,List.mem_map,List.mem_cons] at hg
    obtain ⟨⟨o,h⟩,ho,q,hq,rfl⟩ :=hg
    rw [kq]
    have hh:=bZ hD ho
    have hm:=sJ D ho
    rcases hq with rfl | hq
    ·simpa [Gl.speed,b5] using hm
    · obtain ⟨oE,hE,r,hr,rfl⟩ :=hq
      rw [kq]
      have hi:=ih _ (c4 h hh.1 hh.2 oE hE) r hr
      have hc:=kI h hh.1 hh.2 (cn hD ho) oE hE
      omega
end aa.ay
namespace aa.ay
theorem px (xs:List ℕ) (a b:ℕ)
    (hs: (a::xs).Pairwise (· ≤ ·)) (he: (a::xs).getLast? =some b) :
    ((a::xs).zip xs).flatMap (fun ab=>List.range' ab.1 (ab.2-ab.1)) =
      List.range' a (b-a) :=by
  induction xs generalizing a with
  | nil=>simpa using congrArg (fun q=>List.range' a (q-a)) (by simpa using he:a=b).symm
  | cons c xs ih=>
    have BQ:=List.pairwise_cons.mp hs
    have qJ:a≤c:=BQ.1 c (by simp)
    have dy: (c::xs).getLast? =some b:=by simpa using he
    have nw:c≤b:=by
      have eD:=List.mem_of_getLast? dy
      rcases List.mem_cons.mp eD with rfl | eD
      ·exact le_rfl
      ·exact (List.pairwise_cons.mp BQ.2).1 b eD
    simp only [List.zip_cons_cons,List.flatMap_cons]
    rw [ih c BQ.2 dy]
    have hc:c=a+(c-a) :=by omega
    conv_lhs=>rhs;rw [hc]
    rw [List.range'_append_1]
    congr 1
    omega
theorem yE (xs:List ℕ) (a b:ℕ) (he: (a::xs).getLast? =some b) :
    ((a::xs).zip xs).map Prod.fst++ [b] =a::xs:=by
  induction xs generalizing a with
  | nil=>simpa using he.symm
  | cons c xs ih=>
    have dy: (c::xs).getLast? =some b:=by simpa using he
    simpa using congrArg (a:: ·) (ih c dy)
theorem flatMap_append_perm {α β:Type*} (xs:List α) (f g:α→List β) :
    (xs.flatMap fun x=>f x++g x).Perm (xs.flatMap f++xs.flatMap g) :=by
  classical
  apply List.perm_iff_count.mpr
  intro b
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    simp only [List.flatMap_cons,List.count_append] at ih ⊢
    omega
theorem v8 (xs:List ℕ) (a b:ℕ)
    (hs: (a::xs).Pairwise (· < ·)) (he: (a::xs).getLast? =some b) :
    ((a::xs) ++ (((a::xs).zip xs).flatMap fun ab=>
      List.range' (ab.1+1) (ab.2-(ab.1+1)))).Perm (List.range' a (b+1-a)) :=by
  let ps:= (a::xs).zip xs
  have b4: ∀ab∈ps,ab.1<ab.2:=by
    intro ab hab
    exact d6 hs hab
  have fG:ps.flatMap (fun ab=>List.range' ab.1 (ab.2-ab.1)) =
      ps.flatMap (fun ab=> [ab.1] ++List.range' (ab.1+1) (ab.2-(ab.1+1))) :=by
    apply List.flatMap_congr
    intro ab hab
    have h:=b4 ab hab
    have hh:ab.2-ab.1= (ab.2-(ab.1+1))+1:=by omega
    rw [hh,List.range'_succ]
    rfl
  have hr:=px xs a b (hs.imp Nat.le_of_lt) he
  have hp:=flatMap_append_perm ps (fun ab=> [ab.1])
    (fun ab=>List.range' (ab.1+1) (ab.2-(ab.1+1)))
  have bl:=hp.append_right [b]
  have hb:a≤b:=by
    have hm:=List.mem_of_getLast? he
    rcases List.mem_cons.mp hm with rfl | hm
    ·exact le_rfl
    ·exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 b hm)
  have KJ:List.range' a (b-a) ++ [b] =List.range' a (b+1-a) :=by
    have dZ:b=a+(b-a) :=by omega
    conv_lhs=>rhs;rw [dZ]
    rw [←List.range'_1_concat]
    congr 1
    omega
  have hm:ps.flatMap (fun ab=> [ab.1]) ++ [b] =a::xs:=by
    simpa only [←List.map_eq_flatMap] using yE xs a b he
  rw [←fG,hr,KJ] at bl
  have hh: ((ps.flatMap (fun ab=> [ab.1]) ++
      ps.flatMap (fun ab=>List.range' (ab.1+1) (ab.2-(ab.1+1)))) ++ [b]).Perm
      ((ps.flatMap (fun ab=> [ab.1]) ++ [b]) ++
      ps.flatMap (fun ab=>List.range' (ab.1+1) (ab.2-(ab.1+1)))) :=by
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=ps.flatMap (fun ab=>List.range' (ab.1+1) (ab.2-(ab.1+1))))
        (l₂:= [b])).append_left (ps.flatMap (fun ab=> [ab.1]))
  rw [hm] at hh
  exact hh.symm.trans bl.symm
end aa.ay
namespace aa.ay
open ak
theorem xe (xs ys:List ℕ) (a b:ℕ)
    (ha:xs.getLast? =some a) (hb:ys.head? =some b) :
    (xs++ys).zip (xs++ys).tail=xs.zip xs.tail++ [(a,b)] ++ys.zip ys.tail:=by
  obtain ⟨zs,rfl⟩ :=List.head?_eq_some_iff.mp hb
  induction xs with
  | nil=>simp at ha
  | cons c xs ih=>
    cases xs with
    | nil=>simp at ha;subst a;simp
    | cons d xs=>
      have he: (d::xs).getLast? =some a:=by simpa using ha
      simpa using congrArg ((c,d) :: ·) (ih he)
theorem xf (D:List Bool) (hD:ah D) (ax:D≠ []) :
    (children D).flatMap (fun oE=>List.range' oE.1 oE.2.length) =
      (((b5 D).zip (b5 D).tail).flatMap fun ab=>List.range' (ab.1+1) (ab.2-(ab.1+1))) ++
      (((bz D).zip (bz D).tail).flatMap fun ab=>List.range' (ab.1+1) (ab.2-(ab.1+1))) ++
      List.range' (aI D) ((bz D).headD 0-aI D) :=by
  simp only [children,List.flatMap_append,List.flatMap_map,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,Function.comp_apply,List.length_map]
  congr 2
  · apply List.flatMap_congr
    intro ab hab
    obtain ⟨k,hk,hH,ha,hb⟩ :=l3 hab
    have nv:ab.2≤D.length:=by
      rw [hb]
      exact (bg D (by omega) hH).1.le.trans (ba D).1
    rw [iH D _ nv]
  · apply List.flatMap_congr
    intro ab hab
    obtain ⟨k,hk,hH,ha,hb⟩ :=jo hab
    have nv:ab.2≤D.length:=by
      rw [hb]
      exact (aQ D hD.1 hk (by omega)).2.1.le
    rw [iH D _ nv]
  · have nv: (bz D).headD 0≤D.length:=by
      rw [show (bz D).headD 0=aq D (aD D) from gr D (cA hD ax)]
      exact (aQ D hD.1 (cA hD ax) le_rfl).2.1.le
    rw [iH D _ nv]
theorem lj (D:List Bool) (hD:ah D) (ax:D≠ [])
    (cB: ∀t,0<t→t<D.length→0<aA D t) :
    ((b5 D++bz D) ++
      ((children D).flatMap fun oE=>List.range' oE.1 oE.2.length)).Perm (List.range D.length) :=by
  have hH:=cA hD ax
  have hA:=BN D hH
  rw [nP D hD ax cB] at hA
  have hB:=BP D hH
  have hn: (bz D) ≠ [] :=by
    intro he
    rw [he] at hB
    contradiction
  have Gr: (b5 D++bz D).head? =some 0:=by simp [List.head?_append,hA]
  have Gs: (b5 D++bz D).getLast? =some (D.length-1) :=by
    have hl:aq D 1=D.length-1:=by have:=tH D hD ax;omega
    simp [List.getLast?_append,hB,hl]
  obtain ⟨xs,oq⟩ :=List.head?_eq_some_iff.mp Gr
  have xg:=v8 xs 0 (D.length-1) (by rw [←oq];exact qI D hD.1)
    (by rw [←oq];exact Gs)
  have hlen:D.length-1+1=D.length:=by have:=List.length_pos_iff.mpr ax;omega
  rw [hlen,Nat.sub_zero,←List.range_eq_range'] at xg
  rw [←oq] at xg
  have KK: (bz D).head? =some ((bz D).headD 0) :=by
    rw [List.headD_eq_head?_getD]
    cases h: (bz D).head? with
    | none=>have:=List.head?_eq_none_iff.mp h;exact (hn this).elim
    | some v=>rfl
  have hz:=xe (b5 D) (bz D) (aG D (aD D)) ((bz D).headD 0)
    (BO D hH) KK
  rw [show xs= (b5 D++bz D).tail by rw [oq];rfl] at xg
  rw [hz,List.flatMap_append,List.flatMap_append,List.flatMap_singleton,nO D hH] at xg
  rw [xf D hD ax]
  apply List.Perm.trans ?_ xg
  apply List.Perm.append_left
  simpa only [List.append_assoc] using
    (List.perm_append_comm (l₁:= ((bz D).zip (bz D).tail).flatMap
      (fun ab=>List.range' (ab.1+1) (ab.2-(ab.1+1))))
      (l₂:=List.range' (aI D) ((bz D).headD 0-aI D))).append_left
      (((b5 D).zip (b5 D).tail).flatMap fun ab=>List.range' (ab.1+1) (ab.2-(ab.1+1)))
theorem BS (D:List Bool) (hD:ah D) :
    ((bY D).flatMap fun oh=>List.range' oh.1 oh.2.length) =List.range D.length:=by
  let zs:= (List.range (D.length+1)).filter fun t=>decide (aA D t=0)
  have KL:zs.head? =some 0:=by
    dsimp [zs]
    rw [List.range_eq_range',List.range'_succ]
    simp
  have KM:zs.getLast? =some D.length:=by
    dsimp [zs]
    rw [List.range_succ,List.filter_append]
    simp [ca,hD.1]
  obtain ⟨xs,oq⟩ :=List.head?_eq_some_iff.mp KL
  have hr:=px xs 0 D.length (by rw [←oq];exact List.pairwise_le_range.filter _)
    (by rw [←oq];exact KM)
  rw [Nat.sub_zero,←List.range_eq_range'] at hr
  rw [←oq] at hr
  change ((zs.zip zs.tail).map (fun ab=> (ab.1,aR D ab.1 ab.2))).flatMap _=_
  rw [List.flatMap_map]
  trans (zs.zip zs.tail).flatMap fun ab=>List.range' ab.1 (ab.2-ab.1)
  · apply List.flatMap_congr
    intro ab hab
    have hb:= (List.of_mem_zip hab).2
    have dZ:=List.mem_filter.mp (List.mem_of_mem_tail hb)
    have nv:ab.2≤D.length:=by have:=List.mem_range.mp dZ.1;omega
    simp only [Function.comp_apply]
    rw [iH D _ nv]
  ·simpa only [show zs.tail=xs by rw [oq];rfl] using hr
end aa.ay
namespace aa.ay
open ak
theorem py (gs:List Gl) (o:ℕ) :
    positions (gs.map (Gl.shift o)) = (positions gs).map (o+·) :=by
  simp [positions,Gl.shift,List.flatMap_map,List.map_flatMap,List.map_append]
theorem nx {α:Type*} (xs:List α) (f:α→List Gl) :
    positions (xs.flatMap f) =xs.flatMap fun x=>positions (f x) :=by
  simp only [positions,List.flatMap_assoc]
theorem c6 {D:List Bool} {o:ℕ} {h:List Bool}
    (hh: (o,h) ∈bY D) :h.length≤D.length:=by
  obtain ⟨⟨a,b⟩,hab,he⟩ :=List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  rw [←he.2]
  simp only [aR,List.length_take,List.length_drop]
  omega
theorem os (c5:ℕ) (D:List Bool) (hD:ah D) (hf:D.length<c5) :
    (positions (bE c5 D)).Perm (List.range D.length) :=by
  induction c5 generalizing D with
  | zero=>omega
  | succ c5 ih=>
    rw [cC,nx]
    apply List.Perm.trans (l₂:= (bY D).flatMap fun oh=>List.range' oh.1 oh.2.length)
    · apply List.Perm.flatMap_left
      intro oh ho
      have hh:=bZ hD ho
      have hlen:=c6 ho
      rw [py]
      have hp: (positions (⟨b5 oh.2,bz oh.2⟩ ::
          ((children oh.2).flatMap fun oE=> (bE c5 oE.2).map (Gl.shift oE.1)))).Perm
          (List.range oh.2.length) :=by
        change ((b5 oh.2++bz oh.2) ++positions
          ((children oh.2).flatMap fun oE=> (bE c5 oE.2).map (Gl.shift oE.1))).Perm _
        rw [nx]
        apply List.Perm.trans (l₂:= (b5 oh.2++bz oh.2) ++
          ((children oh.2).flatMap fun oE=>List.range' oE.1 oE.2.length))
        · apply List.Perm.append_left
          apply List.Perm.flatMap_left
          intro oE hE
          rw [py,List.range'_eq_map_range]
          apply List.Perm.map
          exact ih _ (c4 oh.2 hh.1 hh.2 oE hE)
            (by have:=dK oh.2 hh.1 hh.2 oE hE;omega)
        ·exact lj oh.2 hh.1 hh.2 (cn hD ho)
      rw [List.range'_eq_map_range]
      exact hp.map _
    ·rw [BS D hD]
theorem xh (D:List Bool) (hD:ah D) :
    ((gamma D).flatMap fun g=>g.A++g.B).Perm (List.range D.length) :=
  os _ D hD (by omega)
end aa.ay
namespace aa.ay
open ak ag Fin.CommRing
theorem kP (L:List Bool) (t:ℕ) :
    fK L t=true↔ ∀u,u≤t→aA L (t+1) <aA L u:=by
  simp only [fK,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor<;>intro h u hu<;>exact h u (by omega)
theorem BT (L:List Bool) (a b:ℕ) (ha:fK L a=true)
    (hn: ∀t,a<t→t<b→fK L t≠true) :
    ∀t,a+1≤t→t≤b→aA L (a+1) ≤aA L t:=by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih=>
    intro BL Jl
    by_cases he:t=a+1
    ·rw [he]
    · have Rc:fK L (t-1) ≠true:=hn (t-1) (by omega) (by omega)
      have hnot: ¬ (∀u,u≤t-1→aA L ((t-1)+1) <aA L u) :=by
        intro h
        exact Rc ((kP L (t-1)).mpr h)
      push_neg at hnot
      obtain ⟨u,hu,Rd⟩ :=hnot
      have kO:t-1+1=t:=by omega
      rw [kO] at Rd
      by_cases Re:u≤a
      · have hh:= (kP L a).mp ha u Re
        omega
      · have hh:=ih u (by omega) (by omega) (by omega)
        omega
theorem DF (L:List Bool) (hO: ∀t,ht L≤aA L t) :
    ∀oD∈blocks L,ah oD.2:=by
  intro oD eM
  let ss:= (List.range L.length).filter (fK L) ++ [L.length]
  have Oy:ss.Pairwise (· < ·) :=by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_lt_range.filter _,by simp,?_⟩
    intro a ha b hb
    have eg:=List.mem_range.mp (List.mem_filter.mp ha).1
    have he:b=L.length:=by simpa using hb
    omega
  obtain ⟨⟨a,b⟩,hab,he⟩ :=List.mem_map.mp eM
  change (a,b) ∈ss.zip ss.tail at hab
  have rF:=d6 Oy hab
  have hm:=List.of_mem_zip hab
  have ha:a∈ss:=hm.1
  have hb:b∈ss:=List.mem_of_mem_tail hm.2
  have nv:b≤L.length:=by
    rcases List.mem_append.mp hb with h | h
    ·have:=List.mem_range.mp (List.mem_filter.mp h).1;omega
    · have he:b=L.length:=by simpa using h
      omega
  have Rf:fK L a=true:=by
    rcases List.mem_append.mp ha with h | h
    ·exact (List.mem_filter.mp h).2
    · have:a=L.length:=by simpa using h
      omega
  have Nb: ∀t,a<t→t<b→fK L t≠true:=by
    intro t BL Jl Ii
    have ht:t∈ss:=List.mem_append_left _
      (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),Ii⟩)
    exact lS Oy hab ht ⟨BL,Jl⟩
  have Gt:=BT L a b Rf Nb
  have fD:aA L b=aA L (a+1) :=by
    have lb:=Gt b (by omega) le_rfl
    rcases List.mem_append.mp hb with hb | hb
    · have Oz:= (List.mem_filter.mp hb).2
      have P3:=List.mem_range.mp (List.mem_filter.mp hb).1
      have b4:= (kP L b).mp Oz (a+1) (by omega)
      have cx:=dR L b P3 false
      split at cx<;>omega
    · have he:b=L.length:=by simpa using hb
      have hle:=hO (a+1)
      rw [he,ca]
      rw [he,ca] at lb
      omega
  rw [←he]
  exact vZ L (by omega) fD Gt
theorem BU {n:ℕ} [NeZero n] (x:Finset (Fin n)) (hx:2*x.card<n) :
    ∀t,ht ((word x).rotate (bR x).val) ≤aA ((word x).rotate (bR x).val) t:=by
  have hc:=dP x hx
  obtain ⟨Ds,ax,hD,bD,_⟩ :=aa.dm x hx (bR x) hc.1 hc.2
  rw [bD]
  exact aa.rE Ds hD
theorem dx {n:ℕ} [NeZero n] (x:Finset (Fin n)) (hx:2*x.card<n) :
    ∀oD∈blocks ((word x).rotate (bR x).val),ah oD.2:=
  DF _ (BU x hx)
theorem gu {n:ℕ} [NeZero n] (x:Finset (Fin n)) (hx:2*x.card<n) :
    ∀g∈aL x,g.A.length=g.B.length∧1≤g.A.length:=by
  intro g hg
  simp only [aL,List.mem_flatMap,List.mem_map] at hg
  obtain ⟨oD,eM,q,hq,rfl⟩ :=hg
  simpa only [List.length_map] using Il oD.2 (dx x hx oD eM) q hq
end aa.ay
namespace aa.ay
open ak ag Fin.CommRing
def Clean (g:Gl) :Prop:= ∃st:ℕ,
  g.A= (List.range g.speed).map (st+·) ∧
  g.B= (List.range g.speed).map (fun j=>st+(g.speed+j))
theorem qk {g:Gl} (hg:Clean g) (o:ℕ) :Clean (g.shift o) :=by
  unfold Clean
  rw [kq]
  obtain ⟨st,ha,hb⟩ :=hg
  refine ⟨o+st,?_,?_⟩ <;>
    simp only [Gl.shift,ha,hb,List.map_map,Function.comp_def,Nat.add_assoc]
theorem Fm (D:List Bool) (hD:ah D) (ax:D≠ [])
    (cB: ∀t,0<t→t<D.length→0<aA D t)
    (KN: ∀oE∈children D,oE.2= []) :Clean ⟨b5 D,bz D⟩ :=by
  have Nc: (children D).flatMap (fun oE=>List.range' oE.1 oE.2.length) = [] :=by
    apply List.flatMap_eq_nil_iff.mpr
    intro oE hE
    rw [KN oE hE]
    simp
  have hp:=lj D hD ax cB
  rw [Nc,List.append_nil] at hp
  have he:b5 D++bz D=List.range D.length:=
    List.Perm.eq_of_pairwise (le:= (· ≤ ·)) (fun a b _ _ hab KO=>Nat.le_antisymm hab KO)
      ((qI D hD.1).imp Nat.le_of_lt) List.pairwise_le_range hp
  have hlen:=congrArg List.length he
  simp only [List.length_append,b5,bz,List.length_map,List.length_reverse,
    List.length_range] at hlen
  have ha:=congrArg (List.take (aD D)) he
  have hb:=congrArg (List.drop (aD D)) he
  have Gu: (b5 D).length=aD D:=by simp [b5]
  have UF: (bz D).length=aD D:=by simp [bz]
  have eg:b5 D=List.range (aD D) :=by
    simpa [List.take_append,Gu,List.take_range,Nat.min_eq_left (by omega:aD D≤D.length)] using ha
  have dZ:bz D= (List.range (aD D)).map (aD D+·) :=by
    rw [←Gu,List.drop_left] at hb
    rw [Gu,List.range_eq_range',List.drop_range'] at hb
    simpa [show D.length-aD D=aD D by omega,List.range'_eq_map_range] using hb
  refine ⟨0,?_,?_⟩
  ·simpa [Gl.speed,Gu] using eg
  ·simpa [Gl.speed,Gu] using dZ
theorem eY {c5:ℕ} {D:List Bool} {o:ℕ} {h:List Bool}
    (ho: (o,h) ∈bY D) {oE:ℕ×List Bool} (hE:oE∈children h)
    {q:Gl} (hq:q∈bE c5 oE.2) :
    (q.shift oE.1).shift o∈bE (c5+1) D:=by
  rw [cC]
  apply List.mem_flatMap.mpr
  refine ⟨(o,h),ho,List.mem_map.mpr ⟨q.shift oE.1,?_,rfl⟩⟩
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨oE,hE,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
theorem v9 (c5:ℕ) (D:List Bool) (hD:ah D) (hf:D.length<c5)
    (g:Gl) (hg:g∈bE c5 D)
    (hO: ∀q∈bE c5 D,g.speed≤q.speed) :Clean g:=by
  induction c5 generalizing D g with
  | zero=>omega
  | succ c5 ih=>
    rw [cC] at hg
    simp only [List.mem_flatMap,List.mem_map,List.mem_cons] at hg
    obtain ⟨⟨o,h⟩,ho,q,hq,rfl⟩ :=hg
    have hh:=bZ hD ho
    have cB:=cn hD ho
    have hlen:=c6 ho
    rcases hq with rfl | hq
    · apply qk
      apply Fm h hh.1 hh.2 cB
      intro oE hE
      by_contra ax
      have vi:=c4 h hh.1 hh.2 oE hE
      have BV:=dK h hh.1 hh.2 oE hE
      have Rg:oE.2.length<c5:=by omega
      have Gv:bE c5 oE.2≠ [] :=by
        intro hz
        have hp:=os c5 oE.2 vi Rg
        rw [hz] at hp
        have hl:=hp.length_eq
        simp [positions] at hl
        exact ax ((by simpa using hl.symm))
      obtain ⟨r,hr⟩ :=List.exists_mem_of_ne_nil _ Gv
      have hm:=hO _ (eY ho hE hr)
      simp only [kq] at hm
      simp only [Gl.speed,b5,List.length_map,List.length_range] at hm
      have tJ:=xd c5 oE.2 vi r hr
      have b4:=kI h hh.1 hh.2 cB oE hE
      change r.A.length≤aD oE.2 at tJ
      omega
    · obtain ⟨oE,hE,r,hr,rfl⟩ :=hq
      apply qk
      apply qk
      apply ih _ (c4 h hh.1 hh.2 oE hE)
        (by have:=dK h hh.1 hh.2 oE hE;omega) r hr
      intro q hq
      simpa only [kq] using hO _ (eY ho hE hq)
theorem xi (D:List Bool) (hD:ah D) (g:Gl) (hg:g∈gamma D)
    (hO: ∀q∈gamma D,g.speed≤q.speed) :Clean g:=
  v9 _ D hD (by omega) g hg hO
private theorem As (xs:List ℕ) (hp: ∀a∈xs,0<a) :
    (xs= [] ∧xs.foldr (fun a b=>if b=0 then a else min a b) 0=0) ∨
    (0 <xs.foldr (fun a b=>if b=0 then a else min a b) 0∧
      ∀a∈xs,xs.foldr (fun a b=>if b=0 then a else min a b) 0≤a) :=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    have ha:=hp a (by simp)
    have ht: ∀b∈xs,0<b:=fun b hb=>hp b (by simp [hb])
    rcases ih ht with ⟨rfl,hz⟩ | ⟨aH,hle⟩
    ·right;simp [ha]
    · right
      rw [List.foldr_cons,if_neg (by omega)]
      refine ⟨by omega,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      ·exact Nat.min_le_left _ _
      ·exact (Nat.min_le_right _ _).trans (hle b hb)
theorem uN {n:ℕ} [NeZero n] (x:Finset (Fin n)) (hx:2*x.card<n)
    (g:dr n) (hg:g∈aL x) :qj x≤g.speed:=by
  have hp: ∀a∈ (aL x).map dr.speed,0<a:=by
    intro a ha
    obtain ⟨q,hq,rfl⟩ :=List.mem_map.mp ha
    exact (gu x hx q hq).2
  have hm:g.speed∈ (aL x).map dr.speed:=List.mem_map.mpr ⟨g,hg,rfl⟩
  rcases As _ hp with ⟨hz,_⟩ | ⟨_,hle⟩
  ·rw [hz] at hm;contradiction
  ·exact hle _ hm
theorem sK {n:ℕ} [NeZero n] (x:Finset (Fin n)) (hx:2*x.card<n)
    (g:dr n) (hg:g∈aL x) (hO:g.speed=qj x) :
    ∃ st:Fin n,g.A= (List.range g.speed).map (fun j=>st+ (j:Fin n)) ∧
      g.B= (List.range g.speed).map (fun j=>st+ ((g.speed+j:ℕ) :Fin n)) :=by
  classical
  simp only [aL,List.mem_flatMap,List.mem_map] at hg
  obtain ⟨oD,eM,q,hq,rfl⟩ :=hg
  have hm: ∀r∈gamma oD.2,q.speed≤r.speed:=by
    intro r hr
    have eD: (⟨r.A.map (fun a=>bR x+ ((oD.1+a:ℕ) :Fin n)),
      r.B.map (fun b=>bR x+ ((oD.1+b:ℕ) :Fin n))⟩ :dr n) ∈aL x:=by
      exact List.mem_flatMap.mpr ⟨oD,eM,List.mem_map.mpr ⟨r,hr,rfl⟩⟩
    have hh:=uN x hx _ eD
    rw [←hO] at hh
    simpa only [dr.speed,Gl.speed,List.length_map] using hh
  obtain ⟨st,ha,hb⟩ :=xi oD.2 (dx x hx oD eM) q hq hm
  refine ⟨bR x+ ((oD.1+st:ℕ) :Fin n),?_,?_⟩ <;>
    simp [dr.speed,ha,hb,List.map_map,Nat.cast_add,add_assoc] <;>
    simp only [←List.map_eq_flatMap,List.map_map,Function.comp_def,Nat.cast_add]
end aa.ay
namespace aa.ay
open ak
end aa.ay
namespace aa.ay
open ak ag Fin.CommRing
theorem iI (D L:List Bool) (hD:ah D) (u:ℕ) :
    aA (false:: (D++L)) (D.length+1+u) = -1+aA L u:=by
  rw [show D.length+1+u= (D.length+u) +1 by omega]
  simp [aA,List.take_append,List.take_of_length_le (Nat.le_add_right D.length u),bB,hD.1]
theorem mG (D L:List Bool) :
    fK (false:: (D++L)) 0=true:=by
  simp [fK,aA]
theorem rM (D L:List Bool) (hD:ah D)
    (t:ℕ) (ht:0<t) (KP:t<D.length+1) :
    fK (false:: (D++L)) t=false:=by
  apply Bool.eq_false_iff.mpr
  intro hs
  have hh:= (kP _ _).mp hs 1 (by omega)
  have hd:=hD.2 t
  simp only [aA,List.take_succ_cons,c3,Bool.false_eq_true,if_false,
    List.take_zero,qD,add_zero] at hh
  rw [List.take_append_of_le_length (by omega)] at hh
  omega
theorem tK (D L:List Bool) (hD:ah D) (t:ℕ) :
    fK (false:: (D++L)) (D.length+1+t) =fK L t:=by
  apply Bool.eq_iff_iff.mpr
  rw [kP,kP]
  constructor
  · intro hs u hu
    have hh:=hs (D.length+1+u) (by omega)
    rw [show D.length+1+t+1=D.length+1+(t+1) by omega,
      iI D L hD,iI D L hD] at hh
    omega
  · intro hs u hu
    rw [show D.length+1+t+1=D.length+1+(t+1) by omega,
      iI D L hD]
    by_cases hb:D.length+1≤u
    · obtain ⟨v,rfl⟩ :=Nat.exists_eq_add_of_le hb
      rw [iI D L hD]
      have hh:=hs v (by omega)
      omega
    · have hh:=hs 0 (by omega)
      rw [kH] at hh
      cases u with
      | zero=>simp only [kH];omega
      | succ u=>
        change ht (L.take (t+1)) <0 at hh
        have hd:=hD.2 u
        simp only [aA,List.take_succ_cons,c3,Bool.false_eq_true,if_false]
        rw [List.take_append_of_le_length (by omega)]
        omega
def gm (L:List Bool) :List ℕ:=
  (List.range L.length).filter (fK L) ++ [L.length]
theorem xj (D L:List Bool) (hD:ah D) :
    gm (false:: (D++L)) =
      0:: (gm L).map (D.length+1+ ·) :=by
  have Kc: (List.range (D.length+1)).filter (fK (false:: (D++L))) = [0] :=by
    rw [List.range_succ_eq_map,List.filter_cons]
    simp only [mG,↓reduceIte]
    congr 1
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨b,hb,rfl⟩ :=List.mem_map.mp ha
    simp only [rM D L hD (b+1) (by omega) (by
      have:=List.mem_range.mp hb;omega),Bool.false_eq_true,not_false_eq_true]
  unfold gm
  rw [show (false:: (D++L)).length=D.length+1+L.length by simp;omega,
    List.range_add,List.filter_append,Kc,List.filter_map]
  have hp: (fK (false:: (D++L))) ∘ (D.length+1+·) =fK L:=by
    funext t
    exact tK D L hD t
  rw [hp]
  simp
theorem xk (Ds:List (List Bool)) : (gm (xU Ds)).head? =some 0:=by
  cases Ds with
  | nil=>simp [gm,xU]
  | cons D Ds=>
    rw [cb]
    unfold gm
    rw [show (false:: (D++xU Ds)).length= (D++xU Ds).length+1 from rfl,
      List.range_succ_eq_map,List.filter_cons]
    simp [mG]
theorem wa (D L:List Bool) (a b:ℕ) :
    aR (false:: (D++L)) (D.length+1+a) (D.length+1+b) =aR L a b:=by
  unfold aR
  rw [show D.length+1+b-(D.length+1+a) =b-a by omega,
    show D.length+1+a= (D.length+a)+1 by omega,List.drop_succ_cons,
    List.drop_append,List.drop_eq_nil_of_le (Nat.le_add_right D.length a)]
  simp
theorem jQ (D:List Bool) (Ds:List (List Bool)) (hD:ah D) :
    blocks (xU (D::Ds)) = (1,D) ::
      (blocks (xU Ds)).map (fun oE=> (D.length+1+oE.1,oE.2)) :=by
  have hh:=xk Ds
  obtain ⟨ss,hs⟩ : ∃ss,gm (xU Ds) =0::ss:=by
    cases he:gm (xU Ds) with
    | nil=>simp [he] at hh
    | cons a ss=>exact ⟨ss,by simpa [he] using hh⟩
  change ((gm (xU (D::Ds))).zip (gm (xU (D::Ds))).tail).map _=_
  rw [cb,xj D (xU Ds) hD,hs]
  simp only [List.map_cons,Nat.add_zero,List.tail_cons,List.zip_cons_cons,List.map_cons]
  congr 1
  ·simp [aR]
  · change (((0::ss).map (D.length+1+·)).zip (ss.map (D.length+1+·))).map _=_
    rw [List.zip_map,List.map_map]
    change _= (((gm (xU Ds)).zip (gm (xU Ds)).tail).map _).map _
    rw [hs,List.tail_cons,List.map_map]
    apply List.map_congr_left
    intro ab hab
    simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd]
    rw [show D.length+1+ab.1+1=D.length+1+(ab.1+1) by omega,
      wa]
theorem pz (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D) :
    (blocks (xU Ds)).map Prod.snd=Ds:=by
  induction Ds with
  | nil=>simp [blocks,xU]
  | cons D Ds ih=>
    rw [jQ D Ds (hD D (by simp))]
    simp only [List.map_cons,List.map_map,Function.comp_def]
    rw [ih (fun E hE=>hD E (by simp [hE]))]
theorem Kd {n:ℕ} [NeZero n] (x:Finset (Fin n)) (hx:2*x.card<n) (s:ℕ) :
    Q s (word x) =
      ((blocks ((word x).rotate (bR x).val)).map fun oD=>bq s oD.2).sum:=by
  obtain ⟨Ds,ax,hD,bD,_⟩ :=dm x hx (bR x) (dP x hx).1 (dP x hx).2
  rw [bD]
  have hq:Q s (word x) =Q s (xU Ds) :=by
    rw [←bD]
    exact ct s ⟨(bR x).val,rfl⟩
  rw [hq,BD s Ds ax hD]
  change (Ds.map (fun D=> (aX^[s] D).count true)).sum=_
  simpa only [List.map_map,Function.comp_def,bq] using
    congrArg (fun Es:List (List Bool) => (Es.map (fun D=> (aX^[s] D).count true)).sum)
      (pz Ds hD).symm
end aa.ay
namespace aa.ay
open ak ag Fin.CommRing
theorem dH: ∀D:List Bool,(aX D).count true≤D.count true
  | [] =>by simp
  | [a] =>by simp
  | true::false::t=>by
    have h:=dH t
    simpa using (show (aX t).count true≤t.count true+1 by omega)
  | true::true::t=>by
    have h:=dH (true::t)
    simpa using h
  | false::b::t=>by
    simpa using dH (b::t)
termination_by D=>D.length
theorem lk (D:List Bool) (s:ℕ) :bq (s+1) D≤bq s D:=by
  simpa only [bq,Function.iterate_succ_apply'] using dH (aX^[s] D)
theorem xl {α:Type*} (xs:List α) (f g:α→ℕ)
    (h: ∀x∈xs,g x≤f x) :
    (xs.map fun x=>f x-g x).sum= (xs.map f).sum- (xs.map g).sum:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    have ha:=h a (by simp)
    have ht: ∀x∈xs,g x≤f x:=fun x hx=>h x (by simp [hx])
    have hs: (xs.map g).sum≤ (xs.map f).sum:=List.sum_le_sum ht
    simp only [List.map_cons,List.sum_cons]
    rw [ih ht]
    omega
theorem ll {n:ℕ} [NeZero n] (x:Finset (Fin n))
    (Rh: ∀D∈ (blocks ((word x).rotate (bR x).val)).map Prod.snd,∀s,
      ((gamma D).filter fun g=>decide (s<g.speed)).length=bq s D-bq (s+1) D)
    (hQ: ∀s,Q s (word x) =
      ((blocks ((word x).rotate (bR x).val)).map fun oD=>bq s oD.2).sum) (s:ℕ) :
    ((aL x).filter fun g=>decide (s<g.speed)).length=
      Q s (word x) -Q (s+1) (word x) :=by
  rw [hQ s,hQ (s+1)]
  rw [←xl (blocks ((word x).rotate (bR x).val))
    (fun oD=>bq s oD.2) (fun oD=>bq (s+1) oD.2)
    (fun oD _=>lk oD.2 s)]
  simp only [aL,List.filter_flatMap,List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro oD eM
  have hv:=Rh oD.2 (List.mem_map.mpr ⟨oD,eM,rfl⟩) s
  simp only [List.filter_map,List.length_map]
  calc
    _ = ((gamma oD.2).filter fun g=>decide (s<g.speed)).length:=by
      congr 1
      apply List.filter_congr
      intro q hq
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_def,decide_eq_true_eq,dr.speed,Gl.speed,List.length_map]
      exact Iff.of_eq (decide_eq_true_eq (p:=s<q.A.length)).symm
    _=_:=hv
end aa.ay
namespace aa.ay
open ak ag Fin.CommRing
noncomputable def ez {n:ℕ} [NeZero n] (x:Finset (Fin n)) :List (Fin n) :=
  (blocks ((word x).rotate (bR x).val)).flatMap fun oD=>
    (List.range oD.2.length).map fun j=>bR x+ ((oD.1+j:ℕ) :Fin n)
theorem l4 {n:ℕ} [NeZero n]
    (x:Finset (Fin n)) (hx:2*x.card<n) :
    ((aL x).flatMap fun g=>g.A++g.B).Perm (ez x) :=by
  classical
  rw [aL,List.flatMap_assoc]
  unfold ez
  apply List.Perm.flatMap_left
  intro oD eM
  have hp:= (xh oD.2 (dx x hx oD eM)).map
    (fun j=>bR x+ ((oD.1+j:ℕ) :Fin n))
  simpa only [List.flatMap_map,List.map_flatMap,List.map_append,Function.comp_apply] using hp
theorem mH {n:ℕ} [NeZero n]
    (x:Finset (Fin n)) (hx:2*x.card<n)
    (Eo: (ez x).Nodup∧
      ∀j,j∈ez x↔ (j∈x∨j∈fac x)) :
    ((aL x).flatMap fun g=>g.A++g.B).Nodup∧
      ∀j,j∈ (aL x).flatMap (fun g=>g.A++g.B) ↔ (j∈x∨j∈fac x) :=by
  have hp:=l4 x hx
  exact ⟨hp.nodup_iff.mpr Eo.1,fun j=>hp.mem_iff.trans (Eo.2 j)⟩
end aa.ay
namespace aa.ay
open ak ag Fin.CommRing
def c8 (L:List Bool) :List ℕ:=
  (blocks L).flatMap fun oD=> (List.range oD.2.length).map (oD.1+·)
theorem gZ (D:List Bool) (Ds:List (List Bool)) (hD:ah D) :
    c8 (xU (D::Ds)) =
      (List.range D.length).map (1+·) ++ (c8 (xU Ds)).map (D.length+1+·) :=by
  simp only [c8,jQ D Ds hD,List.flatMap_cons,
    List.flatMap_map,Function.comp_def,List.map_flatMap,List.map_map]
  congr 1
  apply List.flatMap_congr
  intro oD eM
  apply List.map_congr_left
  intro j hj
  omega
theorem rN (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D) :
    (c8 (xU Ds)).Sublist (List.range (xU Ds).length) :=by
  induction Ds with
  | nil=>simp [c8,blocks,xU]
  | cons D Ds ih=>
    rw [gZ D Ds (hD D (by simp))]
    rw [cb,show (false:: (D++xU Ds)).length=D.length+1+(xU Ds).length by simp;omega,
      List.range_add]
    apply List.Sublist.append
    · rw [List.range_succ_eq_map]
      simpa only [Nat.add_comm 1,Nat.succ_eq_add_one] using
        (List.sublist_cons_self 0 ((List.range D.length).map Nat.succ))
    ·exact (ih (fun E hE=>hD E (by simp [hE]))).map _
theorem i0 (D:List Bool) (Ds:List (List Bool)) :
    fU (D::Ds) =false:: (D.map not++fU Ds) :=by simp [fU]
theorem Gw (Ds:List (List Bool)) : (fU Ds).length= (xU Ds).length:=by
  simp [fU,xU,List.length_flatten,List.map_map,Function.comp_def]
theorem At (D:List Bool) (j:ℕ) (hj:j<D.length) :
    D.getD j false=true∨ (D.map not).getD j false=true:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
    List.getElem?_map,Option.map_some,Option.getD_some]
  cases D[j] <;>simp
theorem ot (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D) (j:ℕ) :
    j ∈c8 (xU Ds) ↔j< (xU Ds).length∧
      ((xU Ds).getD j false=true∨ (fU Ds).getD j false=true) :=by
  induction Ds generalizing j with
  | nil=>simp [c8,blocks,xU,fU]
  | cons D Ds ih=>
    rw [gZ D Ds (hD D (by simp)),cb,i0]
    cases j with
    | zero=>simp
    | succ j=>
      simp only [List.getD_cons_succ,List.length_cons,List.length_append]
      by_cases hj:j<D.length
      · rw [List.getD_append _ _ _ _ hj,
          List.getD_append _ _ _ _ (by simpa using hj)]
        constructor
        · intro h
          exact ⟨by omega,At D j hj⟩
        · intro h
          exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,by omega⟩)
      · rw [List.getD_append_right _ _ _ _ (by omega),
          List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hj),List.length_map]
        rw [List.mem_append,List.mem_map,List.mem_map]
        have hn: ¬ ∃a,a∈List.range D.length∧1+a=j+1:=by
          rintro ⟨a,ha,he⟩
          have:=List.mem_range.mp ha
          omega
        simp only [hn,false_or]
        constructor
        · rintro ⟨a,ha,he⟩
          have hh:= (ih (fun E hE=>hD E (by simp [hE])) a).mp ha
          have heq:j-D.length=a:=by omega
          rw [heq]
          exact ⟨by omega,hh.2⟩
        · rintro ⟨hl,hm⟩
          refine ⟨j-D.length,(ih (fun E hE=>hD E (by simp [hE])) _).mpr ⟨by omega,hm⟩,?_⟩
          omega
theorem cJ {n:ℕ} [NeZero n] (x:Finset (Fin n)) (c:Fin n)
    (t:ℕ) (ht:t<n) :
    ((word x).rotate c.val).getD t false=decide (c+ (t:Fin n) ∈x) :=by
  have he: (⟨t,ht⟩ :Fin n) = (t:Fin n) :=by
    apply Fin.ext
    simp [Fin.val_natCast,Nat.mod_eq_of_lt ht]
  simp [fQ,List.getD_eq_getElem?_getD,List.getElem?_ofFn,ht,he]
theorem uV {n:ℕ} [NeZero n] (x:Finset (Fin n)) :
    ez x= (c8 ((word x).rotate (bR x).val)).map
      (fun t:ℕ=>bR x+ (t:Fin n)) :=by
  simp only [ez,c8,List.map_flatMap,List.map_map,Function.comp_def]
theorem xm {n:ℕ} [NeZero n] (x:Finset (Fin n)) (hx:2*x.card<n) :
    (ez x).Nodup∧ ∀j,j∈ez x↔ (j∈x∨j∈fac x) :=by
  obtain ⟨Ds,ax,hD,bD,kb⟩ :=dm x hx (bR x) (dP x hx).1 (dP x hx).2
  have hlen: (xU Ds).length=n:=by rw [←bD];simp [word]
  have jr:=rN Ds hD
  have hbound: ∀t∈c8 (xU Ds),t<n:=by
    intro t ht
    simpa [hlen] using List.mem_range.mp (jr.subset ht)
  have hm: ∀t,t<n→ (t∈c8 (xU Ds) ↔
      bR x+ (t:Fin n) ∈x∨bR x+ (t:Fin n) ∈fac x) :=by
    intro t ht
    rw [ot Ds hD,hlen]
    rw [←bD,←kb,cJ x _ t ht,cJ (fac x) _ t ht]
    simp [ht]
  rw [uV,bD]
  constructor
  · apply List.Nodup.map_on _ (List.nodup_range.sublist jr)
    intro a ha b hb he
    have dy: (a:Fin n) = (b:Fin n) :=add_left_cancel he
    have hv:=congrArg Fin.val dy
    simpa [Fin.val_natCast,Nat.mod_eq_of_lt (hbound a ha),Nat.mod_eq_of_lt (hbound b hb)] using hv
  · intro j
    constructor
    · rintro hj
      obtain ⟨t,ht,rfl⟩ :=List.mem_map.mp hj
      exact (hm t (hbound t ht)).mp ht
    · intro hj
      refine List.mem_map.mpr ⟨off (bR x) j,?_,fT _ _⟩
      apply (hm _ (og _ _)).mpr
      simpa [fT] using hj
theorem cM {n:ℕ} [NeZero n] (x:Finset (Fin n)) (hx:2*x.card<n) :
    ((aL x).flatMap fun g=>g.A++g.B).Nodup∧
      ∀j,j∈ (aL x).flatMap (fun g=>g.A++g.B) ↔ (j∈x∨j∈fac x) :=
  mH x hx (xm x hx)
end aa.ay
namespace aa.ay
open ak ag Fin.CommRing
theorem iC (P S:List (List Bool)) :xU (P++S) =xU P++xU S:=by
  simp [xU]
theorem yG (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D)
    (t:ℕ) (ht:t< (xU Ds).length) (hn:t∉c8 (xU Ds)) :
    ∃P S,Ds=P++S∧S≠ [] ∧t= (xU P).length:=by
  induction Ds generalizing t with
  | nil=>simp [xU] at ht
  | cons D Ds ih=>
    cases t with
    | zero=>exact ⟨[],D::Ds,by simp,by simp,by simp [xU]⟩
    | succ t=>
      have b4:D.length≤t:=by
        by_contra h
        apply hn
        rw [gZ D Ds (hD D (by simp))]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨t,List.mem_range.mpr (by omega),by omega⟩)
      have Fn:t-D.length< (xU Ds).length:=by
        rw [cb] at ht
        simp only [List.length_cons,List.length_append] at ht
        omega
      have Ri:t-D.length∉c8 (xU Ds) :=by
        intro hm
        apply hn
        rw [gZ D Ds (hD D (by simp))]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨t-D.length,hm,by omega⟩)
      obtain ⟨P,S,xo,hs,he⟩ :=ih (fun E hE=>hD E (by simp [hE])) _ Fn Ri
      refine ⟨D::P,S,by simp [xo],hs,?_⟩
      simp only [cb,List.length_cons,List.length_append]
      omega
variable {n:ℕ} [NeZero n]
def mr (L:List Bool) (c:Fin n) :List (List (Fin n) ×List (Fin n)) :=
  (blocks L).flatMap fun oD=> (gamma oD.2).map fun g=>
    (g.A.map (fun a=>c+ ((oD.1+a:ℕ) :Fin n)),
     g.B.map (fun b=>c+ ((oD.1+b:ℕ) :Fin n)))
def cu:List (List Bool) →Fin n→List (List (Fin n) ×List (Fin n))
  | [],_=> []
  | D::Ds,c=>
    (gamma D).map (fun g=>
      (g.A.map (fun a=>c+ ((1+a:ℕ) :Fin n)),
       g.B.map (fun b=>c+ ((1+b:ℕ) :Fin n)))) ++
      cu Ds (c+ ((D.length+1:ℕ) :Fin n))
theorem l5 (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D) (c:Fin n) :
    mr (xU Ds) c=cu Ds c:=by
  induction Ds generalizing c with
  | nil=>simp [mr,blocks,xU,cu]
  | cons D Ds ih=>
    unfold mr
    rw [jQ D Ds (hD D (by simp))]
    simp only [List.flatMap_cons,List.flatMap_map,Function.comp_def,cu]
    congr 1
    rw [←ih (fun E hE=>hD E (by simp [hE]))]
    unfold mr
    apply List.flatMap_congr
    intro oE OA
    apply List.map_congr_left
    intro g hg
    congr 1<;>apply List.map_congr_left<;>intro a ha<;>push_cast<;>ring
theorem js (P S:List (List Bool)) (c:Fin n) :
    cu (P++S) c=cu P c++
      cu S (c+ (((xU P).length:ℕ) :Fin n)) :=by
  induction P generalizing c with
  | nil=>simp [cu,xU]
  | cons D P ih=>
    simp only [List.cons_append,cu,ih,List.append_assoc]
    congr 2
    simp only [cb,List.length_cons,List.length_append]
    push_cast
    ring
theorem mI (x:Finset (Fin n)) (c:Fin n) (t:ℕ) :
    ((word x).rotate c.val).rotate t= (word x).rotate (c+(t:Fin n)).val:=by
  rw [List.rotate_rotate]
  have hl: (word x).length=n:=by simp [word]
  rw [←List.rotate_mod _ (c.val+t),hl]
  congr 1
  simp [Fin.val_add,Fin.val_natCast,Nat.add_mod]
theorem kc (x:Finset (Fin n)) (hx:2*x.card<n) (c:Fin n) (hc:c∉x)
    (ef:c∉fac x) :
    ((blocks ((word x).rotate c.val)).flatMap fun oD=>
      (gamma oD.2).map fun g=>
        ((g.A.map fun a=>c+ ((oD.1+a:ℕ) :Fin n)),g.B.map fun b=>c+ ((oD.1+b:ℕ) :Fin n))).Perm
      ((aL x).map fun g=> (g.A,g.B)) :=by
  obtain ⟨Ds,ax,hD,bD,kb⟩ :=dm x hx (bR x) (dP x hx).1 (dP x hx).2
  let t:=off (bR x) c
  have ht:t<n:=og _ _
  have Jo:bR x+ (t:Fin n) =c:=fT _ _
  have hlen: (xU Ds).length=n:=by rw [←bD];simp [word]
  have hn:t∉c8 (xU Ds) :=by
    intro hm
    have hh:= (ot Ds hD t).mp hm
    rw [←bD,←kb,cJ x _ t ht,
      cJ (fac x) _ t ht,Jo] at hh
    simpa [hc,ef] using hh.2
  obtain ⟨P,S,xo,hs,he⟩ :=yG Ds hD t (by omega) hn
  have hP: ∀D∈P,ah D:=fun D h=>hD D (by rw [xo];simp [h])
  have hS: ∀D∈S,ah D:=fun D h=>hD D (by rw [xo];simp [h])
  have KQ: (word x).rotate c.val=xU (S++P) :=by
    rw [←Jo,←mI,bD,xo,he,iC,
      List.rotate_append_length_eq,iC]
  have BW:c+ (((xU S).length:ℕ) :Fin n) =bR x:=by
    rw [←Jo,he,add_assoc,←Nat.cast_add]
    have KR: (xU P).length+ (xU S).length=n:=by
      rw [xo,iC,List.length_append] at hlen
      exact hlen
    rw [KR,Fin.natCast_self,add_zero]
  change (mr ((word x).rotate c.val) c).Perm _
  have KS: (aL x).map (fun g=> (g.A,g.B)) =
      mr ((word x).rotate (bR x).val) (bR x) :=by
    simp [aL,mr,List.map_flatMap,List.map_map,Function.comp_def]
  rw [KS,KQ,bD,xo,
    l5 (S++P) (fun D hd=> (List.mem_append.mp hd).elim (hS D) (hP D)),
    l5 (P++S) (fun D hd=> (List.mem_append.mp hd).elim (hP D) (hS D)),
    js,js,BW,←he,Jo]
  exact List.perm_append_comm
end aa.ay
namespace aa.ay
open ak
theorem pA: ∀ (D:List Bool) (H:ℤ),0≤H→ht D<H→
    (∀t,ht (D.take t) ≤H) → ∀t,ht ((aX D).take t) ≤ max 0 (H-1)
  | [],H,hH,he,hb,t=>by simp<;>omega
  | [true],H,hH,he,hb,t=>by
    simp only [c3,qD,Bool.true_eq,if_true,add_zero] at he
    cases t<;>simp<;>omega
  | [false],H,hH,he,hb,t=>by cases t<;>simp<;>omega
  | true::false::D,H,hH,he,hb,t=>by
    have dy:ht D<H:=by simpa using he
    have dZ: ∀u,ht (D.take u) ≤H:=by
      intro u
      simpa using hb (u+2)
    simpa using pA D H hH dy dZ t
  | true::true::D,H,hH,he,hb,t=>by
    have hh:=hb 2
    simp at hh
    have dy:ht (true::D) <H-1:=by simp only [c3] at he ⊢;simp at he ⊢;omega
    have dZ: ∀u,ht ((true::D).take u) ≤H-1:=by
      intro u
      have hu:=hb (u+1)
      simp only [List.take_succ_cons,c3,Bool.true_eq,if_true] at hu
      omega
    cases t with
    | zero=>simp<;>omega
    | succ t=>
      have ih:=pA (true::D) (H-1) (by omega) dy dZ t
      simp only [gq,List.take_succ_cons,c3,Bool.true_eq,if_true]
      omega
  | false::b::D,H,hH,he,hb,t=>by
    have dy:ht (b::D) <H+1:=by
      change-1+ht (b::D) <H at he
      omega
    have dZ: ∀u,ht ((b::D).take u) ≤H+1:=by
      intro u
      have hu:=hb (u+1)
      simp only [List.take_succ_cons,c3,Bool.false_eq_true,if_false] at hu
      omega
    cases t with
    | zero=>simp<;>omega
    | succ t=>
      have ih:=pA (b::D) (H+1) (by omega) dy dZ t
      simp only [nJ,List.take_succ_cons,c3,Bool.false_eq_true,if_false]
      omega
termination_by D=>D.length
theorem vj (D:List Bool) (hD:ah D) (N:ℕ) (hN:aD D≤N+1) :
    aD (aX D) ≤N:=by
  obtain ⟨t,Nd,he⟩ :=sI (aX D)
  have hu:=pA D (N+1) (by omega) (by rw [hD.1];omega) (fun u=>by
    by_cases hb:u≤D.length
    · have hh:=cP D hb
      change ht (D.take u) ≤_ at hh
      omega
    · rw [List.take_of_length_le (by omega),hD.1]
      omega) t
  change ht ((aX D).take t) =_ at he
  omega
theorem kd (D:List Bool) (hD:ah D) (N:ℕ) (hN:aD D≤N) :
    aX^[N] D= [] :=by
  induction N generalizing D with
  | zero=>
    by_cases hd:D=[]
    ·simpa using hd
    ·have:=cA hD hd;omega
  | succ N ih=>
    rw [Function.iterate_succ_apply]
    exact ih (aX D) hD.del (vj D hD N hN)
end aa.ay
namespace aa.ay
open ak
theorem rO (D:List Bool) {a b c:ℕ} (hab:a≤b) (kr:b≤c) :
    aR D a b++aR D b c=aR D a c:=by
  unfold aR
  have he:D.drop b= (D.drop a).drop (b-a) :=by
    rw [List.drop_drop,Nat.add_sub_of_le hab]
  rw [he,←List.take_add]
  congr 1
  omega
theorem m4 (D:List Bool) (xs:List ℕ) (a b:ℕ)
    (hs: (a::xs).Pairwise (· ≤ ·)) (he: (a::xs).getLast? =some b) :
    (((a::xs).zip xs).map fun ab=>aR D ab.1 ab.2).flatten=aR D a b:=by
  induction xs generalizing a with
  | nil=>
    have hab:a=b:=by simpa using he
    simp [aR,hab]
  | cons c xs ih=>
    have BQ:=List.pairwise_cons.mp hs
    have qJ:a≤c:=BQ.1 c (by simp)
    have dy: (c::xs).getLast? =some b:=by simpa using he
    have nw:c≤b:=by
      have hm:=List.mem_of_getLast? dy
      rcases List.mem_cons.mp hm with rfl | hm
      ·exact le_rfl
      ·exact (List.pairwise_cons.mp BQ.2).1 b hm
    simp only [List.zip_cons_cons,List.map_cons,List.flatten_cons]
    rw [ih c BQ.2 dy,rO D qJ nw]
theorem m5 (D:List Bool) (hD:ah D) :
    ((bY D).map Prod.snd).flatten=D:=by
  let zs:= (List.range (D.length+1)).filter fun t=>decide (aA D t=0)
  have hh:zs.head? =some 0:=by
    dsimp [zs]
    rw [List.range_eq_range',List.range'_succ]
    simp
  have hl:zs.getLast? =some D.length:=by
    dsimp [zs]
    rw [List.range_succ,List.filter_append]
    simp [ca,hD.1]
  obtain ⟨xs,oq⟩ :=List.head?_eq_some_iff.mp hh
  have he:=m4 D xs 0 D.length
    (by rw [←oq];exact List.pairwise_le_range.filter _) (by rw [←oq];exact hl)
  change (((zs.zip zs.tail).map (fun ab=> (ab.1,aR D ab.1 ab.2))).map Prod.snd).flatten=D
  rw [List.map_map,oq]
  simpa only [List.tail_cons,Function.comp_def,aR,Nat.sub_zero,List.drop_zero,
    List.take_length] using he
theorem BX (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D) :
    ah Ds.flatten:=by
  induction Ds with
  | nil=>simp [ah]
  | cons D Ds ih=>
    exact gI (hD D (by simp)) (ih (fun E hE=>hD E (by simp [hE])))
theorem Fo (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D) (s:ℕ) :
    bq s Ds.flatten= (Ds.map (bq s)).sum:=by
  induction Ds with
  | nil=>simp [bq,dw]
  | cons D Ds ih=>
    have ht: ∀E∈Ds,ah E:=fun E hE=>hD E (by simp [hE])
    simp only [List.flatten_cons,List.map_cons,List.sum_cons]
    rw [zD (hD D (by simp)) (BX Ds ht),ih ht]
theorem Im (D:List Bool) (hD:ah D) (s:ℕ) :
    bq s D= ((bY D).map fun oh=>bq s oh.2).sum:=by
  have hd: ∀E∈ (bY D).map Prod.snd,ah E:=by
    intro E hE
    obtain ⟨oh,ho,rfl⟩ :=List.mem_map.mp hE
    exact (bZ hD ho).1
  have hh:=Fo ((bY D).map Prod.snd) hd s
  rw [m5 D hD,List.map_map] at hh
  exact hh
def eh (s:ℕ) (gs:List Gl) :ℕ:= (gs.map fun g=>g.speed-s).sum
theorem pB (s o:ℕ) (gs:List Gl) :
    eh s (gs.map (Gl.shift o)) =eh s gs:=by
  simp [eh,List.map_map,Function.comp_def]
theorem ny {α:Type*} (s:ℕ) (xs:List α) (f:α→List Gl) :
    eh s (xs.flatMap f) = (xs.map fun x=>eh s (f x)).sum:=by
  induction xs with
  | nil=>simp [eh]
  | cons a xs ih=>simpa [eh,List.map_append,List.sum_append] using congrArg ((eh s (f a)) + ·) ih
theorem ie
    (xp: ∀ (D:List Bool),ah D→D≠ [] →
      (∀t,0<t→t<D.length→0<aA D t) → ∀s,
      bq s D=aD D-s+ ((children D).map fun oE=>bq s oE.2).sum)
    (c5:ℕ) (D:List Bool) (hD:ah D) (hf:D.length<c5) (s:ℕ) :
    eh s (bE c5 D) =bq s D:=by
  induction c5 generalizing D with
  | zero=>omega
  | succ c5 ih=>
    rw [cC,ny,Im D hD s]
    congr 1
    apply List.map_congr_left
    intro oh ho
    have hh:=bZ hD ho
    have hlen:=c6 ho
    rw [pB,xp oh.2 hh.1 hh.2 (cn hD ho)]
    have xq: (⟨b5 oh.2,bz oh.2⟩ :Gl).speed=aD oh.2:=by simp [Gl.speed,b5]
    change (⟨b5 oh.2,bz oh.2⟩ :Gl).speed-s+eh s _=_
    rw [xq]
    rw [ny]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro oE hE
    rw [pB]
    exact ih oE.2 (c4 oh.2 hh.1 hh.2 oE hE)
      (by have:=dK oh.2 hh.1 hh.2 oE hE;omega)
theorem yH (s:ℕ) (gs:List Gl) :
    ((gs.filter fun g=>decide (s<g.speed)).length) =eh s gs-eh (s+1) gs:=by
  rw [eh,eh,←xl gs (fun g=>g.speed-s) (fun g=>g.speed-(s+1))
    (by intro g hg;omega)]
  induction gs with
  | nil=>simp
  | cons g gs ih=>
    simp only [List.filter_cons,List.map_cons,List.sum_cons]
    by_cases h:s<g.speed
    · simp only [h,decide_true,↓reduceIte,List.length_cons]
      rw [ih]
      omega
    · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]
      rw [ih]
      omega
theorem nQ
    (xp: ∀ (D:List Bool),ah D→D≠ [] →
      (∀t,0<t→t<D.length→0<aA D t) → ∀s,
      bq s D=aD D-s+ ((children D).map fun oE=>bq s oE.2).sum)
    (D:List Bool) (hD:ah D) (s:ℕ) :
    ((gamma D).filter fun g=>decide (s<g.speed)).length=bq s D-bq (s+1) D:=by
  rw [yH]
  exact congrArg₂ (·-·)
    (ie xp _ D hD (by simp) s)
    (ie xp _ D hD (by simp) (s+1))
end aa.ay
namespace aa.ay
open ak
def eF (Us:List (List Bool)) :List Bool:= (Us.map (true:: ·)).flatten
def eZ (Vs:List (List Bool)) :List Bool:=
  (Vs.map fun V=>V.map not++ [false]).flatten
theorem DG (Us zE:List (List Bool)) :eF (Us++zE) =eF Us++eF zE:=by
  simp [eF]
theorem Gx (Us:List (List Bool)) (L:List Bool) :
    (eF Us++true::L).head? =some true:=by
  cases Us<;>simp [eF]
theorem wb (D L:List Bool) (hD:ah D) (hL:L.head? =some true) :
    (D++L).head? =some true:=by
  by_cases hd:D=[]
  ·simp [hd,hL]
  · obtain ⟨m,rfl⟩ :=hD.shape hd
    simp
theorem wc (L:List Bool) (hL:L.head? =some true) :
    aX (true::L) =true::aX L:=by
  obtain ⟨t,rfl⟩ :=List.head?_eq_some_iff.mp hL
  exact gq t
theorem xr (Us:List (List Bool)) (hU: ∀U∈Us,ah U) (L:List Bool) :
    aX (eF Us++true::L) =eF (Us.map aX) ++aX (true::L) :=by
  induction Us with
  | nil=>simp [eF]
  | cons U Us ih=>
    have hu:=hU U (by simp)
    have ht: ∀V∈Us,ah V:=fun V hV=>hU V (by simp [hV])
    change aX (true:: (U++eF Us++true::L)) =
      true:: (aX U++eF (Us.map aX) ++aX (true::L))
    rw [List.append_assoc,wc _ (wb U _ hu (Gx Us L)),
      dU U _ (l0 hu _),ih ht,List.append_assoc]
theorem In (Vs:List (List Bool)) (hV: ∀V∈Vs,ah V) :
    aX (eZ Vs) =fU (Vs.map aX) :=by
  unfold eZ
  rw [mq _ (by
    intro U hU
    obtain ⟨V,hV,rfl⟩ :=List.mem_map.mp hU
    simp)]
  simp only [List.map_map,fU]
  congr 1
  apply List.map_congr_left
  intro V hv
  exact BA (hV V hv)
theorem Gy (Vs:List (List Bool)) (hV: ∀V∈Vs,ah V) (ax:Vs≠ []) :
    (eZ Vs).head? =some false:=by
  obtain ⟨V,Vs,rfl⟩ :=List.exists_cons_of_ne_nil ax
  have hv:=hV V (by simp)
  by_cases he:V=[]
  ·simp [eZ,he]
  · obtain ⟨m,rfl⟩ :=hv.shape he
    simp [eZ]
theorem tb (L:List Bool) (hL:L.head? =some false) :
    aX (true::L) = (aX L).tail:=by
  obtain ⟨t,rfl⟩ :=List.head?_eq_some_iff.mp hL
  simp
theorem uW (Vs:List (List Bool)) :
    (fU (Vs++[[]])).tail=eZ Vs:=by
  induction Vs with
  | nil=>simp [fU,eZ]
  | cons V Vs ih=>
    have he:fU (Vs++[[]]) =false::eZ Vs:=by
      have hh: (fU (Vs++[[]])).head? =some false:=by cases Vs<;>simp [fU]
      obtain ⟨t,ht⟩ :=List.head?_eq_some_iff.mp hh
      rw [ht] at ih
      simpa using ht.trans (congrArg (false:: ·) ih)
    change (V.map not++fU (Vs++[[]])) = (V.map not++ [false]) ++eZ Vs
    rw [he]
    simp
theorem Gz (Us Vs:List (List Bool))
    (hU: ∀U∈Us,ah U) (hV: ∀V∈Vs,ah V) :
    aX (eF (Us++[[]]) ++eZ (Vs++[[]])) =
      eF (Us.map aX) ++eZ (Vs.map aX) :=by
  rw [DG]
  change aX (eF Us++ (true:: []) ++eZ (Vs++[[]])) =_
  rw [List.append_assoc]
  change aX (eF Us++true::eZ (Vs++[[]])) =_
  rw [xr Us hU,tb _ (Gy _ (by
    intro V hv
    rcases List.mem_append.mp hv with hv | hv
    ·exact hV V hv
    · have he:V=[] :=by simpa using hv
      simp [he,ah]) (by simp)),In _ (by
    intro V hv
    rcases List.mem_append.mp hv with hv | hv
    ·exact hV V hv
    · have he:V=[] :=by simpa using hv
      simp [he,ah])]
  simp only [List.map_append,List.map_cons,List.map_nil,ak.jO]
  rw [uW]
end aa.ay
namespace aa.ay
open ak
def Slope (Us:List (List Bool)) :Prop:=
  ∀ (i:ℕ) (hi:i<Us.length),aD Us[i] +i<Us.length
theorem ou (Us:List (List Bool)) (U:List Bool)
    (hU:ah U) (hs:Slope (Us++[U])) :U=[] :=by
  have hh:=hs Us.length (by simp)
  simp only [List.length_append,List.length_singleton,List.getElem_append_right (Nat.le_refl Us.length),
    Nat.sub_self,List.getElem_cons_zero] at hh
  by_contra hn
  have:=cA hU hn
  omega
theorem qK (Us:List (List Bool))
    (hU: ∀U∈Us,ah U) (hs:Slope (Us++[[]])) :Slope (Us.map aX) :=by
  intro i hi
  have iP:i<Us.length:=by simpa using hi
  have hb:=hs i (by simp;omega)
  simp only [List.length_append,List.length_singleton,List.getElem_append_left iP] at hb
  have hd:=vj Us[i] (hU Us[i] (List.getElem_mem iP)) (Us.length-1-i) (by omega)
  simp only [List.getElem_map,List.length_map]
  omega
theorem Fp (Us:List (List Bool)) :
    (eF Us).count true=Us.length+ (Us.map fun U=>U.count true).sum:=by
  induction Us with
  | nil=>simp [eF]
  | cons U Us ih=>
    simp [eF] at ih ⊢
    omega
theorem Fq (Vs:List (List Bool)) (hV: ∀V∈Vs,ah V) :
    (eZ Vs).count true= (Vs.map fun V=>V.count true).sum:=by
  induction Vs with
  | nil=>simp [eZ]
  | cons V Vs ih=>
    have hc:=BC [V] (by simpa using hV V (by simp))
    have hc' : (V.map not).count true=V.count true:=by simpa [fU,xU] using hc
    simp only [eZ,List.map_cons,List.flatten_cons,List.count_append,List.sum_cons] at ih ⊢
    rw [hc',ih (fun U hU=>hV U (by simp [hU]))]
    simp
@[simp] theorem GA (s:ℕ) :bq s [] =0:=by simp [bq,dw]
theorem Ep (s:ℕ) (D:List Bool) :bq (s+1) D=bq s (aX D) :=by
  simp only [bq,Function.iterate_succ_apply]
theorem xt {α:Type*} (xs:List α) (ax:xs≠ []) :
    ∃ys a,xs=ys++[a] :=by
  induction xs using List.reverseRecOn with
  | nil=>contradiction
  | append_singleton ys a=>exact ⟨ys,a,rfl⟩
theorem Io (s:ℕ) (Us Vs:List (List Bool))
    (hlen:Us.length=Vs.length)
    (hU: ∀U∈Us,ah U) (hV: ∀V∈Vs,ah V)
    (OB:Slope Us) (OC:Slope Vs) :
    bq s (eF Us++eZ Vs) =Us.length-s+
      (Us.map (bq s)).sum+ (Vs.map (bq s)).sum:=by
  induction s generalizing Us Vs with
  | zero=>
    simp only [bq,Function.iterate_zero,id_eq,Nat.sub_zero,List.count_append]
    rw [Fp,Fq Vs hV]
    rfl
  | succ s ih=>
    by_cases hu:Us=[]
    · have hv:Vs=[] :=by simpa [hu] using hlen.symm
      simp [hu,hv,eF,eZ]
    · obtain ⟨zE,U,rfl⟩ :=xt Us hu
      have hv:Vs≠ [] :=by intro hv;simp [hv] at hlen
      obtain ⟨GB,V,rfl⟩ :=xt Vs hv
      have hu:=ou zE U (hU U (by simp)) OB
      have hv:=ou GB V (hV V (by simp)) OC
      subst U;subst V
      have xu: ∀U∈zE,ah U:=fun U h=>hU U (by simp [h])
      have zF: ∀V∈GB,ah V:=fun V h=>hV V (by simp [h])
      rw [Ep,Gz zE GB xu zF]
      rw [ih (zE.map aX) (GB.map aX) (by simpa using hlen)
        (by intro D h;obtain ⟨E,hE,rfl⟩ :=List.mem_map.mp h;exact (xu E hE).del)
        (by intro D h;obtain ⟨E,hE,rfl⟩ :=List.mem_map.mp h;exact (zF E hE).del)
        (qK zE xu OB) (qK GB zF OC)]
      have he:bq (s+1) =fun D=>bq s (aX D) :=funext (Ep s)
      simp only [he,List.length_map,List.length_append,List.length_singleton,
        List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
        List.sum_nil,ak.jO,GA,add_zero,List.map_map,Function.comp_def]
      congr 2
      omega
end aa.ay
namespace aa.ay
open ak
def eA (D:List Bool) :List (List Bool) :=
  ((b5 D).zip ((b5 D).tail++ [aI D])).map fun ab=>aR D (ab.1+1) ab.2
def dz (D:List Bool) :List (List Bool) :=
  ((aI D:: (bz D).map (·+1)).zip (bz D)).map fun ab=> (aR D ab.1 ab.2).map not
theorem Au (xs:List ℕ) (b a:ℕ) (ha:xs.getLast? =some a) :
    xs.zip (xs.tail++[b]) =xs.zip xs.tail++ [(a,b)] :=by
  induction xs with
  | nil=>simp at ha
  | cons c xs ih=>
    cases xs with
    | nil=>
      have he:c=a:=by simpa using ha
      simp [he]
    | cons d xs=>
      have hh: (d::xs).getLast? =some a:=by simpa using ha
      simpa using congrArg ((c,d) :: ·) (ih hh)
theorem rP (D:List Bool) (hH:0<aD D) :
    eA D= (((b5 D).zip (b5 D).tail).map fun ab=>aR D (ab.1+1) ab.2) ++ [[]] :=by
  unfold eA
  rw [Au _ _ _ (BO D hH),List.map_append,List.map_singleton,
    nO D hH]
  simp [aR]
theorem ov (D:List Bool) (hH:0<aD D) :
    dz D= ((aR D (aI D) ((bz D).headD 0)).map not) ::
      (((bz D).zip (bz D).tail).map fun ab=> (aR D (ab.1+1) ab.2).map not) :=by
  have hh: (bz D).head? =some ((bz D).headD 0) :=by
    have hn:bz D≠ [] :=by simp [bz];omega
    cases he:bz D with
    | nil=>contradiction
    | cons b bs=>simp
  obtain ⟨bs,he⟩ :=List.head?_eq_some_iff.mp hh
  unfold dz
  rw [he]
  simp only [List.zip_cons_cons,List.map_cons,List.tail_cons]
  congr 1
  change (((((bz D).headD 0)::bs).map (fun x:ℕ=>x+1)).zip bs).map _=_
  rw [List.zip_map_left,List.map_map]
  rfl
theorem ig (D:List Bool) : (eA D).length=aD D:=by
  simp only [eA,List.length_map,List.length_zip,List.length_append,List.length_tail,
    List.length_singleton,b5,List.length_map,List.length_range]
  omega
theorem iJ (D:List Bool) : (dz D).length=aD D:=by
  simp [dz,bz]
theorem Av (D:List Bool) (hD:ah D) (ax:D≠[]) :
    (∀U∈eA D,ah U) ∧ (∀V∈dz D,ah V) :=by
  have hH:=cA hD ax
  have hc:=c4 D hD ax
  constructor
  · intro U hU
    rw [rP D hH] at hU
    rcases List.mem_append.mp hU with hU | hU
    · obtain ⟨ab,hab,rfl⟩ :=List.mem_map.mp hU
      apply hc (ab.1+1,aR D (ab.1+1) ab.2)
      simp only [children,List.mem_append]
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨ab,hab,rfl⟩))
    · have he:U=[] :=by simpa using hU
      simp [he,ah]
  · intro V hV
    rw [ov D hH] at hV
    rcases List.mem_cons.mp hV with rfl | hV
    · apply hc (aI D,(aR D (aI D) ((bz D).headD 0)).map not)
      simp [children]
    · obtain ⟨ab,hab,rfl⟩ :=List.mem_map.mp hV
      apply hc (ab.1+1,(aR D (ab.1+1) ab.2).map not)
      simp only [children,List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨ab,hab,rfl⟩))
theorem BY (D:List Bool) (hH:0<aD D) (s:ℕ) :
    ((eA D).map (bq s)).sum+ ((dz D).map (bq s)).sum=
      ((children D).map fun oE=>bq s oE.2).sum:=by
  rw [rP D hH,ov D hH]
  simp only [children,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil,List.map_map,Function.comp_def,GA,add_zero]
  omega
end aa.ay
namespace aa.ay
open ak
theorem Er (D:List Bool) (i:ℕ) (hi:i< (bz D).length) :
    (bz D)[i] =aq D (aD D-i) :=by
  have iP:i<aD D:=by simpa [bz] using hi
  simp only [bz,List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range]
  congr 1
  omega
theorem sL (D:List Bool) :Slope (eA D) :=by
  intro i hi
  have KT:i<aD D:=by simpa only [ig] using hi
  have UG:i< (b5 D).length:=by simpa [b5] using KT
  let bs:= (b5 D).tail++ [aI D]
  have OD:i<bs.length:=by simp [bs,b5];omega
  have he: (eA D)[i] =aR D (aG D (i+1)+1) bs[i] :=by
    simp [eA,bs,b5]
  rw [ig,he]
  have hu:=bg D (k:=i+1) (by omega) (by omega)
  have hp:= (ba D).1
  have hb:bs[i] ≤D.length:=by
    have hm:=List.getElem_mem OD
    rcases List.mem_append.mp hm with hm | hm
    · have nt:=List.mem_of_mem_tail hm
      obtain ⟨j,hj,heq⟩ :=List.mem_map.mp nt
      have UH:=List.mem_range.mp hj
      rw [←heq]
      exact ((bg D (by omega:1≤j+1) (by omega)).1.le.trans hp)
    · have hb:bs[i] =aI D:=by simpa using hm
      rw [hb];exact hp
  have hh:aD (aR D (aG D (i+1)+1) bs[i]) ≤aD D-1-i:=by
    apply ew
    intro t ht
    rw [iZ,hu.2.2.1]
    have hz:=cP D (t:=aG D (i+1)+1+min t (bs[i]-(aG D (i+1)+1)))
      (by omega)
    omega
  omega
theorem Ip (D:List Bool) (hH:0<aD D) :0<aI D:=by
  have hh:= (ba D).2
  by_contra hn
  have hz:aI D=0:=by omega
  rw [hz,kH] at hh
  omega
theorem pC (D:List Bool) (hD:ah D) (ax:D≠[])
    (cB: ∀t,0<t→t<D.length→0<aA D t) :Slope (dz D) :=by
  intro i hi
  have KT:i<aD D:=by simpa only [iJ] using hi
  have OD:i< (bz D).length:=by simpa [bz] using KT
  have hH:=cA hD ax
  let a:= (aI D:: (bz D).map (·+1))[i]'(by simp [bz];omega)
  have he: (dz D)[i] = (aR D a (aq D (aD D-i))).map not:=by
    simp only [dz,List.getElem_map,List.getElem_zip]
    rw [Er]
  have hs:=aQ D hD.1 (k:=aD D-i) (by omega) (by omega)
  have ha:0<a∧a≤aq D (aD D-i) ∧aA D a= ((aD D-i:ℕ) :ℤ) :=by
    cases i with
    | zero=>
      simp only [a,List.getElem_cons_zero,Nat.sub_zero]
      exact ⟨Ip D hH,hs.1,(ba D).2⟩
    | succ i=>
      have iP:i< (bz D).length:=by simp [bz];omega
      have Rj:a=aq D (aD D-i)+1:=by
        simp only [a,List.getElem_cons_succ,List.getElem_map,Er]
      rw [Rj]
      have hl:aD D-i= (aD D-(i+1))+1:=by omega
      have hp:=aQ D hD.1 (k:=aD D-i) (by omega) (by omega)
      have ho:=ic D hD.1 (k:=aD D-(i+1)) (by omega) (by omega)
      rw [←hl] at ho
      have hh:=dR D (aq D (aD D-i)) hp.2.1 true
      rw [hp.2.2.1,hp.2.2.2.1] at hh
      simp only [Bool.false_eq_true,if_false] at hh
      exact ⟨by omega,by omega,by push_cast at hh ⊢;omega⟩
  rw [iJ,he]
  have hh:aD ((aR D a (aq D (aD D-i))).map not) ≤aD D-1-i:=by
    apply ew
    intro t ht
    rw [ib,iZ,ha.2.2]
    have hp:=cB (a+min t (aq D (aD D-i)-a)) (by omega) (by omega)
    omega
  omega
end aa.ay
namespace aa.ay
open ak
theorem Aw (xs:List ℕ) (b:ℕ) :
    (xs++[b]).zip (xs++[b]).tail=xs.zip (xs.tail++[b]) :=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    cases xs with
    | nil=>simp
    | cons c xs=>simpa using congrArg ((a,c) :: ·) ih
theorem GC (D:List Bool) {a b:ℕ} (hab:a<b) (ha:a<D.length)
    (v:Bool) (hv:D.getD a false=v) :
    aR D a b=v::aR D (a+1) b:=by
  have he:D[a] =v:=by simpa [List.getD_eq_getElem?_getD,ha] using hv
  unfold aR
  rw [List.drop_eq_getElem_cons ha,show b-a= (b-(a+1))+1 by omega,
    List.take_succ_cons,he]
theorem Iq (D:List Bool) {a b:ℕ} (hab:a≤b) (hb:b<D.length)
    (hv:D.getD b true=false) :
    aR D a (b+1) =aR D a b++ [false] :=by
  rw [←rO D hab (by omega)]
  have he:D[b] =false:=by simpa [List.getD_eq_getElem?_getD,hb] using hv
  congr 1
  simp [aR,List.drop_eq_getElem_cons hb,he]
theorem BZ (D:List Bool) (hD:ah D) (ax:D≠[])
    (cB: ∀t,0<t→t<D.length→0<aA D t) :
    eF (eA D) =aR D 0 (aI D) :=by
  have hH:=cA hD ax
  let zs:=b5 D++ [aI D]
  have hs:zs.Pairwise (· < ·) :=by
    apply List.pairwise_append.mpr
    refine ⟨om D,by simp,?_⟩
    intro a ha b hb
    have dZ:b=aI D:=by simpa using hb
    obtain ⟨i,hi,rfl⟩ :=List.mem_map.mp ha
    have iP:=List.mem_range.mp hi
    rw [dZ]
    exact (bg D (by omega:1≤ i+1) (by omega)).1
  have hh:zs.head? =some 0:=by
    have hu:=BN D hH
    rw [nP D hD ax cB] at hu
    simp [zs,List.head?_append,hu]
  have hl:zs.getLast? =some (aI D) :=by simp [zs]
  obtain ⟨ts,B2⟩ :=List.head?_eq_some_iff.mp hh
  have hi:=m4 D ts 0 (aI D) (by rw [←B2];exact hs.imp Nat.le_of_lt)
    (by rw [←B2];exact hl)
  have hz:zs.zip zs.tail= (b5 D).zip ((b5 D).tail++[aI D]) :=Aw _ _
  have he:eF (eA D) = ((zs.zip zs.tail).map fun ab=>aR D ab.1 ab.2).flatten:=by
    unfold eF eA
    rw [List.map_map,hz]
    congr 1
    apply List.map_congr_left
    intro ab hab
    have rF:ab.1<ab.2:=d6 hs (by rw [hz];exact hab)
    have hm:= (List.of_mem_zip hab).1
    obtain ⟨i,hi,ha⟩ :=List.mem_map.mp hm
    have iP:=List.mem_range.mp hi
    have hu:=bg D (k:=i+1) (by omega) (by omega)
    have hp:= (ba D).1
    simp only [Function.comp_apply]
    apply Eq.symm (GC D rF (by rw [←ha];omega) true _)
    rw [←ha]
    exact hu.2.1
  rw [he,B2]
  exact hi
theorem yI (D:List Bool) (hD:ah D) (ax:D≠[]) :
    eZ (dz D) =aR D (aI D) D.length:=by
  have hH:=cA hD ax
  let zs:=aI D:: (bz D).map (·+1)
  have hs:zs.Pairwise (· < ·) :=by
    apply List.pairwise_cons.mpr
    constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩ :=List.mem_map.mp ha
      obtain ⟨i,hi,rfl⟩ :=List.mem_map.mp hb
      have iP:=List.mem_range.mp (List.mem_reverse.mp hi)
      have hh:=aQ D hD.1 (k:=i+1) (by omega) (by omega)
      omega
    · apply List.pairwise_map.mpr
      exact (oo D hD.1).imp (fun hab=>by omega)
  have hl:zs.getLast? =some D.length:=by
    have hb:=BP D hH
    have he:=tH D hD ax
    have hn:bz D≠ [] :=by simp [bz];omega
    simp only [zs,List.getLast?_cons,List.getLast?_map]
    rw [hb]
    simp only [Option.map_some]
    simpa only [Option.getD_some] using congrArg some he
  have hz:zs.zip zs.tail= ((zs.zip (bz D)).map fun ab=> (ab.1,ab.2+1)) :=by
    change zs.zip ((bz D).map (·+1)) =_
    rw [List.zip_map_right]
    rfl
  have hi:=m4 D ((bz D).map (·+1)) (aI D) D.length
    (hs.imp Nat.le_of_lt) hl
  have he:eZ (dz D) = ((zs.zip zs.tail).map fun ab=>aR D ab.1 ab.2).flatten:=by
    unfold eZ dz
    rw [List.map_map,hz,List.map_map]
    congr 1
    apply List.map_congr_left
    intro ab hab
    have hm:= (List.of_mem_zip hab).2
    obtain ⟨i,hi,hb⟩ :=List.mem_map.mp hm
    have iP:=List.mem_range.mp (List.mem_reverse.mp hi)
    have dZ:=aQ D hD.1 (k:=i+1) (by omega) (by omega)
    have rF:ab.1<ab.2+1:=d6 hs (by rw [hz];exact List.mem_map.mpr ⟨ab,hab,rfl⟩)
    simp only [Function.comp_apply]
    have hn: ∀L:List Bool,(L.map not).map not=L:=by
      intro L
      induction L with
      | nil=>rfl
      | cons b L ih=>cases b<;>simp [ih]
    rw [hn]
    exact (Iq D (a:=ab.1) (b:=ab.2) (by omega) (by rw [←hb];exact dZ.2.1)
      (by rw [←hb];exact dZ.2.2.1)).symm
  rw [he]
  exact hi
theorem lT (D:List Bool) (hD:ah D) (ax:D≠[])
    (cB: ∀t,0<t→t<D.length→0<aA D t) :
    eF (eA D) ++eZ (dz D) =D:=by
  rw [BZ D hD ax cB,yI D hD ax,
    rO D (Nat.zero_le _) (ba D).1]
  simp [aR]
end aa.ay
namespace aa.ay
open ak ag Fin.CommRing
theorem GD (D:List Bool) (hD:ah D) (ax:D≠[])
    (cB: ∀t,0<t→t<D.length→0<aA D t) (s:ℕ) :
    bq s D=aD D-s+ ((children D).map fun oE=>bq s oE.2).sum:=by
  have hd:=Av D hD ax
  have hh:=Io s (eA D) (dz D)
    (by rw [ig,iJ]) hd.1 hd.2
    (sL D) (pC D hD ax cB)
  rw [lT D hD ax cB,ig,add_assoc,
    BY D (cA hD ax) s] at hh
  exact hh
theorem B3 (D:List Bool) (hD:ah D) (s:ℕ) :
    ((gamma D).filter fun g=>decide (s<g.speed)).length=bq s D-bq (s+1) D:=
  nQ GD D hD s
theorem dn {n:ℕ} [NeZero n] (x:Finset (Fin n)) (hx:2*x.card<n) (s:ℕ) :
    ((aL x).filter fun g=>decide (s<g.speed)).length=Q s (word x) -Q (s+1) (word x) :=by
  apply ll x ?_ (Kd x hx) s
  intro D hD t
  obtain ⟨oD,eM,rfl⟩ :=List.mem_map.mp hD
  exact B3 oD.2 (dx x hx oD eM) t
end aa.ay
namespace aa.Part
open ak ag Fin.CommRing
def bc (y:List Bool) (s:ℕ) :ℕ:=Q s y-Q (s+1) y
def Vl (y:List Bool) :List ℕ:=
  (List.range (bc y 0)).map fun i=> ((List.range y.length).filter fun s=>decide (i<bc y s)).length
def psi (V:List ℕ) :List ℕ:=V.mergeSort fun a b=>decide (b≤a)
def dA (V:List ℕ) :List ℕ:=V.mergeSort fun a b=>decide (a≤b)
def mv (V:List ℕ) (a b:ℕ) :List ℕ:=
  (((V.erase (a+1)).erase b) ++ [a,b+1]).filter fun v=>decide (0<v)
def qL (k:ℕ) (q:List ℕ) :Prop:=q.Pairwise (· ≥ ·) ∧ (∀v∈q,0<v) ∧q.sum=k
def fx (p q:List ℕ) :Prop:=List.Lex (· < ·) p q
def rQ (k:ℕ) (p q:List ℕ) :Prop:= ∃r,qL k r∧fx p r∧fx r q
def Succ (k:ℕ) (p q:List ℕ) :Prop:=fx p q∧ ∀r,qL k r→ ¬ (fx p r∧fx r q)
def cv (u:List Bool) :ℕ:=
  ((List.range (u.length+1)).filter fun s=>decide (aX^[s] u≠ [])).length
end aa.Part
namespace aa.Part
private def above (b v:ℕ) :Bool:=decide (b<v)
private theorem iK (V:List ℕ) : (psi V).Perm V:=
  List.mergeSort_perm _ _
private theorem ow (V:List ℕ) : (psi V).Pairwise (· ≥ ·) :=
  List.sortedGE_mergeSort.pairwise
private theorem pD {p q:List ℕ}
    (hp:p.Pairwise (· ≥ ·)) (hq:q.Pairwise (· ≥ ·)) (h:p.Perm q) :p=q:=
  List.Perm.eq_of_pairwise (le:= (· ≥ ·)) (fun _ _ _ _ hab KO=>Nat.le_antisymm KO hab)
    hp hq h
private theorem B4 (b:ℕ) {p:List ℕ} (hp:p.Pairwise (· ≥ ·)) :
    p.filter (above b) ++p.filter (fun v=> !above b v) =p:=by
  refine pD (List.pairwise_append.mpr ⟨hp.filter _,hp.filter _,?_⟩) hp
    (List.filter_append_perm _ _)
  intro x hx y hy
  have cD:b<x:=by simpa [above] using (List.mem_filter.mp hx).2
  have di:y≤b:=by simpa [above] using (List.mem_filter.mp hy).2
  omega
private theorem ox {p q:List ℕ} {b:ℕ}
    (h: (q.filter (above b)).Perm (p.filter (above b) ++ [b+1])) :
    fx (psi p) (psi q) :=by
  let common:= (psi p).filter (above b)
  let B5:= (psi p).filter (fun v=> !above b v)
  let Ir:= (psi q).filter (fun v=> !above b v)
  have Ke: ∀v∈common,b<v:=by
    intro v hv
    simpa [above] using (List.mem_filter.mp hv).2
  have Ng: (psi q).filter (above b) =common++ [b+1] :=by
    refine pD ((ow q).filter _) ?_
      (((iK q).filter _).trans (h.trans (((iK p).filter _).symm.append_right _)))
    refine List.pairwise_append.mpr ⟨(ow p).filter _,by simp,?_⟩
    intro x hx y hy
    have cD:=Ke x hx
    simp only [List.mem_singleton] at hy
    omega
  have hp:common++B5=psi p:=B4 b (ow p)
  have hq:common++ ((b+1) ::Ir) =psi q:=by
    simpa [List.append_assoc,Ng,Ir] using B4 b (ow q)
  have B6: ∀v∈B5,v≤b:=by
    intro v hv
    simpa [above] using (List.mem_filter.mp hv).2
  rw [←hp,←hq]
  change List.Lex (· < ·) (common++B5) (common++ ((b+1) ::Ir))
  apply List.Lex.append_left _ _ common
  cases hl:B5 with
  | nil=>exact List.Lex.nil
  | cons x xs=>
    have hx:x∈B5:=by rw [hl];exact List.mem_cons_self
    exact List.Lex.rel (Nat.lt_succ_of_le (B6 x hx))
private theorem mJ {V:List ℕ} {b c:ℕ} (hc:c≤b) :
    (V.erase c).filter (above b) =V.filter (above b) :=by
  rw [←List.erase_filter,List.erase_of_not_mem]
  intro h
  have:b<c:=by simpa [above] using (List.mem_filter.mp h).2
  omega
private theorem wd (V:List ℕ) (b:ℕ) :
    (V.filter (fun v=>decide (0<v))).filter (above b) =V.filter (above b) :=by
  rw [List.filter_filter]
  congr 1
  funext v
  by_cases h:b<v
  · have hp:0<v:=by omega
    simp [above,h,hp]
  ·simp [above,h]
private theorem ln {V:List ℕ} {a c b:ℕ}
    (ha:a+1≤b) (hc:c≤b) :
    (mv V a c).filter (above b) =V.filter (above b) ++ [c+1].filter (above b) :=by
  have eg: ¬above b a:=by
    simp [above]
    omega
  rw [mv,wd,List.filter_append,mJ hc,mJ ha,
    List.filter_cons_of_neg eg]
theorem B7 (V:List ℕ) (hV: ∀v∈V,0<v) (a b:ℕ) (ha:a+1∈V)
    (hb:b∈V.erase (a+1)) (hab:a+1≤b) :
    fx (psi V) (psi (mv V a b)) :=by
  apply ox (b:=b)
  rw [ln hab (Nat.le_refl b)]
  simp [above]
private theorem yJ (V:List ℕ) :
    (V.filter (fun v=>decide (0<v))).sum=V.sum:=by
  induction V with
  | nil=>rfl
  | cons v V ih=>
    by_cases h:0<v
    ·simp [h,ih]
    · have hv:v=0:=by omega
      simp [hv,ih]
private theorem KU {V:List ℕ} {a b:ℕ}
    (ha:a+1∈V) (hb:b∈V.erase (a+1)) : (mv V a b).sum=V.sum:=by
  have h1:= (List.perm_cons_erase ha).sum_eq
  have h2:= (List.perm_cons_erase hb).sum_eq
  rw [mv,yJ,List.sum_append]
  simp only [List.sum_cons,List.sum_nil] at h1 h2 ⊢
  omega
private theorem xv (V:List ℕ) (h3:3≤V.length) :
    ∃d c t T,dA V=d::c::t::T:=by
  have hlen:3≤ (dA V).length:=by
    simpa [dA,List.length_mergeSort] using h3
  cases hs:dA V with
  | nil=>simp [hs] at hlen
  | cons d xs=>
    cases xs with
    | nil=>simp [hs] at hlen
    | cons c xs=>
      cases xs with
      | nil=>simp [hs] at hlen
      | cons t T=>exact ⟨d,c,t,T,rfl⟩
theorem Et (V:List ℕ) (hV: ∀v∈V,0<v) (a b:ℕ) (ha:a+1∈V)
    (hb:b∈V.erase (a+1)) (h3:3≤V.length) (Eu: (dA V).getD 1 0< (dA V).getD 2 0)
    (Ev:a+1≤ (dA V).getD 1 0) (Ew: (dA V).getD 2 0≤b) :
    rQ V.sum (psi V) (psi (mv V a b)) :=by
  obtain ⟨d,c,t,T,hs⟩ :=xv V h3
  simp only [hs,List.getD_cons_succ,List.getD_cons_zero] at Eu Ev Ew
  have ms: (d::c::t::T).Perm V:=by
    rw [←hs]
    exact List.mergeSort_perm _ _
  have Nh: (d::c::t::T).Pairwise (· ≤ ·) :=by
    rw [←hs]
    exact List.sortedLE_mergeSort.pairwise
  have UI:d≤c:=List.rel_of_pairwise_cons Nh List.mem_cons_self
  have hd:d∈V:=ms.mem_iff.mp List.mem_cons_self
  have hc:c∈V.erase d:= (ms.erase d).mem_iff.mp (by simp)
  have we:d-1+1=d:=by have:=hV d hd;omega
  let W:=mv V (d-1) c
  have hW:qL V.sum (psi W) :=by
    refine ⟨ow W,?_,(iK W).sum_eq.trans (KU ?_ ?_)⟩
    · intro v hv
      have h:= (iK W).mem_iff.mp hv
      exact of_decide_eq_true (List.mem_filter.mp h).2
    ·simpa only [we] using hd
    ·simpa only [we] using hc
  refine ⟨psi W,hW,B7 V hV (d-1) c ?_ ?_ (by omega),?_⟩
  ·simpa only [we] using hd
  ·simpa only [we] using hc
  · have Kf:W.filter (above b) =V.filter (above b) :=by
      change (mv V (d-1) c).filter (above b) =V.filter (above b)
      rw [ln (by omega:d-1+1≤b) (by omega:c≤b)]
      simp [above,show ¬b<c+1 by omega]
    apply ox (b:=b)
    rw [Kf,ln (by omega:a+1≤b) (Nat.le_refl b)]
    simp [above]
end aa.Part
namespace aa.Part
private theorem rR (m:ℕ) (hm:2≤ m) (p:List ℕ) :
    ∀ r:List ℕ,(∀v∈r,0<v) → r.sum=p.sum+m→
      fx (p++ [m-1,1]) r→fx r (p++ [m]) →False:=by
  induction p with
  | nil=>
      intro r aH hsum kt pE
      cases r with
      | nil=>exact List.not_lex_nil kt
      | cons c t=>
          change List.Lex (· < ·) [m-1,1] (c::t) at kt
          change List.Lex (· < ·) (c::t) [m] at pE
          have hl:m-1≤c:=by
            rcases List.cons_lex_cons_iff.mp kt with h | ⟨h,_⟩ <;>omega
          have hu:c< m:=
            (List.cons_lex_cons_iff.mp pE).resolve_right fun ⟨_,h⟩ =>List.not_lex_nil h
          have hc:c=m-1:=by omega
          simp only [List.sum_cons,List.sum_nil,Nat.zero_add] at hsum
          have ht:t.sum=1:=by omega
          have Fn:t= [1] :=by
            cases t with
            | nil=>simp at ht
            | cons d u=>
                have hd:=aH d (by simp)
                simp only [List.sum_cons] at ht
                have Gk:d=1:=by omega
                have B8:u.sum=0:=by omega
                cases u with
                | nil=>simp [Gk]
                | cons e w=>
                    have he:=aH e (by simp)
                    simp only [List.sum_cons] at B8
                    omega
          rw [hc,Fn] at kt
          exact List.lex_irrefl Nat.lt_irrefl _ kt
  | cons a p ih=>
      intro r aH hsum kt pE
      cases r with
      | nil=>exact List.not_lex_nil kt
      | cons c t=>
          change List.Lex (· < ·) (a:: (p++ [m-1,1])) (c::t) at kt
          change List.Lex (· < ·) (c::t) (a:: (p++ [m])) at pE
          rcases List.cons_lex_cons_iff.mp kt with qJ | ⟨rfl,Kg⟩
          ·rcases List.cons_lex_cons_iff.mp pE with GF | ⟨GF,_⟩ <;>omega
          · have Kh:= ((List.cons_lex_cons_iff.mp pE).resolve_left (Nat.lt_irrefl _)).2
            simp only [List.sum_cons] at hsum
            exact ih t (fun v hv=>aH v (List.mem_cons_of_mem _ hv)) (by omega) Kg Kh
private theorem yK (p:List ℕ) (m:ℕ) (hm:2≤ m) :
    Succ (p.sum+m) (p++ [m-1,1]) (p++ [m]) :=by
  have b4:List.Lex (· < ·) [m-1,1] [m] :=List.Lex.rel (by omega)
  refine ⟨List.Lex.append_left _ b4 p,?_⟩
  intro r hr ⟨kt,pE⟩
  exact rR m hm p r hr.2.1 hr.2.2 kt pE
private theorem mK (V p:List ℕ) (ms:V.Perm p)
    (hs:p.Pairwise (· ≥ ·)) :psi V=p:=by
  refine List.Perm.eq_of_pairwise' (List.sortedGE_mergeSort (l:=V)).pairwise hs ?_
  exact (List.mergeSort_perm V _).trans ms
theorem It (V:List ℕ) (hV: ∀v∈V,0<v) (h2:2≤ (dA V).getD 0 0) :
    Succ V.sum (psi (mv V ((dA V).getD 0 0-1) 0)) (psi V) :=by
  cases ha:dA V with
  | nil=>simp [ha,List.getD] at h2
  | cons m t=>
      have hm:2≤ m:=by simpa only [ha,List.getD_cons_zero] using h2
      rw [List.getD_cons_zero]
      have GG: (m::t).Perm V:=by
        rw [←ha,dA]
        exact List.mergeSort_perm _ _
      have wg: (m::t).Pairwise (· ≤ ·) :=by
        rw [←ha,dA]
        exact (List.sortedLE_mergeSort (l:=V)).pairwise
      have GH:psi V=t.reverse++ [m] :=by
        rw [←List.reverse_cons]
        exact mK _ _ (GG.symm.trans (List.reverse_perm _).symm)
          (List.pairwise_reverse.mpr wg)
      have Ni:m-1+1=m:=by omega
      have BI:0∉V.erase m:=fun h=> (Nat.lt_irrefl 0) (hV 0 (List.mem_of_mem_erase h))
      have Nj:mv V (m-1) 0=V.erase m++ [m-1,1] :=by
        rw [mv,Ni,List.erase_of_not_mem BI]
        apply List.filter_eq_self.mpr
        intro v hv
        simp only [decide_eq_true_eq]
        rcases List.mem_append.mp hv with hv | hv
        ·exact hV v (List.mem_of_mem_erase hv)
        · rw [List.mem_cons,List.mem_singleton] at hv
          rcases hv with rfl | rfl<;>omega
      have KV: (V.erase m).Perm t:=by
        simpa only [List.erase_cons_head] using GG.symm.erase m
      have KW:psi (mv V (m-1) 0) =t.reverse++ [m-1,1] :=by
        rw [Nj]
        apply mK _ _
          ((KV.trans (List.reverse_perm t).symm).append_right _)
        refine List.pairwise_append.mpr ⟨List.pairwise_reverse.mpr wg.tail,?_,?_⟩
        · refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
          intro v hv
          rw [List.mem_singleton] at hv
          omega
        · intro v hv w hw
          have hO:= (List.pairwise_cons.mp wg).1 v (List.mem_reverse.mp hv)
          rw [List.mem_cons,List.mem_singleton] at hw
          rcases hw with rfl | rfl<;>omega
      have hsum:V.sum=t.reverse.sum+m:=by
        have KX: (psi V).Perm V:=List.mergeSort_perm _ _
        rw [←KX.sum_nat,GH]
        simp [List.sum_append]
      rw [GH,KW,hsum]
      exact yK _ _ hm
end aa.Part
namespace aa.Part
open ak ag Fin.CommRing
theorem bL {u:List Bool} (hu:ah u) :ah (true:: (u++ [false])) :=by
  constructor
  ·simp [bB,hu.1]
  · intro i
    cases i with
    | zero=>simp
    | succ i=>
      simp only [List.take_succ_cons,c3,Bool.true_eq,if_true,List.take_append,bB]
      have h:=hu.2 i
      cases he:i-u.length with
      | zero=>simp [he];omega
      | succ j=>simp [he];omega
theorem B9 (D:List Bool) :ht D≤ (D.length:ℤ) :=by
  induction D with
  | nil=>simp
  | cons b D ih=>cases b<;>simp at* <;>omega
theorem l6 (D:List Bool) :aa.ay.aD D≤D.length:=by
  apply aa.ay.ew
  intro t ht
  have h:=B9 (D.take t)
  have hl: (D.take t).length≤D.length:=by simp
  unfold aa.ay.aA
  omega
theorem tL (u:List Bool) {i j:ℕ} (hij:i≤j)
    (hi:aX^[i] u= []) :aX^[j] u= [] :=by
  obtain ⟨d,rfl⟩ :=Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm i d,Function.iterate_add_apply,hi,aa.dw]
theorem pF (N h:ℕ) :
    ((List.range N).filter fun s=>decide (s<h)) =List.range (min N h) :=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [List.range_succ,List.filter_append,ih]
    by_cases hN:N<h
    ·simp [hN,Nat.min_eq_left (by omega:N≤h),Nat.min_eq_left (by omega:N+1≤h),List.range_succ]
    ·simp [hN,Nat.min_eq_right (by omega:h≤N),Nat.min_eq_right (by omega:h≤N+1)]
theorem fh (u:List Bool) (hu:ah u) (s:ℕ) :aa.fH u s↔s≤cv u:=by
  have hex: ∃t,aX^[t] u= [] :=
    ⟨u.length,aa.ay.kd u hu _ (l6 u)⟩
  let h:=Nat.find hex
  have hh:aX^[h] u= [] :=Nat.find_spec hex
  have hb:h≤u.length:=Nat.find_min' hex (aa.ay.kd u hu _ (l6 u))
  have he: ∀t,aX^[t] u≠ [] ↔t<h:=by
    intro t
    constructor
    · intro hn
      by_contra b4
      exact hn (tL u (by omega) hh)
    · intro b4
      exact Nat.find_min hex b4
  have qM:cv u=h:=by
    unfold cv
    simp_rw [he]
    rw [pF,List.length_range,Nat.min_eq_right (by omega)]
  rw [qM,aa.fH,he]
  omega
end aa.Part
namespace aa.Part
open ak
private theorem ku: ∀w:List Bool,(aX w).Sublist w
  | [] =>by simp
  | [a] =>by simp
  | true::false::t=>by
      rw [qC]
      exact ((ku t).cons false).cons true
  | true::true::t=>by
      rw [gq]
      exact (ku (true::t)).cons_cons true
  | false::b::t=>by
      rw [nJ]
      exact (ku (b::t)).cons_cons false
termination_by w=>w.length
private theorem xw (w:List Bool) : (rc w).Sublist w:=by
  unfold rc
  split
  · exact (ku w.tail.dropLast).trans
      ((List.dropLast_sublist w.tail).trans (List.tail_sublist w))
  ·exact ku w
theorem mL (w:List Bool) (s:ℕ) :Q (s+1) w≤Q s w:=by
  simpa only [Q,Function.iterate_succ_apply'] using (xw (rc^[s] w)).count_le true
private theorem qN (s:ℕ) (w:List Bool) (h:w.length≤ s) :
    rc (rc^[s] w) =rc^[s] w:=by
  induction s generalizing w with
  | zero=>
      have hw:w= [] :=List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      subst w
      simp [rc]
  | succ s ih=>
      by_cases hw:rc w=w
      ·rw [Function.iterate_fixed hw,hw]
      · rw [Function.iterate_succ_apply]
        have hs:=xw w
        have b4: (rc w).length<w.length:=by
          by_contra! lb
          exact hw (hs.eq_of_length_le lb)
        exact ih (rc w) (by omega)
theorem jt (w:List Bool) (s:ℕ) (h:w.length≤ s) :
    bc w s=0:=by
  rw [bc,Q,Q,Function.iterate_succ_apply',qN s w h,Nat.sub_self]
theorem DH (w:List Bool) : (Vl w).Pairwise (· ≥ ·) :=by
  rw [Vl,List.pairwise_map]
  refine List.pairwise_lt_range.imp ?_
  intro i j hij
  simp only [←List.countP_eq_length_filter]
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  intro s _ h
  exact hij.trans h
theorem Ca (w:List Bool) (hw:0<w.length) (v:ℕ) (hv:v∈Vl w) :
    0<v:=by
  rcases List.mem_map.mp hv with ⟨i,hi,rfl⟩
  rw [←List.countP_eq_length_filter,List.countP_pos_iff]
  exact ⟨0,List.mem_range.mpr hw,decide_eq_true_eq.mpr (List.mem_range.mp hi)⟩
private theorem lq (n k:ℕ) :
    ((List.range n).filter fun j=>decide (j<k)) =List.range (min n k) :=by
  induction n with
  | zero=>simp
  | succ n ih=>
      rw [List.range_succ,List.filter_append,ih]
      by_cases h:n<k
      · have hn:n≤k:=by omega
        have hs:n+1≤k:=by omega
        simp [h,Nat.min_eq_left hn,Nat.min_eq_left hs,←List.range_succ]
      · have hn:k≤n:=by omega
        have hs:k≤n+1:=by omega
        simp [h,Nat.min_eq_right hn,Nat.min_eq_right hs]
private theorem rS (w:List Bool) (hg:Antitone (bc w)) (i s:ℕ) :
    s < ((List.range w.length).filter fun t=>decide (i<bc w t)).length↔
      i<bc w s:=by
  constructor
  · intro h
    by_contra! lb
    have hle:
        (List.range w.length).countP (fun t=>decide (i<bc w t)) ≤
          (List.range w.length).countP (fun t=>decide (t<s)) :=by
      apply List.countP_mono_left
      simp only [decide_eq_true_eq]
      intro t _ ht
      by_contra! hs
      have B2:=hg hs
      omega
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter,lq,
      List.length_range] at hle
    exact (not_lt_of_ge (hle.trans (min_le_right _ _))) h
  · intro h
    have hs:s+1≤w.length:=by
      by_contra! hs
      have hz:=jt w s (by omega)
      omega
    have jr:= (List.range_sublist.mpr hs).filter (fun t=>decide (i<bc w t))
    have fL:
        ((List.range (s+1)).filter fun t=>decide (i<bc w t)) =List.range (s+1) :=by
      apply List.filter_eq_self.mpr
      intro t ht
      exact decide_eq_true_eq.mpr (h.trans_le (hg (by have:=List.mem_range.mp ht;omega)))
    rw [fL] at jr
    simpa only [List.length_range,Nat.succ_le_iff] using jr.length_le
theorem i1 (w:List Bool) (hw: ∀s,bc w (s+1) ≤bc w s) (s:ℕ) :
    (Vl w).countP (fun v=>decide (s<v)) =bc w s:=by
  have hg:=antitone_nat_of_succ_le hw
  rw [Vl,List.countP_map]
  trans (List.range (bc w 0)).countP (fun i=>decide (i<bc w s))
  · apply List.countP_congr
    intro i _
    simpa only [Function.comp_apply,decide_eq_true_eq] using rS w hg i s
  · rw [List.countP_eq_length_filter,lq,List.length_range,
      Nat.min_eq_right (hg (Nat.zero_le s))]
theorem gj (V:List ℕ) (s:ℕ) :
    V.count (s+1) +V.countP (fun v=>decide (s+1<v)) =
      V.countP (fun v=>decide (s<v)) :=by
  induction V with
  | nil=>simp
  | cons v V ih=>
      simp only [List.count_cons,List.countP_cons,beq_iff_eq,decide_eq_true_eq]
      split_ifs<;>omega
theorem wh {V W:List ℕ} (hV: ∀v∈V,0<v) (hW: ∀w∈W,0<w)
    (h: ∀s,V.countP (fun v=>decide (s<v)) =W.countP (fun w=>decide (s<w))) :
    V.Perm W:=by
  apply List.perm_iff_count.mpr
  intro t
  cases t with
  | zero=>
      rw [List.count_eq_zero_of_not_mem (by intro ht;exact (Nat.lt_irrefl 0) (hV 0 ht)),
        List.count_eq_zero_of_not_mem (by intro ht;exact (Nat.lt_irrefl 0) (hW 0 ht))]
  | succ s=>
      have h₁:=gj V s
      have h₂:=gj W s
      have h₃:=h s
      have h₄:=h (s+1)
      omega
end aa.Part
namespace aa.Part
open ak
private theorem Iu (x y:List Bool) (a b:ℕ)
    (hQ: ∀s,Q s y+ (if s≤a then 1 else 0) =Q s x+ (if s≤b then 1 else 0))
    (s:ℕ) :
    bc y s+ (if s=a then 1 else 0) =bc x s+ (if s=b then 1 else 0) :=by
  have GI (t:ℕ) :
      (if s≤t then 1 else 0) =
        (if s+1≤t then 1 else 0) + (if s=t then 1 else 0) :=by
    split_ifs<;>omega
  have h:=hQ s
  rw [GI a,GI b] at h
  have hs:=hQ (s+1)
  have hx:=mL x s
  have hy:=mL y s
  unfold bc
  omega
private theorem kQ (w:List Bool)
    (hw: ∀s,bc w (s+1) ≤bc w s) (s:ℕ) :
    (Vl w).count (s+1) +bc w (s+1) =bc w s:=by
  simpa only [i1 w hw] using gj (Vl w) s
private theorem DI (V:List ℕ) (hV: ∀v∈V,0<v)
    (a b s:ℕ) (ha:a+1∈V) (hb:b=0∨b∈V.erase (a+1)) :
    (mv V a b).countP (fun v=>decide (s<v)) + (if s=a then 1 else 0) =
      V.countP (fun v=>decide (s<v)) + (if s=b then 1 else 0) :=by
  let p:ℕ→Bool:=fun v=>decide (s<v)
  change (mv V a b).countP p+ (if s=a then 1 else 0) =
    V.countP p+ (if s=b then 1 else 0)
  have h₁:V.countP p= (V.erase (a+1)).countP p+ (if s<a+1 then 1 else 0) :=by
    simpa only [List.countP_cons,p,decide_eq_true_eq] using (List.perm_cons_erase ha).countP_eq p
  have h₂:
      (V.erase (a+1)).countP p=
        ((V.erase (a+1)).erase b).countP p+ (if s<b then 1 else 0) :=by
    rcases hb with rfl | hb
    · have hz:0∉V.erase (a+1) :=by
        intro hm
        exact (Nat.lt_irrefl 0) (hV 0 (List.mem_of_mem_erase hm))
      rw [List.erase_of_not_mem hz]
      simp
    ·simpa only [List.countP_cons,p,decide_eq_true_eq] using (List.perm_cons_erase hb).countP_eq p
  have pG:
      (mv V a b).countP p= ((V.erase (a+1)).erase b).countP p+
        ((if s<b+1 then 1 else 0) + (if s<a then 1 else 0)) :=by
    rw [mv,List.countP_filter]
    have hp: (fun v=>p v&&decide (0<v)) =p:=by
      funext v
      apply Bool.eq_iff_iff.mpr
      simp only [p,Bool.and_eq_true,decide_eq_true_eq]
      omega
    rw [hp,List.countP_append]
    simp [List.countP_cons,p]
  have step (t:ℕ) :
      (if s<t+1 then 1 else 0) = (if s<t then 1 else 0) + (if s=t then 1 else 0) :=by
    split_ifs<;>omega
  rw [step a] at h₁
  rw [pG,step b]
  omega
theorem qO (x y:List Bool) (a b:ℕ) (hab:a≠b) (hlen:x.length=y.length)
    (hx: ∀s,bc x (s+1) ≤bc x s) (hy: ∀s,bc y (s+1) ≤bc y s)
    (hQ: ∀s,Q s y+ (if s≤a then 1 else 0) =Q s x+ (if s≤b then 1 else 0)) :
    a+1∈Vl x∧ (b=0∨b∈ (Vl x).erase (a+1)) ∧ (Vl y).Perm (mv (Vl x) a b) :=by
  have ke:=Iu x y a b hQ
  have ha:a+1∈Vl x:=by
    have h₁:=ke a
    have h₂:=ke (a+1)
    have h₃:=hy a
    have h₄:=kQ x hx a
    simp [hab] at h₁
    rw [if_neg (by omega:a+1≠a),Nat.add_zero] at h₂
    apply List.count_pos_iff.mp
    split at h₂<;>omega
  have hb:b=0∨b∈ (Vl x).erase (a+1) :=by
    cases b with
    | zero=>exact Or.inl rfl
    | succ c=>
        right
        have h₁:=ke c
        have h₂:=ke (c+1)
        have h₃:=hy c
        have h₄:=kQ x hx c
        rw [if_neg (by omega:c≠c+1),Nat.add_zero] at h₁
        simp [hab.symm] at h₂
        apply List.count_pos_iff.mp
        simp only [List.count_erase,beq_iff_eq]
        split_ifs at h₁ ⊢ <;>omega
  have Jp:0<x.length:=by
    by_contra! h
    have hzero:=jt x 0 h
    simp [Vl,hzero] at ha
  have Nk:0<y.length:=hlen▸Jp
  refine ⟨ha,hb,wh (Ca y Nk) ?_ ?_⟩
  · intro v hv
    exact decide_eq_true_eq.mp (List.mem_filter.mp hv).2
  · intro s
    rw [i1 y hy s]
    have hm:=DI (Vl x) (Ca x Jp) a b s ha hb
    rw [i1 x hx s] at hm
    have h:=ke s
    omega
end aa.Part
namespace aa.Part
open ak ag Fin.CommRing
variable {n:ℕ} [NeZero n]
def aS (x:Finset (Fin n)) :List ℕ:=psi (Vl (aa.word x))
def bm (x:Finset (Fin n)) :ℕ:=bc (aa.word x) 0
def vv (x:Finset (Fin n)) (j:ℕ) :ℕ:= (Vl (aa.word x)).getD (bm x-j) 0
end aa.Part
namespace aa.Part
open ak ag Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem cp (x:Finset (Fin n)) (hx:2*x.card<n) (s:ℕ) :
    bc (aa.word x) (s+1) ≤bc (aa.word x) s:=by
  unfold bc
  rw [←aa.ay.dn x hx (s+1),←aa.ay.dn x hx s]
  simp only [←List.countP_eq_length_filter]
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  intro g _ hg
  omega
theorem nS (x:Finset (Fin n)) : (aa.word x).count true=x.card:=by
  rw [aa.word,List.ofFn_eq_map,List.count_eq_countP,List.countP_map]
  have he: ((List.finRange n).toFinset.filter (fun j=>j∈x)).card=
      (List.finRange n).countP (fun j=>decide (j∈x)) :=
    (List.nodup_finRange n).card_eq_countP
  simpa [Function.comp_def] using he.symm
theorem xx (Ds:List (List Bool)) (D:List Bool) (hD:D∈Ds) :
    D.length≤ (xU Ds).length:=by
  induction Ds with
  | nil=>simp at hD
  | cons E Ds ih=>
    rw [aa.cb]
    simp only [List.length_cons,List.length_append]
    rcases List.mem_cons.mp hD with rfl | hD
    ·omega
    ·have:=ih hD;omega
theorem Ax (x:Finset (Fin n)) (hx:2*x.card<n) :Q n (aa.word x) =0:=by
  obtain ⟨c,gV,ef⟩ :=aa.cI x hx
  obtain ⟨Ds,ax,hD,vY,_⟩ :=aa.dm x hx c gV ef
  have hl: (xU Ds).length=n:=by rw [←vY];simp [aa.word]
  have ij:Q n (aa.word x) =Q n (xU Ds) :=by
    rw [←vY]
    exact ct n ⟨c.val,rfl⟩
  rw [ij,BD n Ds ax hD]
  apply List.sum_eq_zero_iff.mpr
  intro a ha
  obtain ⟨D,eD,rfl⟩ :=List.mem_map.mp ha
  have hb:=xx Ds D eD
  have hz:=aa.ay.kd D (hD D eD) n
    (le_trans (l6 D) (by omega))
  rw [hz]
  rfl
theorem DJ (w:List Bool) (N:ℕ) :
    ((List.range N).map (bc w)).sum+Q N w=Q 0 w:=by
  induction N with
  | zero=>simp
  | succ N ih=>
    have hm:=mL w N
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil]
    unfold bc
    unfold bc at ih
    omega
theorem xy {α β:Type*} (A:List α) (B:List β) (p:α→β→Bool) :
    (A.map fun a=> (B.filter (p a)).length).sum=
      (B.map fun b=> (A.filter fun a=>p a b).length).sum:=by
  induction A with
  | nil=>simp
  | cons a A ih=>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    clear ih
    induction B with
    | nil=>simp
    | cons b B UJ=>
      simp only [List.filter_cons,List.map_cons,List.sum_cons] at*
      cases hp:p a b<;>simp [hp] at* <;>omega
theorem uX (w:List Bool) (hw: ∀s,bc w (s+1) ≤bc w s) :
    (Vl w).sum= ((List.range w.length).map (bc w)).sum:=by
  rw [Vl,xy]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [pF,List.length_range,
    Nat.min_eq_right ((antitone_nat_of_succ_le hw) (Nat.zero_le s))]
theorem gJ (x:Finset (Fin n)) (hx:2*x.card<n) :
    aS x=Vl (aa.word x) ∧qL x.card (aS x) :=by
  have hs:=DH (aa.word x)
  have he:aS x=Vl (aa.word x) :=List.mergeSort_eq_self (r:= (· ≥ ·)) hs
  refine ⟨he,?_⟩
  rw [he]
  refine ⟨hs,Ca (aa.word x) (by simpa [aa.word] using Nat.pos_of_ne_zero (NeZero.ne n)),?_⟩
  rw [uX _ (cp x hx)]
  have hh:=DJ (aa.word x) n
  rw [Ax x hx,Nat.add_zero] at hh
  simpa [aa.word,Q] using hh.trans (nS x)
end aa.Part
namespace aa.Part
variable {n:ℕ} [NeZero n]
theorem sM (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<bm x) :
    vv x 1= ((List.range n).filter fun s=>decide (bc (aa.word x) s=bm x)).length:=by
  change 0<bc (aa.word x) 0 at aH
  have P4:bc (aa.word x) 0-1<bc (aa.word x) 0:=by omega
  have hlen: (aa.word x).length=n:=by simp [aa.word]
  simp only [vv,Vl,bm,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range P4,
    Option.map_some,Option.getD_some,hlen]
  apply congrArg List.length
  apply List.filter_congr
  intro s _
  have hle:= (antitone_nat_of_succ_le (cp x hx)) (Nat.zero_le s)
  have heq: (bc (aa.word x) 0-1<bc (aa.word x) s) ↔
      bc (aa.word x) s=bc (aa.word x) 0:=by omega
  exact decide_eq_decide.mpr heq
theorem gw (x:Finset (Fin n)) (hx:2*x.card<n) (ax:x.Nonempty) :
    vv x 1= ((List.range n).filter fun s=>decide (bc (aa.word x) s=bm x)).length:=by
  apply sM x hx
  apply Nat.pos_of_ne_zero
  intro hzero
  change bc (aa.word x) 0=0 at hzero
  obtain ⟨he,hp⟩ :=gJ x hx
  have hsum: (aS x).sum=x.card:=hp.2.2
  rw [he] at hsum
  have hc:x.card=0:=by simpa [Vl,hzero] using hsum.symm
  exact (Finset.card_pos.mpr ax).ne' hc
end aa.Part
namespace aa.al
open ak ag aa.Part Fin.CommRing
inductive Sym
  | one
  | zero
  | free
  deriving DecidableEq,Repr
variable {n:ℕ} [NeZero n]
noncomputable def bh (x:Finset (Fin n)) (j:Fin n) :Sym:=by
  classical
  exact if j∈x then .one else if j∈fac x then .zero else .free
noncomputable def sym (x:Finset (Fin n)) :List Sym:=List.ofFn (bh x)
def dk (u:List Bool) :List Sym:=u.map fun b=>if b then Sym.one else Sym.zero
def O (m:ℕ) :List Sym:=List.replicate m Sym.one
def Z (m:ℕ) :List Sym:=List.replicate m Sym.zero
def F (m:ℕ) :List Sym:=List.replicate m Sym.free
def bb (b:ℕ) :List Bool:=List.replicate b true++List.replicate b false
def bw (x:Finset (Fin n)) :ℕ:=n-2*x.card
def gK (p:Fin n) (r lo hi:ℕ) :Prop:= ∃j,lo≤j∧j<hi∧ ((r+j:ℕ) :Fin n) =p
def Dp (u:List Bool) :Prop:=ah u∧u≠ []
def nT (t:List Sym) :Prop:=t= [] ∨t.getLast? =some Sym.free
def fy (x:Finset (Fin n)) :Prop:=3≤bm x∧vv x 2<vv x 3
def bo (v:Bool) :List Sym:=if v then [.free,.one,.zero] else [.one,.zero,.free]
def rT (p:Fin n) (x:Finset (Fin n)) (r:ℕ) (u:List Bool) :Prop:=
  r <n∧Dp u∧ (sym x).rotate r=dk u++ [.free,.one,.zero] ++F (bw x-1) ∧
    gK p r u.length (u.length+1)
def ju (x:Finset (Fin n)) (u:List Bool) :List Sym:=
  dk u++ [.zero,.free,.free] ++F (bw x-2) ++ [.one]
def Cc (p:Fin n) (x:Finset (Fin n)) (r a:ℕ) (t:List Sym) :Prop:=
  r <n∧1≤a∧ (sym x).rotate r= [.one] ++O (a-1) ++Z (a-1) ++ [.zero] ++F 3++t∧
    gK p r a (2*a) ∧2≤bm x∧a=vv x 1∧a % 2=0
def m6 (v:Bool) (a:ℕ) (t:List Sym) :List Sym:=
  [.free] ++O (a-1) ++Z (a-1) ++ [.free] ++bo v++t
def tM (p:Fin n) (x:Finset (Fin n)) (r a c:ℕ) (w:List Bool) (t:List Sym) :Prop:=
  r <n∧1≤a∧
    (sym x).rotate r= [.one] ++O (a-1) ++Z (a-1) ++ [.zero] ++F c++ [.free] ++dk w++
      [.free] ++t∧
    gK p r a (2*a) ∧a=vv x 1∧a % 2=0∧c≤1∧Dp w
def m7 (a c:ℕ) (w:List Bool) (t:List Sym) :List Sym:=
  [.free] ++O (a-1) ++Z (a-1) ++ [.free] ++F c++ [.one] ++dk w++ [.zero] ++t
def wj (p:Fin n) (x:Finset (Fin n)) (r a c:ℕ) (t:List Sym) :Prop:=
  r <n∧1≤a∧
    (sym x).rotate r= [.one] ++O (a-1) ++Z (a-1) ++ [.zero] ++F 3++F c++t∧
    gK p r 0 a∧2≤bm x∧a=vv x 1∧a % 2=1∧ (3≤a∨c=bw x-3)
def l7 (v:Bool) (a c:ℕ) (t:List Sym) :List Sym:=
  [.free] ++O (a-1) ++Z (a-1) ++ [.free] ++bo v++F c++t
def kJ (p:Fin n) (x:Finset (Fin n)) (r:ℕ) (u:List Bool) (a c:ℕ) (w:List Bool)
    (t:List Sym) :Prop:=
  r <n∧ah u∧1≤a∧
    (sym x).rotate r=dk u++ [.one] ++O (a-1) ++Z (a-1) ++ [.zero] ++F c++ [.free] ++
      dk w++ [.free] ++t∧
    gK p r u.length (u.length+a) ∧Dp w∧nT t∧a=vv x 1∧a % 2=1∧ (a=1∨c≤1) ∧
    ¬ (a=1∧c=0∧fy x∧u=bb (vv x 2)) ∧
    (¬ (a=1∧fy x∧w=bb (vv x 2)) ∨ (c=0∧w= [true,false]))
def jv (u:List Bool) (a c:ℕ) (w:List Bool) (t:List Sym) :List Sym:=
  dk u++ [.free] ++O (a-1) ++Z (a-1) ++ [.free] ++F c++ [.one] ++dk w++ [.zero] ++t
def wk (p:Fin n) (x:Finset (Fin n)) (r b:ℕ) (w:List Bool) (t:List Sym) :Prop:=
  r <n∧1≤b∧
    (sym x).rotate r= [.one] ++O (b-1) ++Z (b-1) ++ [.zero] ++ [.one,.zero,.free] ++
      dk w++ [.free] ++t∧
    gK p r (2*b) (2*b+1) ∧Dp w∧nT t∧fy x∧b=vv x 2
def m8 (b:ℕ) (w:List Bool) (t:List Sym) :List Sym:=
  [.free] ++O (b-1) ++Z (b-1) ++ [.free] ++ [.one,.zero,.one] ++dk w++ [.zero] ++t
def tN (p:Fin n) (x:Finset (Fin n)) (r c b e:ℕ) (w:List Bool) (t:List Sym) :Prop:=
  r <n∧
    (sym x).rotate r= [.one,.zero] ++F c++ [.free] ++O b++Z b++F e++ [.free] ++dk w++
      [.free] ++t∧
    gK p r 0 1∧Dp w∧fy x∧b=vv x 2∧ (2≤b∨1≤c)
def iL (c b e:ℕ) (w:List Bool) (t:List Sym) :List Sym:=
  [.free,.free] ++F c++ [.free] ++O b++Z b++F e++ [.one] ++dk w++ [.zero] ++t
def yL (p:Fin n) (x:Finset (Fin n)) (r:ℕ) (u:List Bool) (c b e:ℕ) :Prop:=
  r <n∧Dp u∧1≤b∧
    (sym x).rotate r=dk u++ [.one,.zero,.free] ++F c++ [.one] ++O (b-1) ++Z (b-1) ++
      [.zero] ++F e++ [.free] ∧
    gK p r u.length (u.length+1) ∧fy x∧b=vv x 2∧ (2≤b∨c=1)
def kK (u:List Bool) (c b e:ℕ) :List Sym:=
  dk u++ [.one,.zero,.zero] ++F c++ [.free] ++O (b-1) ++Z (b-1) ++ [.free] ++F e++
    [.one]
def Cd (p:Fin n) (x:Finset (Fin n)) (r:ℕ) (u:List Bool) (c e:ℕ) :Prop:=
  r <n∧Dp u∧
    (sym x).rotate r=dk u++ [.one,.zero] ++F c++F 3++ [.one,.zero] ++F e++ [.free] ∧
    gK p r u.length (u.length+1) ∧3≤bm x∧1<vv x 3
def kg (u:List Bool) (c e:ℕ) :List Sym:=
  dk u++ [.free,.free] ++F c++ [.one,.zero,.free] ++ [.one,.zero] ++F e++ [.free]
def bd (i:ℕ) (p:Fin n) (x:Finset (Fin n)) :Prop:=
  match i with
  | 1=> ∃r u,rT p x r u
  | 2=> ∃r a t,Cc p x r a t
  | 3=> ∃r a c w t,tM p x r a c w t
  | 4=> ∃r a c t,wj p x r a c t
  | 5=> ∃r u a c w t,kJ p x r u a c w t
  | 6=> ∃r b w t,wk p x r b w t
  | 7=> ∃r c b e w t,tN p x r c b e w t
  | 8=> ∃r u c b e,yL p x r u c b e
  | 9=> ∃r u c e,Cd p x r u c e
  | _=>False
def Rel (i:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n)) :Prop:=
  match i with
  | 1=> ∃r u,rT p x r u∧ (sym y).rotate r=ju x u
  | 2=> ∃r a t,Cc p x r a t∧ (sym y).rotate r=m6 v a t
  | 3=> ∃r a c w t,tM p x r a c w t∧ (sym y).rotate r=m7 a c w t
  | 4=> ∃r a c t,wj p x r a c t∧ (sym y).rotate r=l7 v a c t
  | 5=> ∃r u a c w t,kJ p x r u a c w t∧ (sym y).rotate r=jv u a c w t
  | 6=> ∃r b w t,wk p x r b w t∧ (sym y).rotate r=m8 b w t
  | 7=> ∃r c b e w t,tN p x r c b e w t∧ (sym y).rotate r=iL c b e w t
  | 8=> ∃r u c b e,yL p x r u c b e∧ (sym y).rotate r=kK u c b e
  | 9=> ∃r u c e,Cd p x r u c e∧ (sym y).rotate r=kg u c e
  | _=>False
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
@[simp] theorem dq (x:Finset (Fin n)) : (sym x).length=n:=by
  simp [sym]
@[simp] theorem mM (x:Finset (Fin n)) (j:Fin n) :
    bh x j= .one↔j∈x:=by
  classical
  simp only [bh]
  split_ifs<;>simp_all
@[simp] theorem rU (x:Finset (Fin n)) (j:Fin n) :
    bh x j= .zero↔j∉x∧j∈fac x:=by
  classical
  simp only [bh]
  split_ifs<;>simp_all
@[simp] theorem rV (x:Finset (Fin n)) (j:Fin n) :
    bh x j= .free↔j∉x∧j∉fac x:=by
  classical
  simp only [bh]
  split_ifs<;>simp_all
theorem Ce (x:Finset (Fin n)) :
    (sym x).map (fun s=>decide (s= .one)) =aa.word x:=by
  classical
  simp [sym,aa.word,List.map_ofFn,Function.comp_def]
theorem fA (x:Finset (Fin n)) (r:ℕ) :
    ((sym x).rotate r).map (fun s=>decide (s= .one)) = (aa.word x).rotate r:=by
  rw [List.map_rotate,Ce]
theorem sym_injective:Function.Injective (sym:Finset (Fin n) →List Sym) :=by
  intro x y h
  have hh:=List.ofFn_injective h
  ext j
  have:=congrFun hh j
  simpa only [mM] using (congrArg (fun s=>s=Sym.one) this).to_iff
def ones (s:List Sym) :ℕ:= (s.map fun a=>if a= .one then 1 else 0).sum
@[simp] theorem Iv:ones [] =0:=rfl
@[simp] theorem zG (a:Sym) (s:List Sym) :
    ones (a::s) = (if a= .one then 1 else 0) +ones s:=by simp [ones]
@[simp] theorem DK (s t:List Sym) :ones (s++t) =ones s+ones t:=by
  simp [ones]
@[simp] theorem Ki (a:Sym) (m:ℕ) :
    ones (List.replicate m a) =m* (if a= .one then 1 else 0) :=by simp [ones]
@[simp] theorem Rl (m:ℕ) :ones (O m) =m:=by simp [O]
@[simp] theorem Rn (m:ℕ) :ones (Z m) =0:=by simp [Z]
@[simp] theorem KY (m:ℕ) :ones (F m) =0:=by simp [F]
@[simp] theorem OE (v:Bool) :ones (bo v) =1:=by cases v<;>simp [bo]
@[simp] theorem qm (s:List Sym) (r:ℕ) :ones (s.rotate r) =ones s:=by
  exact ((List.rotate_perm s r).map _).sum_eq
@[simp] theorem rW (x:Finset (Fin n)) :ones (sym x) =x.card:=by
  classical
  simp [ones,sym,List.map_ofFn,Function.comp_def,List.sum_ofFn]
def Compatible (a b:Sym) :Prop:=
  ¬ (a= .one∧b= .zero) ∧ ¬ (a= .zero∧b= .one)
@[simp] theorem xA (a:Sym) :Compatible a a:=by cases a<;>simp [Compatible]
@[simp] theorem Jq (s:List Sym) :List.Forall₂ Compatible s s:=
  List.forall₂_same.mpr (fun _ _=>xA _)
theorem yM {α β:Type*} {R:α→β→Prop} {s:List α} {t:List β}
    (h:List.Forall₂ R s t) (r:ℕ) :List.Forall₂ R (s.rotate r) (t.rotate r) :=by
  rw [List.rotate_eq_drop_append_take_mod,List.rotate_eq_drop_append_take_mod,←h.length_eq]
  exact List.rel_append (List.forall₂_drop _ h) (List.forall₂_take _ h)
theorem dD {α β:Type*} {R:α→β→Prop} {s:List α} {t:List β}
    (r:ℕ) (h:List.Forall₂ R (s.rotate r) (t.rotate r)) :List.Forall₂ R s t:=by
  have hl:s.length=t.length:=by simpa using h.length_eq
  by_cases hz:s.length=0
  · have hs:s= [] :=List.length_eq_zero_iff.mp hz
    have ht:t= [] :=List.length_eq_zero_iff.mp (hl.symm.trans hz)
    simp [hs,ht]
  · have hm:r % s.length<s.length:=Nat.mod_lt _ (Nat.pos_of_ne_zero hz)
    rw [←List.rotate_mod s r,←List.rotate_mod t r,←hl] at h
    have hh:=yM h (s.length-r % s.length)
    rw [List.rotate_rotate,List.rotate_rotate,
      Nat.add_sub_of_le (Nat.le_of_lt hm),List.rotate_length,hl,List.rotate_length] at hh
    exact hh
theorem qn (x y:Finset (Fin n))
    (hx:2*x.card<n) (hy:2*y.card<n)
    (h:List.Forall₂ Compatible (sym x) (sym y)) :
    Disjoint x (fac y) ∧Disjoint y (fac x) :=by
  have hj (j:Fin n) :Compatible (bh x j) (bh y j) :=by
    have:=h.get (i:=j.val) (by simpa using j.isLt) (by simpa using j.isLt)
    simpa [sym,List.get_eq_getElem] using this
  constructor
  · rw [Finset.disjoint_left]
    intro j h1 h2
    have hn:j∉y:=fun h=>Finset.disjoint_left.mp (bJ y hy) h h2
    exact (hj j).1 ⟨(mM x j).mpr h1,(rU y j).mpr ⟨hn,h2⟩⟩
  · rw [Finset.disjoint_left]
    intro j h1 h2
    have hn:j∉x:=fun h=>Finset.disjoint_left.mp (bJ x hx) h h2
    exact (hj j).2 ⟨(rU x j).mpr ⟨hn,h2⟩,(mM y j).mpr h1⟩
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem dj (i:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h:Rel i v p x y) :y.card=x.card:=by
  unfold Rel at h
  split at h
  · obtain ⟨r,u,hx,hy⟩ :=h
    have hc:=congrArg ones hx.2.2.1
    have hd:=congrArg ones hy
    simp [ju] at hc hd
    omega
  · obtain ⟨r,a,t,hx,hy⟩ :=h
    have hc:=congrArg ones hx.2.2.1
    have hd:=congrArg ones hy
    simp [m6] at hc hd
    omega
  · obtain ⟨r,a,c,w,t,hx,hy⟩ :=h
    have hc:=congrArg ones hx.2.2.1
    have hd:=congrArg ones hy
    simp [m7] at hc hd
    omega
  · obtain ⟨r,a,c,t,hx,hy⟩ :=h
    have hc:=congrArg ones hx.2.2.1
    have hd:=congrArg ones hy
    simp [l7] at hc hd
    omega
  · obtain ⟨r,u,a,c,w,t,hx,hy⟩ :=h
    have hc:=congrArg ones hx.2.2.2.1
    have hd:=congrArg ones hy
    simp [jv] at hc hd
    omega
  · obtain ⟨r,b,w,t,hx,hy⟩ :=h
    have hc:=congrArg ones hx.2.2.1
    have hd:=congrArg ones hy
    simp [m8] at hc hd
    omega
  · obtain ⟨r,c,b,e,w,t,hx,hy⟩ :=h
    have hc:=congrArg ones hx.2.1
    have hd:=congrArg ones hy
    simp [iL] at hc hd
    omega
  · obtain ⟨r,u,c,b,e,hx,hy⟩ :=h
    have hc:=congrArg ones hx.2.2.2.1
    have hd:=congrArg ones hy
    simp [kK] at hc hd
    omega
  · obtain ⟨r,u,c,e,hx,hy⟩ :=h
    have hc:=congrArg ones hx.2.2.1
    have hd:=congrArg ones hy
    simp [kg] at hc hd
    omega
  ·contradiction
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
@[simp] theorem Ib (s t u:List Sym) :
    List.Forall₂ Compatible (s++t) (s++u) ↔List.Forall₂ Compatible t u:=by
  induction s with
  | nil=>simp
  | cons a s ih=>simp [List.forall₂_cons,ih]
theorem GJ (i:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h:Rel i v p x y) :Disjoint x (fac y) ∧Disjoint y (fac x) :=by
  have hc:=dj i v p x y hn h
  apply qn x y (by omega) (by omega)
  unfold Rel at h
  split at h
  · obtain ⟨r,u,hx,hy⟩ :=h
    apply dD r
    rw [hx.2.2.1,hy]
    have he:bw x-1= (bw x-2) +1:=by unfold bw;omega
    rw [he]
    simp [ju,F,List.replicate_add,List.append_assoc,List.forall₂_cons,Compatible] <;>intro z hz<;>cases z<;>simp
  · obtain ⟨r,a,t,hx,hy⟩ :=h
    apply dD r
    rw [hx.2.2.1,hy]
    cases v<;>simp [m6,F,bo,List.append_assoc,List.forall₂_cons,Compatible] <;>intro z hz<;>cases z<;>simp
  · obtain ⟨r,a,c,w,t,hx,hy⟩ :=h
    apply dD r
    rw [hx.2.2.1,hy]
    simp [m7,F,List.append_assoc,List.forall₂_cons,Compatible] <;>intro z hz<;>cases z<;>simp
  · obtain ⟨r,a,c,t,hx,hy⟩ :=h
    apply dD r
    rw [hx.2.2.1,hy]
    cases v<;>simp [l7,F,bo,List.append_assoc,List.forall₂_cons,Compatible] <;>intro z hz<;>cases z<;>simp
  · obtain ⟨r,u,a,c,w,t,hx,hy⟩ :=h
    apply dD r
    rw [hx.2.2.2.1,hy]
    simp [jv,F,List.append_assoc,List.forall₂_cons,Compatible] <;>intro z hz<;>cases z<;>simp
  · obtain ⟨r,b,w,t,hx,hy⟩ :=h
    apply dD r
    rw [hx.2.2.1,hy]
    simp [m8,F,List.append_assoc,List.forall₂_cons,Compatible] <;>intro z hz<;>cases z<;>simp
  · obtain ⟨r,c,b,e,w,t,hx,hy⟩ :=h
    apply dD r
    rw [hx.2.1,hy]
    simp [iL,F,List.append_assoc,List.forall₂_cons,Compatible] <;>intro z hz<;>cases z<;>simp
  · obtain ⟨r,u,c,b,e,hx,hy⟩ :=h
    apply dD r
    rw [hx.2.2.2.1,hy]
    simp [kK,F,List.append_assoc,List.forall₂_cons,Compatible] <;>intro z hz<;>cases z<;>simp
  · obtain ⟨r,u,c,e,hx,hy⟩ :=h
    apply dD r
    rw [hx.2.2.1,hy]
    simp [kg,F,List.append_assoc,List.forall₂_cons,Compatible] <;>intro z hz<;>cases z<;>simp
  ·contradiction
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem vk (p:Fin n) (x x' :Finset (Fin n)) (r r' :ℕ) (u u' :List Bool)
    (he:bw x=bw x') (hx:rT p x r u) (cD:rT p x' r' u') :
    u.length=u'.length∧r=r' :=by
  have hlen:=congrArg List.length hx.2.2.1
  have Nl:=congrArg List.length cD.2.2.1
  simp only [List.length_rotate,dq,List.length_append,dk,List.length_map,
    List.length_cons,List.length_nil,F,List.length_replicate] at hlen Nl
  have hu:u.length=u'.length:=by omega
  refine ⟨hu,?_⟩
  obtain ⟨j,kt,pE,hj⟩ :=hx.2.2.2
  obtain ⟨j',TW,TX,cR⟩ :=cD.2.2.2
  have oy:j=u.length:=by omega
  have Iw:j' =u'.length:=by omega
  have hr: (r:Fin n) = (r' :Fin n) :=by
    apply add_right_cancel (b:= (u.length:Fin n))
    simpa only [oy,Iw,←hu,Nat.cast_add] using hj.trans cR.symm
  have hv:=congrArg Fin.val hr
  simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hx.1,Nat.mod_eq_of_lt cD.1] using hv
theorem xB (v:Bool) (p:Fin n) (x y y' :Finset (Fin n))
    (hn:2*x.card+3≤n) (h:Rel 1 v p x y) (h' :Rel 1 v p x y') :y=y' :=by
  obtain ⟨r,u,hx,hy⟩ :=h
  obtain ⟨r',u',cD,di⟩ :=h'
  obtain ⟨_,hr⟩ :=vk p x x r r' u u' rfl hx cD
  subst r'
  have hu:dk u=dk u' :=
    List.append_cancel_right (List.append_cancel_right (hx.2.2.1.symm.trans cD.2.2.1))
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hy,di]
  simp only [ju,hu]
theorem Cf (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (hn:2*x.card+3≤n) (b6:2*x'.card+3≤n)
    (h:Rel 1 v p x y) (h' :Rel 1 v' p x' y) :x=x' :=by
  have hc:x.card=x'.card:= (dj 1 v p x y hn h).symm.trans
    (dj 1 v' p x' y b6 h')
  have he:bw x=bw x' :=by simp only [bw,hc]
  obtain ⟨r,u,hx,hy⟩ :=h
  obtain ⟨r',u',cD,di⟩ :=h'
  obtain ⟨_,hr⟩ :=vk p x x' r r' u u' he hx cD
  subst r'
  have hh:=hy.symm.trans di
  simp only [ju,he] at hh
  have hu:dk u=dk u' :=List.append_cancel_right
    (List.append_cancel_right (List.append_cancel_right hh))
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hx.2.2.1,cD.2.2.1,hu,he]
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
def a9 (s:List Sym) :List Bool:=s.map fun a=>decide (a= .one)
@[simp] theorem gL (u:List Bool) :a9 (dk u) =u:=by
  simp only [a9,dk,List.map_map]
  have h: (fun b:Bool=>decide ((if b then Sym.one else .zero) = .one)) =id:=by
    funext b;cases b<;>rfl
  simpa [Function.comp_def,h]
@[simp] theorem nU (m:ℕ) :a9 (F m) =List.replicate m false:=by
  simp [a9,F]
@[simp] theorem eG (s t:List Sym) :
    a9 (s++t) =a9 s++a9 t:=by simp [a9]
@[simp] theorem eN (a:Sym) (s:List Sym) :
    a9 (a::s) =decide (a= .one) ::a9 s:=rfl
@[simp] theorem lr:a9 [] = [] :=rfl
theorem l8 (a b:List Bool) (hl:a.length=b.length)
    (hq: ∀s,Q s a=Q s b) :psi (Vl a) =psi (Vl b) :=by
  have hg:bc a=bc b:=by funext s;simp only [bc,hq]
  simp only [Vl,hg,hl]
theorem Ay (a b:List Bool) (h0:a.count true=b.count true)
    (h1:rc a=rc b) (s:ℕ) :Q s a=Q s b:=by
  cases s with
  | zero=>exact h0
  | succ s=>simp only [Q,Function.iterate_succ_apply,h1]
@[simp] theorem Nm (m:ℕ) :aX (List.replicate m false) =List.replicate m false:=by
  induction m with
  | zero=>simp
  | succ m ih=>simp [List.replicate_succ,ih]
theorem uY (m:ℕ) (l:List Bool) :
    aX (List.replicate m false++l) =List.replicate m false++aX l:=by
  induction m with
  | zero=>simp
  | succ m ih=>simp [List.replicate_succ,ih]
theorem Ix (u:List Bool) (hu:ah u) (c e:ℕ) :
    rc (u++ [true,false] ++List.replicate c false++ [false,false,false] ++
      [true,false] ++List.replicate e false++ [false]) =
    rc (u++ [false,false] ++List.replicate c false++ [true,false,false] ++
      [true,false] ++List.replicate e false++ [false]) :=by
  rw [jl _ (by rw [List.getLast?_append];simp),
    jl _ (by rw [List.getLast?_append];simp)]
  simp only [List.append_assoc]
  rw [dU _ _ (aa.l0 hu _),dU _ _ (aa.l0 hu _)]
  simp only [qC,nJ,uY,List.cons_append,List.nil_append]
  induction c with
  | zero=>simp
  | succ c ih=>simpa [List.replicate_succ] using congrArg (false:: ·) ih
theorem Jr (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h:Rel 9 false p x y) :aS y=aS x:=by
  obtain ⟨r,u,c,e,hx,hy⟩ :=h
  have zH:=congrArg a9 hx.2.2.1
  have Ex:=congrArg a9 hy
  have hr (z:Finset (Fin n)) :a9 ((sym z).rotate r) = (aa.word z).rotate r:=
    fA z r
  simp only [hr,eG,gL,eN,lr,nU,
    List.replicate_succ,List.replicate_zero,decide_true,decide_false] at zH
  simp only [hr,kg,eG,gL,eN,lr,nU,
    decide_true,decide_false] at Ex
  have h0: ((aa.word y).rotate r).count true= ((aa.word x).rotate r).count true:=by
    rw [zH,Ex]
    simp [List.count_append,List.count_cons,List.count_replicate]
  have h1:rc ((aa.word y).rotate r) =rc ((aa.word x).rotate r) :=by
    rw [zH,Ex]
    exact (Ix u hx.2.1.1 c e).symm
  apply l8 _ _ (by simp [aa.word])
  intro s
  calc
    Q s (aa.word y) =Q s ((aa.word y).rotate r) :=
      (ct s (List.IsRotated.forall _ r)).symm
    _=Q s ((aa.word x).rotate r) :=Ay _ _ h0 h1 s
    _=Q s (aa.word x) :=ct s (List.IsRotated.forall _ r)
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
@[simp] theorem dS:ah [] :=by simp [ah]
theorem bL (u:List Bool) (hu:ah u) :ah (true:: (u++ [false])) :=by
  refine ⟨by simp [bB,hu.1],?_⟩
  intro i
  cases i with
  | zero=>simp
  | succ i=>
    simp only [List.take_succ_cons,c3,if_true]
    by_cases hi:i≤u.length
    · rw [List.take_append_of_le_length hi]
      have:=hu.2 i
      omega
    · rw [List.take_of_length_le (by simp;omega)]
      simp [bB,hu.1]
@[simp] theorem iC (A B:List (List Bool)) :xU (A++B) =xU A++xU B:=by
  simp [xU]
@[simp] theorem Fr (m:ℕ) :xU (List.replicate m []) =List.replicate m false:=by
  induction m with
  | zero=>simp [xU]
  | succ m ih=>simp [List.replicate_succ,aa.cb,ih]
@[simp] theorem P5 (s:ℕ) :aa.bq s [] =0:=by simp [aa.bq,aa.dw]
theorem Cg (s:ℕ) (u w:List Bool) (hu:ah u) (hw:ah w) (m:ℕ) :
    Q s (u++ [false] ++w++List.replicate m false++ [false]) =
      aa.bq s u+aa.bq s w:=by
  have hr:=ct s (List.isRotated_append (l:=u++ [false] ++w++
    List.replicate m false) (l' := [false]))
  rw [hr]
  have he: [false] ++ (u++ [false] ++w++List.replicate m false) =
      xU ([u,w] ++List.replicate m []) :=by
    simp [aa.cb,xU,List.append_assoc]
  rw [he,BD s _ (by simp)]
  ·simp [aa.bq,List.map_replicate,aa.dw]
  · intro D hD
    simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.mem_replicate,List.not_mem_nil,or_false] at hD
    rcases hD with (rfl | rfl) | ⟨_,rfl⟩
    ·exact hu
    ·exact hw
    ·exact dS
theorem DL (s:ℕ) (u:List Bool) (hu:ah u) (m:ℕ) :
    Q s (u++List.replicate (m+1) false) =aa.bq s u:=by
  have hr:=ct s (List.isRotated_append (l:=u) (l' :=List.replicate (m+1) false))
  rw [hr]
  have he:List.replicate (m+1) false++u=xU (List.replicate m [] ++ [u]) :=by
    rw [iC,Fr]
    simp [xU,List.replicate_succ',List.append_assoc]
  rw [he,BD s _ (by simp)]
  ·simp [aa.bq,List.map_replicate,aa.dw]
  · intro D hD
    simp only [List.mem_append,List.mem_singleton,List.mem_replicate,List.not_mem_nil,or_false] at hD
    rcases hD with ⟨_,rfl⟩ | rfl
    ·exact dS
    ·exact hu
theorem nA (u:List Bool) (hu:ah u) :aX^[cv u] u= [] :=by
  have hh:=fh u hu (cv u+1)
  by_contra h
  have KZ:aa.fH u (cv u+1) :=Or.inr (by simpa using h)
  have:=hh.mp KZ
  omega
theorem height_pos (u:List Bool) (hu:Dp u) :0<cv u:=by
  by_contra h
  have hh:=nA u hu.1
  have hz:cv u=0:=by omega
  simp [hz] at hh
  exact hu.2 hh
theorem eH (u:List Bool) (hu:ah u) (s:ℕ) (hs:cv u≤ s) :
    aa.bq s u=0:=by
  obtain ⟨d,rfl⟩ :=Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm]
  simp [aa.bq,Function.iterate_add_apply,nA u hu,aa.dw]
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem iK {a b:List ℕ} (h:a.Perm b) :psi a=psi b:=by
  apply List.Perm.eq_of_pairwise' (r:= (· ≥ ·))
    (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)
  exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)
theorem yN {V:List ℕ} (hV:V.Pairwise (· ≥ ·)) :dA V=V.reverse:=by
  apply List.Perm.eq_of_pairwise' (r:= (· ≤ ·)) (List.pairwise_mergeSort' _ _)
  ·simpa only [List.pairwise_reverse] using hV
  ·exact (List.mergeSort_perm _ _).trans (List.reverse_perm V).symm
@[simp] theorem tO (a:List Bool) : (Vl a).length=bc a 0:=by simp [Vl]
theorem fI (x:Finset (Fin n)) (hx:2*x.card<n) (j:ℕ)
    (hj:j<bm x) : (dA (Vl (aa.word x))).getD j 0=vv x (j+1) :=by
  obtain ⟨he,hv⟩ :=gJ x hx
  rw [he] at hv
  rw [yN hv.1,List.getD_reverse j (by simpa [bm] using hj)]
  simp only [tO,vv,bm,Nat.sub_sub]
  congr 1<;>omega
theorem gM (x:Finset (Fin n)) (hx:2*x.card<n) :
    ∀a∈Vl (aa.word x),0<a:=by
  obtain ⟨he,hv⟩ :=gJ x hx
  rw [he] at hv
  exact hv.2.1
theorem Ch (x:Finset (Fin n)) (hx:2*x.card<n) :
    (Vl (aa.word x)).sum=x.card:=by
  obtain ⟨he,hv⟩ :=gJ x hx
  rw [he] at hv
  exact hv.2.2
theorem xC (a:List Bool) (b:ℕ) (hb: ∀s,b≤ s→Q s a=0) :
    ∀v∈Vl a,v≤b:=by
  intro v hv
  obtain ⟨i,hi,rfl⟩ :=List.mem_map.mp hv
  let L:= (List.range a.length).filter fun s=>decide (i<bc a s)
  have jr:L⊆List.range b:=by
    intro s hs
    have aW:=List.mem_filter.mp hs
    have Rp:i<bc a s:=of_decide_eq_true aW.2
    have OF:s<b:=by
      by_contra h
      have hq:=hb s (by omega)
      simp [bc,hq] at Rp
    simpa using OF
  simpa using (List.subperm_of_subset ((List.nodup_range (n:=a.length)).filter _) jr).length_le
theorem Az (x y:Finset (Fin n)) (hx:2*x.card<n) (hy:2*y.card<n)
    (hc:y.card=x.card) (b:ℕ) (hb:0<b)
    (hQ: ∀s,Q s (aa.word y) + (if s≤0 then 1 else 0) =
      Q s (aa.word x) + (if s≤b then 1 else 0))
    (hbound: ∀a∈Vl (aa.word x),a≤b) :
    fx (aS x) (aS y) ∧ (fy x→ rQ x.card (aS x) (aS y)) :=by
  obtain ⟨ha,dZ,hp⟩ :=qO (aa.word x) (aa.word y) 0 b (by omega)
    (by simp [aa.word]) (cp x hx) (cp y hy) hQ
  have hrec:b∈ (Vl (aa.word x)).erase 1:=by rcases dZ with h | h;omega;exact h
  have rX:aS y=psi (mv (Vl (aa.word x)) 0 b) :=iK hp
  rw [rX]
  refine ⟨B7 _ (gM x hx) 0 b ha hrec (by omega),?_⟩
  intro hv
  have hlen:3≤ (Vl (aa.word x)).length:=by simpa [bm] using hv.1
  have eD (j:ℕ) (hj:j< (Vl (aa.word x)).length) :
      (dA (Vl (aa.word x))).getD j 0∈Vl (aa.word x) :=by
    have hh:j< (dA (Vl (aa.word x))).length:=by simpa [dA] using hj
    have hm:=List.getElem_mem (l:=dA (Vl (aa.word x))) (n:=j) hh
    rw [List.getD_eq_getElem _ _ hh]
    simpa only [dA,List.mem_mergeSort] using hm
  have h2:0< (dA (Vl (aa.word x))).getD 1 0:=gM x hx _ (eD 1 (by omega))
  have h3:=hbound _ (eD 2 (by omega))
  have Eu: (dA (Vl (aa.word x))).getD 1 0< (dA (Vl (aa.word x))).getD 2 0:=by
    rw [fI x hx 1 (by have:=hv.1;omega),fI x hx 2 (by have:=hv.1;omega)]
    exact hv.2
  have ht:=Et _ (gM x hx) 0 b ha hrec hlen Eu (by omega) h3
  simpa only [Ch x hx,aS] using ht
theorem kR (x y:Finset (Fin n))
    (hx:2*x.card<n) (hy:2*y.card<n) (d9:1≤bm x)
    (a:ℕ) (ha:a=vv x 1) (Ev:2≤a)
    (hQ: ∀s,Q s (aa.word y) + (if s≤a-1 then 1 else 0) =
      Q s (aa.word x) + (if s≤0 then 1 else 0)) :
    Succ x.card (aS y) (aS x) :=by
  have hO: (dA (Vl (aa.word x))).getD 0 0=a:=by
    rw [fI x hx 0 (by omega)]
    exact ha.symm
  obtain ⟨_,_,hp⟩ :=qO (aa.word x) (aa.word y) (a-1) 0 (by omega)
    (by simp [aa.word]) (cp x hx) (cp y hy) hQ
  have rX:aS y=psi (mv (Vl (aa.word x)) (a-1) 0) :=iK hp
  have ht:=It _ (gM x hx) (by rw [hO];exact Ev)
  rw [rX]
  simpa only [Ch x hx,hO,aS] using ht
theorem tc (x y:Finset (Fin n)) (a:ℕ)
    (hQ: ∀s,Q s (aa.word y) + (if s≤a then 1 else 0) =
      Q s (aa.word x) + (if s≤a then 1 else 0)) :aS y=aS x:=by
  apply l8 _ _ (by simp [aa.word])
  intro s
  exact Nat.add_right_cancel (hQ s)
theorem mN (x y:Finset (Fin n))
    (hx:2*x.card<n) (hy:2*y.card<n) (a b:ℕ) (hab:a+1≤b)
    (hQ: ∀s,Q s (aa.word y) + (if s≤a then 1 else 0) =
      Q s (aa.word x) + (if s≤b then 1 else 0)) :fx (aS x) (aS y) :=by
  obtain ⟨ha,hb,hp⟩ :=qO (aa.word x) (aa.word y) a b (by omega)
    (by simp [aa.word]) (cp x hx) (cp y hy) hQ
  have hrec:b∈ (Vl (aa.word x)).erase (a+1) :=by rcases hb with h | h;omega;exact h
  have rX:aS y=psi (mv (Vl (aa.word x)) a b) :=iK hp
  rw [rX]
  exact B7 _ (gM x hx) a b ha hrec hab
theorem kD (x y:Finset (Fin n))
    (hx:2*x.card<n) (hy:2*y.card<n) (hv:fy x)
    (a b:ℕ) (ha:a+1≤vv x 2) (hb:vv x 3≤b)
    (hQ: ∀s,Q s (aa.word y) + (if s≤a then 1 else 0) =
      Q s (aa.word x) + (if s≤b then 1 else 0)) :rQ x.card (aS x) (aS y) :=by
  have Eu:=hv.2
  have hn:=hv.1
  have hab:a+1<b:=by omega
  obtain ⟨eg,dZ,hp⟩ :=qO (aa.word x) (aa.word y) a b (by omega)
    (by simp [aa.word]) (cp x hx) (cp y hy) hQ
  have hrec:b∈ (Vl (aa.word x)).erase (a+1) :=by rcases dZ with h | h;omega;exact h
  have rX:aS y=psi (mv (Vl (aa.word x)) a b) :=iK hp
  rw [rX]
  have K0:=fI x hx 1 (by omega)
  have K1:=fI x hx 2 (by omega)
  have ht:=Et _ (gM x hx) a b eg hrec
    (by simpa only [tO,bm] using hn)
    (by simpa only [K0,K1] using Eu)
    (by simpa only [K0] using ha) (by simpa only [K1] using hb)
  simpa only [Ch x hx,aS] using ht
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
@[simp] theorem K2 (s:ℕ) :aa.bq s [true,false] =if s=0 then 1 else 0:=by
  cases s with
  | zero=>simp [aa.bq]
  | succ s=>simp [aa.bq,Function.iterate_succ_apply,aa.dw]
theorem xD (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (hx:rT p x r u) (s:ℕ) :
    Q s (aa.word x) =aa.bq s u+if s=0 then 1 else 0:=by
  have he:bw x-1= (bw x-2) +1:=by unfold bw;omega
  have zH:=congrArg a9 hx.2.2.1
  have hr:a9 ((sym x).rotate r) = (aa.word x).rotate r:=fA x r
  simp only [hr,eG,gL,eN,lr,
    nU,decide_true,decide_false] at zH
  calc
    Q s (aa.word x) =Q s ((aa.word x).rotate r) :=
      (ct s (List.IsRotated.forall _ r)).symm
    _ =Q s (u++ [false] ++ [true,false] ++List.replicate (bw x-2) false++ [false]) :=by
      rw [zH,he,List.replicate_succ']
      simp [List.append_assoc]
    _ =aa.bq s u+if s=0 then 1 else 0:=by
      rw [Cg s u [true,false] hx.2.1.1 (bL [] dS),K2]
theorem K3 (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (hx:rT p x r u)
    (hy: (sym y).rotate r=ju x u) (s:ℕ) :
    Q s (aa.word y) =aa.bq s u+if s≤cv u then 1 else 0:=by
  have he:bw x-2+2=bw x:=by unfold bw;omega
  have dy:bw x-1+1=bw x:=by unfold bw;omega
  have Ex:=congrArg a9 hy
  have hr:a9 ((sym y).rotate r) = (aa.word y).rotate r:=fA y r
  simp only [hr,ju,eG,gL,eN,lr,
    nU,decide_true,decide_false] at Ex
  calc
    Q s (aa.word y) =Q s ((aa.word y).rotate r) :=
      (ct s (List.IsRotated.forall _ r)).symm
    _=Q s ((u++ [false,false,false] ++List.replicate (bw x-2) false) ++ [true]) :=by rw [Ex];rfl
    _ =Q s ([true] ++ (u++ [false,false,false] ++List.replicate (bw x-2) false)) :=
      ct s List.isRotated_append
    _ =Q s ((true:: (u++ [false])) ++List.replicate (bw x-1+1) false) :=by
      have hf: [false,false] ++List.replicate (bw x-2) false=
          List.replicate (bw x-1+1) false:=by
        rw [dy,←he]
        simp only [List.replicate_succ,Nat.add_sub_cancel,List.cons_append,List.nil_append]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        congrArg (fun l=>Q s (true:: (u++false::l))) hf
    _ =aa.bq s (true:: (u++ [false])) :=
      DL s _ (bL u hx.2.1.1) (bw x-1)
    _ =aa.bq s u+if s≤cv u then 1 else 0:=by
      rw [aa.uM hx.2.1.1 s]
      simp only [fh u hx.2.1.1 s]
theorem Nn (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n) (r:ℕ) (u:List Bool)
    (hx:rT p x r u) (hy: (sym y).rotate r=ju x u) :
    fx (aS x) (aS y) ∧ (fy x→ rQ x.card (aS x) (aS y)) :=by
  have hc:=dj 1 false p x y hn ⟨r,u,hx,hy⟩
  have hb:=height_pos u hx.2.1
  apply Az x y (by omega) (by omega) hc (cv u) hb
  · intro s
    rw [xD p x hn r u hx s,K3 p x y hn r u hx hy s]
    simp only [Nat.le_zero]
    omega
  · apply xC
    intro s hs
    rw [xD p x hn r u hx s,eH u hx.2.1.1 s hs]
    simp [show s≠0 by omega]
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
def eS (Ds:List (List Bool)) :List Sym:=
  (Ds.map fun D=>Sym.free::dk D).flatten
def dT (s:List Sym) :List Bool:=s.map fun a=>decide (a= .zero)
@[simp] theorem P6:eS [] = [] :=rfl
@[simp] theorem mO (D:List Bool) (Ds:List (List Bool)) :
    eS (D::Ds) = .free:: (dk D++eS Ds) :=by simp [eS]
@[simp] theorem M0 (A B:List (List Bool)) :eS (A++B) =eS A++eS B:=by
  simp [eS]
@[simp] theorem iQ (Ds:List (List Bool)) :a9 (eS Ds) =xU Ds:=by
  induction Ds with
  | nil=>rfl
  | cons D Ds ih=>simp [aa.cb,ih]
@[simp] theorem DM (D:List Bool) :dT (dk D) =D.map not:=by
  simp only [dT,dk,List.map_map]
  congr 1
  funext b;cases b<;>rfl
@[simp] theorem m9 (Ds:List (List Bool)) :dT (eS Ds) =fU Ds:=by
  induction Ds with
  | nil=>rfl
  | cons D Ds ih=>
    simp only [mO,dT,List.map_cons,List.map_append,decide_false]
    change false:: (dT (dk D) ++dT (eS Ds)) =_
    rw [DM,ih]
    simp [fU]
theorem l9 (a b:List Sym) (h1:a9 a=a9 b)
    (h0:dT a=dT b) :a=b:=by
  induction a generalizing b with
  | nil=>simpa [a9] using h1.symm
  | cons a as ih=>
    cases b with
    | nil=>simp [a9] at h1
    | cons b bs=>
      simp only [eN,List.cons.injEq] at h1
      have h0: (decide (a= .zero) =decide (b= .zero)) ∧dT as=dT bs:=
        List.cons.inj h0
      have hab:a=b:=by cases a<;>cases b<;>simp_all
      exact congrArg₂ List.cons hab (ih bs h1.2 h0.2)
theorem tP (x:Finset (Fin n)) (hx:2*x.card<n) :
    dT (sym x) =aa.word (fac x) :=by
  classical
  have hd:=bJ x hx
  simp only [dT,sym,aa.word,List.map_ofFn,Function.comp_def]
  congr 1
  funext j
  by_cases hj:j∈x
  · have Rq:j∉fac x:=fun h=>Finset.disjoint_left.mp hd hj h
    simp [bh,hj,Rq]
  ·simp [bh,hj]
theorem xE (x:Finset (Fin n)) (c:Fin n) :
    (sym x).rotate c.val=List.ofFn (fun j:Fin n=>bh x (c+j)) :=by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk:k<n:=by simpa using h2
  simp only [List.getElem_rotate,sym,List.getElem_ofFn,List.length_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.val_add]
  exact Nat.add_comm _ _ |>congrArg (· % n)
theorem yO (x:Finset (Fin n)) (hx:2*x.card<n) (c:Fin n)
    (hc:bh x c= .free) :
    ∃Ds,Ds≠ [] ∧ (∀D∈Ds,ah D) ∧ (sym x).rotate c.val=eS Ds:=by
  obtain ⟨gV,ef⟩ := (rV x c).mp hc
  obtain ⟨Ds,ax,hD,h1,h0⟩ :=aa.dm x hx c gV ef
  refine ⟨Ds,ax,hD,l9 _ _ ?_ ?_⟩
  · rw [iQ]
    exact (fA x c.val).trans h1
  · rw [show dT ((sym x).rotate c.val) = (dT (sym x)).rotate c.val from
      List.map_rotate _ _ _,tP x hx,m9]
    exact h0
theorem mP (x:Finset (Fin n)) (hx:2*x.card<n) (r:ℕ)
    (L:List Sym) (h: (sym x).rotate r= .free::L) :
    ∃Ds,Ds≠ [] ∧ (∀D∈Ds,ah D) ∧ .free::L=eS Ds:=by
  have hr: (sym x).rotate (r:Fin n).val= (sym x).rotate r:=by
    simpa only [Fin.val_natCast,dq] using List.rotate_mod (sym x) r
  have hc:bh x (r:Fin n) = .free:=by
    have hh:=congrArg (fun l=>l[0]?) (hr.trans h)
    rw [xE] at hh
    simpa [List.getElem?_ofFn,Nat.pos_of_neZero n] using hh
  obtain ⟨Ds,hn,hd,he⟩ :=yO x hx (r:Fin n) hc
  exact ⟨Ds,hn,hd,h.symm.trans (hr.symm.trans he)⟩
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
def sh (L:List Sym) :ℤ:=
  (L.map fun a=>match a with | .one=>1 | .zero=> -1 | .free=>0).sum
@[simp] theorem Rr:sh [] =0:=rfl
@[simp] theorem Ey (a:Sym) (L:List Sym) :
    sh (a::L) = (match a with | .one=>1 | .zero=> -1 | .free=>0) +sh L:=by simp [sh]
@[simp] theorem tQ (L R:List Sym) :sh (L++R) =sh L+sh R:=by simp [sh]
@[simp] theorem Js (D:List Bool) :sh (dk D) =ht D:=by
  induction D with
  | nil=>rfl
  | cons b D ih=>cases b<;>simp [dk,c3,←ih]
structure aU (L:List Sym) :Prop where
  tot:sh L=0
  nonneg: ∀A B,L=A++B→0≤ sh A
  sep: ∀A B,L=A++ .free::B→sh A=0
@[simp] theorem fZ:aU [] :=by
  constructor
  ·rfl
  ·intro A B h;simp_all
  ·intro A B h;simp_all
theorem aO (D:List Bool) :Sym.free∉dk D:=by
  simp only [dk,List.mem_map,not_exists,not_and]
  intro b hb;cases b<;>decide
theorem au (D:List Bool) (hD:ah D) :aU (dk D) :=by
  refine ⟨by simpa using hD.1,?_,?_⟩
  · intro A B he
    have hh:A=dk (D.take A.length) :=by
      have hh:=congrArg (List.take A.length) he
      simpa [dk,←List.map_take] using hh.symm
    rw [hh,Js]
    exact hD.2 _
  · intro A B he
    exact False.elim (aO D (by rw [he];simp))
theorem jR (A B:List Sym) (h:aU (A++B)) (hA:sh A=0) :
    aU A∧aU B:=by
  constructor
  · refine ⟨hA,?_,?_⟩
    ·intro P S he;exact h.nonneg P (S++B) (by rw [he,List.append_assoc])
    ·intro P S he;exact h.sep P (S++B) (by rw [he];simp [List.append_assoc])
  · refine ⟨by have:=h.tot;simp only [tQ,hA,zero_add] at this;exact this,?_,?_⟩
    · intro P S he
      have hh:=h.nonneg (A++P) S (by rw [he,List.append_assoc])
      simpa [hA] using hh
    · intro P S he
      have hh:=h.sep (A++P) S (by rw [he,List.append_assoc])
      simpa [hA] using hh
theorem vl (A B:List Sym) (h:aU (A++B)) (hB:sh B=0) :aU A:=by
  exact (jR A B h (by have:=h.tot;simpa [hB] using this)).1
theorem af (A B:List Sym) (ha:aU A) (hb:aU B) :aU (A++B) :=by
  refine ⟨by simp [ha.tot,hb.tot],?_,?_⟩
  · intro P S he
    rcases List.append_eq_append_iff.mp he with ⟨C,h1,h2⟩ | ⟨C,h1,h2⟩
    · rw [h1,tQ,ha.tot,zero_add]
      exact hb.nonneg C S h2
    ·exact ha.nonneg P C h1
  · intro P S he
    rcases List.append_eq_append_iff.mp he with ⟨C,h1,h2⟩ | ⟨C,h1,h2⟩
    · rw [h1,tQ,ha.tot,zero_add]
      exact hb.sep C S h2
    · cases C with
      | nil=>simpa using (congrArg sh h1.symm).trans ha.tot
      | cons c C=>
        have hc:c= .free:=by simpa using (congrArg List.head? h2).symm
        subst c
        exact ha.sep P C h1
@[simp] theorem aM:aU [.free] :=by
  constructor
  ·simp
  · intro A B he
    cases A with
    | nil=>simp
    | cons a A=>
      simp only [List.cons_append,List.cons.injEq] at he
      have ha:=he.1.symm
      have hA:A= [] :=List.append_eq_nil_iff.mp he.2.symm |>.1
      simp [ha,hA]
  · intro A B he
    have hl:=congrArg List.length he
    have:A= [] :=List.length_eq_zero_iff.mp (by simp at hl;omega)
    simp [this]
@[simp] theorem cF (L:List Sym) :aU (.free::L) ↔aU L:=by
  constructor
  ·intro h;exact (jR [.free] L h (by simp)).2
  ·intro h;exact af [.free] L aM h
theorem zI (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D) :aU (eS Ds) :=by
  induction Ds with
  | nil=>exact fZ
  | cons D Ds ih=>
    simp only [mO,cF]
    exact af _ _ (au D (hD D (by simp)))
      (ih (fun E hE=>hD E (by simp [hE])))
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
def oc (a:Sym) :Bool×Bool:= (decide (a= .one),decide (a= .zero))
def jS (q:Bool×Bool) :Sym:=if q.1 then .one else if q.2 then .zero else .free
@[simp] theorem Jt (a:Sym) :jS (oc a) =a:=by cases a<;>rfl
@[simp] theorem decode_encode (L:List Sym) : (L.map oc).map jS=L:=by simp [Function.comp_def]
theorem tR (L:List (Bool×Bool)) :sh (L.map jS) =aa.hsum L:=by
  induction L with
  | nil=>rfl
  | cons q L ih=>cases q with | mk a b=>cases a<;>cases b<;>simp [jS,ih]
theorem Fs (L:List Sym) (h:aU L) :aa.Bo (L.map oc) :=by
  constructor
  · intro q hq
    obtain ⟨a,_,rfl⟩ :=List.mem_map.mp hq
    cases a<;>decide
  · intro P S he
    rw [←tR]
    apply h.nonneg _ (S.map jS)
    simpa only [decode_encode,List.map_append] using congrArg (List.map jS) he
  · intro P S he
    rw [←tR]
    apply h.sep _ (S.map jS)
    simpa only [decode_encode,List.map_append,List.map_cons,jS,Bool.false_eq_true,↓reduceIte] using congrArg (List.map jS) he
  · rw [←tR,decode_encode]
    exact h.tot
theorem i2 (L:List Sym) (h:aU L) :
    ∃D Ds,ah D∧ (∀E∈Ds,ah E) ∧L=dk D++eS Ds:=by
  have hc:=Fs (.free::L) ((cF _).mpr h)
  obtain ⟨Ds,ax,hd,h1,h0⟩ :=aa.vV ((.free::L).map oc) rfl hc
  have he: .free::L=eS Ds:=by
    apply l9
    · rw [iQ]
      simpa only [List.map_map,Function.comp_def,oc,a9,dT] using h1
    · rw [m9]
      simpa only [List.map_map,Function.comp_def,oc,a9,dT] using h0
  obtain ⟨D,Ds,rfl⟩ :=List.exists_cons_of_ne_nil ax
  refine ⟨D,Ds,hd D (by simp),fun E hE=>hd E (by simp [hE]),?_⟩
  simpa only [mO,List.cons.injEq,true_and] using he
theorem fo (x:Finset (Fin n)) (hx:2*x.card<n)
    (r:ℕ) (A t:List Sym) (hA:aU A)
    (h: (sym x).rotate r=A++ .free::t) :aU t:=by
  have hc: (sym x).rotate (r+A.length) = .free:: (t++A) :=by
    rw [←List.rotate_rotate,h,List.rotate_append_length_eq]
    rfl
  obtain ⟨Ds,_,hD,he⟩ :=mP x hx _ _ hc
  have hg:aU (.free:: (t++A)) :=he▸zI Ds hD
  exact vl t A ((cF _).mp hg) hA.tot
@[simp] theorem cw (m:ℕ) :aU (F m) :=by
  induction m with
  | zero=>exact fZ
  | succ m ih=>simpa only [F,List.replicate_succ,cF] using ih
theorem b7 (D E:List Bool) :dk (D++E) =dk D++dk E:=by simp [dk]
theorem dg (b:Bool) (D:List Bool) :
    dk (b::D) = (if b then Sym.one else .zero) ::dk D:=rfl
@[simp] theorem tS:dk [] = [] :=rfl
theorem bO (a:ℕ) :dk (bb a) =O a++Z a:=by simp [bb,dk,O,Z]
theorem aV (a:ℕ) :ah (bb a) :=by
  induction a with
  | zero=>exact dS
  | succ a ih=>
    have he:bb (a+1) =true:: (bb a++ [false]) :=by
      rw [bb,List.replicate_succ,List.replicate_succ']
      simp [bb,List.append_assoc]
    rw [he]
    exact bL _ ih
theorem ma (a:ℕ) (ha:1≤a) :bb a=true:: (bb (a-1) ++ [false]) :=by
  obtain ⟨b,rfl⟩ :=Nat.exists_eq_succ_of_ne_zero (by omega:a≠0)
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  rw [bb,List.replicate_succ,List.replicate_succ']
  simp [bb,List.append_assoc]
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
def SQ (s:ℕ) (L:List Sym) :ℕ:=aa.bq s (a9 L)
@[simp] theorem jw (s:ℕ) (L:List Bool) :
    aX^[s] (false::L) =false::aX^[s] L:=by
  induction s with
  | zero=>rfl
  | succ s ih=>simp only [Function.iterate_succ_apply',ih,nJ]
theorem ea (s:ℕ) (D E:List Bool) (hD:ah D) :
    aX^[s] (D++E) =aX^[s] D++aX^[s] E:=by
  induction s with
  | zero=>rfl
  | succ s ih=>
    simp only [Function.iterate_succ_apply',ih]
    exact dU _ _ (aa.l0 (hD.iY s) _)
theorem qP (s:ℕ) (Ds:List (List Bool))
    (hD: ∀D∈Ds,ah D) (E:List Bool) :
    aX^[s] (xU Ds++E) =aX^[s] (xU Ds) ++aX^[s] E:=by
  induction Ds with
  | nil=>simp [xU,aa.dw]
  | cons D Ds ih=>
    simp only [aa.cb,List.cons_append,jw,List.append_assoc]
    rw [ea s D _ (hD D (by simp)),
      ea s D _ (hD D (by simp)),ih (fun F hF=>hD F (by simp [hF]))]
    simp [List.append_assoc]
theorem No (s:ℕ) (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D) :
    aa.bq s (xU Ds) = (Ds.map (aa.bq s)).sum:=by
  induction Ds with
  | nil=>simp [xU]
  | cons D Ds ih=>
    simp only [aa.cb,aa.bq,jw,
      ea s D _ (hD D (by simp)),List.count_cons,Bool.false_eq_true,
      ↓reduceIte,Nat.add_zero,List.count_append,List.map_cons,List.sum_cons]
    exact congrArg ((aa.bq s D) + ·) (ih (fun F hF=>hD F (by simp [hF])))
theorem aE (s:ℕ) (A B:List Sym) (hA:aU A) :SQ s (A++B) =SQ s A+SQ s B:=by
  obtain ⟨D,Ds,hd,vm,rfl⟩ :=i2 A hA
  simp only [SQ,eG,gL,iQ,aa.bq,List.append_assoc]
  rw [ea s D _ hd,ea s D _ hd,
    qP s Ds vm]
  simp [List.count_append,Nat.add_assoc]
@[simp] theorem oz (s:ℕ) :SQ s [] =0:=by simp [SQ]
@[simp] theorem cY (s:ℕ) (D:List Bool) :SQ s (dk D) =aa.bq s D:=by simp [SQ]
@[simp] theorem d3 (s:ℕ) (L:List Sym) :SQ s (.free::L) =SQ s L:=by
  simp [SQ,aa.bq,jw]
@[simp] theorem tT (s m:ℕ) :SQ s (F m) =0:=by
  induction m with
  | zero=>exact oz s
  | succ m ih=>simpa only [F,List.replicate_succ,d3] using ih
theorem DN (s:ℕ) (A B:List Sym) (hA:aU A) (hB:aU B) :
    Q s (a9 (A++ .free::B)) =SQ s A+SQ s B:=by
  have hr:Q s (a9 (A++ .free::B)) =Q s (false::a9 (B++A)) :=by
    simpa only [eG,eN,show decide (Sym.free=Sym.one) =false from rfl,List.cons_append]
      using ct s (List.isRotated_append (l:=a9 A) (l' :=false::a9 B))
  rw [hr]
  obtain ⟨D,Ds,hd,vm,he⟩ :=i2 (B++A) (af B A hB hA)
  have hb:false::a9 (B++A) =xU (D::Ds) :=by
    rw [he];simp [aa.cb]
  rw [hb,BD s _ (by simp) (by simpa using And.intro hd vm)]
  have heq:SQ s (B++A) =aa.bq s D+ (Ds.map (aa.bq s)).sum:=by
    rw [he,aE _ _ _ (au D hd)]
    rw [cY]
    change aa.bq s D+aa.bq s (a9 (eS Ds)) =_
    rw [iQ,No s Ds vm]
  rw [aE s B A hB] at heq
  change aa.bq s D+ (Ds.map (aa.bq s)).sum=_
  omega
theorem K4 (s:ℕ) (L:List Sym) (h:aU L) (hf:Sym.free∈L) :
    Q s (a9 L) =SQ s L:=by
  obtain ⟨A,B,he⟩ :=List.mem_iff_append.mp hf
  subst L
  have ha:sh A=0:=h.sep A B rfl
  obtain ⟨hA,hB⟩ :=jR A (.free::B) h ha
  rw [DN s A B hA ((cF _).mp hB),aE s A _ hA,d3]
theorem cN (x:Finset (Fin n)) (r:ℕ) (L:List Sym)
    (he: (sym x).rotate r=L) (hg:aU L) (hf:Sym.free∈L) (s:ℕ) :
    Q s (aa.word x) =SQ s L:=by
  rw [←ct s (List.IsRotated.forall (aa.word x) r)]
  rw [←fA x r]
  change Q s (a9 ((sym x).rotate r)) =_
  rw [he]
  exact K4 s L hg hf
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
@[simp] theorem kS (a:ℕ) :bb a= [] ↔a=0:=by simp [bb]
@[simp] theorem K5 (a:ℕ) :aX (bb a) =bb (a-1) :=by
  induction a with
  | zero=>simp [bb]
  | succ a ih=>
    rw [ma (a+1) (by omega)]
    simp only [Nat.add_sub_cancel]
    by_cases ha:a=0
    ·subst a;simp [bb]
    · rw [aa.BJ (aV a) (by simpa using ha),ih]
      simpa using (ma a (by omega)).symm
@[simp] theorem xF (s a:ℕ) :aX^[s] (bb a) =bb (a-s) :=by
  induction s with
  | zero=>rfl
  | succ s ih=>
    rw [Function.iterate_succ_apply',ih,K5]
    congr 1
@[simp] theorem gy (a:ℕ) :cv (bb a) =a:=by
  have he (s:ℕ) :s≤cv (bb a) ↔s≤a:=by
    rw [←fh _ (aV a),aa.fH,xF,ne_eq,kS]
    omega
  exact Nat.le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)
@[simp] theorem mw (s a:ℕ) :aa.bq s (bb a) =a-s:=by
  rw [aa.bq,xF]
  simp [bb,List.count_replicate]
@[simp] theorem zJ (v:Bool) :aU (bo v) :=by
  have hd:=au [true,false] (bL [] dS)
  cases v
  ·simpa [bo,dk] using af _ _ hd aM
  ·simpa [bo,dk] using af _ _ aM hd
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
@[local simp] private theorem GK:type_of% @af:= @af
@[local simp] private theorem GM:type_of% @au:= @au
@[local simp] private theorem GN:type_of% @aV:= @aV
@[simp] theorem Kj (s:ℕ) (v:Bool) :SQ s (bo v) =if s=0 then 1 else 0:=by
  have he:bo false=dk (bb 1) ++ [.free] :=rfl
  cases v
  · rw [he,aE _ _ _ (by simp)]
    simp [mw];split_ifs<;>omega
  · change SQ s (.free::dk (bb 1)) =_
    simp [mw];split_ifs<;>omega
theorem aN (a:ℕ) (ha:1≤a) :
    dk (bb a) = [.one] ++O (a-1) ++Z (a-1) ++ [.zero] :=by
  rw [ma a ha]
  simp [b7,dg,bO,List.append_assoc]
theorem e8 (x y:Finset (Fin n)) (hx:2*x.card<n)
    (r a:ℕ) (t:List Sym) (v:Bool) (ha:1≤a)
    (hs: (sym x).rotate r=dk (bb a) ++ [.free,.free,.free] ++t)
    (hi: (sym y).rotate r= [.free] ++dk (bb (a-1)) ++ [.free] ++bo v++t) :
    ∀ s,Q s (aa.word y) + (if s≤a-1 then 1 else 0) =
      Q s (aa.word x) + (if s≤0 then 1 else 0) :=by
  have ht:aU t:=by
    have hh:=fo x hx r (dk (bb a)) (.free:: .free::t) (by simp)
      (by simpa [List.append_assoc] using hs)
    simpa using hh
  have zK:aU (dk (bb a) ++ [.free,.free,.free] ++t) :=by
    apply af _ _ (af _ _ (by simp) ?_) ht
    simp only [cF];exact fZ
  have Ez:aU ([.free] ++dk (bb (a-1)) ++ [.free] ++bo v++t) :=by
    apply af _ _ (af _ _ (af _ _ (af _ _ aM (by simp)) aM) (zJ v)) ht
  intro s
  rw [cN y r _ hi Ez (by simp) s,cN x r _ hs zK (by simp) s]
  have hm:aU ([.free] ++dk (bb (a-1)) ++ [.free]) :=by simp
  rw [aE _ _ _ (af _ _ hm (zJ v)),aE _ _ _ hm,
    aE _ _ _ (af _ _ aM (by simp)),aE _ _ _ aM]
  rw [aE _ _ _ (af _ _ (by simp) (by simp only [cF];exact fZ)),
    aE _ _ _ (by simp)]
  simp only [d3,oz,cY,mw,Kj,Nat.le_zero]
  split_ifs<;>omega
theorem Np (v:Bool) (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n) (r a:ℕ)
    (t:List Sym) (hx:Cc p x r a t) (hy: (sym y).rotate r=m6 v a t) :
    Succ x.card (aS y) (aS x) :=by
  have hc:=dj 2 v p x y hn ⟨r,a,t,hx,hy⟩
  obtain ⟨hr,ha,hs,hh,Rs,dW,dE⟩ :=hx
  apply kR x y (by omega) (by omega) (by omega) a dW (by omega)
  apply e8 x y (by omega) r a t v ha
  · simpa only [aN a ha,F,List.replicate_succ,List.replicate_zero,
      List.append_assoc] using hs
  ·simpa only [m6,bO,List.append_assoc] using hy
theorem Nq (v:Bool) (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n) (r a c:ℕ)
    (t:List Sym) (hx:wj p x r a c t) (hy: (sym y).rotate r=l7 v a c t) :
    (3≤a→Succ x.card (aS y) (aS x)) ∧ (a=1→aS y=aS x) :=by
  have hc:=dj 4 v p x y hn ⟨r,a,c,t,hx,hy⟩
  obtain ⟨hr,ha,hs,hh,Rs,dW,gN,hlast⟩ :=hx
  have hQ:=e8 x y (by omega) r a (F c++t) v ha
    (by simpa only [aN a ha,F,List.replicate_succ,List.replicate_zero,
      List.append_assoc] using hs)
    (by simpa only [l7,bO,List.append_assoc] using hy)
  constructor
  · intro K6
    exact kR x y (by omega) (by omega) (by omega) a dW (by omega) hQ
  · intro fp
    apply tc x y 0
    simpa only [fp,Nat.sub_self] using hQ
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem fM (D E A B:List Bool) (hD:ht D=0) (hE:ah E)
    (h:D++false::A=E++B) :E.length≤D.length:=by
  by_contra hle
  have hn:D.length+1≤E.length:=by omega
  have hh:=congrArg (List.take (D.length+1)) h
  rw [List.take_append_of_le_length hn] at hh
  have hd: (D++false::A).take (D.length+1) =D++ [false] :=by
    simp [List.take_append]
  rw [hd] at hh
  have hp:=hE.2 (D.length+1)
  rw [←hh,bB,hD] at hp
  simp at hp
theorem uZ (Ds Es:List (List Bool))
    (hD: ∀D∈Ds,ah D) (hE: ∀E∈Es,ah E)
    (h:xU Ds=xU Es) :Ds=Es:=by
  have hl:Ds.length=Es.length:=by
    have hh:=congrArg ht h
    rw [aa.w8 Ds hD,aa.w8 Es hE] at hh
    omega
  induction Ds generalizing Es with
  | nil=>exact (List.length_eq_zero_iff.mp (by simpa using hl.symm)).symm
  | cons D Ds ih=>
    cases Es with
    | nil=>simp at hl
    | cons E Es=>
      have hd:=hD D (by simp)
      have he:=hE E (by simp)
      have vm: ∀F∈Ds,ah F:=fun F hF=>hD F (by simp [hF])
      have Rt: ∀F∈Es,ah F:=fun F hF=>hE F (by simp [hF])
      have heq:D++xU Ds=E++xU Es:=by simpa only [aa.cb,List.cons.injEq,true_and] using h
      have UK:D=E:=by
        cases Ds with
        | nil=>
          have:Es= [] :=List.length_eq_zero_iff.mp (by simpa using hl.symm)
          simpa [this,xU] using heq
        | cons D' Ds=>
          cases Es with
          | nil=>simp at hl
          | cons E' Es=>
            have GO:=fM D E (D' ++xU Ds) (xU (E' ::Es)) hd.1 he heq
            have zL:=fM E D (E' ++xU Es) (xU (D' ::Ds)) he.1 hd heq.symm
            have hlen:D.length=E.length:=by omega
            have hh:=congrArg (List.take D.length) heq
            simpa [hlen] using hh
      subst E
      have Nr:=List.append_cancel_left heq
      exact congrArg (D:: ·) (ih Es vm Rt Nr (by simpa using hl))
theorem Ft (y:Finset (Fin n)) (hy:2*y.card<n) (c:Fin n)
    (Ds:List (List Bool)) (ax:Ds≠ []) (hD: ∀D∈Ds,ah D)
    (h: (aa.word y).rotate c.val=xU Ds) : (sym y).rotate c.val=eS Ds:=by
  obtain ⟨kp,zM⟩ :=aa.vX y hy c Ds ax hD h
  obtain ⟨Es,_,hE,h1,h0⟩ :=aa.dm y hy c kp zM
  have he:Es=Ds:=uZ Es Ds hE hD (h1.symm.trans h)
  subst Es
  apply l9
  · rw [iQ]
    exact (fA y c.val).trans h
  · rw [show dT ((sym y).rotate c.val) = (dT (sym y)).rotate c.val from
      List.map_rotate _ _ _,tP y hy,m9]
    exact h0
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
@[simp] theorem yP (L:List Sym) : (a9 L).count true=ones L:=by
  induction L with
  | nil=>rfl
  | cons a L ih=>cases a<;>simp [ih,Nat.add_comm]
@[simp] theorem nS (x:Finset (Fin n)) : (aa.word x).count true=x.card:=by
  rw [←Ce x]
  exact (yP (sym x)).trans (rW x)
theorem wm (L:List Bool) :ht L=2* (L.count true:ℤ) -L.length:=by
  induction L with
  | nil=>simp
  | cons b L ih=>cases b<;>simp [ih] <;>omega
theorem AA (y:Finset (Fin n)) (r:ℕ) (Ds:List (List Bool))
    (ax:Ds≠ []) (hD: ∀D∈Ds,ah D)
    (h: (aa.word y).rotate r=xU Ds) :2*y.card<n:=by
  have hh:=congrArg ht h
  rw [wm,aa.w8 Ds hD] at hh
  have hc: ((aa.word y).rotate r).count true=y.card:=by
    exact (List.rotate_perm (aa.word y) r).count_eq true |>.trans (nS y)
  have hl: ((aa.word y).rotate r).length=n:=by simp [aa.word]
  rw [hc,hl] at hh
  have hp:0<Ds.length:=List.length_pos_iff.mpr ax
  omega
theorem yQ (y:Finset (Fin n)) (r:ℕ)
    (Ds:List (List Bool)) (ax:Ds≠ []) (hD: ∀D∈Ds,ah D)
    (h: (aa.word y).rotate r=xU Ds) : (sym y).rotate r=eS Ds:=by
  have Ci: (aa.word y).rotate (r:Fin n).val= (aa.word y).rotate r:=by
    simpa only [Fin.val_natCast,aa.word,List.length_ofFn] using List.rotate_mod (aa.word y) r
  have Ru: (sym y).rotate (r:Fin n).val= (sym y).rotate r:=by
    simpa only [Fin.val_natCast,dq] using List.rotate_mod (sym y) r
  rw [←Ru]
  exact Ft y (AA y r Ds ax hD h) (r:Fin n) Ds ax hD (Ci.trans h)
theorem DO (L:List Bool) (hl:L.length=n) : ∃y:Finset (Fin n),aa.word y=L:=by
  classical
  let y:Finset (Fin n) :=Finset.univ.filter fun j=>L[j.val]'(by omega) =true
  refine ⟨y,?_⟩
  apply List.ext_getElem (by simp [aa.word,hl])
  intro j hj cR
  simp only [aa.word,List.getElem_ofFn,y,Finset.mem_filter,Finset.mem_univ,true_and]
  simp
theorem tU (L:List Bool) (hl:L.length=n) (r:ℕ) :
    ∃y:Finset (Fin n),(aa.word y).rotate r=L:=by
  obtain ⟨y,hy⟩ :=DO (L.rotate (n-r % n)) (by simpa using hl)
  refine ⟨y,?_⟩
  rw [hy,←List.rotate_mod _ r]
  simp only [List.length_rotate,hl]
  rw [List.rotate_rotate,Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_neZero n)))]
  simpa only [←hl] using List.rotate_length L
theorem ik (L:List Sym) (hl:L.length=n) (r c:ℕ)
    (t:List Sym) (he:L.rotate c= .free::t) (ht:aU t) :
    ∃y:Finset (Fin n),(sym y).rotate r=L:=by
  obtain ⟨y,hy⟩ :=tU (a9 L) (by simpa [a9] using hl) r
  obtain ⟨D,Ds,hd,vm,KP⟩ :=i2 t ht
  have vY: (aa.word y).rotate (r+c) =xU (D::Ds) :=by
    rw [←List.rotate_rotate,hy]
    change ((L.map fun a=>decide (a= .one)).rotate c) =_
    rw [←List.map_rotate,he]
    change a9 (.free::t) =_
    rw [eN,KP]
    simp [aa.cb]
  have hs:=yQ y (r+c) (D::Ds) (by simp) (by simpa using And.intro hd vm) vY
  refine ⟨y,List.rotate_injective c ?_⟩
  dsimp only
  rw [List.rotate_rotate,hs,he,KP,mO]
theorem ej (L:List Sym) (hl:L.length=n) (r:ℕ)
    (hg:aU L) (hf:Sym.free∈L) : ∃y:Finset (Fin n),(sym y).rotate r=L:=by
  obtain ⟨A,B,he⟩ :=List.mem_iff_append.mp hf
  subst L
  have hA:=hg.sep A B rfl
  obtain ⟨Cj,K7⟩ :=jR A (.free::B) hg hA
  exact ik _ hl r A.length (B++A)
    (by rw [List.rotate_append_length_eq];rfl)
    (af B A ((cF _).mp K7) Cj)
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
@[local simp] private theorem GQ:type_of% @af:= @af
@[local simp] private theorem GR:type_of% @au:= @au
@[local simp] private theorem GS:type_of% @aV:= @aV
@[local simp] private theorem GU:type_of% @bL:= @bL
@[local simp] private theorem GV:type_of% @aa.gI:= @aa.gI
private theorem fa:aU [.one,.zero] :=au [true,false] (bL [] dS)
private theorem gz (u:List Bool) : (dk u).length=u.length:=by simp [dk]
private theorem AD (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (hx:rT p x r u) :
    ∃y:Finset (Fin n),(sym y).rotate r=ju x u:=by
  have hu:=hx.2.1.1
  have he:3≤bw x:=by unfold bw;omega
  have hl: (ju x u).length=n:=by
    have hh:=congrArg List.length hx.2.2.1
    simp only [List.length_rotate,dq,List.length_append,gz,
      List.length_cons,List.length_nil,F,List.length_replicate] at hh
    simp only [ju,List.length_append,gz,List.length_cons,List.length_nil,
      F,List.length_replicate]
    omega
  let A:=dk u++ [.zero]
  let B:= [.free] ++F (bw x-2) ++ [.one]
  have hi:ju x u=A++ .free::B:=by simp [b7,dg,ju,A,B,List.append_assoc]
  apply ik _ hl r A.length (B++A)
  ·rw [hi,List.rotate_append_length_eq];rfl
  · have hh:B++A= [.free] ++F (bw x-2) ++dk (true:: (u++ [false])) :=by
      simp [b7,dg,A,B,List.append_assoc]
    rw [hh]
    exact (af _ _ (af _ _ aM (cw _)) (au _ (bL _ hu)))
private theorem qQ (x:Finset (Fin n)) (hn:2*x.card<n) (r a:ℕ)
    (t:List Sym) (v:Bool) (ha:1≤a)
    (hs: (sym x).rotate r=dk (bb a) ++ [.free,.free,.free] ++t) :
    ∃y:Finset (Fin n),(sym y).rotate r= [.free] ++dk (bb (a-1)) ++ [.free] ++bo v++t:=by
  have ht:aU t:=by
    have hh:=fo x hn r (dk (bb a)) (.free:: .free::t) (by simp)
      (by simpa [List.append_assoc] using hs)
    simpa using hh
  apply ej
  · have hh:=congrArg List.length hs
    simp only [List.length_rotate,dq,List.length_append,gz,
      bb,List.length_replicate,List.length_cons,List.length_nil] at hh
    have hv: (bo v).length=3:=by cases v<;>rfl
    simp only [List.length_append,gz,bb,List.length_replicate,
      List.length_cons,List.length_nil,hv]
    omega
  ·simp [ht]
  ·simp
private theorem qR (x:Finset (Fin n)) (hn:2*x.card<n) (r a c:ℕ)
    (u w:List Bool) (t:List Sym) (ha:1≤a) (hu:ah u) (hw:ah w)
    (hs: (sym x).rotate r=dk u++dk (bb a) ++F c++ [.free] ++dk w++ [.free] ++t) :
    ∃ y:Finset (Fin n),(sym y).rotate r=dk u++ [.free] ++dk (bb (a-1)) ++ [.free] ++F c++
      dk (true:: (w++ [false])) ++t:=by
  have ht:aU t:=by
    apply fo x hn r (dk u++dk (bb a) ++F c++ [.free] ++dk w) t
    ·exact (af _ _ (af _ _ (af _ _ (af _ _ (au _ hu) (au _ (aV _))) (cw _)) aM) (au _ hw))
    ·simpa only [List.append_assoc,List.singleton_append] using hs
  apply ej
  · have hh:=congrArg List.length hs
    simp only [List.length_rotate,dq,List.length_append,gz,
      bb,F,List.length_replicate,List.length_cons,List.length_nil] at hh
    simp only [List.length_append,gz,bb,F,List.length_replicate,
      List.length_cons,List.length_nil]
    omega
  ·exact (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (au _ hu) aM) (au _ (aV _))) aM) (cw _)) (au _ (bL _ hw))) ht)
  ·simp
private theorem AF (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r b:ℕ) (w:List Bool) (t:List Sym) (hx:wk p x r b w t) :
    ∃y:Finset (Fin n),(sym y).rotate r=m8 b w t:=by
  obtain ⟨hr,hb,hs,hp,hw,il,hv,jx⟩ :=hx
  have ht:aU t:=by
    apply fo x (by omega) r (dk (bb b) ++ [.one,.zero] ++ [.free] ++dk w) t
    ·exact (af _ _ (af _ _ (af _ _ (au _ (aV _)) fa) aM) (au _ hw.1))
    ·simpa [aN b hb,List.append_assoc] using hs
  have hi:m8 b w t= [.free] ++dk (bb (b-1)) ++ [.free] ++
      dk ([true,false] ++ (true:: (w++ [false]))) ++t:=by
    simp [b7,dg,m8,bO,List.append_assoc]
  rw [hi]
  apply ej
  · have hh:=congrArg List.length hs
    simp only [List.length_rotate,dq,List.length_append,List.length_cons,
      List.length_nil,O,Z,List.length_replicate,gz] at hh
    simp only [List.length_append,List.length_cons,List.length_nil,gz,
      bb,List.length_replicate]
    omega
  ·exact (af _ _ (af _ _ (af _ _ (af _ _ aM (au _ (aV _))) aM) (au _ (aa.gI (bL [] dS) (bL _ hw.1)))) ht)
  ·simp
private theorem AG (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r c b e:ℕ) (w:List Bool) (t:List Sym) (hx:tN p x r c b e w t) :
    ∃y:Finset (Fin n),(sym y).rotate r=iL c b e w t:=by
  obtain ⟨hr,hs,hp,hw,hv,hb,kr⟩ :=hx
  have ht:aU t:=by
    apply fo x (by omega) r
      ([.one,.zero] ++F c++ [.free] ++dk (bb b) ++F e++ [.free] ++dk w) t
    ·exact (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ fa (cw _)) aM) (au _ (aV _))) (cw _)) aM) (au _ hw.1))
    ·simpa [bO,List.append_assoc] using hs
  have hi:iL c b e w t= [.free,.free] ++F c++ [.free] ++dk (bb b) ++F e++
      dk (true:: (w++ [false])) ++t:=by
    simp [b7,dg,iL,bO,List.append_assoc]
  rw [hi]
  apply ej
  · have hh:=congrArg List.length hs
    simp only [List.length_rotate,dq,List.length_append,List.length_cons,
      List.length_nil,O,Z,F,List.length_replicate,gz] at hh
    simp only [List.length_append,List.length_cons,List.length_nil,gz,
      bb,F,List.length_replicate]
    omega
  ·exact (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ aM aM) (cw _)) aM) (au _ (aV _))) (cw _)) (au _ (bL _ hw.1))) ht)
  ·simp
private theorem AH (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (c b e:ℕ) (hx:yL p x r u c b e) :
    ∃y:Finset (Fin n),(sym y).rotate r=kK u c b e:=by
  obtain ⟨hr,hu,hb,hs,hp,hv,jx,kr⟩ :=hx
  have hl: (kK u c b e).length=n:=by
    have hh:=congrArg List.length hs
    simp only [List.length_rotate,dq,List.length_append,List.length_cons,
      List.length_nil,O,Z,F,List.length_replicate,gz] at hh
    simp only [kK,List.length_append,List.length_cons,List.length_nil,gz,
      O,Z,F,List.length_replicate]
    omega
  let A:=dk u++ [.one,.zero,.zero] ++F c
  let B:=dk (bb (b-1)) ++ [.free] ++F e++ [.one]
  have hi:kK u c b e=A++ .free::B:=by
    simp [b7,dg,kK,A,B,bO,List.append_assoc]
  apply ik _ hl r A.length (B++A)
  ·rw [hi,List.rotate_append_length_eq];rfl
  · have hh:B++A=dk (bb (b-1)) ++ [.free] ++F e++
        dk (true:: ((u++ [true,false]) ++ [false])) ++F c:=by
      simp [b7,dg,A,B,List.append_assoc]
    rw [hh]
    exact (af _ _ (af _ _ (af _ _ (af _ _ (au _ (aV _)) aM) (cw _)) (au _ (bL _ (aa.gI hu.1 (bL [] dS))))) (cw _))
private theorem AI (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (c e:ℕ) (hx:Cd p x r u c e) :
    ∃y:Finset (Fin n),(sym y).rotate r=kg u c e:=by
  obtain ⟨hr,hu,hs,hp,hv,h3⟩ :=hx
  have hi:kg u c e=dk u++ [.free,.free] ++F c++ [.one,.zero] ++ [.free] ++
      [.one,.zero] ++F e++ [.free] :=by simp [kg,List.append_assoc]
  rw [hi]
  apply ej
  · have hh:=congrArg List.length hs
    simp only [List.length_rotate,dq,List.length_append,List.length_cons,
      List.length_nil,F,List.length_replicate,gz] at hh
    simp only [List.length_append,List.length_cons,List.length_nil,gz,
      F,List.length_replicate]
    omega
  ·exact (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (au _ hu.1) (af _ _ aM aM)) (cw _)) fa) aM) fa) (cw _)) aM)
  ·simp
theorem gO (i:ℕ) (v:Bool) (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (hx:bd i p x) : ∃y,Rel i v p x y:=by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i<;>simp only [bd,Rel] at hx ⊢
  · obtain ⟨r,u,hx⟩ :=hx
    obtain ⟨y,hy⟩ :=AD p x hn r u hx
    exact ⟨y,r,u,hx,hy⟩
  · obtain ⟨r,a,t,hx⟩ :=hx
    obtain ⟨y,hy⟩ :=qQ x (by omega) r a t v hx.2.1
      (by simpa [aN a hx.2.1,F,List.append_assoc] using hx.2.2.1)
    refine ⟨y,r,a,t,hx,?_⟩
    simpa [m6,bO,List.append_assoc] using hy
  · obtain ⟨r,a,c,w,t,hx⟩ :=hx
    have na:=hx
    obtain ⟨_,ha,hs,_,_,_,_,hw⟩ :=hx
    obtain ⟨y,hy⟩ :=qR x (by omega) r a c [] w t ha dS hw.1
      (by simpa [aN a ha,List.append_assoc] using hs)
    refine ⟨y,r,a,c,w,t,na,?_⟩
    simpa [b7,dg,m7,bO,List.append_assoc] using hy
  · obtain ⟨r,a,c,t,hx⟩ :=hx
    obtain ⟨y,hy⟩ :=qQ x (by omega) r a (F c++t) v hx.2.1
      (by simpa [aN a hx.2.1,F,List.append_assoc] using hx.2.2.1)
    refine ⟨y,r,a,c,t,hx,?_⟩
    simpa [l7,bO,List.append_assoc] using hy
  · obtain ⟨r,u,a,c,w,t,hx⟩ :=hx
    have na:=hx
    obtain ⟨_,hu,ha,hs,_,hw,_⟩ :=hx
    obtain ⟨y,hy⟩ :=qR x (by omega) r a c u w t ha hu hw.1
      (by simpa [aN a ha,List.append_assoc] using hs)
    refine ⟨y,r,u,a,c,w,t,na,?_⟩
    simpa [b7,dg,jv,bO,List.append_assoc] using hy
  · obtain ⟨r,b,w,t,hx⟩ :=hx
    obtain ⟨y,hy⟩ :=AF p x hn r b w t hx
    exact ⟨y,r,b,w,t,hx,hy⟩
  · obtain ⟨r,c,b,e,w,t,hx⟩ :=hx
    obtain ⟨y,hy⟩ :=AG p x hn r c b e w t hx
    exact ⟨y,r,c,b,e,w,t,hx,hy⟩
  · obtain ⟨r,u,c,b,e,hx⟩ :=hx
    obtain ⟨y,hy⟩ :=AH p x hn r u c b e hx
    exact ⟨y,r,u,c,b,e,hx,hy⟩
  · obtain ⟨r,u,c,e,hx⟩ :=hx
    obtain ⟨y,hy⟩ :=AI p x hn r u c e hx
    exact ⟨y,r,u,c,e,hx,hy⟩
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
@[local simp] private theorem Iy:type_of% @af:= @af
@[local simp] private theorem Iz:type_of% @au:= @au
@[local simp] private theorem IA:type_of% @aV:= @aV
@[local simp] private theorem IB:type_of% @bL:= @bL
theorem lu (x y:Finset (Fin n)) (hx:2*x.card<n) (r:ℕ)
    (A d B w:List Bool) (C t:List Sym)
    (hA:ah A) (hd:ah d) (hB:ah B) (hw:ah w) (hC:aU C)
    (hs: (sym x).rotate r=dk A++dk (true:: (d++ [false])) ++dk B++C++ [.free] ++
      dk w++ [.free] ++t)
    (hi: (sym y).rotate r=dk A++ [.free] ++dk d++ [.free] ++dk B++C++
      dk (true:: (w++ [false])) ++t) :
    ∀ s,Q s (aa.word y) + (if s≤cv d then 1 else 0) =
      Q s (aa.word x) + (if s≤cv w then 1 else 0) :=by
  have ht:aU t:=by
    apply fo x hx r
      (dk A++dk (true:: (d++ [false])) ++dk B++C++ [.free] ++dk w) t
    ·exact (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (au _ hA) (au _ (bL _ hd))) (au _ hB)) hC) aM) (au _ hw))
    ·simpa only [List.append_assoc,List.singleton_append] using hs
  have zK:aU (dk A++dk (true:: (d++ [false])) ++dk B++C++ [.free] ++
      dk w++ [.free] ++t) :=by exact (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (au _ hA) (au _ (bL _ hd))) (au _ hB)) hC) aM) (au _ hw)) aM) ht)
  have Ez:aU (dk A++ [.free] ++dk d++ [.free] ++dk B++C++
      dk (true:: (w++ [false])) ++t) :=by exact (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (au _ hA) aM) (au _ hd)) aM) (au _ hB)) hC) (au _ (bL _ hw))) ht)
  intro s
  rw [cN y r _ hi Ez (by simp) s,cN x r _ hs zK (by simp) s]
  simp only [aE s _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (au _ hA) (au _ (bL _ hd))) (au _ hB)) hC) aM) (au _ hw)) aM),
    aE s _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (au _ hA) (au _ (bL _ hd))) (au _ hB)) hC) aM) (au _ hw)),
    aE s _ _ (af _ _ (af _ _ (af _ _ (af _ _ (au _ hA) (au _ (bL _ hd))) (au _ hB)) hC) aM),
    aE s _ _ (af _ _ (af _ _ (af _ _ (au _ hA) (au _ (bL _ hd))) (au _ hB)) hC),
    aE s _ _ (af _ _ (af _ _ (au _ hA) (au _ (bL _ hd))) (au _ hB)),
    aE s _ _ (af _ _ (au _ hA) (au _ (bL _ hd))),
    aE s _ _ (au _ hA),
    aE s _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (au _ hA) aM) (au _ hd)) aM) (au _ hB)) hC) (au _ (bL _ hw))),
    aE s _ _ (af _ _ (af _ _ (af _ _ (af _ _ (af _ _ (au _ hA) aM) (au _ hd)) aM) (au _ hB)) hC),
    aE s _ _ (af _ _ (af _ _ (af _ _ (af _ _ (au _ hA) aM) (au _ hd)) aM) (au _ hB)),
    aE s _ _ (af _ _ (af _ _ (af _ _ (au _ hA) aM) (au _ hd)) aM),
    aE s _ _ (af _ _ (af _ _ (au _ hA) aM) (au _ hd)),
    aE s _ _ (af _ _ (au _ hA) aM),
    aE s _ _ (au _ hA),cY,d3,oz]
  rw [aa.uM hd s,aa.uM hw s]
  simp only [fh d hd s,fh w hw s]
  omega
theorem yR (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r a c:ℕ) (w:List Bool) (t:List Sym) (hx:tM p x r a c w t)
    (hy: (sym y).rotate r=m7 a c w t) :
    ∀ s,Q s (aa.word y) + (if s≤a-1 then 1 else 0) =
      Q s (aa.word x) + (if s≤cv w then 1 else 0) :=by
  obtain ⟨hr,ha,hs,hp,dW,dE,hc,hw⟩ :=hx
  have hQ:=lu x y (by omega) r [] (bb (a-1)) [] w (F c) t
    dS (aV _) dS hw.1 (cw c)
    (by simpa [←ma a ha,aN a ha,b7,dg,List.append_assoc] using hs)
    (by simpa [m7,bO,b7,dg,List.append_assoc] using hy)
  simpa only [gy] using hQ
theorem qS (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (a c:ℕ) (w:List Bool) (t:List Sym)
    (hx:kJ p x r u a c w t) (hy: (sym y).rotate r=jv u a c w t) :
    ∀ s,Q s (aa.word y) + (if s≤a-1 then 1 else 0) =
      Q s (aa.word x) + (if s≤cv w then 1 else 0) :=by
  obtain ⟨hr,hu,ha,hs,hp,hw,gl⟩ :=hx
  have hQ:=lu x y (by omega) r u (bb (a-1)) [] w (F c) t
    hu (aV _) dS hw.1 (cw c)
    (by simpa [←ma a ha,aN a ha,b7,dg,List.append_assoc] using hs)
    (by simpa [jv,bO,b7,dg,List.append_assoc] using hy)
  simpa only [gy] using hQ
theorem EA (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r b:ℕ) (w:List Bool) (t:List Sym) (hx:wk p x r b w t)
    (hy: (sym y).rotate r=m8 b w t) :
    ∀ s,Q s (aa.word y) + (if s≤b-1 then 1 else 0) =
      Q s (aa.word x) + (if s≤cv w then 1 else 0) :=by
  obtain ⟨hr,hb,hs,hp,hw,gl⟩ :=hx
  have hQ:=lu x y (by omega) r [] (bb (b-1)) [true,false] w [] t
    dS (aV _) (bL [] dS) hw.1 fZ
    (by simpa [←ma b hb,aN b hb,b7,dg,List.append_assoc] using hs)
    (by simpa [m8,bO,b7,dg,List.append_assoc] using hy)
  simpa only [gy] using hQ
theorem yS (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r c b e:ℕ) (w:List Bool) (t:List Sym) (hx:tN p x r c b e w t)
    (hy: (sym y).rotate r=iL c b e w t) :
    ∀ s,Q s (aa.word y) + (if s≤0 then 1 else 0) =
      Q s (aa.word x) + (if s≤cv w then 1 else 0) :=by
  obtain ⟨hr,hs,hp,hw,gl⟩ :=hx
  have hQ:=lu x y (by omega) r [] [] [] w (F c++ [.free] ++dk (bb b) ++F e) t
    dS dS dS hw.1 (af _ _ (af _ _ (af _ _ (cw c) aM) (au _ (aV b))) (cw e))
    (by simpa [bO,b7,dg,List.append_assoc] using hs)
    (by simpa [iL,bO,b7,dg,List.append_assoc] using hy)
  have hh:cv [] =0:=gy 0
  simpa only [hh] using hQ
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem jT (x:Finset (Fin n)) (hx:2*x.card<n) (r:ℕ)
    (P:List Sym) (w:List Bool) (t:List Sym) (hP:aU P) (hw:ah w)
    (hs: (sym x).rotate r=P++ [.free] ++dk w++ [.free] ++t) :
    aU t∧ ∀s,Q s (aa.word x) =SQ s P+aa.bq s w+SQ s t:=by
  have OG:=af _ _ hP aM
  have K8:=af _ _ OG (au w hw)
  have OH:=af _ _ K8 aM
  have ht:aU t:=fo x hx r _ t K8 (by simpa [List.append_assoc] using hs)
  refine ⟨ht,?_⟩
  intro s
  rw [cN x r _ hs (af _ _ OH ht) (by simp) s]
  rw [aE _ _ _ OH,aE _ _ _ K8,aE _ _ _ OG,aE _ _ _ hP]
  simp [cY]
theorem EB (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r a c:ℕ) (w:List Bool) (t:List Sym) (hx:tM p x r a c w t) :
    aU t∧ ∀s,Q s (aa.word x) =aa.bq s w+aa.bq s (bb a) +SQ s t:=by
  obtain ⟨hr,ha,hs,hp,dW,dE,hc,hw⟩ :=hx
  obtain ⟨ht,hQ⟩ :=jT x (by omega) r (dk (bb a) ++F c) w t
    (af _ _ (au _ (aV a)) (cw c)) hw.1
    (by simpa [aN a ha,List.append_assoc] using hs)
  refine ⟨ht,fun s=> ?_⟩
  rw [hQ,aE _ _ _ (au _ (aV a))]
  simp only [cY,tT]
  omega
theorem uO (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (a c:ℕ) (w:List Bool) (t:List Sym)
    (hx:kJ p x r u a c w t) :
    aU t∧ ∀s,Q s (aa.word x) =aa.bq s w+aa.bq s u+aa.bq s (bb a) +SQ s t:=by
  obtain ⟨hr,hu,ha,hs,hp,hw,gl⟩ :=hx
  have hP:=af _ _ (au _ hu) (au _ (aV a))
  obtain ⟨ht,hQ⟩ :=jT x (by omega) r (dk u++dk (bb a) ++F c) w t
    (af _ _ hP (cw c)) hw.1
    (by simpa [aN a ha,List.append_assoc] using hs)
  refine ⟨ht,fun s=> ?_⟩
  rw [hQ,aE _ _ _ hP,aE _ _ _ (au _ hu)]
  simp only [cY,tT]
  omega
theorem EC (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r b:ℕ) (w:List Bool) (t:List Sym) (hx:wk p x r b w t) :
    aU t∧ ∀s,Q s (aa.word x) =aa.bq s w+aa.bq s (bb b) +aa.bq s (bb 1) +SQ s t:=by
  obtain ⟨hr,hb,hs,hp,hw,gl⟩ :=hx
  obtain ⟨ht,hQ⟩ :=jT x (by omega) r (dk (bb b) ++dk (bb 1)) w t
    (af _ _ (au _ (aV b)) (au _ (aV 1))) hw.1
    (by simpa only [aN b hb,show dk (bb 1) = [.one,.zero] by simp [dk,bb],
      List.append_assoc,List.cons_append,List.nil_append] using hs)
  refine ⟨ht,fun s=> ?_⟩
  rw [hQ,aE _ _ _ (au _ (aV b))]
  simp only [cY]
  omega
theorem ED (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r c b e:ℕ) (w:List Bool) (t:List Sym) (hx:tN p x r c b e w t) :
    aU t∧ ∀s,Q s (aa.word x) =aa.bq s w+aa.bq s (bb b) +aa.bq s (bb 1) +SQ s t:=by
  obtain ⟨hr,hs,hp,hw,gl⟩ :=hx
  have h1:=au (bb 1) (aV 1)
  have h2:=af _ _ h1 (cw c)
  have h3:=af _ _ h2 aM
  have h4:=af _ _ h3 (au _ (aV b))
  obtain ⟨ht,hQ⟩ :=jT x (by omega) r (dk (bb 1) ++F c++ [.free] ++dk (bb b) ++F e) w t
    (af _ _ h4 (cw e)) hw.1
    (by simpa [bO,O,Z,List.append_assoc] using hs)
  refine ⟨ht,fun s=> ?_⟩
  rw [hQ,aE _ _ _ h4,aE _ _ _ h3,aE _ _ _ h2,aE _ _ _ h1]
  simp only [cY,tT,d3,oz]
  omega
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem dH: ∀L:List Bool,(aX L).count true≤L.count true
  | [] =>by simp
  | [true] =>by simp
  | false::L=>by simpa using dH L
  | true::false::L=>by have:=dH L;simp only [qC,List.count_cons] at*;omega
  | true::true::L=>by
    have hh:=dH (true::L)
    simpa only [gq,List.count_cons,beq_self_eq_true,↓reduceIte] using Nat.add_le_add_right hh 1
theorem lk (s:ℕ) (L:List Bool) :aa.bq (s+1) L≤aa.bq s L:=by
  simpa only [aa.bq,Function.iterate_succ_apply'] using dH (aX^[s] L)
theorem jU (s:ℕ) (L:List Sym) :SQ (s+1) L≤SQ s L:=lk s _
def SG (s:ℕ) (L:List Sym) :ℕ:=SQ s L-SQ (s+1) L
@[simp] theorem Rv (s:ℕ) :SG s [] =0:=by simp [SG]
@[simp] theorem tV (s:ℕ) (L:List Sym) :SG s (.free::L) =SG s L:=by simp [SG]
theorem jy (s:ℕ) (A B:List Sym) (hA:aU A) :SG s (A++B) =SG s A+SG s B:=by
  have ha:=jU s A
  have hb:=jU s B
  simp only [SG,aE _ _ _ hA]
  omega
theorem mb (D:List Bool) (hD:ah D) (s:ℕ) :
    SG (s+1) (dk D) ≤SG s (dk D) :=by
  simp only [SG,cY,←aa.ay.B3 D hD]
  simp only [←List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro g hg hh
  simp only [decide_eq_true_eq] at hh ⊢
  omega
theorem wq (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D) (s:ℕ) :
    SG (s+1) (eS Ds) ≤SG s (eS Ds) :=by
  induction Ds with
  | nil=>simp
  | cons D Ds ih=>
    rw [mO,tV,tV,jy _ _ _ (au _ (hD D (by simp))),
      jy _ _ _ (au _ (hD D (by simp)))]
    exact Nat.add_le_add (mb D (hD D (by simp)) s)
      (ih (fun E hE=>hD E (by simp [hE])))
theorem mz (L:List Sym) (h:aU L) :Antitone (fun s=>SG s L) :=by
  apply antitone_nat_of_succ_le
  intro s
  obtain ⟨D,Ds,hd,vm,rfl⟩ :=i2 L h
  rw [jy _ _ _ (au _ hd),jy _ _ _ (au _ hd)]
  exact Nat.add_le_add (mb D hd s) (wq Ds vm s)
theorem fE (w:List Bool) (hw:Dp w) :0<aa.bq 0 w-aa.bq 1 w:=by
  have hp:=height_pos w hw
  have hh:=fh w hw.1 (cv w)
  have hn:aX^[cv w-1] w≠ [] :=by
    rcases hh.mpr le_rfl with h | h
    ·omega
    ·exact h
  have hc:0<aa.bq (cv w-1) w:=by
    have hd:=hw.1.iY (cv w-1)
    obtain ⟨u,he⟩ :=hd.shape hn
    simp [aa.bq,he]
  have hz:=eH w hw.1 (cv w) le_rfl
  have ha:Antitone (fun s=>SG s (dk w)) :=mz _ (au w hw.1)
  have he:cv w-1+1=cv w:=by omega
  have aH:0<SG (cv w-1) (dk w) :=by
    simpa only [SG,cY,he,hz,Nat.sub_zero] using hc
  have hh:=lt_of_lt_of_le aH (ha (Nat.zero_le (cv w-1)))
  simpa only [SG,cY,Nat.zero_add] using hh
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem yT (V:List ℕ) (v:ℕ) :v∈dA V↔v∈V:=by simp [dA]
theorem AJ (x:Finset (Fin n)) (hx:2*x.card<n) (d9:0<bm x)
    (v:ℕ) (hv:v∈Vl (aa.word x)) :vv x 1≤v:=by
  have he:=fI x hx 0 d9
  have hm:= (yT _ _).mpr hv
  have hp: (dA (Vl (aa.word x))).Pairwise (· ≤ ·) :=List.pairwise_mergeSort' _ _
  cases hh:dA (Vl (aa.word x)) with
  | nil=>simp [hh] at hm
  | cons a as=>
    rw [hh] at he hp hm
    simp only [List.getD_cons_zero,Nat.zero_add] at he
    rcases List.mem_cons.mp hm with rfl | hm
    ·omega
    · have hh:= (List.pairwise_cons.mp hp).1 v hm
      omega
theorem nb (x:Finset (Fin n)) (hx:2*x.card<n) (d9:0<bm x)
    (s:ℕ) (hs:s<vv x 1) :bc (aa.word x) s=bm x:=by
  rw [←i1 _ (cp x hx)]
  have hh: (Vl (aa.word x)).countP (fun v=>decide (s<v)) = (Vl (aa.word x)).length:=by
    apply List.countP_eq_length.mpr
    intro v hv
    simp only [decide_eq_true_eq]
    have:=AJ x hx d9 v hv
    omega
  simpa only [tO,bm] using hh
theorem oA (x:Finset (Fin n)) (hx:2*x.card<n) (hv:fy x) :
    bc (aa.word x) (vv x 3-1) +2=bm x:=by
  have hn:=hv.1
  have hlen: (dA (Vl (aa.word x))).length=bm x:=by simp [dA,bm]
  have h2:=fI x hx 1 (by omega)
  have h3:=fI x hx 2 (by omega)
  have hp: (dA (Vl (aa.word x))).Pairwise (· ≤ ·) :=List.pairwise_mergeSort' _ _
  have hc:=List.Perm.countP_eq (fun v=>decide (vv x 3-1<v))
    (List.mergeSort_perm (Vl (aa.word x)) (fun a b=>decide (a≤b)))
  change (dA (Vl (aa.word x))).countP _=_ at hc
  cases he:dA (Vl (aa.word x)) with
  | nil=>simp [he] at hlen;omega
  | cons a as=>
    cases as with
    | nil=>simp [he] at hlen;omega
    | cons b bs=>
      cases bs with
      | nil=>simp [he] at hlen;omega
      | cons c cs=>
        simp only [he,List.getD_cons_succ,List.getD_cons_zero] at h2 h3
        change b=vv x 2 at h2
        change c=vv x 3 at h3
        rw [he] at hp hlen hc
        have hab:a≤b:= (List.pairwise_cons.mp hp).1 b (by simp)
        have kT: ∀d∈cs,c≤d:= (List.pairwise_cons.mp
          (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1
        have kr:b<c:=by simpa [←h2,←h3] using hv.2
        have Kk:cs.countP (fun v=>decide (vv x 3-1<v)) =cs.length:=by
          apply List.countP_eq_length.mpr
          intro v hm
          have:=kT v hm
          simp only [decide_eq_true_eq]
          omega
        have K9: ¬ (vv x 3-1<a) :=by omega
        have Ck: ¬ (vv x 3-1<b) :=by omega
        have kp:vv x 3-1<c:=by omega
        simp only [List.countP_cons,K9,Ck,kp,decide_false,decide_true,
          Bool.false_eq_true,Bool.true_eq,↓reduceIte,Kk] at hc
        rw [i1 _ (cp x hx)] at hc
        simp only [List.length_cons] at hlen
        omega
theorem lv (x:Finset (Fin n)) (A B:List Sym)
    (hQ: ∀s,Q s (aa.word x) =SQ s A+SQ s B) (s:ℕ) :
    bc (aa.word x) s=SG s A+SG s B:=by
  have ha:=jU s A
  have hb:=jU s B
  simp only [bc,hQ,SG]
  omega
theorem f9 (x:Finset (Fin n)) (hx:2*x.card<n)
    (w:List Bool) (hw:Dp w) (R:List Sym) (hR:aU R)
    (hQ: ∀s,Q s (aa.word x) =aa.bq s w+SQ s R) :vv x 1≤cv w:=by
  have hg (s:ℕ) :bc (aa.word x) s=SG s (dk w) +SG s R:=
    lv x (dk w) R (by simpa only [cY] using hQ) s
  have hp:0<SG 0 (dk w) :=by simpa only [SG,cY] using fE w hw
  have d9:0<bm x:=by have:=hg 0;change 0<bc (aa.word x) 0;omega
  by_contra hh
  have xG:=nb x hx d9 (cv w) (by omega)
  have hz:SG (cv w) (dk w) =0:=by
    simp only [SG,cY,eH w hw.1 (cv w) le_rfl,Nat.zero_sub]
  have hm:=mz R hR (show 0≤cv w by omega)
  change SG (cv w) R≤SG 0 R at hm
  have h0:=hg 0
  have h1:=hg (cv w)
  change bc (aa.word x) (cv w) =bc (aa.word x) 0 at xG
  omega
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem Ns (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n) (r a c:ℕ)
    (w:List Bool) (t:List Sym) (hx:tM p x r a c w t) (hy: (sym y).rotate r=m7 a c w t) :
    fx (aS x) (aS y) :=by
  have hc:=dj 3 false p x y hn ⟨r,a,c,w,t,hx,hy⟩
  have hQ:=yR p x y hn r a c w t hx hy
  obtain ⟨ht,gP⟩ :=EB p x hn r a c w t hx
  obtain ⟨hr,ha,hs,hp,dW,dE,kT,hw⟩ :=hx
  have qM:=f9 x (by omega) w hw (dk (bb a) ++t)
    (af _ _ (au _ (aV a)) ht)
    (by intro s;rw [aE _ _ _ (au _ (aV a)),cY];
        simpa only [Nat.add_assoc] using gP s)
  apply mN x y (by omega) (by omega) (a-1) (cv w) (by omega) hQ
theorem yU (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (a c:ℕ) (w:List Bool) (t:List Sym)
    (hx:kJ p x r u a c w t) (hy: (sym y).rotate r=jv u a c w t) :
    fx (aS x) (aS y) :=by
  have hc:=dj 5 false p x y hn ⟨r,u,a,c,w,t,hx,hy⟩
  have hQ:=qS p x y hn r u a c w t hx hy
  obtain ⟨ht,gP⟩ :=uO p x hn r u a c w t hx
  obtain ⟨hr,hu,ha,hs,hp,hw,il,dW,gl⟩ :=hx
  have hR:=af _ _ (au _ hu) (au _ (aV a))
  have qM:=f9 x (by omega) w hw (dk u++dk (bb a) ++t)
    (af _ _ hR ht)
    (by intro s;rw [aE _ _ _ hR,aE _ _ _ (au _ hu),cY,cY];
        simpa only [Nat.add_assoc] using gP s)
  exact mN x y (by omega) (by omega) (a-1) (cv w) (by omega) hQ
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
@[simp] theorem Bp (s a:ℕ) :SG s (dk (bb a)) =if s<a then 1 else 0:=by
  simp only [SG,cY,mw]
  split_ifs<;>omega
theorem fb (x:Finset (Fin n)) (hx:2*x.card<n) (hv:fy x) :0<vv x 2:=by
  have hn:=hv.1
  have he:=fI x hx 1 (by omega)
  have hl:1< (dA (Vl (aa.word x))).length:=by simp [dA,bm] at*;omega
  have hm: (dA (Vl (aa.word x))).getD 1 0∈Vl (aa.word x) :=by
    apply (yT _ _).mp
    rw [List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  rw [he] at hm
  exact gM x hx _ hm
theorem eB (x:Finset (Fin n)) (hx:2*x.card<n) (hv:fy x)
    (b:ℕ) (hb:b=vv x 2) (w:List Bool) (hw:Dp w) (R:List Sym) (hR:aU R)
    (hQ: ∀s,Q s (aa.word x) =aa.bq s w+aa.bq s (bb b) +aa.bq s (bb 1) +SQ s R) :
    vv x 3≤cv w:=by
  have hp:0<b:=by rw [hb];exact fb x hx hv
  have hB:=af _ _ (au _ (aV b)) (au _ (aV 1))
  have hg (s:ℕ) :bc (aa.word x) s=
      SG s (dk w) +SG s (dk (bb b)) +SG s (dk (bb 1)) +SG s R:=by
    have hh:=lv x (dk w) (dk (bb b) ++dk (bb 1) ++R)
      (by intro s;rw [aE _ _ _ hB,aE _ _ _ (au _ (aV b))];
          simpa only [cY,Nat.add_assoc] using hQ s) s
    rw [jy _ _ _ hB,jy _ _ _ (au _ (aV b))] at hh
    simpa only [Nat.add_assoc] using hh
  by_contra b4
  let s:=vv x 3-1
  have hs:cv w≤ s:=by dsimp [s];omega
  have OF:b≤ s:=by have:=hv.2;dsimp [s];omega
  have tW:1≤ s:=by omega
  have La:SG s (dk w) =0:=by
    simp only [SG,cY,eH w hw.1 s hs,Nat.zero_sub]
  have Nt:0<SG 0 (dk w) :=by simpa only [SG,cY] using fE w hw
  have hm:=mz R hR (Nat.zero_le s)
  change SG s R≤SG 0 R at hm
  have vn:=hg 0
  have zK:=hg s
  simp only [Bp,Nat.zero_lt_one,hp,↓reduceIte] at vn
  simp only [La,Bp,show ¬s<b by omega,show ¬s<1 by omega,↓reduceIte] at zK
  have ht:=oA x hx hv
  change bc (aa.word x) s+2=bc (aa.word x) 0 at ht
  omega
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem AL (u w:List Bool) (hu:ah u) (hw:ah w) :
    cv (u++w) =max (cv u) (cv w) :=by
  have hh (s:ℕ) :aa.fH (u++w) s↔aa.fH u s∨aa.fH w s:=by
    simp only [aa.fH,aa.jn hu hw,ne_eq,List.append_eq_nil_iff,
      not_and_or]
    tauto
  have he (s:ℕ) :s≤cv (u++w) ↔s≤cv u∨s≤cv w:=by
    simpa only [fh (u++w) (aa.gI hu hw),fh u hu,fh w hw] using hh s
  have h0:= (he (cv (u++w))).mp le_rfl
  have h1:= (he (cv u)).mpr (Or.inl le_rfl)
  have h2:= (he (cv w)).mpr (Or.inr le_rfl)
  omega
theorem EE (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (c b e:ℕ) (hx:yL p x r u c b e) :
    ∀s,Q s (aa.word x) =aa.bq s u+aa.bq s (bb b) +aa.bq s (bb 1) +SQ s [] :=by
  obtain ⟨hr,hu,hb,hs,hp,gl⟩ :=hx
  let S:=dk u++dk (bb 1) ++ [.free] ++F c++dk (bb b) ++F e++ [.free]
  have hS: (sym x).rotate r=S:=by
    simpa only [S,aN b hb,show dk (bb 1) = [.one,.zero] by simp [dk,bb],
      List.append_assoc,List.cons_append,List.nil_append] using hs
  have g1:=au u hu.1
  have g2:=af _ _ g1 (au _ (aV 1))
  have g3:=af _ _ g2 aM
  have g4:=af _ _ g3 (cw c)
  have g5:=af _ _ g4 (au _ (aV b))
  have g6:=af _ _ g5 (cw e)
  have g7:aU S:=af _ _ g6 aM
  intro s
  rw [cN x r S hS g7 (by simp [S]) s]
  dsimp only [S]
  rw [aE _ _ _ g6,aE _ _ _ g5,aE _ _ _ g4,
    aE _ _ _ g3,aE _ _ _ g2,aE _ _ _ g1]
  simp only [cY,tT,d3,oz]
  omega
theorem EG (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (c b e:ℕ) (hx:yL p x r u c b e)
    (hy: (sym y).rotate r=kK u c b e) :
    ∀ s,Q s (aa.word y) + (if s≤b-1 then 1 else 0) =
      Q s (aa.word x) + (if s≤cv u then 1 else 0) :=by
  have gP:=EE p x hn r u c b e hx
  obtain ⟨hr,hu,hb,hs,hp,gl⟩ :=hx
  let A:=dk u++ [.one,.zero,.zero] ++F c++ [.free] ++dk (bb (b-1)) ++ [.free] ++F e
  let T:=dk (true:: ((u++bb 1) ++ [false])) ++F c++ [.free] ++dk (bb (b-1)) ++ [.free] ++F e
  have hi:kK u c b e=A++ [.one] :=by simp [kK,A,bO,List.append_assoc]
  have ht: [.one] ++A=T:=by simp [A,T,b7,dg,dk,bb,List.append_assoc]
  have Rw: (sym y).rotate (r+A.length) =T:=by
    rw [←List.rotate_rotate,hy,hi,List.rotate_append_length_eq,ht]
  have xH:=aa.gI hu.1 (aV 1)
  have g1:=au _ (bL _ xH)
  have g2:=af _ _ g1 (cw c)
  have g3:=af _ _ g2 aM
  have g4:=af _ _ g3 (au _ (aV (b-1)))
  have g5:=af _ _ g4 aM
  have g6:aU T:=af _ _ g5 (cw e)
  have hh:cv (u++bb 1) =cv u:=by
    rw [AL u (bb 1) hu.1 (aV 1),gy]
    have:=height_pos u hu
    omega
  intro s
  rw [cN y _ T Rw g6 (by simp [T]) s,gP s]
  dsimp only [T]
  rw [aE _ _ _ g5,aE _ _ _ g4,aE _ _ _ g3,
    aE _ _ _ g2,aE _ _ _ g1]
  simp only [cY,tT,d3,oz]
  rw [aa.uM xH s,aa.zD hu.1 (aV 1) s]
  simp only [fh _ xH s,hh,mw]
  split_ifs<;>omega
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem mc (i:ℕ) (hi:i=6∨i=7∨i=8) (p:Fin n) (x y:Finset (Fin n))
    (hn:2*x.card+3≤n) (h:Rel i false p x y) :
    rQ x.card (aS x) (aS y) :=by
  have hc:=dj i false p x y hn h
  rcases hi with rfl | rfl | rfl
  · obtain ⟨r,b,w,t,hx,hy⟩ :=h
    have hQ:=EA p x y hn r b w t hx hy
    obtain ⟨ht,gP⟩ :=EC p x hn r b w t hx
    obtain ⟨hr,hb,hs,hp,hw,il,hv,jx⟩ :=hx
    have hh:=eB x (by omega) hv b jx w hw t ht gP
    exact kD x y (by omega) (by omega) hv (b-1) (cv w) (by omega) hh hQ
  · obtain ⟨r,c,b,e,w,t,hx,hy⟩ :=h
    have hQ:=yS p x y hn r c b e w t hx hy
    obtain ⟨ht,gP⟩ :=ED p x hn r c b e w t hx
    obtain ⟨hr,hs,hp,hw,hv,jx,kr⟩ :=hx
    have hh:=eB x (by omega) hv b jx w hw t ht gP
    have hb:=fb x (by omega) hv
    exact kD x y (by omega) (by omega) hv 0 (cv w) (by omega) hh hQ
  · obtain ⟨r,u,c,b,e,hx,hy⟩ :=h
    have hQ:=EG p x y hn r u c b e hx hy
    have gP:=EE p x hn r u c b e hx
    obtain ⟨hr,hu,hb,hs,hp,hv,jx,kr⟩ :=hx
    have hh:=eB x (by omega) hv b jx u hu [] fZ gP
    exact kD x y (by omega) (by omega) hv (b-1) (cv u) (by omega) hh hQ
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
theorem jb: ∀L:List Bool,L.getLast? ≠some true→
    (aX L).count true=L.count true→L.count true=0
  | [],_,_=>by simp
  | [true],hl,_=>by simp at hl
  | false::L,hl,he=>by
    have ht:L.getLast? ≠some true:=by cases L<;>simpa using hl
    have hc: (aX L).count true=L.count true:=by simpa using he
    simpa using jb L ht hc
  | true::false::L,_,he=>by
    have hh:=dH L
    simp only [qC,List.count_cons] at he
    simp at he
    omega
  | true::true::L,hl,he=>by
    have ht: (true::L).getLast? ≠some true:=by simpa using hl
    have hc: (aX (true::L)).count true= (true::L).count true:=by
      simpa only [gq,List.count_cons,beq_self_eq_true,↓reduceIte,Nat.add_right_cancel_iff] using he
    have hh:=jb (true::L) ht hc
    simp at hh
theorem pb (L:List Bool) (h:L.count true=0) :
    L=List.replicate L.length false:=by
  induction L with
  | nil=>simp
  | cons b L ih=>
    cases b with
    | false=>
      have hz:L.count true=0:=by simpa using h
      rw [List.length_cons,List.replicate_succ,←ih hz]
    | true=>simp at h
theorem oB: ∀L:List Bool,
    ∃a,L=List.replicate a true∨ ∃t,L=List.replicate a true++false::t
  | [] => ⟨0,Or.inl (by simp)⟩
  | false::L=> ⟨0,Or.inr ⟨L,by simp⟩⟩
  | true::L=>by
    obtain ⟨a,ha | ⟨t,ht⟩⟩ :=oB L
    ·exact ⟨a+1,Or.inl (by simp [List.replicate_succ,ha])⟩
    ·exact ⟨a+1,Or.inr ⟨t,by simp [List.replicate_succ,ht]⟩⟩
theorem Cl (a:ℕ) (t:List Bool) :
    aX (List.replicate (a+1) true++false::t) =List.replicate a true++aX t:=by
  induction a with
  | zero=>simp
  | succ a ih=>
    simpa only [List.replicate_succ,List.cons_append,gq] using congrArg (true:: ·) ih
theorem u0 (w:List Bool) (hw:Dp w)
    (hp:aa.bq 0 w-aa.bq 1 w=1) :w=bb (cv w) :=by
  obtain ⟨a,ha | ⟨t,he⟩⟩ :=oB w
  · have hh:=hw.1.1
    rw [ha,wm] at hh
    simp [List.count_replicate] at hh
    have hz:a=0:=by omega
    have:w= [] :=by simpa [hz] using ha
    exact False.elim (hw.2 this)
  · have TJ:0<a:=by
      by_contra hh
      have hz:a=0:=by omega
      have ht:=hw.1.2 1
      rw [he,hz] at ht
      simp at ht
    obtain ⟨k,hk⟩ :=Nat.exists_eq_succ_of_ne_zero (by omega:a≠0)
    have Rx:w.getLast? ≠some true:=by
      obtain ⟨m,hm⟩ :=hw.1.shape hw.2
      rw [hm]
      change ((true::m) ++ [false]).getLast? ≠some true
      rw [List.getLast?_append]
      simp
    have b4:t.getLast? ≠some true:=by
      intro hh
      apply Rx
      rw [he,List.getLast?_append]
      cases t with
      | nil=>simp at hh
      | cons b t=>simpa using hh
    have Bq: (aX t).count true=t.count true:=by
      have Ju:=dH t
      change w.count true- (aX w).count true=1 at hp
      rw [he,hk,Cl] at hp
      simp only [List.count_append,List.count_replicate,beq_self_eq_true,↓reduceIte,
        List.count_cons,show (false==true) =false from rfl,Bool.false_eq_true,Nat.add_zero] at hp
      omega
    have ht:=pb t (jb t b4 Bq)
    have hlen:t.length+1=a:=by
      have hh:=hw.1.1
      rw [he,wm] at hh
      simp only [List.count_append,List.count_replicate,beq_self_eq_true,↓reduceIte,
        List.count_cons,show (false==true) =false from rfl,Bool.false_eq_true,Nat.add_zero,List.length_append,
        List.length_replicate,List.length_cons] at hh
      rw [jb t b4 Bq] at hh
      omega
    have xI:w=bb a:=by
      rw [he,ht,bb]
      congr 1
      rw [←List.replicate_succ,hlen]
    rw [xI,gy]
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem xJ (x:Finset (Fin n)) (hx:2*x.card<n) (hv:fy x)
    (v:ℕ) (hm:v∈Vl (aa.word x)) (kt:v≠vv x 1) (pE:v<vv x 3) :
    v=vv x 2:=by
  have hn:=hv.1
  have hlen: (dA (Vl (aa.word x))).length=bm x:=by simp [dA,bm]
  have h1:=fI x hx 0 (by omega)
  have h2:=fI x hx 1 (by omega)
  have h3:=fI x hx 2 (by omega)
  have hp: (dA (Vl (aa.word x))).Pairwise (· ≤ ·) :=List.pairwise_mergeSort' _ _
  have nt:= (yT _ _).mpr hm
  cases he:dA (Vl (aa.word x)) with
  | nil=>simp [he] at hlen;omega
  | cons a as=>
    cases as with
    | nil=>simp [he] at hlen;omega
    | cons b bs=>
      cases bs with
      | nil=>simp [he] at hlen;omega
      | cons c cs=>
        simp only [he,List.getD_cons_succ,List.getD_cons_zero] at h1 h2 h3
        change a=vv x 1 at h1
        change b=vv x 2 at h2
        change c=vv x 3 at h3
        rw [he] at hp nt
        have kT: ∀d∈cs,c≤d:= (List.pairwise_cons.mp
          (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1
        simp only [List.mem_cons] at nt
        rcases nt with h | h | h | h
        ·omega
        ·omega
        ·omega
        ·have:=kT v h;omega
theorem qT (x:Finset (Fin n)) (hx:2*x.card<n) (hv:fy x)
    (w:List Bool) (hw:Dp w) (R:List Sym) (hR:aU R)
    (hQ: ∀s,Q s (aa.word x) =aa.bq s w+aa.bq s (bb 1) +SQ s R)
    (b4:cv w<vv x 3) :aa.bq 0 w-aa.bq 1 w=1:=by
  have hg (s:ℕ) :bc (aa.word x) s=SG s (dk w) +SG s (dk (bb 1)) +SG s R:=by
    have hh:=lv x (dk w) (dk (bb 1) ++R)
      (by intro s;rw [aE _ _ _ (au _ (aV 1)),cY];
          simpa only [cY,Nat.add_assoc] using hQ s) s
    rw [jy _ _ _ (au _ (aV 1))] at hh
    simpa only [Nat.add_assoc] using hh
  let s:=vv x 3-1
  have hs:cv w≤ s:=by dsimp [s];omega
  have tW:1≤ s:=by have:=fb x hx hv;have:=hv.2;dsimp [s];omega
  have La:SG s (dk w) =0:=by
    simp only [SG,cY,eH w hw.1 s hs,Nat.zero_sub]
  have Nt:0<SG 0 (dk w) :=by simpa only [SG,cY] using fE w hw
  have hm:=mz R hR (Nat.zero_le s)
  change SG s R≤SG 0 R at hm
  have vn:=hg 0
  have zK:=hg s
  simp only [Bp,Nat.zero_lt_one,↓reduceIte] at vn
  simp only [La,Bp,show ¬s<1 by omega,↓reduceIte] at zK
  have ht:=oA x hx hv
  change bc (aa.word x) s+2=bc (aa.word x) 0 at ht
  have hp:SG 0 (dk w) =1:=by omega
  simpa only [SG,cY,Nat.zero_add] using hp
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem Jv (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n) (r:ℕ) (u:List Bool)
    (a c:ℕ) (w:List Bool) (t:List Sym) (hx:kJ p x r u a c w t)
    (hy: (sym y).rotate r=jv u a c w t) :
    fx (aS x) (aS y) ∧
      (a=1∧fy x∧w≠ [true,false] → rQ x.card (aS x) (aS y)) :=by
  refine ⟨yU p x y hn r u a c w t hx hy,?_⟩
  rintro ⟨fp,hv,Jw⟩
  have hc:=dj 5 false p x y hn ⟨r,u,a,c,w,t,hx,hy⟩
  have hQ:=qS p x y hn r u a c w t hx hy
  obtain ⟨ht,gP⟩ :=uO p x hn r u a c w t hx
  obtain ⟨hr,hu,ha,hs,hp,hw,il,dW,gN,qJ,wt,Fu⟩ :=hx
  have OI: ∀s,Q s (aa.word y) + (if s≤0 then 1 else 0) =
      Q s (aa.word x) + (if s≤cv w then 1 else 0) :=by
    simpa only [fp,Nat.sub_self] using hQ
  have P7:=height_pos w hw
  have Kl:cv w∈Vl (aa.word x) :=by
    obtain ⟨_,hb,_⟩ :=qO (aa.word x) (aa.word y) 0 (cv w) (by omega)
      (by simp [aa.word]) (cp x (by omega)) (cp y (by omega)) OI
    rcases hb with hb | hb
    ·omega
    ·exact List.mem_of_mem_erase hb
  have Ld:w≠bb (vv x 2) :=by
    intro he
    rcases Fu with IC | IC
    ·exact IC ⟨fp,hv,he⟩
    ·exact Jw IC.2
  have qM:vv x 3≤cv w:=by
    by_contra hh
    have xK:=qT x (by omega) hv w hw (dk u++t)
      (af _ _ (au _ hu) ht)
      (by intro s;rw [aE _ _ _ (au _ hu),cY];
          have hh:=gP s;rw [fp] at hh;omega) (by omega)
    have xI:=u0 w hw xK
    have P8:cv w≠vv x 1:=by
      intro he
      have qU:vv x 1=1:=dW.symm.trans fp
      apply Jw
      rw [xI,he,qU]
      simp [bb]
    have he:=xJ x (by omega) hv (cv w) Kl P8 (by omega)
    exact Ld (by rw [xI,he])
  have hb:=fb x (by omega) hv
  exact kD x y (by omega) (by omega) hv 0 (cv w) (by omega) qM OI
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem de (A B X Y:List Sym) (hA:Sym.free∉A) (hB:Sym.free∉B)
    (h:A++ .free::X=B++ .free::Y) :A=B∧X=Y:=by
  have hab:A=B:=by
    rcases List.append_eq_append_iff.mp h with ⟨C,h1,h2⟩ | ⟨C,h1,h2⟩
    · cases C with
      | nil=>simpa using h1.symm
      | cons c C=>
        have hc:c= .free:=by simpa using (congrArg List.head? h2).symm
        subst c
        exact False.elim (hB (by rw [h1];simp))
    · cases C with
      | nil=>simpa using h1
      | cons c C=>
        have hc:c= .free:=by simpa using (congrArg List.head? h2).symm
        subst c
        exact False.elim (hA (by rw [h1];simp))
  refine ⟨hab,?_⟩
  rw [hab] at h
  simpa using List.append_cancel_left h
theorem dX (x:Finset (Fin n)) (r:ℕ) (L:List Sym)
    (he: (sym x).rotate r=L) (j:ℕ) (hj:j<L.length) :
    bh x ((r+j:ℕ) :Fin n) =L[j] :=by
  have hl:L.length=n:=by rw [←he];simp
  have sN:j<n:=by omega
  have hr: (sym x).rotate (r:Fin n).val= (sym x).rotate r:=by
    simpa only [Fin.val_natCast,dq] using List.rotate_mod (sym x) r
  have hh:=congrArg (fun l=>l[j]?) (hr.trans he)
  rw [xE] at hh
  have EH:bh x ((r:Fin n) + ⟨j,sN⟩) =L[j] :=by
    simpa [List.getElem?_ofFn,List.getElem?_eq_getElem hj,sN] using hh
  rw [Nat.cast_add]
  have Ry: (j:Fin n) = ⟨j,sN⟩ :=by ext;simp [Nat.mod_eq_of_lt sN]
  rw [Ry]
  exact EH
def wu (x:Finset (Fin n)) (p:Fin n) (d:ℕ) :Prop:=
  bh x (p+ (d:Fin n)) = .free∧ ∀e<d,bh x (p+ (e:Fin n)) ≠ .free
def r3 (x:Finset (Fin n)) (p:Fin n) (d:ℕ) :Prop:=
  bh x (p- (d:Fin n)) = .free∧ ∀e<d,bh x (p- (e:Fin n)) ≠ .free
theorem xL (x:Finset (Fin n)) (p:Fin n) (d e:ℕ)
    (hd:wu x p d) (he:wu x p e) :d=e:=by
  by_contra hh
  rcases lt_or_gt_of_ne hh with h | h
  ·exact he.2 d h hd.1
  ·exact hd.2 e h he.1
theorem pH (x:Finset (Fin n)) (p:Fin n) (d e:ℕ)
    (hd:r3 x p d) (he:r3 x p e) :d=e:=by
  by_contra hh
  rcases lt_or_gt_of_ne hh with h | h
  ·exact he.2 d h hd.1
  ·exact hd.2 e h he.1
theorem pI (x:Finset (Fin n)) (p:Fin n) (r j:ℕ) (A B:List Sym)
    (he: (sym x).rotate r=A++ .free::B) (ha:Sym.free∉A)
    (hj:j<A.length) (hp: ((r+j:ℕ) :Fin n) =p) :wu x p (A.length-j) :=by
  have aH:p+ ((A.length-j:ℕ) :Fin n) = ((r+A.length:ℕ) :Fin n) :=by
    rw [←hp,←Nat.cast_add]
    congr 1
    omega
  constructor
  · rw [aH]
    have hh:=dX x r _ he A.length (by simp)
    simpa using hh
  · intro e dy hf
    have oy:j+e<A.length:=by omega
    have Fv:p+ (e:Fin n) = ((r+ (j+e) :ℕ) :Fin n) :=by rw [←hp];push_cast;ring
    rw [Fv] at hf
    have hh:=dX x r _ he (j+e) (by simp;omega)
    rw [List.getElem_append_left oy] at hh
    exact ha (by rw [←hf,hh];exact List.getElem_mem oy)
theorem td (x:Finset (Fin n)) (p:Fin n) (r r' :ℕ)
    (A A' B B' :List Sym) (hr:r<n) (cW:r' <n)
    (he: (sym x).rotate r=A++ .free::B) (dy: (sym x).rotate r' =A' ++ .free::B')
    (ha:Sym.free∉A) (eg:Sym.free∉A') (hl:A.length=A'.length)
    (j j' :ℕ) (hj:j<A.length) (cR:j' <A'.length)
    (hp: ((r+j:ℕ) :Fin n) =p) (bl: ((r' +j' :ℕ) :Fin n) =p) :r=r' :=by
  have hh:=xL x p _ _ (pI x p r j A B he ha hj hp)
    (pI x p r' j' A' B' dy eg cR bl)
  have oy:j=j' :=by omega
  have r4: (r:Fin n) = (r' :Fin n) :=by
    apply add_right_cancel (b:= (j:Fin n))
    simpa only [←oy,Nat.cast_add] using hp.trans bl.symm
  have hv:=congrArg Fin.val r4
  simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt cW] using hv
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem pJ (x:Finset (Fin n)) (p:Fin n) (r j:ℕ) (A B:List Sym)
    (he: (sym x).rotate r=A++ .free::B) (ha:Sym.free∉A)
    (hlast: (A++ .free::B).getLast? =some .free)
    (hj:j<A.length) (hp: ((r+j:ℕ) :Fin n) =p) :r3 x p (j+1) :=by
  have hl: (A++ .free::B).length=n:=by rw [←he];simp
  have BI:0<n:=Nat.pos_of_neZero n
  have aH:p- ((j+1:ℕ) :Fin n) = ((r+ (n-1) :ℕ) :Fin n) :=by
    calc
      p- ((j+1:ℕ) :Fin n) = (r:Fin n) -1:=by rw [←hp];push_cast;ring
      _ = (r:Fin n) + ((n-1:ℕ) :Fin n) :=by
        rw [Nat.cast_sub (by omega:1≤n)]
        simp [sub_eq_add_neg]
      _= ((r+ (n-1) :ℕ) :Fin n) :=by push_cast;rfl
  constructor
  · rw [aH,dX x r _ he (n-1) (by omega)]
    rw [List.getLast?_eq_getElem?,hl,List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  · intro e dy hf
    have oy:j-e<A.length:=by omega
    have Fv:p- (e:Fin n) = ((r+ (j-e) :ℕ) :Fin n) :=by
      rw [←hp,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega:e≤j)]
      ring
    rw [Fv] at hf
    have hh:=dX x r _ he (j-e) (by simp;omega)
    rw [List.getElem_append_left oy] at hh
    exact ha (by rw [←hf,hh];exact List.getElem_mem oy)
theorem wv (x:Finset (Fin n)) (p:Fin n) (r r' :ℕ)
    (A A' B B' :List Sym) (hr:r<n) (cW:r' <n)
    (he: (sym x).rotate r=A++ .free::B) (dy: (sym x).rotate r' =A' ++ .free::B')
    (ha:Sym.free∉A) (eg:Sym.free∉A')
    (hlast: (A++ .free::B).getLast? =some .free)
    (hlast' : (A' ++ .free::B').getLast? =some .free)
    (j j' :ℕ) (hj:j<A.length) (cR:j' <A'.length)
    (hp: ((r+j:ℕ) :Fin n) =p) (bl: ((r' +j' :ℕ) :Fin n) =p) :r=r' :=by
  have hh:=pH x p _ _ (pJ x p r j A B he ha hlast hj hp)
    (pJ x p r' j' A' B' dy eg hlast' cR bl)
  have oy:j=j' :=by omega
  have r4: (r:Fin n) = (r' :Fin n) :=by
    apply add_right_cancel (b:= (j:Fin n))
    simpa only [←oy,Nat.cast_add] using hp.trans bl.symm
  have hv:=congrArg Fin.val r4
  simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt cW] using hv
theorem da (A t:List Sym) (ht:nT t) :
    (A++ [Sym.free] ++t).getLast? =some Sym.free:=by
  rcases ht with rfl | ht
  ·rw [List.append_nil,List.getLast?_append];simp
  ·rw [List.getLast?_append,ht];simp
theorem oC (m:ℕ) :F m++ [.free] = .free::F m:=by
  change List.replicate m Sym.free++ [Sym.free] =Sym.free::List.replicate m Sym.free
  rw [←List.replicate_succ',List.replicate_succ]
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem bH (m m' :ℕ) (X Y:List Sym)
    (hX:X.head? =some .one) (hY:Y.head? =some .one)
    (he:F m++X=F m' ++Y) :m=m' ∧X=Y:=by
  induction m generalizing m' with
  | zero=>
    cases m' with
    | zero=>simpa [F] using he
    | succ m' =>
      have hh:=congrArg List.head? he
      simp [F,List.replicate_succ,hX] at hh
  | succ m ih=>
    cases m' with
    | zero=>
      have hh:=congrArg List.head? he
      simp [F,List.replicate_succ,hY] at hh
    | succ m' =>
      have hh:F m++X=F m' ++Y:=by simpa [F,List.replicate_succ] using he
      obtain ⟨hm,zN⟩ :=ih m' hh
      exact ⟨by omega,zN⟩
theorem dM (w:List Bool) (hw:Dp w) : (dk w).head? =some .one:=by
  obtain ⟨m,he⟩ :=hw.1.shape hw.2
  simp [he,dk]
theorem eI:Function.Injective dk:=by
  intro u v he
  simpa only [gL] using congrArg a9 he
theorem kU (c c' :ℕ) (w w' :List Bool) (t t' :List Sym)
    (hw:Dp w) (dG:Dp w')
    (he:F c++ [.free] ++dk w++ [.free] ++t=F c' ++ [.free] ++dk w' ++ [.free] ++t') :
    c=c' ∧w=w' ∧t=t' :=by
  have dV (D:List Bool) (hD:Dp D) (R:List Sym) :
      (dk D++ .free::R).head? =some .one:=by
    rw [List.head?_append,dM D hD];rfl
  have hh:F (c+1) ++ (dk w++ .free::t) =F (c' +1) ++ (dk w' ++ .free::t') :=by
    simpa only [F,List.replicate_succ',List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using he
  obtain ⟨hc,hr⟩ :=bH (c+1) (c' +1) _ _ (dV w hw t) (dV w' dG t') hh
  obtain ⟨hd,ht⟩ :=de (dk w) (dk w') t t' (aO w) (aO w') hr
  exact ⟨by omega,eI hd,ht⟩
theorem fB (x:Finset (Fin n)) (p:Fin n) (r r' a:ℕ) (B B' :List Sym)
    (hr:r<n) (cW:r' <n)
    (he: (sym x).rotate r=dk (bb a) ++ .free::B)
    (dy: (sym x).rotate r' =dk (bb a) ++ .free::B')
    (j j' :ℕ) (hj:j<2*a) (cR:j' <2*a)
    (hp: ((r+j:ℕ) :Fin n) =p) (bl: ((r' +j' :ℕ) :Fin n) =p) :r=r' :=by
  apply td x p r r' (dk (bb a)) (dk (bb a)) B B' hr cW he dy
    (aO _) (aO _) rfl j j' _ _ hp bl
  ·simpa [dk,bb,two_mul] using hj
  ·simpa [dk,bb,two_mul] using cR
theorem pK (x:Finset (Fin n)) (p:Fin n) (r r' :ℕ)
    (D D' :List Bool) (B B' :List Sym) (hr:r<n) (cW:r' <n)
    (he: (sym x).rotate r=dk D++ .free::B)
    (dy: (sym x).rotate r' =dk D' ++ .free::B')
    (hlast: (dk D++ .free::B).getLast? =some .free)
    (hlast' : (dk D' ++ .free::B').getLast? =some .free)
    (j j' :ℕ) (hj:j<D.length) (cR:j' <D'.length)
    (hp: ((r+j:ℕ) :Fin n) =p) (bl: ((r' +j' :ℕ) :Fin n) =p) :r=r' :=by
  exact wv x p r r' (dk D) (dk D') B B' hr cW he dy
    (aO _) (aO _) hlast hlast' j j'
    (by simpa [dk] using hj) (by simpa [dk] using cR) hp bl
theorem br (y y' :Finset (Fin n)) (r:ℕ)
    (L:List Sym) (hy: (sym y).rotate r=L) (di: (sym y').rotate r=L) :y=y' :=by
  apply sym_injective
  exact List.rotate_injective r (hy.trans di.symm)
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem b3 (c:ℕ) (L:List Sym) :F c++ .free::L= .free:: (F c++L) :=by
  simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
    congrArg (fun a=>a++L) (oC c)
theorem xM (v:Bool) (p:Fin n) (x y y' :Finset (Fin n))
    (h:Rel 2 v p x y) (h' :Rel 2 v p x y') :y=y' :=by
  obtain ⟨r,a,t,hx,hy⟩ :=h
  obtain ⟨r',a',t',cD,di⟩ :=h'
  obtain ⟨hr,ha,hs,hp,hv,dW,Lf⟩ :=hx
  obtain ⟨cW,eg,aW,bl,nB,el,Lg⟩ :=cD
  have pL:a' =a:=el.trans dW.symm
  clear el
  subst a'
  have hS: (sym x).rotate r=dk (bb a) ++ .free:: .free:: .free::t:=by
    simpa [aN a ha,F,List.append_assoc] using hs
  have eb: (sym x).rotate r' =dk (bb a) ++ .free:: .free:: .free::t' :=by
    simpa [aN a ha,F,List.append_assoc] using aW
  obtain ⟨j,iD,hj,hp⟩ :=hp
  obtain ⟨j',nc,cR,bl⟩ :=bl
  have iR:=fB x p r r' a _ _ hr cW hS eb j j' hj cR hp bl
  subst r'
  have mQ:t=t' :=by simpa using List.append_cancel_left (hS.symm.trans eb)
  subst t'
  exact br y y' r _ hy di
theorem wx (v:Bool) (p:Fin n) (x y y' :Finset (Fin n))
    (h:Rel 4 v p x y) (h' :Rel 4 v p x y') :y=y' :=by
  obtain ⟨r,a,c,t,hx,hy⟩ :=h
  obtain ⟨r',a',c',t',cD,di⟩ :=h'
  obtain ⟨hr,ha,hs,hp,hv,dW,gl⟩ :=hx
  obtain ⟨cW,eg,aW,bl,nB,el,nV⟩ :=cD
  have pL:a' =a:=el.trans dW.symm
  clear el
  subst a'
  have hS: (sym x).rotate r=dk (bb a) ++ .free:: .free:: .free:: (F c++t) :=by
    simpa only [aN a ha,F,List.replicate_succ,List.replicate_zero,
      List.append_assoc,List.cons_append,List.nil_append] using hs
  have eb: (sym x).rotate r' =dk (bb a) ++ .free:: .free:: .free:: (F c' ++t') :=by
    simpa only [aN a ha,F,List.replicate_succ,List.replicate_zero,
      List.append_assoc,List.cons_append,List.nil_append] using aW
  obtain ⟨j,iD,hj,hp⟩ :=hp
  obtain ⟨j',nc,cR,bl⟩ :=bl
  have iR:=fB x p r r' a _ _ hr cW hS eb j j' (by omega) (by omega) hp bl
  subst r'
  have mQ:F c++t=F c' ++t' :=by simpa using List.append_cancel_left (hS.symm.trans eb)
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hy,di]
  simp only [l7,List.append_assoc]
  rw [mQ]
theorem u1 (v:Bool) (p:Fin n) (x y y' :Finset (Fin n))
    (h:Rel 3 v p x y) (h' :Rel 3 v p x y') :y=y' :=by
  obtain ⟨r,a,c,w,t,hx,hy⟩ :=h
  obtain ⟨r',a',c',w',t',cD,di⟩ :=h'
  obtain ⟨hr,ha,hs,hp,dW,dE,hc,hw⟩ :=hx
  obtain ⟨cW,eg,aW,bl,el,GX,hc',dG⟩ :=cD
  have pL:a' =a:=el.trans dW.symm
  clear el
  subst a'
  have vo: (sym x).rotate r=dk (bb a) ++F c++ [.free] ++dk w++ [.free] ++t:=by
    simpa only [aN a ha,List.append_assoc] using hs
  have tX: (sym x).rotate r' =dk (bb a) ++F c' ++ [.free] ++dk w' ++ [.free] ++t' :=by
    simpa only [aN a ha,List.append_assoc] using aW
  have hS: (sym x).rotate r=dk (bb a) ++ .free:: (F c++dk w++ .free::t) :=by
    simpa [List.append_assoc,b3] using vo
  have eb: (sym x).rotate r' =dk (bb a) ++ .free:: (F c' ++dk w' ++ .free::t') :=by
    simpa [List.append_assoc,b3] using tX
  obtain ⟨j,iD,hj,hp⟩ :=hp
  obtain ⟨j',nc,cR,bl⟩ :=bl
  have iR:=fB x p r r' a _ _ hr cW hS eb j j' hj cR hp bl
  subst r'
  have he:dk (bb a) ++ (F c++ [.free] ++dk w++ [.free] ++t) =
      dk (bb a) ++ (F c' ++ [.free] ++dk w' ++ [.free] ++t') :=by
    simpa only [List.append_assoc] using vo.symm.trans tX
  obtain ⟨tY,sO,mQ⟩ :=kU c c' w w' t t' hw dG (List.append_cancel_left he)
  subst c';subst w';subst t'
  exact br y y' r _ hy di
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem wy (v:Bool) (p:Fin n) (x y y' :Finset (Fin n))
    (h:Rel 5 v p x y) (h' :Rel 5 v p x y') :y=y' :=by
  obtain ⟨r,u,a,c,w,t,hx,hy⟩ :=h
  obtain ⟨r',u',a',c',w',t',cD,di⟩ :=h'
  obtain ⟨hr,hu,ha,hs,hp,hw,il,dW,gl⟩ :=hx
  obtain ⟨cW,mR,eg,aW,bl,dG,Cm,el,nV⟩ :=cD
  have pL:a' =a:=el.trans dW.symm
  clear el
  subst a'
  have vo: (sym x).rotate r=dk (u++bb a) ++F c++ [.free] ++dk w++ [.free] ++t:=by
    simpa only [b7,aN a ha,List.append_assoc] using hs
  have tX: (sym x).rotate r' =dk (u' ++bb a) ++F c' ++ [.free] ++dk w' ++ [.free] ++t' :=by
    simpa only [b7,aN a ha,List.append_assoc] using aW
  have hS: (sym x).rotate r=dk (u++bb a) ++ .free:: (F c++dk w++ .free::t) :=by
    simpa [List.append_assoc,b3] using vo
  have eb: (sym x).rotate r' =dk (u' ++bb a) ++ .free:: (F c' ++dk w' ++ .free::t') :=by
    simpa [List.append_assoc,b3] using tX
  have hlast: (dk (u++bb a) ++ .free:: (F c++dk w++ .free::t)).getLast? =some .free:=by
    rw [←hS,vo]
    exact da (dk (u++bb a) ++F c++ [.free] ++dk w) t il
  have hlast' : (dk (u' ++bb a) ++ .free:: (F c' ++dk w' ++ .free::t')).getLast? =some .free:=by
    rw [←eb,tX]
    exact da (dk (u' ++bb a) ++F c' ++ [.free] ++dk w') t' Cm
  obtain ⟨j,iD,hj,hp⟩ :=hp
  obtain ⟨j',nc,cR,bl⟩ :=bl
  have iR:=pK x p r r' (u++bb a) (u' ++bb a) _ _ hr cW hS eb
    hlast hlast' j j' (by simp [bb];omega) (by simp [bb];omega) hp bl
  subst r'
  obtain ⟨hD,_⟩ :=de _ _ _ _ (aO _) (aO _) (hS.symm.trans eb)
  have EI:u=u' :=List.append_cancel_right (eI hD)
  subst u'
  have he:dk (u++bb a) ++ (F c++ [.free] ++dk w++ [.free] ++t) =
      dk (u++bb a) ++ (F c' ++ [.free] ++dk w' ++ [.free] ++t') :=by
    simpa only [List.append_assoc] using vo.symm.trans tX
  obtain ⟨tY,sO,mQ⟩ :=kU c c' w w' t t' hw dG (List.append_cancel_left he)
  subst c';subst w';subst t'
  exact br y y' r _ hy di
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem fj (p:Fin n) (r r' j:ℕ) (hr:r<n) (cW:r' <n)
    (hp:gK p r j (j+1)) (bl:gK p r' j (j+1)) :r=r' :=by
  obtain ⟨s,pM,tW,hs⟩ :=hp
  obtain ⟨s',TZ,Cn,aW⟩ :=bl
  have Rz:s=j:=by omega
  have Qa:s' =j:=by omega
  have hh: (r:Fin n) = (r' :Fin n) :=by
    apply add_right_cancel (b:= (j:Fin n))
    simpa only [Rz,Qa,Nat.cast_add] using hs.trans aW.symm
  have hv:=congrArg Fin.val hh
  simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt cW] using hv
theorem xN (v:Bool) (p:Fin n) (x y y' :Finset (Fin n))
    (h:Rel 6 v p x y) (h' :Rel 6 v p x y') :y=y' :=by
  obtain ⟨r,b,w,t,hx,hy⟩ :=h
  obtain ⟨r',b',w',t',cD,di⟩ :=h'
  obtain ⟨hr,hb,hs,hp,hw,il,hv,jx⟩ :=hx
  obtain ⟨cW,dZ,aW,bl,dG,Cm,nB,lx⟩ :=cD
  have xO:b' =b:=lx.trans jx.symm
  clear lx
  subst b'
  have iR:=fj p r r' (2*b) hr cW hp bl
  subst r'
  have he:dk w++ .free::t=dk w' ++ .free::t' :=by
    have hh:=hs.symm.trans aW
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hh
    simpa only [List.cons.injEq,true_and,List.append_cancel_left_eq] using hh
  obtain ⟨sO,mQ⟩ :=de _ _ _ _ (aO _) (aO _) he
  have Qb:=eI sO
  subst w';subst t'
  exact br y y' r _ hy di
theorem u2 (v:Bool) (p:Fin n) (x y y' :Finset (Fin n)) (hn:2*x.card+3≤n)
    (h:Rel 7 v p x y) (h' :Rel 7 v p x y') :y=y' :=by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ :=h
  obtain ⟨r',c',b',e',w',t',cD,di⟩ :=h'
  obtain ⟨hr,hs,hp,hw,hv,jx,gl⟩ :=hx
  obtain ⟨cW,aW,bl,dG,nB,lx,nV⟩ :=cD
  have xO:b' =b:=lx.trans jx.symm
  clear lx
  subst b'
  have iR:=fj p r r' 0 hr cW hp bl
  subst r'
  have Jx:0<b:=by rw [jx];exact fb x (by omega) hv
  have EJ:Dp (bb b) := ⟨aV b,by simpa only [ne_eq,kS] using Nat.ne_of_gt Jx⟩
  have dV (D:List Bool) (hD:Dp D) (T:List Sym) : (dk D++T).head? =some .one:=by
    rw [List.head?_append,dM D hD];rfl
  have he:F (c+1) ++ (dk (bb b) ++F (e+1) ++dk w++ .free::t) =
      F (c' +1) ++ (dk (bb b) ++F (e' +1) ++dk w' ++ .free::t') :=by
    have hh:=hs.symm.trans aW
    simp only [List.cons_append,List.nil_append,List.cons.injEq,true_and] at hh
    simpa only [F,List.replicate_succ',bO,List.append_assoc,List.cons_append,List.nil_append] using hh
  obtain ⟨tY,hh⟩ :=bH (c+1) (c' +1) _ _
    (by simpa only [List.append_assoc] using dV (bb b) EJ (F (e+1) ++dk w++ .free::t))
    (by simpa only [List.append_assoc] using dV (bb b) EJ (F (e' +1) ++dk w' ++ .free::t')) he
  have hc:c=c' :=by omega
  have RA:F (e+1) ++ (dk w++ .free::t) =F (e' +1) ++ (dk w' ++ .free::t') :=by
    apply List.append_cancel_left (as:=dk (bb b))
    simpa only [List.append_assoc] using hh
  obtain ⟨GY,RB⟩ :=bH (e+1) (e' +1) _ _ (dV w hw _) (dV w' dG _) RA
  have T0:e=e' :=by omega
  obtain ⟨sO,mQ⟩ :=de _ _ _ _ (aO _) (aO _) RB
  have Qb:=eI sO
  subst c';subst e';subst w';subst t'
  exact br y y' r _ hy di
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem tZ (x:Finset (Fin n)) (p:Fin n) (r r' :ℕ) (u u' :List Bool) (B B' :List Sym)
    (hr:r<n) (cW:r' <n)
    (he: (sym x).rotate r=dk (u++ [true,false]) ++Sym.free::B)
    (dy: (sym x).rotate r' =dk (u' ++ [true,false]) ++Sym.free::B')
    (hlast: (dk (u++ [true,false]) ++Sym.free::B).getLast? =some Sym.free)
    (hlast' : (dk (u' ++ [true,false]) ++Sym.free::B').getLast? =some Sym.free)
    (hp:gK p r u.length (u.length+1)) (bl:gK p r' u'.length (u'.length+1)) :
    r=r' ∧u=u' ∧B=B' :=by
  obtain ⟨j,iD,hj,hp⟩ :=hp
  obtain ⟨j',nc,cR,bl⟩ :=bl
  have iR:=pK x p r r' _ _ B B' hr cW he dy hlast hlast' j j'
    (by simp;omega) (by simp;omega) hp bl
  subst r'
  obtain ⟨hD,hB⟩ :=de _ _ _ _ (aO _) (aO _) (he.symm.trans dy)
  exact ⟨rfl,List.append_cancel_right (eI hD),hB⟩
theorem u3 (v:Bool) (p:Fin n) (x y y' :Finset (Fin n))
    (h:Rel 8 v p x y) (h' :Rel 8 v p x y') :y=y' :=by
  obtain ⟨r,u,c,b,e,hx,hy⟩ :=h
  obtain ⟨r',u',c',b',e',cD,di⟩ :=h'
  obtain ⟨hr,hu,hb,hs,hp,hv,jx,gl⟩ :=hx
  obtain ⟨cW,mR,dZ,aW,bl,nB,lx,nV⟩ :=cD
  have xO:b' =b:=lx.trans jx.symm
  clear lx
  subst b'
  have hS: (sym x).rotate r=dk (u++ [true,false]) ++Sym.free:: (F c++dk (bb b) ++F e++ [Sym.free]) :=by
    simpa [b7,dg,aN b hb,List.append_assoc] using hs
  have eb: (sym x).rotate r' =dk (u' ++ [true,false]) ++Sym.free:: (F c' ++dk (bb b) ++F e' ++ [Sym.free]) :=by
    simpa [b7,dg,aN b hb,List.append_assoc] using aW
  have hlast: (dk (u++ [true,false]) ++Sym.free:: (F c++dk (bb b) ++F e++ [Sym.free])).getLast? =some Sym.free:=by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
      da (dk (u++ [true,false]) ++ [Sym.free] ++F c++dk (bb b) ++F e) [] (Or.inl rfl)
  have hlast' : (dk (u' ++ [true,false]) ++Sym.free:: (F c' ++dk (bb b) ++F e' ++ [Sym.free])).getLast? =some Sym.free:=by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
      da (dk (u' ++ [true,false]) ++ [Sym.free] ++F c' ++dk (bb b) ++F e') [] (Or.inl rfl)
  obtain ⟨iR,EI,he⟩ :=tZ x p r r' u u' _ _ hr cW hS eb hlast hlast' hp bl
  subst r';subst u'
  have EJ:Dp (bb b) := ⟨aV b,by simp only [ne_eq,kS];omega⟩
  have dV (e:ℕ) : (dk (bb b) ++ (F e++ [Sym.free])).head? =some Sym.one:=by
    rw [List.head?_append,dM (bb b) EJ];rfl
  have dy:F c++ (dk (bb b) ++ (F e++ [Sym.free])) =F c' ++ (dk (bb b) ++ (F e' ++ [Sym.free])) :=by
    simpa only [List.append_assoc] using he
  obtain ⟨tY,het⟩ :=bH c c' _ _ (dV e) (dV e') dy
  have GY:e=e' :=by
    have hh:=congrArg List.length het
    simp only [List.length_append,F,List.length_replicate,List.length_cons,List.length_nil] at hh
    omega
  subst c';subst e'
  exact br y y' r _ hy di
theorem r5 (c:ℕ) :F c++F 3=Sym.free::F (c+2) :=by
  change List.replicate c Sym.free++List.replicate 3 Sym.free=Sym.free::List.replicate (c+2) Sym.free
  rw [←List.replicate_add,show c+3= (c+2) +1 by omega,List.replicate_succ]
theorem wz (v:Bool) (p:Fin n) (x y y' :Finset (Fin n))
    (h:Rel 9 v p x y) (h' :Rel 9 v p x y') :y=y' :=by
  obtain ⟨r,u,c,e,hx,hy⟩ :=h
  obtain ⟨r',u',c',e',cD,di⟩ :=h'
  obtain ⟨hr,hu,hs,hp,gl⟩ :=hx
  obtain ⟨cW,mR,aW,bl,nV⟩ :=cD
  have vo: (sym x).rotate r=dk (u++ [true,false]) ++ (F c++F 3) ++ [Sym.one,Sym.zero] ++F e++ [Sym.free] :=by
    simpa [b7,dg,List.append_assoc] using hs
  have tX: (sym x).rotate r' =dk (u' ++ [true,false]) ++ (F c' ++F 3) ++ [Sym.one,Sym.zero] ++F e' ++ [Sym.free] :=by
    simpa [b7,dg,List.append_assoc] using aW
  have hS: (sym x).rotate r=dk (u++ [true,false]) ++Sym.free:: (F (c+2) ++ [Sym.one,Sym.zero] ++F e++ [Sym.free]) :=by
    simpa only [r5,List.append_assoc,List.cons_append] using vo
  have eb: (sym x).rotate r' =dk (u' ++ [true,false]) ++Sym.free:: (F (c' +2) ++ [Sym.one,Sym.zero] ++F e' ++ [Sym.free]) :=by
    simpa only [r5,List.append_assoc,List.cons_append] using tX
  have hlast: (dk (u++ [true,false]) ++Sym.free:: (F (c+2) ++ [Sym.one,Sym.zero] ++F e++ [Sym.free])).getLast? =some Sym.free:=by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
      da (dk (u++ [true,false]) ++ [Sym.free] ++F (c+2) ++ [Sym.one,Sym.zero] ++F e) [] (Or.inl rfl)
  have hlast' : (dk (u' ++ [true,false]) ++Sym.free:: (F (c' +2) ++ [Sym.one,Sym.zero] ++F e' ++ [Sym.free])).getLast? =some Sym.free:=by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using
      da (dk (u' ++ [true,false]) ++ [Sym.free] ++F (c' +2) ++ [Sym.one,Sym.zero] ++F e') [] (Or.inl rfl)
  obtain ⟨iR,EI,he⟩ :=tZ x p r r' u u' _ _ hr cW hS eb hlast hlast' hp bl
  subst r';subst u'
  have dy:F (c+2) ++ (Sym.one::Sym.zero:: (F e++ [Sym.free])) =
      F (c' +2) ++ (Sym.one::Sym.zero:: (F e' ++ [Sym.free])) :=by
    simpa [List.append_assoc] using he
  obtain ⟨tY,het⟩ :=bH (c+2) (c' +2) _ _ rfl rfl dy
  have Qc:c=c' :=by omega
  have GY:e=e' :=by
    have hh:=congrArg List.length het
    simp only [List.length_append,F,List.length_replicate,List.length_cons,List.length_nil] at hh
    omega
  subst c';subst e'
  exact br y y' r _ hy di
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem DP (i:ℕ) (v:Bool) (p:Fin n) (x y y' :Finset (Fin n))
    (hn:2*x.card+3≤n) (h:Rel i v p x y) (h' :Rel i v p x y') :y=y' :=by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i<;>simp only [Rel] at h h'
  ·exact xB v p x y y' hn h h'
  ·exact xM v p x y y' h h'
  ·exact u1 v p x y y' h h'
  ·exact wx v p x y y' h h'
  ·exact wy v p x y y' h h'
  ·exact xN v p x y y' h h'
  ·exact u2 v p x y y' hn h h'
  ·exact u3 v p x y y' h h'
  ·exact wz v p x y y' h h'
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem oF (x:Finset (Fin n)) (p:Fin n) (r j:ℕ) (A B:List Sym)
    (he: (sym x).rotate r=Sym.free:: (A++Sym.free::B)) (ha:Sym.free∉A)
    (hj:j≤A.length) (hp: ((r+j:ℕ) :Fin n) =p) :r3 x p j:=by
  constructor
  · have aH:p- (j:Fin n) = (r:Fin n) :=by rw [←hp,Nat.cast_add];simp
    rw [aH]
    have hh:=dX x r _ he 0 (by simp)
    simpa using hh
  · intro e UL hf
    have aH:p- (e:Fin n) = ((r+ (j-e) :ℕ) :Fin n) :=by
      rw [←hp,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega:e≤j)]
      ring
    rw [aH] at hf
    have hk:j-e-1<A.length:=by omega
    have hh:=dX x r _ he ((j-e-1) +1) (by simp;omega)
    simp only [List.getElem_cons_succ,List.getElem_append_left hk] at hh
    have hi:r+ (j-e-1+1) =r+ (j-e) :=by omega
    rw [hi] at hh
    have hm: (A[j-e-1]'hk) ∈A:=List.getElem_mem hk
    have heq:=hh
    exact ha (by rw [←heq,hf] at hm;exact hm)
theorem te (x:Finset (Fin n)) (p:Fin n) (r r' :ℕ)
    (A A' B B' :List Sym) (hr:r<n) (cW:r' <n)
    (he: (sym x).rotate r=Sym.free:: (A++Sym.free::B))
    (dy: (sym x).rotate r' =Sym.free:: (A' ++Sym.free::B'))
    (ha:Sym.free∉A) (eg:Sym.free∉A')
    (j j' :ℕ) (hj:j≤A.length) (cR:j' ≤A'.length)
    (hp: ((r+j:ℕ) :Fin n) =p) (bl: ((r' +j' :ℕ) :Fin n) =p) :
    r=r' ∧A=A' ∧B=B' :=by
  have oy:=pH x p j j' (oF x p r j A B he ha hj hp)
    (oF x p r' j' A' B' dy eg cR bl)
  have Nv: (r:Fin n) = (r' :Fin n) :=by
    apply add_right_cancel (b:= (j:Fin n))
    simpa only [←oy,Nat.cast_add] using hp.trans bl.symm
  have iR:r=r' :=by
    have hh:=congrArg Fin.val Nv
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt cW] using hh
  subst r'
  refine ⟨rfl,?_⟩
  apply de A A' B B' ha eg
  simpa using he.symm.trans dy
theorem gA (u u' :List Bool) (t t' :List Sym) (hu:ah u) (mR:ah u')
    (he:Sym.one:: (dk u++Sym.zero::t) =Sym.one:: (dk u' ++Sym.zero::t')) :
    u=u' ∧t=t' :=by
  have hh:=congrArg a9 he
  simp only [eN,eG,gL] at hh
  have hb:u++false::a9 t=u' ++false::a9 t' :=by simpa using hh
  have GO:=fM u u' (a9 t) (false::a9 t') hu.1 mR hb
  have zL:=fM u' u (a9 t') (false::a9 t) mR.1 hu hb.symm
  have hl:u.length=u'.length:=by omega
  have EI:u=u' :=by
    have hh:=congrArg (List.take u.length) hb
    simpa [hl] using hh
  subst u'
  exact ⟨rfl,by simpa using he⟩
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem jz (y:Finset (Fin n)) (p:Fin n) (r r' a a' :ℕ) (B B' :List Sym)
    (hr:r<n) (cW:r' <n) (ha:1≤a) (eg:1≤a')
    (he: (sym y).rotate r=Sym.free:: (dk (bb (a-1)) ++Sym.free::B))
    (dy: (sym y).rotate r' =Sym.free:: (dk (bb (a'-1)) ++Sym.free::B'))
    (j j' :ℕ) (hj:j≤2* (a-1)) (cR:j' ≤2* (a'-1))
    (hp: ((r+j:ℕ) :Fin n) =p) (bl: ((r'+j' :ℕ) :Fin n) =p) :
    r=r' ∧a=a' ∧B=B' :=by
  obtain ⟨iR,hA,hB⟩ :=te y p r r' _ _ B B' hr cW he dy
    (aO _) (aO _) j j'
    (by simpa [dk,bb,two_mul] using hj) (by simpa [dk,bb,two_mul] using cR) hp bl
  have hh:=congrArg List.length hA
  simp only [dk,bb,List.length_map,List.length_append,List.length_replicate] at hh
  exact ⟨iR,by omega,hB⟩
theorem od (p:Fin n) (r j d:ℕ) (hd:d≤j) (hp: ((r+j:ℕ) :Fin n) =p) :
    ((r+(j-d) :ℕ) :Fin n) =p- (d:Fin n) :=by
  rw [←hp,Nat.cast_add,Nat.cast_add,Nat.cast_sub hd]
  ring
theorem oG (v v' :Bool) (t t' :List Sym)
    (he:bo v++t=bo v' ++t') :t=t' :=by
  cases v<;>cases v' <;>simpa [bo] using he
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem Co (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (h:Rel 2 v p x y) (h' :Rel 2 v' p x' y) :x=x' :=by
  obtain ⟨r,a,t,hx,hy⟩ :=h
  obtain ⟨r',a',t',cD,di⟩ :=h'
  obtain ⟨hr,ha,hs,hp,hv,dW,Lf⟩ :=hx
  obtain ⟨cW,eg,aW,bl,nB,el,Lg⟩ :=cD
  obtain ⟨j,iD,hj,hp⟩ :=hp
  obtain ⟨j',nc,cR,bl⟩ :=bl
  have hS: (sym y).rotate r=Sym.free:: (dk (bb (a-1)) ++Sym.free:: (bo v++t)) :=by
    simpa [m6,bO,List.append_assoc] using hy
  have eb: (sym y).rotate r' =Sym.free:: (dk (bb (a'-1)) ++Sym.free:: (bo v' ++t')) :=by
    simpa [m6,bO,List.append_assoc] using di
  obtain ⟨iR,pL,ht⟩ :=jz y (p-1) r r' a a' _ _ hr cW ha eg hS eb
    (j-1) (j'-1) (by omega) (by omega) (od p r j 1 (by omega) hp) (od p r' j' 1 (by omega) bl)
  have mQ:=oG v v' t t' ht
  clear el;subst a';subst r';subst t'
  exact br x x' r _ hs aW
theorem yV (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (h:Rel 3 v p x y) (h' :Rel 3 v' p x' y) :x=x' :=by
  obtain ⟨r,a,c,w,t,hx,hy⟩ :=h
  obtain ⟨r',a',c',w',t',cD,di⟩ :=h'
  obtain ⟨hr,ha,hs,hp,dW,Lf,hc,hw⟩ :=hx
  obtain ⟨cW,eg,aW,bl,el,Lg,hc',dG⟩ :=cD
  obtain ⟨j,iD,hj,hp⟩ :=hp
  obtain ⟨j',nc,cR,bl⟩ :=bl
  have hS: (sym y).rotate r=Sym.free:: (dk (bb (a-1)) ++Sym.free:: (F c++Sym.one:: (dk w++Sym.zero::t))) :=by
    simpa [m7,bO,List.append_assoc] using hy
  have eb: (sym y).rotate r' =Sym.free:: (dk (bb (a'-1)) ++Sym.free:: (F c' ++Sym.one:: (dk w' ++Sym.zero::t'))) :=by
    simpa [m7,bO,List.append_assoc] using di
  obtain ⟨iR,pL,ht⟩ :=jz y (p-1) r r' a a' _ _ hr cW ha eg hS eb
    (j-1) (j'-1) (by omega) (by omega) (od p r j 1 (by omega) hp) (od p r' j' 1 (by omega) bl)
  obtain ⟨tY,GZ⟩ :=bH c c' _ _ rfl rfl ht
  obtain ⟨sO,mQ⟩ :=gA w w' t t' hw.1 dG.1 GZ
  clear el;subst a';subst r';subst c';subst w';subst t'
  exact br x x' r _ hs aW
theorem AM (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (h:Rel 4 v p x y) (h' :Rel 4 v' p x' y) :x=x' :=by
  obtain ⟨r,a,c,t,hx,hy⟩ :=h
  obtain ⟨r',a',c',t',cD,di⟩ :=h'
  obtain ⟨hr,ha,hs,hp,hv,dW,gl⟩ :=hx
  obtain ⟨cW,eg,aW,bl,nB,el,nV⟩ :=cD
  obtain ⟨j,iD,hj,hp⟩ :=hp
  obtain ⟨j',nc,cR,bl⟩ :=bl
  have hS: (sym y).rotate r=Sym.free:: (dk (bb (a-1)) ++Sym.free:: (bo v++ (F c++t))) :=by
    simpa [l7,bO,List.append_assoc] using hy
  have eb: (sym y).rotate r' =Sym.free:: (dk (bb (a'-1)) ++Sym.free:: (bo v' ++ (F c' ++t'))) :=by
    simpa [l7,bO,List.append_assoc] using di
  obtain ⟨iR,pL,ht⟩ :=jz y p r r' a a' _ _ hr cW ha eg hS eb
    j j' (by omega) (by omega) hp bl
  have mQ:=oG v v' _ _ ht
  clear el;subst a';subst r'
  apply sym_injective
  apply List.rotate_injective r
  dsimp only
  rw [hs,aW]
  simp only [List.append_assoc]
  rw [mQ]
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem bx (x:Finset (Fin n)) (r:ℕ) (A B:List Sym)
    (he: (sym x).rotate r=A++B) :
    (sym x).rotate ((r+A.length) % n) =B++A:=by
  have hm:=List.rotate_mod (sym x) (r+A.length)
  simp only [dq] at hm
  rw [hm,←List.rotate_rotate,he,List.rotate_append_length_eq]
theorem f3 (z:ℕ) : ((z % n:ℕ) :Fin n) = (z:Fin n) :=by
  ext
  simp
theorem b8 (u:List Bool) : (dk u).length=u.length:=by simp [dk]
theorem AN (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (h:Rel 5 v p x y) (h' :Rel 5 v' p x' y) :x=x' :=by
  obtain ⟨r,u,a,c,w,t,hx,hy⟩ :=h
  obtain ⟨r',u',a',c',w',t',cD,di⟩ :=h'
  obtain ⟨hr,hu,ha,hs,hp,hw,ht,dW,gl⟩ :=hx
  obtain ⟨cW,mR,eg,aW,bl,dG,mF,el,nV⟩ :=cD
  let q:= (r+u.length) % n
  let q' := (r' +u'.length) % n
  let T:=t++dk u
  let T' :=t' ++dk u'
  have hq:q<n:=Nat.mod_lt _ (Nat.pos_of_neZero n)
  have jc:q' <n:=Nat.mod_lt _ (Nat.pos_of_neZero n)
  have hS: (sym y).rotate q=Sym.free:: (dk (bb (a-1)) ++Sym.free:: (F c++Sym.one:: (dk w++Sym.zero::T))) :=by
    have hh:=bx y r (dk u) _ (by simpa only [jv,List.append_assoc] using hy)
    simpa [q,T,bO,b8,List.append_assoc] using hh
  have eb: (sym y).rotate q' =Sym.free:: (dk (bb (a'-1)) ++Sym.free:: (F c' ++Sym.one:: (dk w' ++Sym.zero::T'))) :=by
    have hh:=bx y r' (dk u') _ (by simpa only [jv,List.append_assoc] using di)
    simpa [q',T',bO,b8,List.append_assoc] using hh
  obtain ⟨j,iD,hj,hp⟩ :=hp
  obtain ⟨j',nc,cR,bl⟩ :=bl
  have hpq: ((q+ (j-u.length) :ℕ) :Fin n) =p:=by
    rw [←hp]
    simp only [q,Nat.cast_add,f3]
    rw [Nat.cast_sub iD]
    ring
  have yW: ((q' + (j'-u'.length) :ℕ) :Fin n) =p:=by
    rw [←bl]
    simp only [q',Nat.cast_add,f3]
    rw [Nat.cast_sub nc]
    ring
  obtain ⟨OJ,pL,hB⟩ :=jz y p q q' a a' _ _ hq jc ha eg hS eb
    (j-u.length) (j'-u'.length) (by omega) (by omega) hpq yW
  obtain ⟨tY,GZ⟩ :=bH c c' _ _ rfl rfl hB
  obtain ⟨sO,RD⟩ :=gA w w' T T' hw.1 dG.1 GZ
  have hX: (sym x).rotate q=dk (bb a) ++F c++Sym.free:: (dk w++Sym.free::T) :=by
    have hh:=bx x r (dk u) _ (by simpa only [List.append_assoc] using hs)
    simpa [q,T,aN a ha,b8,List.append_assoc] using hh
  have RF: (sym x').rotate q' =dk (bb a') ++F c' ++Sym.free:: (dk w' ++Sym.free::T') :=by
    have hh:=bx x' r' (dk u') _ (by simpa only [List.append_assoc] using aW)
    simpa [q',T',aN a' eg,b8,List.append_assoc] using hh
  apply sym_injective
  apply List.rotate_injective q
  dsimp only
  rw [hX,OJ,RF,pL,tY,sO,RD]
theorem Cp (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (h:Rel 6 v p x y) (h' :Rel 6 v' p x' y) :x=x' :=by
  obtain ⟨r,b,w,t,hx,hy⟩ :=h
  obtain ⟨r',b',w',t',cD,di⟩ :=h'
  obtain ⟨hr,hb,hs,hp,hw,gl⟩ :=hx
  obtain ⟨cW,dZ,aW,bl,dG,nV⟩ :=cD
  obtain ⟨j,iD,hj,hp⟩ :=hp
  obtain ⟨j',nc,cR,bl⟩ :=bl
  have hS: (sym y).rotate r=Sym.free:: (dk (bb (b-1)) ++Sym.free:: (Sym.one::Sym.zero::Sym.one:: (dk w++Sym.zero::t))) :=by
    simpa [m8,bO,List.append_assoc] using hy
  have eb: (sym y).rotate r' =Sym.free:: (dk (bb (b'-1)) ++Sym.free:: (Sym.one::Sym.zero::Sym.one:: (dk w' ++Sym.zero::t'))) :=by
    simpa [m8,bO,List.append_assoc] using di
  obtain ⟨iR,xO,hB⟩ :=jz y (p-2) r r' b b' _ _ hr cW hb dZ hS eb
    (j-2) (j'-2) (by omega) (by omega) (od p r j 2 (by omega) hp) (od p r' j' 2 (by omega) bl)
  have GZ:Sym.one:: (dk w++Sym.zero::t) =Sym.one:: (dk w' ++Sym.zero::t') :=by simpa using hB
  obtain ⟨sO,mQ⟩ :=gA w w' t t' hw.1 dG.1 GZ
  subst r';subst b';subst w';subst t'
  exact br x x' r _ hs aW
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem jV (m m' :ℕ) (X Y:List Sym)
    (he:O m++Sym.zero::X=O m' ++Sym.zero::Y) :m=m' ∧X=Y:=by
  induction m generalizing m' with
  | zero=>
    cases m' with
    | zero=>simpa [O] using he
    | succ m' =>simp [O,List.replicate_succ] at he
  | succ m ih=>
    cases m' with
    | zero=>simp [O,List.replicate_succ] at he
    | succ m' =>
      have hh:O m++Sym.zero::X=O m' ++Sym.zero::Y:=by simpa [O,List.replicate_succ] using he
      obtain ⟨hm,zN⟩ :=ih m' hh
      exact ⟨by omega,zN⟩
theorem lU (b b' :ℕ) (T T' :List Sym) (hb:0<b) (dZ:0<b')
    (he:dk (bb b) ++T=dk (bb b') ++T') :b=b' ∧T=T' :=by
  have hz:Z b=Sym.zero::Z (b-1) :=by
    have hh:b= (b-1)+1:=by omega
    conv_lhs=>rw [hh]
    simp only [Z,List.replicate_succ]
  have gB:Z b' =Sym.zero::Z (b'-1) :=by
    have hh:b' = (b'-1)+1:=by omega
    conv_lhs=>rw [hh]
    simp only [Z,List.replicate_succ]
  have hh:O b++Sym.zero:: (Z (b-1) ++T) =O b' ++Sym.zero:: (Z (b'-1) ++T') :=by
    simpa only [bO,hz,gB,List.append_assoc,List.cons_append] using he
  obtain ⟨xO,mQ⟩ :=jV b b' _ _ hh
  subst b'
  exact ⟨rfl,List.append_cancel_left mQ⟩
theorem yX (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (hn:2*x.card+3≤n) (b6:2*x'.card+3≤n)
    (h:Rel 7 v p x y) (h' :Rel 7 v' p x' y) :x=x' :=by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ :=h
  obtain ⟨r',c',b',e',w',t',cD,di⟩ :=h'
  obtain ⟨hr,hs,hp,hw,hv,jx,gl⟩ :=hx
  obtain ⟨cW,aW,bl,dG,nB,lx,nV⟩ :=cD
  have iR:=fj p r r' 0 hr cW hp bl
  subst r'
  have hb:0<b:=by rw [jx];exact fb x (by omega) hv
  have dZ:0<b' :=by rw [lx];exact fb x' (by omega) nB
  have dV (a:ℕ) (ha:0<a) (T:List Sym) : (dk (bb a) ++T).head? =some Sym.one:=by
    rw [List.head?_append,dM _ ⟨aV a,by simpa only [ne_eq,kS] using Nat.ne_of_gt ha⟩]
    rfl
  have he:F (c+1) ++ (dk (bb b) ++F e++Sym.one:: (dk w++Sym.zero::t)) =
      F (c'+1) ++ (dk (bb b') ++F e' ++Sym.one:: (dk w' ++Sym.zero::t')) :=by
    have hh:=hy.symm.trans di
    simp only [iL,List.cons_append,List.nil_append,List.cons.injEq,true_and] at hh
    simpa only [F,List.replicate_succ',bO,List.append_assoc,List.cons_append,List.nil_append] using hh
  obtain ⟨tY,hM⟩ :=bH (c+1) (c'+1) _ _
    (by simpa only [List.append_assoc] using dV b hb (F e++Sym.one:: (dk w++Sym.zero::t)))
    (by simpa only [List.append_assoc] using dV b' dZ (F e' ++Sym.one:: (dk w' ++Sym.zero::t'))) he
  have Qc:c=c' :=by omega
  obtain ⟨xO,hE⟩ :=lU b b' _ _ hb dZ (by simpa only [List.append_assoc] using hM)
  obtain ⟨GY,hW⟩ :=bH e e' _ _ rfl rfl hE
  obtain ⟨sO,mQ⟩ :=gA w w' t t' hw.1 dG.1 hW
  clear lx;subst b';subst c';subst e';subst w';subst t'
  exact br x x' r _ hs aW
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem EK (e:ℕ) :nT (F e) :=by
  cases e with
  | zero=>exact Or.inl rfl
  | succ e=>
    right
    simp [F,List.getLast?_replicate]
theorem pN (y:Finset (Fin n)) (p:Fin n) (r:ℕ) (u:List Bool) (c b e:ℕ)
    (hy: (sym y).rotate r=kK u c b e) (hp:gK p r u.length (u.length+1)) :
    ∃ q,q<n∧
      (sym y).rotate q=dk ((true:: (u++ [true,false,false]))) ++Sym.free:: (F c++dk (bb (b-1)) ++Sym.free::F e) ∧
      ((q+ (u.length+1) :ℕ) :Fin n) =p:=by
  let A:=dk u++ [Sym.one,Sym.zero,Sym.zero] ++F c++ [Sym.free] ++O (b-1) ++Z (b-1) ++ [Sym.free] ++F e
  have hA: (sym y).rotate r=A++ [Sym.one] :=hy
  have hlen:A.length+1=n:=by
    have hh:=congrArg List.length hA
    simpa using hh.symm
  let q:= (r+A.length) % n
  refine ⟨q,Nat.mod_lt _ (Nat.pos_of_neZero n),?_,?_⟩
  · have hh:=bx y r A [Sym.one] hA
    simpa only [q,A,dg,b7,tS,bO,ite_true,Bool.false_eq_true,ite_false,List.append_assoc,
      List.singleton_append,List.cons_append,List.nil_append,b3] using hh
  · obtain ⟨j,iD,nC,hj⟩ :=hp
    have OK:j=u.length:=by omega
    rw [←hj,OK]
    have hc: (q:Fin n) + (u.length+1:ℕ) = (r:Fin n) + (u.length:Fin n) :=by
      have hz: ((A.length+1:ℕ) :Fin n) =0:=by rw [hlen];simp
      simp only [Nat.cast_add,Nat.cast_one] at hz
      simp only [q,f3,Nat.cast_add,Nat.cast_one]
      calc
        (r : Fin n) + (A.length:Fin n) + ((u.length:Fin n) +1) =
            (r:Fin n) + (u.length:Fin n) + ((A.length:Fin n) +1) :=by ring
        _=_:=by rw [hz];simp
    simpa only [Nat.cast_add] using hc
theorem yY (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (h:Rel 8 v p x y) (h' :Rel 8 v' p x' y) :x=x' :=by
  obtain ⟨r,u,c,b,e,hx,hy⟩ :=h
  obtain ⟨r',u',c',b',e',cD,di⟩ :=h'
  obtain ⟨hr,hu,hb,hs,hp,hv,jx,kr⟩ :=hx
  obtain ⟨cW,mR,dZ,aW,bl,nB,lx,Qd⟩ :=cD
  obtain ⟨q,hq,hS,hpq⟩ :=pN y p r u c b e hy hp
  obtain ⟨q',jc,eb,yW⟩ :=pN y p r' u' c' b' e' di bl
  let D:= (true:: (u++ [true,false,false]))
  let D' := (true:: (u' ++ [true,false,false]))
  let B:=F c++dk (bb (b-1)) ++Sym.free::F e
  let B' :=F c' ++dk (bb (b'-1)) ++Sym.free::F e'
  have hlast: (dk D++Sym.free::B).getLast? =some Sym.free:=by
    simpa only [B,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
      da (dk D++ [Sym.free] ++F c++dk (bb (b-1))) (F e) (EK e)
  have hlast' : (dk D' ++Sym.free::B').getLast? =some Sym.free:=by
    simpa only [B',List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
      da (dk D' ++ [Sym.free] ++F c' ++dk (bb (b'-1))) (F e') (EK e')
  have OJ:=pK y p q q' D D' B B' hq jc hS eb hlast hlast'
    (u.length+1) (u'.length+1) (by simp [D]) (by simp [D']) hpq yW
  subst q'
  obtain ⟨hD,hB⟩ :=de _ _ _ _ (aO _) (aO _) (hS.symm.trans eb)
  have EI:u=u' :=by
    have hh:=eI hD
    simpa using hh
  have iR:=fj p r r' u.length hr cW hp (by simpa only [EI] using bl)
  have xO:b=b' :=by
    have hh:=congrArg (List.count Sym.one) hB
    simp only [List.count_append,bO,O,Z,F,List.count_cons,List.count_replicate] at hh
    simp at hh
    omega
  clear lx;subst b';subst r';subst u'
  have he:F c++ (dk (bb (b-1)) ++Sym.free::F e) =
      F c' ++ (dk (bb (b-1)) ++Sym.free::F e') :=by simpa only [List.append_assoc] using hB
  have tY:c=c' :=by
    by_cases sP:2≤b
    · have RG:Dp (bb (b-1)) := ⟨aV _,by simp only [ne_eq,kS];omega⟩
      have hh (t:List Sym) : (dk (bb (b-1)) ++t).head? =some Sym.one:=by
        rw [List.head?_append,dM _ RG];rfl
      exact (bH c c' _ _ (hh _) (hh _) he).1
    · rcases kr with Qe | hc
      ·omega
      rcases Qd with Qe | hc'
      ·omega
      omega
  have GY:e=e' :=by
    have hh:=congrArg List.length he
    simp only [List.length_append,List.length_cons,F,List.length_replicate] at hh
    omega
  subst c';subst e'
  exact br x x' r _ hs aW
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem AO (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (h:Rel 9 v p x y) (h' :Rel 9 v' p x' y) :x=x' :=by
  obtain ⟨r,u,c,e,hx,hy⟩ :=h
  obtain ⟨r',u',c',e',cD,di⟩ :=h'
  obtain ⟨hr,hu,hs,hp,gl⟩ :=hx
  obtain ⟨cW,mR,aW,bl,nV⟩ :=cD
  let B:=Sym.free:: (F c++ [Sym.one,Sym.zero,Sym.free,Sym.one,Sym.zero] ++F e++ [Sym.free])
  let B' :=Sym.free:: (F c' ++ [Sym.one,Sym.zero,Sym.free,Sym.one,Sym.zero] ++F e' ++ [Sym.free])
  have hS: (sym y).rotate r=dk u++Sym.free::B:=by simp [B,kg,List.append_assoc] at hy ⊢;exact hy
  have eb: (sym y).rotate r' =dk u' ++Sym.free::B' :=by simp [B',kg,List.append_assoc] at di ⊢;exact di
  have hlast: (dk u++Sym.free::B).getLast? =some Sym.free:=by
    rw [←hS,hy]
    unfold kg
    rw [List.getLast?_append];simp
  have hlast' : (dk u' ++Sym.free::B').getLast? =some Sym.free:=by
    rw [←eb,di]
    unfold kg
    rw [List.getLast?_append];simp
  have UM:0<u.length:=List.length_pos_iff.mpr hu.2
  have T3:0<u'.length:=List.length_pos_iff.mpr mR.2
  obtain ⟨j,iD,nC,hj⟩ :=hp
  obtain ⟨j',nc,T4,cR⟩ :=bl
  have oy:j=u.length:=by omega
  have Iw:j' =u'.length:=by omega
  have kV: ((r+ (u.length-1) :ℕ) :Fin n) =p-1:=by
    rw [←hj,oy,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega:1≤u.length)]
    push_cast
    ring
  have Qf: ((r' + (u'.length-1) :ℕ) :Fin n) =p-1:=by
    rw [←cR,Iw,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega:1≤u'.length)]
    push_cast
    ring
  have iR:=pK y (p-1) r r' u u' B B' hr cW hS eb hlast hlast'
    (u.length-1) (u'.length-1) (by omega) (by omega) kV Qf
  subst r'
  obtain ⟨hU,hB⟩ :=de _ _ _ _ (aO _) (aO _) (hS.symm.trans eb)
  have EI:=eI hU
  subst u'
  have he:F c++ (Sym.one::Sym.zero::Sym.free::Sym.one::Sym.zero:: (F e++ [Sym.free])) =
      F c' ++ (Sym.one::Sym.zero::Sym.free::Sym.one::Sym.zero:: (F e' ++ [Sym.free])) :=by
    simpa [B,B',List.append_assoc] using hB
  obtain ⟨tY,het⟩ :=bH c c' _ _ rfl rfl he
  have GY:e=e' :=by
    have hh:=congrArg List.length het
    simp only [List.length_append,F,List.length_replicate,List.length_cons,List.length_nil] at hh
    omega
  subst c';subst e'
  exact br x x' r _ hs aW
end aa.al
namespace aa.al
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem ID (i:ℕ) (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (hn:2*x.card+3≤n) (b6:2*x'.card+3≤n) (h:Rel i v p x y) (h' :Rel i v' p x' y) :
    x=x' :=by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i<;>simp only [Rel] at h h'
  ·exact Cf v v' p x x' y hn b6 h h'
  ·exact Co v v' p x x' y h h'
  ·exact yV v v' p x x' y h h'
  ·exact AM v v' p x x' y h h'
  ·exact AN v v' p x x' y h h'
  ·exact Cp v v' p x x' y h h'
  ·exact yX v v' p x x' y hn b6 h h'
  ·exact yY v v' p x x' y h h'
  ·exact AO v v' p x x' y h h'
end aa.al
namespace zO
def kneser (n k:ℕ) :SimpleGraph {s:Finset (Fin n) //s.card=k} :=
  SimpleGraph.fromRel fun s t=>Disjoint s.1 t.1
open SimpleGraph
theorem isHamiltonian_of_list {α:Type*} [Fintype α] [DecidableEq α] (G:SimpleGraph α)
    (u:α) (l:List α) (gW: (u::l).Nodup) (fL: ∀x,x∈u::l)
    (Lh: (u::l).IsChain G.Adj) (hlen:2≤l.length)
    (BW:G.Adj ((u::l).getLast (List.cons_ne_nil u l)) u) :G.IsHamiltonian:=by
  intro _
  let q:G.Walk u ((u::l).getLast (List.cons_ne_nil u l)) :=
    Walk.ofSupport (u::l) (List.cons_ne_nil u l) Lh
  have RH:q.support=u::l:=Walk.support_ofSupport _ _
  have OL:q.length=l.length:=by
    rw [show q.length= (u::l).length-1 from Walk.length_ofSupport _ _];simp
  have RI:q.IsPath:=Walk.isPath_def _ |>.mpr (by rw [RH];exact gW)
  have fC:Fintype.card α=l.length+1:=by
    have h1: (u::l).toFinset=Finset.univ:=Finset.eq_univ_iff_forall.mpr (by simpa using fL)
    have h2:=List.toFinset_card_of_nodup gW
    rw [h1,Finset.card_univ] at h2
    simpa using h2
  refine ⟨_,Walk.cons BW q,?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_,by simp [OL,fC]⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_,by simp [OL];omega⟩
  rw [Walk.tail_cons]
  simpa using RI
theorem isHamiltonian_of_fin {α:Type*} [Fintype α] [DecidableEq α] (G:SimpleGraph α)
    (N:ℕ) (g:Fin (N+3) →α) (hinj:Function.Injective g)
    (fC:Fintype.card α=N+3) (jA: ∀i:Fin (N+3),G.Adj (g i) (g (i+1))) :
    G.IsHamiltonian:=by
  have Fw:Function.Surjective g:=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj,by simp [fC]⟩).2
  have hL:List.ofFn g=g 0::List.ofFn (fun i:Fin (N+2) =>g i.succ) :=List.ofFn_succ
  refine isHamiltonian_of_list G (g 0) (List.ofFn fun i:Fin (N+2) =>g i.succ) ?_ ?_ ?_
    (by simp) ?_
  ·rw [←hL];exact List.nodup_ofFn.mpr hinj
  ·intro x;rw [←hL,List.mem_ofFn];exact Fw x
  · rw [←hL,List.isChain_ofFn]
    intro i hi
    have:=jA ⟨i,by omega⟩
    convert this using 2
    ext;simp [Fin.val_add,Nat.mod_eq_of_lt hi]
  · have:=jA (Fin.last (N+2))
    convert this using 1
    ·rw [List.getLast_cons (by simp),List.getLast_ofFn];rfl
    ·congr 1;ext;simp [Fin.val_add]
open Equiv
theorem isHamiltonian_of_perm {α:Type*} [Fintype α] [DecidableEq α] (G:SimpleGraph α)
    (σ:Perm α) (hσ: ∀x y,σ.SameCycle x y) (jA: ∀x,G.Adj x (σ x))
    (h3:3≤Fintype.card α) :G.IsHamiltonian:=by
  obtain ⟨N,hN⟩ : ∃N,Fintype.card α=N+3:= ⟨Fintype.card α-3,by omega⟩
  have ax:Nonempty α:=Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x0⟩ :=ax
  have Jy: ∀y,y∈σ.support:=fun y=>Perm.mem_support.mpr (jA y).ne.symm
  have Cr: (σ.cycleOf x0).support=Finset.univ:=by
    ext y;simp only [Finset.mem_univ,iff_true]
    exact Perm.mem_support_cycleOf_iff.mpr ⟨hσ x0 y,Jy x0⟩
  have fC: (σ.cycleOf x0).support.card=N+3:=by rw [Cr,Finset.card_univ,hN]
  let g:Fin (N+3) →α:=fun i=> (σ^i.1) x0
  have Fw:Function.Surjective g:=by
    intro y
    obtain ⟨i,hi,Li⟩ := (hσ x0 y).exists_pow_eq_of_mem_support (Jy x0)
    exact ⟨⟨i,fC▸hi⟩,Li⟩
  have hinj:Function.Injective g:=
    ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨Fw,by simp [hN]⟩).1
  refine isHamiltonian_of_fin G N g hinj hN fun i=> ?_
  have key:g (i+1) =σ (g i) :=by
    simp only [g]
    rw [←Perm.mul_apply,←pow_succ',
      ←Perm.pow_mod_card_support_cycleOf_self_apply σ (i.1+1) x0,fC,Fin.val_add]
    simp
  rw [key];exact jA _
theorem sameCycle_mul_swap {α:Type*} [Fintype α] [DecidableEq α] (σ:Perm α) (x y:α)
    (h: ¬σ.SameCycle x y) (z:α) (hz:σ.SameCycle x z∨σ.SameCycle y z) :
    (σ*swap x y).SameCycle x z:=by
  set τ:=σ*swap x y with TK
  have zN:x≠y:=fun e=>h (e▸Perm.SameCycle.refl σ x)
  have RJ:τ x=σ y:=by simp [τ,swap_apply_left]
  have RK:τ y=σ x:=by simp [τ,swap_apply_right]
  have OM: ∀z,z≠x→z≠y→τ z=σ z:=fun z h1 h2=>by
    simp [τ,swap_apply_of_ne_of_ne h1 h2]
  have step: ∀z,τ.SameCycle x z→τ.SameCycle x (τ z) :=fun z hz=>
    Perm.sameCycle_apply_right.mpr hz
  have ON:τ.SameCycle x (σ y) :=RJ▸step x (Perm.SameCycle.refl τ x)
  have Lj: ∀i,τ.SameCycle x ((σ^ (i+1)) y) :=by
    intro i
    induction i with
    | zero=>simpa using ON
    | succ i ih=>
      set z:= (σ^ (i+1)) y with Fx
      have Jz:z≠x:=fun e=>
        h (Perm.SameCycle.symm ⟨((i+1:ℕ) :ℤ),by rw [zpow_natCast];exact e⟩)
      rw [pow_succ',Perm.mul_apply,←Fx]
      by_cases JA:z=y
      ·rw [JA];exact ON
      ·rw [←OM z Jz JA];exact step z ih
  have RL:τ.SameCycle x y:=by
    obtain ⟨i,hi,-,Li⟩ :=Perm.SameCycle.exists_pow_eq σ (Perm.SameCycle.refl σ y)
    obtain ⟨j,rfl⟩ : ∃j,i=j+1:= ⟨i-1,by omega⟩
    rw [←Li];exact Lj j
  have OO:τ.SameCycle x (σ x) :=RK▸step y RL
  have Qg: ∀i,τ.SameCycle x ((σ^ (i+1)) x) :=by
    intro i
    induction i with
    | zero=>simpa using OO
    | succ i ih=>
      set z:= (σ^ (i+1)) x with Fx
      have JA:z≠y:=fun e=>h ⟨((i+1:ℕ) :ℤ),by rw [zpow_natCast];exact e⟩
      rw [pow_succ',Perm.mul_apply,←Fx]
      by_cases Jz:z=x
      ·rw [Jz];exact OO
      ·rw [←OM z Jz JA];exact step z ih
  rcases hz with hz | hz
  · obtain ⟨i,hi,-,Lk⟩ :=Perm.SameCycle.exists_pow_eq σ hz
    obtain ⟨j,rfl⟩ : ∃j,i=j+1:= ⟨i-1,by omega⟩
    rw [←Lk];exact Qg j
  · obtain ⟨i,hi,-,Lk⟩ :=Perm.SameCycle.exists_pow_eq σ hz
    obtain ⟨j,rfl⟩ : ∃j,i=j+1:= ⟨i-1,by omega⟩
    rw [←Lk];exact Lj j
theorem sameCycle_mul_swap_of_sameCycle {α:Type*} [Fintype α] [DecidableEq α] (σ:Perm α)
    (x y:α) (h: ¬σ.SameCycle x y) (a b:α) (hab:σ.SameCycle a b) :
    (σ*swap x y).SameCycle a b:=by
  by_cases ha:σ.SameCycle x a∨σ.SameCycle y a
  · have h1:=sameCycle_mul_swap σ x y h a ha
    have h2:=sameCycle_mul_swap σ x y h b (ha.imp (·.trans hab) (·.trans hab))
    exact h1.symm.trans h2
  · simp only [not_or] at ha
    have hj: ∀j:ℕ,((σ*swap x y) ^j) a= (σ^j) a:=by
      intro j
      induction j with
      | zero=>simp
      | succ j ih=>
        have hx: (σ^j) a≠x:=fun e=>
          ha.1 (Perm.SameCycle.symm ⟨((j:ℕ) :ℤ),by rw [zpow_natCast];exact e⟩)
        have hy: (σ^j) a≠y:=fun e=>
          ha.2 (Perm.SameCycle.symm ⟨((j:ℕ) :ℤ),by rw [zpow_natCast];exact e⟩)
        rw [pow_succ',Perm.mul_apply,ih,pow_succ',Perm.mul_apply,Perm.mul_apply,
          swap_apply_of_ne_of_ne hx hy]
    obtain ⟨i,-,-,hi⟩ :=Perm.SameCycle.exists_pow_eq σ hab
    exact ⟨((i:ℕ) :ℤ),by rw [zpow_natCast,hj,hi]⟩
theorem G0 {α:Type*} [Fintype α] [DecidableEq α] (G:SimpleGraph α) (σ:Perm α)
    (hσ: ∀z,G.Adj z (σ z)) (S:Finset α) (hS: ∀z,z∈S↔σ z∈S) :
    ∃ τ:Perm α,(∀z,z∉S→τ z=σ z) ∧ (∀z,z∈S→τ (σ z) =z) ∧
      (∀z,G.Adj z (τ z)) ∧ ∀a b,τ.SameCycle a b↔σ.SameCycle a b:=by
  have eb: ∀z,z∈S↔σ.symm z∈S:=fun z=>by
    rw [hS (σ.symm z),Equiv.apply_symm_apply]
  let τ:Perm α:=
    { toFun:=fun z=>if z∈S then σ.symm z else σ z
      invFun:=fun z=>if z∈S then σ z else σ.symm z
      left_inv:=fun z=>by
        by_cases hz:z∈S
        ·simp [hz,(eb z).mp hz]
        · have:σ z∉S:=fun h=>hz ((hS z).mpr h)
          simp [hz,this]
      right_inv:=fun z=>by
        by_cases hz:z∈S
        ·simp [hz,(hS z).mp hz]
        · have:σ.symm z∉S:=fun h=>hz ((eb z).mpr h)
          simp [hz,this]}
  have hτ: ∀z,τ z=if z∈S then σ.symm z else σ z:=fun z=>rfl
  have mS: ∀j:ℕ,∀a∈S,(τ^j) a= (σ⁻¹ ^j) a∧ (σ⁻¹ ^j) a∈S:=by
    intro j;induction j with
    | zero=>intro a ha;simp [ha]
    | succ j ih=>
      intro a ha
      obtain ⟨h1,h2⟩ :=ih a ha
      rw [pow_succ',Perm.mul_apply,h1,hτ,if_pos h2,pow_succ',Perm.mul_apply]
      exact ⟨rfl,(eb _).mp h2⟩
  have Ll: ∀j:ℕ,∀a∉S,(τ^j) a= (σ^j) a∧ (σ^j) a∉S:=by
    intro j;induction j with
    | zero=>intro a ha;simp [ha]
    | succ j ih=>
      intro a ha
      obtain ⟨h1,h2⟩ :=ih a ha
      rw [pow_succ',Perm.mul_apply,h1,hτ,if_neg h2,pow_succ',Perm.mul_apply]
      exact ⟨rfl,fun h=>h2 ((hS _).mpr h)⟩
  refine ⟨τ,fun z hz=>by rw [hτ,if_neg hz],fun z hz=> ?_,fun z=> ?_,fun a b=> ?_⟩
  ·rw [hτ,if_pos ((hS z).mp hz)];simp
  · rw [hτ];split_ifs
    ·have:=hσ (σ.symm z);rw [Equiv.apply_symm_apply] at this;exact this.symm
    ·exact hσ z
  · constructor
    · intro h
      obtain ⟨j,hj⟩ :=h.exists_nat_pow_eq
      by_cases ha:a∈S
      · rw [(mS j a ha).1] at hj
        exact (Perm.sameCycle_inv.mp ⟨((j:ℕ) :ℤ),by rw [zpow_natCast,hj]⟩)
      · rw [(Ll j a ha).1] at hj
        exact ⟨((j:ℕ) :ℤ),by rw [zpow_natCast,hj]⟩
    · intro h
      by_cases ha:a∈S
      · obtain ⟨j,hj⟩ := (Perm.sameCycle_inv.mpr h).exists_nat_pow_eq
        exact ⟨((j:ℕ) :ℤ),by rw [zpow_natCast,(mS j a ha).1,hj]⟩
      · obtain ⟨j,hj⟩ :=h.exists_nat_pow_eq
        exact ⟨((j:ℕ) :ℤ),by rw [zpow_natCast,(Ll j a ha).1,hj]⟩
def nW {α:Type*} (τ:Perm α) (a b:α) :Prop:=τ a=b∨τ b=a
def Fy {α:Type*} (σ:Perm α) (t a b:α) :Prop:= (a=t∧b=σ t) ∨ (a=σ t∧b=t)
inductive wB {α ι:Type*} [DecidableEq ι] (r:α→ι) :Finset ι→List (List α) →Prop
  | single (x:ι) :wB r {x} []
  | join (ts:List α) (parts:List (Finset ι×List (List α))) :
      (∀p∈parts,wB r p.1 p.2) →
      parts.Pairwise (fun p q=>Disjoint p.1 q.1) →
      List.Forall₂ (fun t p=>r t∈p.1) ts parts→
      wB r (parts.foldr (fun p X=>p.1∪X) ∅) (ts::parts.flatMap Prod.snd)
theorem Fy.symm {α:Type*} {σ:Perm α} {t a b:α} (h:Fy σ t a b) :Fy σ t b a:=by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  ·exact Or.inr ⟨h2,h1⟩
  ·exact Or.inl ⟨h2,h1⟩
theorem nW.symm {α:Type*} {τ:Perm α} {a b:α} (h:nW τ a b) :nW τ b a:=
  Or.symm h
section Lm
variable {α ι:Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
end Lm
end zO
namespace aa
open Equiv zO
section Nw
variable {α:Type*} [Fintype α] [DecidableEq α]
theorem G1 (G:SimpleGraph α) (τ:Perm α) (hτ: ∀z,G.Adj z (τ z)) (a b c d:α)
    (hab:τ a=b) (kW:τ c=d) (xP: ¬τ.SameCycle a c)
    (hQ: (G.Adj a d∧G.Adj c b) ∨ (G.Adj a c∧G.Adj b d)) :
    ∃ τ' :Perm α,(∀z,G.Adj z (τ' z)) ∧ (∀u,u≠a→u≠c→nW τ' u (τ u)) ∧
      (∀u v,τ.SameCycle u v→τ'.SameCycle u v) ∧τ'.SameCycle a c:=by
  have qJ:a≠c:=fun e=>xP (e▸Perm.SameCycle.refl τ a)
  rcases hQ with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · refine ⟨τ*swap a c,fun z=> ?_,fun u xH Ln=> ?_,fun u v h=> ?_,?_⟩
    · by_cases G3:z=a
      ·subst G3;simp [swap_apply_left,kW,h1]
      by_cases jB:z=c
      ·subst jB;simp [swap_apply_right,hab,h2]
      simp only [Perm.mul_apply,swap_apply_of_ne_of_ne G3 jB];exact hτ z
    ·left;simp [swap_apply_of_ne_of_ne xH Ln]
    ·exact sameCycle_mul_swap_of_sameCycle τ a c xP u v h
    ·exact sameCycle_mul_swap τ a c xP c (Or.inr (Perm.SameCycle.refl τ c))
  · classical
    let S:=Finset.univ.filter fun z=>τ.SameCycle c z
    have hS: ∀z,z∈S↔τ z∈S:=fun z=>by
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
      exact Perm.sameCycle_apply_right.symm
    obtain ⟨ρ,JC,Lo,Nx,Fz⟩ :=G0 G τ hτ S hS
    have OP:c∈S:=by
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and];exact Perm.SameCycle.refl τ c
    have Lq:a∉S:=by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and];exact fun h=>xP h.symm
    have OQ:d∈S:=kW▸ (hS c).mp OP
    have RM:ρ a=b:=by rw [JC a Lq,hab]
    have RN:ρ d=c:=by rw [←kW];exact Lo c OP
    have UN:a≠d:=fun e=>Lq (e▸OQ)
    have Lr: ¬ρ.SameCycle a d:=by
      rw [Fz,←kW];exact fun h=>xP (Perm.sameCycle_apply_right.mp h)
    refine ⟨ρ*swap a d,fun z=> ?_,fun u xH Ln=> ?_,fun u v h=> ?_,?_⟩
    · by_cases G3:z=a
      ·subst G3;simp [swap_apply_left,RN,h1]
      by_cases jB:z=d
      ·subst jB;simp only [Perm.mul_apply,swap_apply_right,RM];exact h2.symm
      simp only [Perm.mul_apply,swap_apply_of_ne_of_ne G3 jB];exact Nx z
    · by_cases JE:u∈S
      · right
        have RO:τ u∈S:= (hS u).mp JE
        have qV:τ u≠a:=fun e=>Lq (e▸RO)
        have pO:τ u≠d:=fun e=>Ln (τ.injective (e.trans kW.symm))
        simp only [Perm.mul_apply,swap_apply_of_ne_of_ne qV pO]
        exact Lo u JE
      · left
        have pO:u≠d:=fun e=>JE (e▸OQ)
        simp only [Perm.mul_apply,swap_apply_of_ne_of_ne xH pO]
        exact JC u JE
    ·exact sameCycle_mul_swap_of_sameCycle ρ a d Lr u v ((Fz u v).mpr h)
    · refine sameCycle_mul_swap ρ a d Lr c (Or.inr ?_)
      rw [Fz,←kW];exact Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl τ c)
def Q4 (G:SimpleGraph α) (x x' y y' :α) :Prop:=
  (G.Adj x y' ∧G.Adj y x') ∨ (G.Adj x y∧G.Adj x' y')
theorem Q4.JF {G:SimpleGraph α} {x x' y y' :α} (h:Q4 G x x' y y') :Q4 G x' x y y' :=by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  ·exact Or.inr ⟨h2.symm,h1⟩
  ·exact Or.inl ⟨h2,h1.symm⟩
theorem Q4.JG {G:SimpleGraph α} {x x' y y' :α} (h:Q4 G x x' y y') :Q4 G x x' y' y:=by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  ·exact Or.inr ⟨h1,h2.symm⟩
  ·exact Or.inl ⟨h1,h2.symm⟩
theorem Q4.step {G:SimpleGraph α} {a b c d:α} (h:Q4 G a b c d) :
    (G.Adj a d∧G.Adj c b) ∨ (G.Adj a c∧G.Adj b d) :=h
def Cs (σ:Perm α) (t a b:α) :Prop:= ¬ ((t=a∧σ t=b) ∨ (t=b∧σ t=a))
theorem DR (G:SimpleGraph α) (σ:Perm α) (Ct: ∀z,σ (σ z) ≠z) :
    ∀ (qs:List (α×α)) (τ:Perm α),(∀z,G.Adj z (τ z)) →
      (qs.flatMap fun q=> [q.1,q.2]).Nodup→
      (∀q∈qs,Q4 G q.1 (σ q.1) q.2 (σ q.2)) →
      (∀q∈qs,nW τ q.1 (σ q.1) ∧nW τ q.2 (σ q.2)) →
      (∀a b,Relation.EqvGen (fun u v=>τ.SameCycle u v∨ (u,v) ∈qs) a b) →
      ∃τ' :Perm α,(∀a b,τ'.SameCycle a b) ∧ ∀z,G.Adj z (τ' z) :=by
  intro qs
  induction qs with
  | nil=>
    intro τ hτ _ _ _ pP
    refine ⟨τ,fun a b=> ?_,hτ⟩
    induction pP a b with
    | rel u v h=>simpa using h
    | refl u=>exact Perm.SameCycle.refl τ u
    | symm u v _ ih=>exact ih.symm
    | trans u v w _ _ G4 G5=>exact G4.trans G5
  | cons p gl ih=>
    obtain ⟨x,y⟩ :=p
    intro τ hτ gW hq Lu pP
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.nodup_cons,
      List.mem_cons,List.mem_flatMap] at gW
    obtain ⟨hx,hy,gW⟩ :=gW
    have OR: ∀q∈gl,q.1≠x∧q.2≠x:=fun q hq=>
      ⟨fun e=>hx (Or.inr ⟨q,hq,by simp [e]⟩),fun e=>hx (Or.inr ⟨q,hq,by simp [e]⟩)⟩
    have OS: ∀q∈gl,q.1≠y∧q.2≠y:=fun q hq=>
      ⟨fun e=>hy ⟨q,hq,by simp [e]⟩,fun e=>hy ⟨q,hq,by simp [e]⟩⟩
    have jc: ∀q∈gl,Q4 G q.1 (σ q.1) q.2 (σ q.2) :=fun q h=>hq q (List.mem_cons_of_mem _ h)
    have ax: ∀t z:α,t≠z→ ∀a b,((a=z∧b=σ z) ∨ (a=σ z∧b=z)) →Cs σ t a b:=by
      intro t z OT a b hab h
      rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
      ·exact OT (h1.trans ha)
      ·exact Ct z (by rw [←hb,←h1,h2,ha])
      ·exact Ct z (by rw [←ha,←h1,h2,hb])
      ·exact OT (h1.trans hb)
    by_cases hs:τ.SameCycle x y
    · refine ih τ hτ gW jc (fun q h=>Lu q (List.mem_cons_of_mem _ h)) fun a b=> ?_
      induction pP a b with
      | rel u v h=>
        rcases h with h | h
        ·exact Relation.EqvGen.rel _ _ (Or.inl h)
        · rcases List.mem_cons.mp h with h | h
          · obtain ⟨rfl,rfl⟩ :=Prod.mk.inj h
            exact Relation.EqvGen.rel _ _ (Or.inl hs)
          ·exact Relation.EqvGen.rel _ _ (Or.inr h)
      | refl u=>exact Relation.EqvGen.refl u
      | symm u v _ ih=>exact ih.symm
      | trans u v w _ _ G4 G5=>exact G4.trans _ _ _ G5
    ·
      have hQ:=hq (x,y) (List.mem_cons_self ..)
      obtain ⟨Lv,RP⟩ :=Lu (x,y) (List.mem_cons_self ..)
      have G6: ∀z:α,nW τ z (σ z) →
          ∃a b,τ a=b∧ ((a=z∧b=σ z) ∨ (a=σ z∧b=z)) :=by
        intro z h
        rcases h with h | h
        ·exact ⟨z,σ z,h,Or.inl ⟨rfl,rfl⟩⟩
        ·exact ⟨σ z,z,h,Or.inr ⟨rfl,rfl⟩⟩
      obtain ⟨a,b,hab,FA⟩ :=G6 x Lv
      obtain ⟨c,d,kW,FB⟩ :=G6 y RP
      have Cv:Q4 G a b c d:=by
        rcases FA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>rcases FB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        ·exact hQ
        ·exact hQ.JG
        ·exact hQ.JF
        ·exact hQ.JF.JG
      have OU:τ.SameCycle x a:=by
        rcases FA with ⟨ha,hb⟩ | ⟨ha,hb⟩
        ·simpa [ha] using Perm.SameCycle.refl τ x
        · have h' :τ (σ x) =x:=by rw [←ha,hab,hb]
          rw [ha];exact Perm.SameCycle.symm (⟨1,by simpa using h'⟩ :τ.SameCycle (σ x) x)
      have OV:τ.SameCycle y c:=by
        rcases FB with ⟨ha,hb⟩ | ⟨ha,hb⟩
        ·simpa [ha] using Perm.SameCycle.refl τ y
        · have h' :τ (σ y) =y:=by rw [←ha,kW,hb]
          rw [ha];exact Perm.SameCycle.symm (⟨1,by simpa using h'⟩ :τ.SameCycle (σ y) y)
      have xP: ¬τ.SameCycle a c:=fun h=>hs ((OU.trans h).trans OV.symm)
      obtain ⟨τ',RQ,JH,Cr,qJ⟩ :=G1 G τ hτ a b c d hab kW xP Cv.step
      have keep: ∀t,Cs σ t a b→Cs σ t c d→nW τ t (σ t) →nW τ' t (σ t) :=by
        intro t h1 h2 h
        rcases h with h | h
        · have:=JH t (fun e=>h1 (Or.inl ⟨e,by rw [←h,e,hab]⟩))
            (fun e=>h2 (Or.inl ⟨e,by rw [←h,e,kW]⟩))
          rwa [h] at this
        · have:=JH (σ t) (fun e=>h1 (Or.inr ⟨by rw [←h,e,hab],e⟩))
            (fun e=>h2 (Or.inr ⟨by rw [←h,e,kW],e⟩))
          rw [h] at this;exact this.symm
      refine ih τ' RQ gW jc (fun q h=> ?_) fun u v=> ?_
      · obtain ⟨h1,h2⟩ :=Lu q (List.mem_cons_of_mem _ h)
        refine ⟨keep _ (ax _ x (OR q h).1 a b FA) (ax _ y (OS q h).1 c d FB) h1,
          keep _ (ax _ x (OR q h).2 a b FA) (ax _ y (OS q h).2 c d FB) h2⟩
      · induction pP u v with
        | rel u v h=>
          rcases h with h | h
          ·exact Relation.EqvGen.rel _ _ (Or.inl (Cr u v h))
          · rcases List.mem_cons.mp h with h | h
            · obtain ⟨rfl,rfl⟩ :=Prod.mk.inj h
              exact Relation.EqvGen.rel _ _
                (Or.inl (((Cr _ _ OU).trans qJ).trans (Cr _ _ OV.symm)))
            ·exact Relation.EqvGen.rel _ _ (Or.inr h)
        | refl u=>exact Relation.EqvGen.refl u
        | symm u v _ ih=>exact ih.symm
        | trans u v w _ _ G4 G5=>exact G4.trans _ _ _ G5
theorem qr (G:SimpleGraph α) (h3:3≤Fintype.card α) (σ:Perm α)
    (hσ: ∀z,G.Adj z (σ z)) (Ct: ∀z,σ (σ z) ≠z) (qs:List (α×α))
    (gW: (qs.flatMap fun q=> [q.1,q.2]).Nodup)
    (hq: ∀q∈qs,Q4 G q.1 (σ q.1) q.2 (σ q.2))
    (pP: ∀a b,Relation.EqvGen (fun u v=>σ.SameCycle u v∨ (u,v) ∈qs) a b) :
    G.IsHamiltonian:=by
  obtain ⟨τ,hτ,jA⟩ :=DR G σ Ct qs σ hσ gW hq
    (fun q _=> ⟨Or.inl rfl,Or.inl rfl⟩) pP
  exact isHamiltonian_of_perm G τ hτ jA h3
end Nw
section Join
theorem G7 {α:Type*} (σ:Perm α) (s:ℕ→α) (n k:ℕ) (hk:1≤k) (gg:k<n)
    (Cw: ∀i,s (i+n) =s i) (hσ: ∀i,σ (s i) =s (i+k)) (r:ℕ) (R:α→α→Prop)
    (hR: ∀u v,σ.SameCycle u v→R u v)
    (FC: ∀j,j+1<Nat.gcd n k→R (s (r+j)) (s (r+j+k+1))) :
    ∀i,Relation.EqvGen R (s i) (s r) :=by
  set g:=Nat.gcd n k with hg
  have vn:0<g:=Nat.gcd_pos_of_pos_right _ (by omega)
  have OW:g∣k:=Nat.gcd_dvd_right n k
  have Ny: ∀i q,s (i+n*q) =s i:=by
    intro i q;induction q with
    | zero=>simp
    | succ q ih=>rw [Nat.mul_succ,←add_assoc,Cw,ih]
  have RR: ∀i m,Relation.EqvGen R (s i) (s (i+m*k)) :=by
    intro i m;induction m with
    | zero=>simpa using Relation.EqvGen.refl _
    | succ m ih=>
      refine ih.trans _ _ _ (Relation.EqvGen.rel _ _ (hR _ _ ⟨1,?_⟩))
      rw [zpow_one,hσ,Nat.succ_mul,add_assoc]
  have cx: ∀i,Relation.EqvGen R (s i) (s (i+g)) :=by
    intro i
    have b4:Nat.gcd k n<n:=by
      rw [Nat.gcd_comm];exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) OW) gg
    obtain ⟨m,-,hm⟩ :=Nat.exists_mul_mod_eq_gcd b4
    have:=RR i m
    rw [show i+m*k=i+g+n* (k*m/n) by
      have:=Nat.div_add_mod (k*m) n
      rw [Nat.gcd_comm] at hm;rw [←hg] at hm
      rw [mul_comm m k];omega,Ny] at this
    exact this
  have Lw: ∀i t,Relation.EqvGen R (s i) (s (i+t*g)) :=by
    intro i t;induction t with
    | zero=>simpa using Relation.EqvGen.refl _
    | succ t ih=>exact ih.trans _ _ _ (by rw [Nat.succ_mul,←add_assoc];exact cx _)
  have Qi: ∀c,c<g→Relation.EqvGen R (s (r+c)) (s r) :=by
    intro c;induction c with
    | zero=>intro;simpa using Relation.EqvGen.refl _
    | succ c ih=>
      intro hc
      obtain ⟨k',OX⟩ :=OW
      have h1:Relation.EqvGen R (s (r+c)) (s (r+c+k+1)) :=Relation.EqvGen.rel _ _ (FC c hc)
      have h2:Relation.EqvGen R (s (r+ (c+1))) (s (r+c+k+1)) :=by
        have:=Lw (r+ (c+1)) k'
        rwa [show r+ (c+1) +k' *g=r+c+k+1 by rw [OX];ring] at this
      exact h2.trans _ _ _ (h1.symm.trans _ _ _ (ih (by omega)))
  intro i
  have hD:i+g*r=r+ (i+g*r-r) % g+ (i+g*r-r) /g*g:=by
    have:=Nat.mod_add_div (i+g*r-r) g
    have hr:r≤ i+g*r:=le_trans (Nat.le_mul_of_pos_left r vn) (Nat.le_add_left _ _)
    rw [mul_comm ((i+g*r-r) /g) g];omega
  have e1:Relation.EqvGen R (s i) (s (i+g*r)) :=by
    have:=Lw i r;rwa [mul_comm r g] at this
  rw [hD] at e1
  exact e1.trans _ _ _ ((Lw _ _).symm.trans _ _ _ (Qi _ (Nat.mod_lt _ vn)))
open ag Fin.CommRing
def bP (n k i:ℕ) [NeZero n] :Finset (Fin n) :=
  (Finset.range k).image fun t=> ((i+t:ℕ) :Fin n)
variable {n:ℕ} [NeZero n]
theorem fq {i t m:ℕ} (ht:t<n) (hm:m<n) :
    ((i+t:ℕ) :Fin n) = ((i+m:ℕ) :Fin n) ↔t=m:=by
  constructor
  · intro h
    have h' :=congrArg Fin.val h
    simp only [Fin.val_natCast] at h'
    have:t % n=m % n:=Nat.ModEq.add_left_cancel' i h'
    rwa [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hm] at this
  ·rintro rfl;rfl
theorem ly {k i m:ℕ} (hk:k≤n) (hm:m<n) :
    ((i+m:ℕ) :Fin n) ∈bP n k i↔m<k:=by
  simp only [bP,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨t,ht,h⟩
    rwa [← (fq (by omega) hm).mp h]
  ·intro h;exact ⟨m,h,rfl⟩
theorem mA {k:ℕ} (i:ℕ) (hk:k≤n) : (bP n k i).card=k:=by
  rw [bP,Finset.card_image_of_injOn,Finset.card_range]
  intro a ha b hb h
  simp only [Finset.coe_range,Set.mem_Iio] at ha hb
  exact (fq (by omega) (by omega)).mp h
theorem Cy (k i:ℕ) :bP n k (i+n) =bP n k i:=by
  simp only [bP]
  congr 1;funext t
  rw [show i+n+t=i+t+n by ring,Nat.cast_add (R:=Fin n),Fin.natCast_self,add_zero]
theorem pQ {k:ℕ} (a:ℕ) (hn:2*k+1≤n) :
    Disjoint (bP n k a) (bP n k (a+k+1)) :=by
  rw [Finset.disjoint_left]
  intro z hz gB
  obtain ⟨t,ht,rfl⟩ :=Finset.mem_image.mp hz
  obtain ⟨t',mF,h⟩ :=Finset.mem_image.mp gB
  simp only [Finset.mem_range] at ht mF
  rw [show a+k+1+t' =a+ (k+1+t') by ring] at h
  have:= (fq (by omega) (by omega)).mp h
  omega
theorem xQ (i t e:ℕ) : ((i+t:ℕ) :Fin n) + ((e:ℕ) :Fin n) = ((i+ (t+e) :ℕ) :Fin n) :=by
  push_cast;ring
theorem FD {k:ℕ} (hk:1≤k) (hn:2*k<n) (i:ℕ) :
    fac (bP n k i) =bP n k (i+k) :=by
  classical
  set x:=bP n k i with hx
  have RS:x.card=k:=mA i (by omega)
  have Qj: ∀t e,t+e<n→dh x ((i+t:ℕ) + (e:Fin n)) =if t+e<k then 1 else-1:=by
    intro t e RT
    have hm:=ly (n:=n) (k:=k) (i:=i) (by omega) RT
    rw [xQ];unfold dh
    by_cases h:t+e<k
    ·rw [if_pos (hm.mpr h),if_pos h]
    ·rw [if_neg (fun h' =>h (hm.mp h')),if_neg h]
  have hw: ∀t,t<k→ ∀d,d≤2* (k-t) →
      a8 x ((i+t:ℕ) :Fin n) d=if d≤k-t then (d:ℤ) else 2* (k-t:ℕ) -d:=by
    intro t ht d
    induction d with
    | zero=>intro;simp [ch]
    | succ d ih=>
      intro hd
      rw [bC,ih (by omega),Qj t d (by omega)]
      split_ifs<;>push_cast<;>omega
  have vW: ∀t,t<k→ ret x ((i+t:ℕ) :Fin n) =2* (k-t) :=by
    intro t ht
    apply fP x _ _ (by omega)
    ·rw [hw t ht _ le_rfl];split_ifs<;>push_cast<;>omega
    · intro d Gk Jj
      rw [hw t ht d (by omega)];split_ifs<;>push_cast<;>omega
  have jr:fac x⊆bP n k (i+k) :=by
    intro z hz
    simp only [fac,Finset.mem_image] at hz
    obtain ⟨j,hj,rfl⟩ :=hz
    obtain ⟨t,ht,rfl⟩ :=Finset.mem_image.mp hj
    simp only [Finset.mem_range] at ht
    rw [cZ,vW t ht,xQ,show i+ (t+ (2* (k-t) -1)) =i+k+ (k-1-t) by omega,
      ly (by omega) (by omega)]
    omega
  exact Finset.eq_of_subset_of_card_le jr (by
    rw [c0 x (by omega),RS,mA _ (by omega)])
theorem FE (x:Finset (Fin n)) (hk:1≤x.card) (hn:2*x.card<n) :fac (fac x) ≠x:=by
  classical
  set A:=x∪fac x with hA
  have RU: (fac x).card=x.card:=c0 x hn
  have Lx:A.card<n:=by
    have:=Finset.card_union_le x (fac x);rw [←hA] at this;omega
  obtain ⟨j,hj⟩ : ∃j,j∈A:=by
    obtain ⟨j,hj⟩ :=Finset.card_pos.mp (by omega:0<x.card)
    exact ⟨j,Finset.mem_union_left _ hj⟩
  have hex: ∃m,j+ ((m:ℕ) :Fin n) ∉A:=by
    by_contra h
    push_neg at h
    have: (Finset.univ:Finset (Fin n)) ⊆A:=by
      intro z _
      have:=h ((z-j).val)
      simpa using this
    have:=Finset.card_le_card this
    simp at this;omega
  let m:=Nat.find hex
  have hm:j+ ((m:ℕ) :Fin n) ∉A:=Nat.find_spec hex
  have Ly:m≠0:=by
    intro h;apply hm;rw [h];simpa using hj
  have r6:j+ ((m-1:ℕ) :Fin n) ∈A:=by
    by_contra h;exact Nat.find_min hex (by omega:m-1< m) h
  set p:=j+ ((m-1:ℕ) :Fin n)
  have kX:j+ ((m:ℕ) :Fin n) =p+1:=by
    simp only [p];rw [show m= (m-1) +1 by omega];push_cast;ring
  rw [kX] at hm
  have hq:p+1∉x:=fun h=>hm (Finset.mem_union_left _ h)
  have jc:p+1∉fac x:=fun h=>hm (Finset.mem_union_right _ h)
  have Cz:p∈fac x:=by
    rcases Finset.mem_union.mp r6 with h | h
    · exfalso;apply jc
      have:ret x p=2:=by
        apply fP x _ _ (by omega)
        · rw [show (2:ℕ) =0+1+1 from rfl,bC,bC,ch]
          simp [dh,h,hq]
        · intro t h1 h2
          rw [show t=0+1 by omega,bC,ch];simp [dh,h]
      exact Finset.mem_image.mpr ⟨p,h,by rw [cZ,this];simp⟩
    ·exact h
  have UO:2* (fac x).card<n:=by rw [RU];exact hn
  have vW:ret (fac x) p=2:=by
    apply fP (fac x) _ _ (by omega)
    · rw [show (2:ℕ) =0+1+1 from rfl,bC,bC,ch]
      simp [dh,Cz,jc]
    · intro t h1 h2
      rw [show t=0+1 by omega,bC,ch];simp [dh,Cz]
  intro heq
  apply hq
  rw [←heq]
  exact Finset.mem_image.mpr ⟨p,Cz,by rw [cZ,vW];simp⟩
end Join
section G8
open ag
abbrev V (n k:ℕ) := {s:Finset (Fin n) //s.card=k}
def sv (n k:ℕ) [NeZero n] (hk:k≤n) (i:ℕ) :V n k:= ⟨bP n k i,mA i hk⟩
variable {n:ℕ} [NeZero n]
theorem en {k:ℕ} (hk:1≤k) {a b:V n k} (h:Disjoint a.1 b.1) :
    (ag.kneser n k).Adj a b:=by
  simp only [ag.kneser,SimpleGraph.fromRel_adj]
  refine ⟨fun e=> ?_,Or.inl h⟩
  rw [e] at h
  have:=disjoint_self.mp h
  have h2:=b.2;rw [this] at h2;simp at h2;omega
theorem oH {k:ℕ} (hk:1≤k) (hn:2*k+1≤n)
    (σ:Perm (V n k)) (iT: ∀s,(σ s).1=fac s.1) (U:List (V n k×V n k))
    (hU: ∀q∈U,Disjoint q.1.1 (fac q.2.1) ∧Disjoint q.2.1 (fac q.1.1)) (r:ℕ)
    (gW : ((U++ (List.range (Nat.gcd n k-1)).map fun j=>
        (sv n k (by omega) (r+j),sv n k (by omega) (r+j+k+1))).flatMap
        fun q=> [q.1,q.2]).Nodup)
    (pP: ∀v,∃i,Relation.EqvGen (fun a b=>σ.SameCycle a b∨ (a,b) ∈U) v (sv n k (by omega) i)) :
    (ag.kneser n k).IsHamiltonian:=by
  classical
  have gg:k≤n:=by omega
  set S:= (List.range (Nat.gcd n k-1)).map fun j=>
    (sv n k gg (r+j),sv n k gg (r+j+k+1)) with hS
  have Lz: ∀i,σ (sv n k gg i) =sv n k gg (i+k) :=
    fun i=>Subtype.ext (by rw [iT];exact FD hk (by omega) i)
  have jA: ∀z,(ag.kneser n k).Adj z (σ z) :=fun z=>
    en hk (by rw [iT];exact bJ z.1 (by rw [z.2];omega))
  have Ct: ∀z,σ (σ z) ≠z:=fun z e=>by
    have:=congrArg Subtype.val e
    rw [iT,iT] at this
    exact FE z.1 (by rw [z.2];exact hk) (by rw [z.2];omega) this
  have h3:3≤Fintype.card (V n k) :=by
    have hd:=Ct (sv n k gg 0)
    by_contra b4
    push_neg at b4
    set z:=sv n k gg 0
    have h1:z≠σ z:= (jA z).ne
    have h2:σ z≠σ (σ z) := (jA (σ z)).ne
    have: ({z,σ z,σ (σ z)} :Finset (V n k)).card=3:=by
      rw [Finset.card_insert_of_notMem,Finset.card_pair h2]
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨h1,fun e=>hd e.symm⟩
    have:=Finset.card_le_univ ({z,σ z,σ (σ z)} :Finset (V n k));omega
  refine aa.qr _ h3 σ jA Ct (U++S) gW (fun q hq=> ?_) ?_
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨h1,h2⟩ :=hU q hq
      exact Or.inl ⟨en hk (by rw [iT];exact h1),
        en hk (by rw [iT];exact h2)⟩
    · obtain ⟨j,-,rfl⟩ :=List.mem_map.mp hq
      refine Or.inr ⟨en hk (pQ _ hn),?_⟩
      rw [Lz,Lz]
      apply en hk
      have:=pQ (n:=n) (k:=k) (r+j+k) hn
      simpa [sv,show r+j+k+1+k=r+j+k+k+1 by ring] using this
  ·
    have Nz:=G7 σ (sv n k gg) n k hk (by omega)
      (fun i=>Subtype.ext (Cy k i)) Lz r
      (fun u v=>σ.SameCycle u v∨ (u,v) ∈U++S) (fun u v h=>Or.inl h)
      (fun j hj=>Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨j,by simp;omega,rfl⟩)))
    have OY: ∀v,Relation.EqvGen (fun u v=>σ.SameCycle u v∨ (u,v) ∈U++S) v (sv n k gg r) :=by
      intro v
      obtain ⟨i,hi⟩ :=pP v
      refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.mono (fun u w h=> ?_) _ _ hi) (Nz i)
      rcases h with h | h
      ·exact Or.inl h
      ·exact Or.inr (List.mem_append_left _ h)
    intro a b
    exact (OY a).trans _ _ _ (OY b).symm
end G8
end aa
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem dQ (i:ℕ) (p:Fin n) (x:Finset (Fin n)) (h:bd i p x) :
    1≤ i∧i≤9:=by
  unfold bd at h
  split at h<;>simp_all
theorem ip (i:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (h:aa.al.Rel i v p x y) :bd i p x:=by
  unfold aa.al.Rel at h
  split at h<;>simp_all only [bd] <;>aesop
theorem cS (x:Finset (Fin n)) (p:Fin n) (r m:ℕ)
    (A B:List Sym) (s:Sym)
    (he: (sym x).rotate r=A++List.replicate m s++B)
    (hp:gK p r A.length (A.length+m)) :bh x p=s:=by
  obtain ⟨j,iD,hj,hp⟩ :=hp
  have lZ:=dX x r _ he j (by simp;omega)
  rw [hp] at lZ
  rw [List.getElem_append_left (by simp;omega),
    List.getElem_append_right (by omega)] at lZ
  simpa using lZ
theorem DS (p:Fin n) (x:Finset (Fin n)) (h:bd 1 p x) :
    bh x p= .free:=by
  obtain ⟨r,u,hr,hu,hs,hp⟩ :=h
  apply cS x p r 1 (dk u) (.one:: .zero::F (bw x-1)) .free
  ·simpa [List.append_assoc] using hs
  ·simpa [dk] using hp
theorem DT (p:Fin n) (x:Finset (Fin n)) (h:bd 2 p x) :
    bh x p= .zero:=by
  obtain ⟨r,a,t,hr,ha,hs,hp,_⟩ :=h
  have aW: (sym x).rotate r=O a++Z a++ (F 3++t) :=by
    rw [←bO] ;simpa only [aN a ha,List.append_assoc] using hs
  apply cS x p r a (O a) (F 3++t) .zero aW
  simpa [O,two_mul] using hp
theorem DU (p:Fin n) (x:Finset (Fin n)) (h:bd 3 p x) :
    bh x p= .zero:=by
  obtain ⟨r,a,c,w,t,hr,ha,hs,hp,_⟩ :=h
  have aW: (sym x).rotate r=O a++Z a++ (F c++ [.free] ++dk w++ [.free] ++t) :=by
    rw [←bO] ;simpa only [aN a ha,List.append_assoc] using hs
  apply cS x p r a (O a) _ .zero aW
  simpa [O,two_mul] using hp
theorem DV (p:Fin n) (x:Finset (Fin n)) (h:bd 4 p x) :
    bh x p= .one:=by
  obtain ⟨r,a,c,t,hr,ha,hs,hp,_⟩ :=h
  have aW: (sym x).rotate r= [] ++O a++ (Z a++F 3++F c++t) :=by
    simp only [List.nil_append,List.append_assoc]
    rw [←List.append_assoc (O a) (Z a),←bO]
    simpa only [aN a ha,List.append_assoc] using hs
  exact cS x p r a [] _ .one aW (by simpa using hp)
theorem DW (p:Fin n) (x:Finset (Fin n)) (h:bd 5 p x) :
    bh x p= .one:=by
  obtain ⟨r,u,a,c,w,t,hr,hu,ha,hs,hp,_⟩ :=h
  have aW: (sym x).rotate r=dk u++O a++ (Z a++F c++ [.free] ++dk w++ [.free] ++t) :=by
    have hh:dk u++O a++ (Z a++F c++ [.free] ++dk w++ [.free] ++t) =
        dk u++dk (bb a) ++F c++ [.free] ++dk w++ [.free] ++t:=by
      simp only [bO,List.append_assoc]
    rw [hh]
    simpa only [aN a ha,List.append_assoc] using hs
  apply cS x p r a (dk u) _ .one aW
  simpa [dk] using hp
theorem DX (p:Fin n) (x:Finset (Fin n)) (h:bd 6 p x) :
    bh x p= .one:=by
  obtain ⟨r,b,w,t,hr,hb,hs,hp,_⟩ :=h
  have aW: (sym x).rotate r=dk (bb b) ++List.replicate 1 Sym.one++
      (.zero:: .free:: (dk w++ .free::t)) :=by
    simpa [aN b hb,List.append_assoc] using hs
  apply cS x p r 1 (dk (bb b)) _ .one aW
  simpa [dk,bb,two_mul] using hp
theorem DY (p:Fin n) (x:Finset (Fin n)) (h:bd 7 p x) :
    bh x p= .one:=by
  obtain ⟨r,c,b,e,w,t,hr,hs,hp,_⟩ :=h
  apply cS x p r 1 []
    (.zero:: (F c++ [.free] ++O b++Z b++F e++ [.free] ++dk w++ [.free] ++t)) .one
  ·simpa [List.append_assoc] using hs
  ·exact hp
theorem DZ (p:Fin n) (x:Finset (Fin n)) (h:bd 8 p x) :
    bh x p= .one:=by
  obtain ⟨r,u,c,b,e,hr,hu,hb,hs,hp,_⟩ :=h
  apply cS x p r 1 (dk u)
    (.zero:: .free:: (F c++ [.one] ++O (b-1) ++Z (b-1) ++ [.zero] ++F e++ [.free])) .one
  ·simpa [List.append_assoc] using hs
  ·simpa [dk] using hp
theorem D0 (p:Fin n) (x:Finset (Fin n)) (h:bd 9 p x) :
    bh x p= .one:=by
  obtain ⟨r,u,c,e,hr,hu,hs,hp,_⟩ :=h
  apply cS x p r 1 (dk u)
    (.zero:: (F c++F 3++ [.one,.zero] ++F e++ [.free])) .one
  ·simpa [List.append_assoc] using hs
  ·simpa [dk] using hp
theorem jW (i:ℕ) (p:Fin n) (x:Finset (Fin n)) (h:bd i p x) :
    bh x p=if i=1 then .free else if i≤3 then .zero else .one:=by
  obtain ⟨CA,LA⟩ :=dQ i p x h
  interval_cases i
  ·simpa using DS p x h
  ·simpa using DT p x h
  ·simpa using DU p x h
  ·simpa using DV p x h
  ·simpa using DW p x h
  ·simpa using DX p x h
  ·simpa using DY p x h
  ·simpa using DZ p x h
  ·simpa using D0 p x h
theorem sQ (p:Fin n) (x:Finset (Fin n))
    (h2:bd 2 p x) (h3:bd 3 p x) :False:=by
  obtain ⟨r,a,t,hr,ha,hs,hp,hv,dW,dE⟩ :=h2
  obtain ⟨r',a',c,w,t',cW,eg,aW,bl,el,GX,hc,hw⟩ :=h3
  have pL:a' =a:=el.trans dW.symm
  clear el
  subst a'
  have hS: (sym x).rotate r=dk (bb a) ++ .free:: .free:: .free::t:=by
    simpa [aN a ha,F,List.append_assoc] using hs
  have eb: (sym x).rotate r' =dk (bb a) ++ .free:: (F c++dk w++ .free::t') :=by
    simpa [aN a ha,List.append_assoc,b3] using aW
  obtain ⟨j,iD,hj,hp⟩ :=hp
  obtain ⟨j',nc,cR,bl⟩ :=bl
  have iR:=fB x p r r' a _ _ hr cW hS eb j j' hj cR hp bl
  subst r'
  have ht: .free:: .free::t=F c++dk w++ .free::t' :=by
    simpa using List.append_cancel_left (hS.symm.trans eb)
  have dV: (dk w++ .free::t').head? =some .one:=by
    rw [List.head?_append,dM w hw];rfl
  interval_cases c
  · have hh:=congrArg List.head? ht
    simp [F,dV] at hh
  · have hh:=congrArg (fun L:List Sym=>L.tail.head?) ht
    simp [F,dV] at hh
theorem qu (i j:ℕ) (p:Fin n) (x:Finset (Fin n))
    (hi:bd i p x) (hj:bd j p x) :i=j∨ (4≤ i∧4≤j) :=by
  obtain ⟨CA,LA⟩ :=dQ i p x hi
  obtain ⟨JI,OK⟩ :=dQ j p x hj
  have he:= (jW i p x hi).symm.trans (jW j p x hj)
  by_cases h:i=j
  ·exact Or.inl h
  right
  by_contra hh
  have hb:i≤3∨j≤3:=by omega
  interval_cases i<;>interval_cases j<;>simp_all
  all_goals first | exact sQ p x hi hj | exact sQ p x hj hi
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem eJ (a b:ℕ) (X Y:List Sym)
    (h:Z a++ .free::X=Z b++ .free::Y) :a=b∧X=Y:=by
  induction a generalizing b with
  | zero=>cases b<;>simp_all [Z,List.replicate_succ]
  | succ a ih=>
    cases b with
    | zero=>simp [Z,List.replicate_succ] at h
    | succ b=>
      have hh:Z a++ .free::X=Z b++ .free::Y:=by
        simpa [Z,List.replicate_succ] using h
      obtain ⟨hab,zN⟩ :=ih b hh
      exact ⟨by omega,zN⟩
theorem a6 (x:Finset (Fin n)) (p:Fin n) (r a j:ℕ)
    (U B:List Sym) (hj:j<a)
    (hs: (sym x).rotate r=U++dk (bb a) ++ .free::B)
    (hp: ((r+U.length+j:ℕ) :Fin n) =p) :
    (sym x).rotate p.val=O (a-j) ++Z a++ .free:: (B++U++O j) :=by
  have ho:O a=O j++O (a-j) :=by
    simp only [O,←List.replicate_add];congr 1;omega
  have aW: (sym x).rotate r= (U++O j) ++
      (O (a-j) ++Z a++ .free::B) :=by
    simpa only [bO,ho,List.append_assoc] using hs
  have hh:=bx x r (U++O j) _ aW
  have hi: (r+ (U++O j).length) % n=p.val:=by
    have:=congrArg Fin.val hp
    simpa only [Fin.val_natCast,List.length_append,O,List.length_replicate,Nat.add_assoc] using this
  rw [hi] at hh
  simpa [List.append_assoc] using hh
theorem jC (x:Finset (Fin n)) (p:Fin n)
    (r r' a a' j j' :ℕ) (U U' B B' :List Sym)
    (hj:j<a) (cR:j' <a')
    (hs: (sym x).rotate r=U++dk (bb a) ++ .free::B)
    (aW: (sym x).rotate r' =U' ++dk (bb a') ++ .free::B')
    (hp: ((r+U.length+j:ℕ) :Fin n) =p)
    (bl: ((r' +U'.length+j' :ℕ) :Fin n) =p) :
    a=a' ∧j=j' ∧B++U=B' ++U' :=by
  have hh:= (a6 x p r a j U B hj hs hp).symm.trans
    (a6 x p r' a' j' U' B' cR aW bl)
  have hz:Z a= .zero::Z (a-1) :=by
    conv_lhs=>rw [show a= (a-1)+1 by omega]
    simp [Z,List.replicate_succ]
  have gB:Z a' = .zero::Z (a'-1) :=by
    conv_lhs=>rw [show a' = (a'-1)+1 by omega]
    simp [Z,List.replicate_succ]
  rw [hz,gB] at hh
  obtain ⟨hd,ht⟩ :=jV (a-j) (a'-j') _ _
    (by simpa [List.append_assoc] using hh)
  obtain ⟨ha,hb⟩ :=eJ (a-1) (a'-1) _ _
    (by simpa [List.append_assoc] using ht)
  have pL:a=a' :=by omega
  have eV:j=j' :=by omega
  subst a';subst j'
  exact ⟨rfl,rfl,List.append_cancel_right (by simpa only [List.append_assoc] using hb)⟩
def kh (x:Finset (Fin n)) (p:Fin n) (u:List Bool) (a:ℕ) (B:List Sym) :Prop:=
  ∃ r j,j<a∧ (sym x).rotate r=dk u++dk (bb a) ++ .free::B∧
    ((r+u.length+j:ℕ) :Fin n) =p
theorem kh.unique {x:Finset (Fin n)} {p:Fin n} {u u' :List Bool}
    {a a' :ℕ} {B B' :List Sym} (h:kh x p u a B) (h' :kh x p u' a' B') :
    a=a' ∧B++dk u=B' ++dk u' :=by
  obtain ⟨r,j,hj,hs,hp⟩ :=h
  obtain ⟨r',j',cR,aW,bl⟩ :=h'
  obtain ⟨ha,_,ht⟩ :=jC x p r r' a a' j j' (dk u) (dk u') B B'
    hj cR hs aW (by simpa [b8] using hp) (by simpa [b8] using bl)
  exact ⟨ha,ht⟩
theorem iq (x:Finset (Fin n)) (p:Fin n) (r a:ℕ)
    (u:List Bool) (B:List Sym)
    (hs: (sym x).rotate r=dk u++dk (bb a) ++ .free::B)
    (hp:gK p r u.length (u.length+a)) :kh x p u a B:=by
  obtain ⟨j,iD,hj,hp⟩ :=hp
  exact ⟨r,j-u.length,by omega,hs,by convert hp using 2<;>omega⟩
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
def Tail (c:ℕ) (w:List Bool) (t:List Sym) :=F c++dk w++ .free::t
theorem kw (c c' :ℕ) (w w' :List Bool) (t t' :List Sym)
    (hw:Dp w) (dG:Dp w') (he:Tail c w t=Tail c' w' t') :
    c=c' ∧w=w' ∧t=t' :=by
  have head (D:List Bool) (hD:Dp D) (T:List Sym) :
      (dk D++ .free::T).head? =some .one:=by
    rw [List.head?_append,dM D hD];rfl
  obtain ⟨hc,he⟩ :=bH c c' _ _ (head w hw t) (head w' dG t')
    (by simpa only [Tail,List.append_assoc] using he)
  obtain ⟨hw,ht⟩ :=de _ _ _ _ (aO _) (aO _) he
  exact ⟨hc,eI hw,ht⟩
theorem tail_append (c:ℕ) (w:List Bool) (t U:List Sym) :
    Tail c w t++U=Tail c w (t++U) :=by simp [Tail,List.append_assoc]
theorem FF {p:Fin n} {x:Finset (Fin n)} {r a c:ℕ} {t:List Sym}
    (h:wj p x r a c t) :kh x p [] a (F 2++F c++t) :=by
  apply iq x p r a []
  ·simpa [aN a h.2.1,F,List.append_assoc] using h.2.2.1
  ·simpa using h.2.2.2.1
theorem Br {p:Fin n} {x:Finset (Fin n)} {r a c:ℕ} {u w:List Bool} {t:List Sym}
    (h:kJ p x r u a c w t) :kh x p u a (Tail c w t) :=by
  apply iq x p r a u
  ·simpa [Tail,aN a h.2.2.1,List.append_assoc,b3] using h.2.2.2.1
  ·exact h.2.2.2.2.1
theorem Bs {p:Fin n} {x:Finset (Fin n)} {r b:ℕ} {w:List Bool} {t:List Sym}
    (h:wk p x r b w t) :kh x p (bb b) 1 (Tail 0 w t) :=by
  apply iq x p r 1 (bb b)
  ·simpa only [Tail,aN b h.2.1,show dk (bb 1) = [.one,.zero] by rfl,F,List.replicate_zero,List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  ·simpa [bb,two_mul] using h.2.2.2.1
theorem xR {p:Fin n} {x:Finset (Fin n)} {r c b e:ℕ} {w:List Bool} {t:List Sym}
    (h:tN p x r c b e w t) :kh x p [] 1 (Tail c (bb b) (Tail e w t)) :=by
  apply iq x p r 1 []
  ·simpa [Tail,bO,O,Z,List.append_assoc,b3] using h.2.1
  ·simpa using h.2.2.1
theorem uP {p:Fin n} {x:Finset (Fin n)} {r c b e:ℕ} {u:List Bool}
    (h:yL p x r u c b e) :kh x p u 1 (Tail c (bb b) (F e)) :=by
  apply iq x p r 1 u
  ·simpa only [Tail,aN b h.2.2.1,show dk (bb 1) = [.one,.zero] by rfl,List.append_assoc,List.cons_append,List.nil_append,oC] using h.2.2.2.1
  ·exact h.2.2.2.2.1
theorem uQ {p:Fin n} {x:Finset (Fin n)} {r c e:ℕ} {u:List Bool}
    (h:Cd p x r u c e) :kh x p u 1 (Tail (c+2) (bb 1) (F e)) :=by
  apply iq x p r 1 u
  ·simpa [Tail,dk,bb,List.append_assoc,r5,oC] using h.2.2.1
  ·exact h.2.2.2.1
theorem t6 (u v:List Bool) (A B:List Sym)
    (hA:A.getLast? =some .free) (hB:B.getLast? =some .free)
    (h:A++dk u=B++dk v) :u=v:=by
  obtain ⟨A',ha⟩ :=List.getLast?_eq_some_iff.mp hA
  obtain ⟨B',hb⟩ :=List.getLast?_eq_some_iff.mp hB
  have hh:=congrArg List.reverse h
  rw [ha,hb] at hh
  have he: (dk u).reverse++ .free::A'.reverse= (dk v).reverse++ .free::B'.reverse:=by
    simpa using hh
  have hd:= (de _ _ _ _ (by simpa using aO u)
    (by simpa using aO v) he).1
  apply eI
  simpa using congrArg List.reverse hd
theorem zP (c:ℕ) (w:List Bool) (t:List Sym) (ht:nT t) :
    (Tail c w t).getLast? =some .free:=by
  simpa [Tail,List.append_assoc] using da (F c++dk w) t ht
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem lz (L:List Sym) :
    (L.count .free:ℤ) +2*ones L=L.length+sh L:=by
  induction L with
  | nil=>simp
  | cons a L ih=>cases a<;>simp [List.count_cons,Ey] <;>omega
theorem t8 {x:Finset (Fin n)} {p:Fin n} {u:List Bool}
    {a:ℕ} {B:List Sym} (hn:2*x.card<n) (hu:ah u)
    (h:kh x p u a B) : (sym x).count .free=bw x:=by
  obtain ⟨r,j,hj,hs,hp⟩ :=h
  have hP:=af _ _ (au u hu) (au (bb a) (aV a))
  have hB:=fo x hn r _ B hP hs
  have hg:=af _ _ hP ((cF _).mpr hB)
  have hi:=lz (dk u++dk (bb a) ++ .free::B)
  rw [hg.tot,add_zero,←hs] at hi
  have hc:= (List.rotate_perm (sym x) r).count_eq Sym.free
  simp only [List.length_rotate,dq,qm,rW,hc] at hi
  unfold bw
  omega
theorem t9 (x:Finset (Fin n)) (hn:2*x.card<n)
    (h2:2≤bm x) (JJ:bc (aa.word x) 1+2≤bm x) :vv x 2=1:=by
  have hi:bm x-2<bc (aa.word x) 0:=by change bm x-2<bm x;omega
  have hf: ((List.range n).filter fun s=>decide (bm x-2<bc (aa.word x) s)) = [0] :=by
    have he: ((List.range n).filter fun s=>decide (bm x-2<bc (aa.word x) s)) =
        ((List.range n).filter fun s=>decide (s=0)) :=by
      apply List.filter_congr
      intro s hs
      apply decide_eq_decide.mpr
      by_cases h:s=0
      ·subst s;simp [hi]
      · have hm:= (antitone_nat_of_succ_le (cp x hn)) (show 1≤ s by omega)
        have hh: ¬bm x-2<bc (aa.word x) s:=by omega
        simp [h,hh]
    rw [he]
    have BI:=Nat.pos_of_neZero n
    rw [show n=1+ (n-1) by omega,List.range_add]
    simp
  simp only [vv,Vl,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range hi,Option.map_some,Option.getD_some]
  simpa only [aa.word,List.length_ofFn,List.length_cons,List.length_nil] using congrArg List.length hf
theorem IE {p:Fin n} {x:Finset (Fin n)} {r c e:ℕ} {u:List Bool}
    (hn:2*x.card+3≤n) (h:Cd p x r u c e) :vv x 2=1:=by
  obtain ⟨hr,hu,hs,hp,d9,xS⟩ :=h
  let A:=dk u++dk (bb 1) ++F c++F 3++dk (bb 1) ++F e++ [.free]
  have aW: (sym x).rotate r=A:=by
    simpa [A,dk,bb,List.append_assoc] using hs
  have h1:=au u hu.1
  have h2:=af _ _ h1 (au (bb 1) (aV 1))
  have h3:=af _ _ h2 (cw c)
  have h4:=af _ _ h3 (cw 3)
  have h5:=af _ _ h4 (au (bb 1) (aV 1))
  have h6:=af _ _ h5 (cw e)
  have h7:=af _ _ h6 aM
  have hQ (s:ℕ) :Q s (aa.word x) =aa.bq s u+2* (1-s) :=by
    rw [cN x r A aW h7 (by simp [A])]
    dsimp only [A]
    rw [aE _ _ _ h6,aE _ _ _ h5,aE _ _ _ h4,
      aE _ _ _ h3,aE _ _ _ h2,aE _ _ _ h1]
    simp only [cY,tT,d3,oz,mw]
    omega
  apply t9 x (by omega) (by omega)
  have hm:=mb u hu.1 0
  simp only [SG,cY,Nat.zero_add] at hm
  change Q 1 (aa.word x) -Q 2 (aa.word x) +2≤
    Q 0 (aa.word x) -Q 1 (aa.word x)
  rw [hQ 0,hQ 1,hQ 2]
  have RV:=lk 0 u
  simp only [Nat.zero_add] at RV
  norm_num at hm ⊢
  omega
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem jd (b:ℕ) (hb:0<b) :Dp (bb b) :=
  ⟨aV b,by simp only [ne_eq,kS];omega⟩
theorem AR (p:Fin n) (x:Finset (Fin n))
    (h5:bd 5 p x) (h6:bd 6 p x) :False:=by
  obtain ⟨r,u,a,c,w,t,h5⟩ :=h5
  obtain ⟨s,b,v,T,h6⟩ :=h6
  obtain ⟨ha,he⟩ := (Br h5).unique (Bs h6)
  have hlast:=t6 u (bb b) _ _
    (zP c w t h5.2.2.2.2.2.2.1)
    (zP 0 v T h6.2.2.2.2.2.1) he
  obtain ⟨hc,_,_⟩ :=kw c 0 w v (t++dk u) (T++dk (bb b))
    h5.2.2.2.2.2.1 h6.2.2.2.2.1 (by simpa only [tail_append] using he)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hex,_⟩ :=h5
  obtain ⟨_,_,_,_,_,_,hv,hb⟩ :=h6
  exact hex ⟨ha,hc,hv,hlast.trans (congrArg bb hb)⟩
theorem jD {p:Fin n} {x:Finset (Fin n)}
    {r a c d b:ℕ} {u w U:List Bool} {t T:List Sym}
    (h5:kJ p x r u a c w t) (hH:kh x p U 1 (Tail d (bb b) T))
    (hb:0<b) (hv:fy x) (jx:b=vv x 2) (kr:2≤b∨1≤d) :False:=by
  obtain ⟨ha,he⟩ := (Br h5).unique hH
  obtain ⟨hc,hw,_⟩ :=kw c d w (bb b) (t++dk u) (T++dk U)
    h5.2.2.2.2.2.1 (jd b hb) (by simpa only [tail_append] using he)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hex⟩ :=h5
  rcases hex with hex | ⟨zM,RW⟩
  ·exact hex ⟨ha,hv,hw.trans (congrArg bb jx)⟩
  · have hl:=congrArg List.length (hw.symm.trans RW)
    simp only [bb,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at hl
    omega
theorem AS (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h5:bd 5 p x) (h7:bd 7 p x) :False:=by
  obtain ⟨r,u,a,c,w,t,h5⟩ :=h5
  obtain ⟨s,d,b,e,v,T,h7⟩ :=h7
  have hh:=xR h7
  obtain ⟨_,_,_,_,hv,hb,kr⟩ :=h7
  exact jD h5 hh (by rw [hb];exact fb x (by omega) hv) hv hb kr
theorem AT (p:Fin n) (x:Finset (Fin n))
    (h5:bd 5 p x) (h8:bd 8 p x) :False:=by
  obtain ⟨r,u,a,c,w,t,h5⟩ :=h5
  obtain ⟨s,U,d,b,e,h8⟩ :=h8
  have hh:=uP h8
  obtain ⟨_,_,hb,_,_,hv,jx,kr⟩ :=h8
  exact jD h5 hh (by omega) hv jx (by omega)
theorem AU (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h5:bd 5 p x) (h9:bd 9 p x) :False:=by
  obtain ⟨r,u,a,c,w,t,h5⟩ :=h5
  obtain ⟨s,U,d,e,h9⟩ :=h9
  have hb:=IE hn h9
  have hh:=uQ h9
  obtain ⟨_,_,_,_,d9,xS⟩ :=h9
  exact jD h5 hh (by omega) ⟨d9,by omega⟩ hb.symm (by omega)
theorem ki {p:Fin n} {x:Finset (Fin n)}
    {r b d b' :ℕ} {w U:List Bool} {t T:List Sym}
    (hn:2*x.card+3≤n) (h6:wk p x r b w t)
    (hH:kh x p U 1 (Tail d (bb b') T)) (dZ:0<b') (xO:b' ≤b) :False:=by
  obtain ⟨_,he⟩ := (Bs h6).unique hH
  obtain ⟨_,hw,_⟩ :=kw 0 d w (bb b') (t++dk (bb b)) (T++dk U)
    h6.2.2.2.2.1 (jd b' dZ) (by simpa only [tail_append] using he)
  obtain ⟨ht,hQ⟩ :=EC p x hn r b w t h6
  obtain ⟨_,_,_,_,CB,_,hv,jx⟩ :=h6
  have hh:=eB x (by omega) hv b jx w CB t ht hQ
  rw [hw,gy] at hh
  have:=hv.2
  omega
theorem AV (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h6:bd 6 p x) (h7:bd 7 p x) :False:=by
  obtain ⟨r,b,w,t,h6⟩ :=h6
  obtain ⟨s,d,b',e,v,T,h7⟩ :=h7
  have hh:=xR h7
  obtain ⟨_,_,_,_,hv,dZ,_⟩ :=h7
  exact ki hn h6 hh (by rw [dZ];exact fb x (by omega) hv)
    (by have hb:=h6.2.2.2.2.2.2.2;omega)
theorem AW (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h6:bd 6 p x) (h8:bd 8 p x) :False:=by
  obtain ⟨r,b,w,t,h6⟩ :=h6
  obtain ⟨s,U,d,b',e,h8⟩ :=h8
  have hh:=uP h8
  obtain ⟨_,_,dZ,_,_,_,lx,_⟩ :=h8
  exact ki hn h6 hh (by omega)
    (by have hb:=h6.2.2.2.2.2.2.2;omega)
theorem AX (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h6:bd 6 p x) (h9:bd 9 p x) :False:=by
  obtain ⟨r,b,w,t,h6⟩ :=h6
  obtain ⟨s,U,d,e,h9⟩ :=h9
  exact ki hn h6 (uQ h9) (by omega) h6.2.1
theorem xT (e e' :ℕ) (w U:List Bool) (t:List Sym)
    (hw:Dp w) (hU:Dp U) :Tail e w t≠F e' ++dk U:=by
  intro he
  have head (D:List Bool) (hD:Dp D) (T:List Sym) :
      (dk D++T).head? =some .one:=by rw [List.head?_append,dM D hD];rfl
  obtain ⟨_,he⟩ :=bH e e' (dk w++ .free::t) (dk U)
    (head w hw _) (dM U hU) (by simpa [Tail,List.append_assoc] using he)
  exact aO U (by rw [←he];simp)
theorem j6 {p:Fin n} {x:Finset (Fin n)}
    {r c b e d b' e' :ℕ} {w U:List Bool} {t:List Sym}
    (hn:2*x.card+3≤n) (h7:tN p x r c b e w t)
    (hH:kh x p U 1 (Tail d (bb b') (F e')))
    (dZ:0<b') (hU:Dp U) :False:=by
  obtain ⟨_,he⟩ := (xR h7).unique hH
  have hb:0<b:=by
    rw [h7.2.2.2.2.2.1];exact fb x (by omega) h7.2.2.2.2.1
  obtain ⟨_,_,ht⟩ :=kw c d (bb b) (bb b') (Tail e w t) (F e' ++dk U)
    (jd b hb) (jd b' dZ) (by simpa only [tS,List.append_nil,tail_append] using he)
  exact xT e e' w U t h7.2.2.2.1 hU ht
theorem AY (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h7:bd 7 p x) (h8:bd 8 p x) :False:=by
  obtain ⟨r,c,b,e,w,t,h7⟩ :=h7
  obtain ⟨s,U,d,b',e',h8⟩ :=h8
  exact j6 hn h7 (uP h8) (by have:=h8.2.2.1;omega) h8.2.1
theorem AZ (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h7:bd 7 p x) (h9:bd 9 p x) :False:=by
  obtain ⟨r,c,b,e,w,t,h7⟩ :=h7
  obtain ⟨s,U,d,e',h9⟩ :=h9
  exact j6 hn h7 (uQ h9) (by omega) h9.2.1
theorem A0 (p:Fin n) (x:Finset (Fin n))
    (h8:bd 8 p x) (h9:bd 9 p x) :False:=by
  obtain ⟨r,u,c,b,e,h8⟩ :=h8
  obtain ⟨s,U,d,e',h9⟩ :=h9
  obtain ⟨_,he⟩ := (uP h8).unique (uQ h9)
  have hb:=h8.2.2.1
  obtain ⟨hc,hw,_⟩ :=kw c (d+2) (bb b) (bb 1) (F e++dk u) (F e' ++dk U)
    (jd b (by omega)) (jd 1 (by omega)) (by simpa only [tail_append] using he)
  have hl:=congrArg List.length hw
  simp only [bb,List.length_append,List.length_replicate] at hl
  have kr:=h8.2.2.2.2.2.2.2
  omega
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem yZ (m d:ℕ) (X Y:List Sym) (hy:Y.head? =some .one)
    (he:F m++X=F d++Y) :m≤d:=by
  induction m generalizing d with
  | zero=>omega
  | succ m ih=>
    cases d with
    | zero=>
      have hh:=congrArg List.head? he
      simp [F,List.replicate_succ,hy] at hh
    | succ d=>
      have hh:F m++X=F d++Y:=by simpa [F,List.replicate_succ] using he
      have:=ih d hh
      omega
theorem ft {p:Fin n} {x:Finset (Fin n)}
    {r a c a' d:ℕ} {u w:List Bool} {t T:List Sym}
    (hn:2*x.card+3≤n) (h4:wj p x r a c t)
    (hH:kh x p u a' (Tail d w T)) (hw:Dp w)
    (qJ:a' =1∨d≤1) :False:=by
  obtain ⟨ha,he⟩ := (FF h4).unique hH
  have hm:c+2≤d:=by
    apply yZ (c+2) d t (dk w++ .free:: (T++dk u))
      (by rw [List.head?_append,dM w hw];rfl)
    simpa only [tS,List.append_nil,tail_append,Tail,F,←List.replicate_add,
      Nat.add_comm 2 c,List.append_assoc,List.cons_append] using he
  have fp:a=1:=by omega
  have hc:=h4.2.2.2.2.2.2.2
  have UP:c=bw x-3:=by omega
  have hf:=t8 (by omega:2*x.card<n) dS (FF h4)
  obtain ⟨s,j,hj,hs,hp⟩ :=hH
  have hc:=congrArg (List.count Sym.free) hs
  have NB:= (List.rotate_perm (sym x) s).count_eq Sym.free
  have cz (v:List Bool) : (dk v).count .free=0:=List.count_eq_zero.mpr (aO v)
  rw [NB,hf] at hc
  simp only [Tail,List.count_append,List.count_cons,cz,F,List.count_replicate_self,
    beq_self_eq_true,ite_true,Nat.zero_add,Nat.add_zero] at hc
  have IF:3≤bw x:=by unfold bw;omega
  omega
theorem A1 (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h4:bd 4 p x) (h5:bd 5 p x) :False:=by
  obtain ⟨r,a,c,t,h4⟩ :=h4
  obtain ⟨s,u,a',d,w,T,h5⟩ :=h5
  exact ft hn h4 (Br h5) h5.2.2.2.2.2.1 h5.2.2.2.2.2.2.2.2.2.1
theorem A2 (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h4:bd 4 p x) (h6:bd 6 p x) :False:=by
  obtain ⟨r,a,c,t,h4⟩ :=h4
  obtain ⟨s,b,w,T,h6⟩ :=h6
  exact ft hn h4 (Bs h6) h6.2.2.2.2.1 (Or.inl rfl)
theorem A3 (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h4:bd 4 p x) (h7:bd 7 p x) :False:=by
  obtain ⟨r,a,c,t,h4⟩ :=h4
  obtain ⟨s,d,b,e,w,T,h7⟩ :=h7
  have hb:0<b:=by
    rw [h7.2.2.2.2.2.1];exact fb x (by omega) h7.2.2.2.2.1
  exact ft hn h4 (xR h7) (jd b hb) (Or.inl rfl)
theorem A4 (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h4:bd 4 p x) (h8:bd 8 p x) :False:=by
  obtain ⟨r,a,c,t,h4⟩ :=h4
  obtain ⟨s,u,d,b,e,h8⟩ :=h8
  exact ft hn h4 (uP h8) (jd b h8.2.2.1) (Or.inl rfl)
theorem A5 (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h4:bd 4 p x) (h9:bd 9 p x) :False:=by
  obtain ⟨r,a,c,t,h4⟩ :=h4
  obtain ⟨s,u,d,e,h9⟩ :=h9
  exact ft hn h4 (uQ h9) (jd 1 (by omega)) (Or.inl rfl)
theorem y5 (i j:ℕ) (p:Fin n) (x:Finset (Fin n))
    (hn:2*x.card+3≤n) (zQ:4≤ i) (G9:4≤j)
    (hi:bd i p x) (hj:bd j p x) :i=j:=by
  have zR:= (dQ i p x hi).2
  have JK:= (dQ j p x hj).2
  wlog hij:i<j
  · by_cases he:i=j
    ·exact he
    ·exact (this j i p x hn G9 zQ hj hi JK zR (by omega)).symm
  exfalso
  interval_cases i<;>interval_cases j<;>try omega
  all_goals first
    | exact A1 p x hn hi hj
    | exact A2 p x hn hi hj
    | exact A3 p x hn hi hj
    | exact A4 p x hn hi hj
    | exact A5 p x hn hi hj
    | exact AR p x hi hj
    | exact AS p x hn hi hj
    | exact AT p x hi hj
    | exact AU p x hn hi hj
    | exact AV p x hn hi hj
    | exact AW p x hn hi hj
    | exact AX p x hn hi hj
    | exact AY p x hn hi hj
    | exact AZ p x hn hi hj
    | exact A0 p x hi hj
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem A6 (x:Finset (Fin n)) (st:Fin n) (a:ℕ)
    (ho: ∀j<a,st+ (j:Fin n) ∈x)
    (hz: ∀j<a,st+ ((a+j:ℕ) :Fin n) ∉x) :
    ∀d≤2*a,a8 x st d=if d≤a then (d:ℤ) else 2*a-d:=by
  intro d hd
  induction d with
  | zero=>simp [ch]
  | succ d ih=>
    rw [bC,ih (by omega)]
    by_cases h:d<a
    · have hs:dh x (st+ (d:Fin n)) =1:=by simp [dh,ho d h]
      rw [hs]
      split_ifs<;>push_cast<;>omega
    · have hs:dh x (st+ (d:Fin n)) = -1:=by
        have hh:=hz (d-a) (by omega)
        rw [show a+(d-a)=d by omega] at hh
        simp [dh,hh]
      rw [hs]
      split_ifs<;>push_cast<;>omega
theorem qW (x:Finset (Fin n)) (st:Fin n) (a:ℕ) (ha:1≤a)
    (ho: ∀j<a,st+ (j:Fin n) ∈x)
    (hz: ∀j<a,st+ ((a+j:ℕ) :Fin n) ∉x) :
    st+ ((2*a-1:ℕ) :Fin n) ∈fac x:=by
  have hw:=A6 x st a ho hz
  have hr:ret x st=2*a:=by
    apply fP x st (2*a) (by omega)
    ·rw [hw _ (by omega)];split_ifs<;>push_cast<;>omega
    · intro d hd vq
      rw [hw _ (by omega)];split_ifs<;>push_cast<;>omega
  have hs:st∈x:=by simpa using ho 0 (by omega)
  apply Finset.mem_image.mpr
  refine ⟨st,hs,?_⟩
  simp only [cZ,hr]
theorem qv (x:Finset (Fin n)) (st:Fin n) (a:ℕ)
    (ho: ∀j<a,st+ (j:Fin n) ∈x)
    (hz: ∀j<a,st+ ((a+j:ℕ) :Fin n) ∉x) :
    ∀j<a,st+ ((a+j:ℕ) :Fin n) ∈fac x:=by
  intro j hj
  have hh:=qW x (st+ ((a-1-j:ℕ) :Fin n)) (j+1) (by omega)
    (fun k hk=>by
      have nD:=ho (a-1-j+k) (by omega)
      simpa only [Nat.cast_add,add_assoc] using nD)
    (fun k hk=>by
      have gB:=hz k (by omega)
      have he: (st+ ((a-1-j:ℕ) :Fin n)) + ((j+1+k:ℕ) :Fin n) =
          st+ ((a+k:ℕ) :Fin n) :=by
        rw [add_assoc,←Nat.cast_add]
        congr 2
        omega
      rwa [he])
  convert hh using 1
  rw [add_assoc,←Nat.cast_add]
  congr 2
  omega
theorem tg (x:Finset (Fin n)) (st:Fin n) (a:ℕ)
    (ho: ∀j<a,st+ (j:Fin n) ∈x)
    (hf:st+ ((2*a:ℕ) :Fin n) ∉x) :a≤x.card:=by
  have ha:a<n:=by
    by_contra hh
    have hj:2*a % n<a:=lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_neZero n)) (by omega)
    have hm:=ho (2*a % n) hj
    rw [f3] at hm
    exact hf hm
  let A:= (Finset.range a).image (fun j:ℕ=>st+ (j:Fin n))
  have hA:A⊆x:=by
    intro q hq
    obtain ⟨j,hj,rfl⟩ :=Finset.mem_image.mp hq
    exact ho j (Finset.mem_range.mp hj)
  have fC:A.card=a:=by
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj he
    have r4:=add_left_cancel he
    have hv:=congrArg Fin.val r4
    have iP:=Finset.mem_range.mp hi
    have cR:=Finset.mem_range.mp hj
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (by omega:i<n),
      Nat.mod_eq_of_lt (by omega:j<n)] using hv
  rw [←fC]
  exact Finset.card_le_card hA
theorem ky (x:Finset (Fin n)) (st:Fin n) (a:ℕ)
    (hn:2*x.card+3≤n)
    (ho: ∀j<a,st+ (j:Fin n) ∈x)
    (hz: ∀j<a,st+ ((a+j:ℕ) :Fin n) ∉x)
    (hf:st+ ((2*a:ℕ) :Fin n) ∉x)
    (Ha:st+ ((2*a:ℕ) :Fin n) ∉fac x) :
    ∃T,(sym x).rotate st.val=dk (bb a) ++ .free::T∧aU T:=by
  have ha:=tg x st a ho hf
  have hlen:2*a+1≤n:=by omega
  have hzero:=qv x st a ho hz
  let S:= (sym x).rotate st.val
  have LB:S.length=n:=by simp [S]
  have NC:S.take (2*a+1) =dk (bb a) ++ [.free] :=by
    apply List.ext_getElem
    ·simp [LB,dk,bb];omega
    · intro j hj cR
      have sN:j<n:=by simp only [List.length_take,LB] at hj;omega
      have oI:j<2*a+1:=by simp only [List.length_take,LB] at hj;omega
      rw [List.getElem_take]
      have hh:=dX x st.val S rfl j (by omega)
      have hcast: ((st.val+j:ℕ) :Fin n) =st+ (j:Fin n) :=by simp only [Nat.cast_add,Fin.cast_val_eq_self]
      rw [hcast] at hh
      rw [←hh]
      simp only [bO] at cR ⊢
      by_cases gX:j<a
      · rw [(mM x _).mpr (ho j gX)]
        simp [O,Z,List.getElem_append_left,gX]
      · by_cases UQ:j<2*a
        · have cR:j-a<a:=by omega
          have he:a+(j-a)=j:=by omega
          have i8:= (rU x _).mpr ⟨hz (j-a) cR,hzero (j-a) cR⟩
          rw [he] at i8
          rw [i8]
          rw [List.getElem_append_left (by simp [O,Z];omega),
            List.getElem_append_right (by simp [O];omega)]
          simp [Z]
        · have he:j=2*a:=by omega
          subst j
          rw [(rV x _).mpr ⟨hf,Ha⟩]
          rw [List.getElem_append_right (by simp [O,Z];omega)]
          simp [O,Z,two_mul]
  have hs: (sym x).rotate st.val=dk (bb a) ++ .free::S.drop (2*a+1) :=by
    have hh:=List.take_append_drop (2*a+1) S
    rw [NC] at hh
    simpa using hh.symm
  exact ⟨_,hs,fo x (by omega) st.val (dk (bb a)) _ (au _ (aV a)) hs⟩
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem lA (L:List Sym) (h:aU L) :
    (∃c u,ah u∧L=F c++dk u) ∨
    (∃c w T,Dp w∧aU T∧L=Tail c w T) :=by
  obtain ⟨D,Ds,hD,sG,he⟩ :=i2 L h
  cases Ds with
  | nil=>exact Or.inl ⟨0,D,hD,by simpa [F] using he⟩
  | cons E Es=>
    have dy:L=dk D++ .free:: (dk E++eS Es) :=by simpa using he
    have hT:= (jR (dk D) (.free:: (dk E++eS Es)) (dy▸h)
      (by simpa using hD.1)).2
    have JL:= (cF _).mp hT
    by_cases hd:D= []
    · subst D
      have he'' :L= .free:: (dk E++eS Es) :=by simpa using dy
      have hlen: (dk E++eS Es).length<L.length:=by rw [he''];simp
      rcases lA (dk E++eS Es) JL with ⟨c,u,hu,ht⟩ | ⟨c,w,T,hw,hT,ht⟩
      ·exact Or.inl ⟨c+1,u,hu,by rw [he'',ht];simp [F,List.replicate_succ]⟩
      ·exact Or.inr ⟨c+1,w,T,hw,hT,by rw [he'',ht];simp [Tail,F,List.replicate_succ,List.append_assoc]⟩
    ·exact Or.inr ⟨0,D,dk E++eS Es,⟨hD,hd⟩,JL,by simpa [Tail,F] using dy⟩
termination_by L.length
theorem A7 (L:List Sym) (h:aU L) :
    ∃T u,aU T∧nT T∧ah u∧L=T++dk u:=by
  obtain ⟨D,Ds,hD,sG,he⟩ :=i2 L h
  by_cases hd:Ds= []
  · subst Ds
    exact ⟨[],D,fZ,Or.inl rfl,hD,by simpa using he⟩
  · obtain ⟨P,hP⟩ :=List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hd)
    let u:=Ds.getLast hd
    have hu:ah u:=sG u (List.getLast_mem hd)
    have dy:L= (dk D++eS P++ [.free]) ++dk u:=by
      rw [he,hP]
      simp [u,List.append_assoc]
    refine ⟨_,u,?_,?_,hu,dy⟩
    ·exact vl _ _ (dy▸h) (by simpa using hu.1)
    ·right;simp
theorem gd {x:Finset (Fin n)} {r a:ℕ} {T:List Sym}
    (hn:2*x.card<n) (hs: (sym x).rotate r=dk (bb a) ++ .free::T) :
    T.count .free+1=bw x:=by
  have hT:=fo x hn r (dk (bb a)) T (au _ (aV a)) hs
  have ND:=af _ _ (au _ (aV a)) ((cF _).mpr hT)
  have OZ:=lz (dk (bb a) ++ .free::T)
  rw [ND.tot,add_zero,←hs] at OZ
  have qX:=congrArg (List.count Sym.free) hs
  have hr:= (List.rotate_perm (sym x) r).count_eq Sym.free
  have JM: (dk (bb a)).count .free=0:=List.count_eq_zero.mpr (aO _)
  simp only [List.count_append,List.count_cons,JM,beq_self_eq_true,ite_true,Nat.zero_add] at qX
  simp only [List.length_rotate,dq,qm,rW,hr] at OZ
  rw [hr] at qX
  unfold bw
  omega
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem JN (c d:ℕ) :F (c+d) =F c++F d:=by simp only [F,List.replicate_add]
theorem Km (c:ℕ) (hc:2≤c) : .free::F c=F 3++F (c-2) :=by
  rw [←JN]
  simp only [F,show 3+(c-2)=c+1 by omega,List.replicate_succ]
theorem pR (p:Fin n) (x:Finset (Fin n)) (r a c j:ℕ) (T:List Sym)
    (hr:r<n) (ha:1≤a) (hc:2≤c) (hj:j<a)
    (hs: (sym x).rotate r=dk (bb a) ++ .free:: (F c++T))
    (hp: ((r+ (if a%2=0 then a else 0) +j:ℕ) :Fin n) =p)
    (d9:2≤bm x) (dW:a=vv x 1)
    (JO:a%2≠0→3≤a∨c-2=bw x-3) : ∃i,2≤ i∧i≤9∧bd i p x:=by
  have aW: (sym x).rotate r=dk (bb a) ++F 3++ (F (c-2) ++T) :=by
    simpa only [←List.cons_append,Km c hc,List.append_assoc] using hs
  by_cases dE:a%2=0
  · refine ⟨2,by omega,by omega,r,a,F (c-2) ++T,hr,ha,?_,?_,d9,dW,dE⟩
    ·simpa [aN a ha,List.append_assoc] using aW
    ·exact ⟨a+j,by omega,by omega,by simpa [dE,Nat.add_assoc] using hp⟩
  · refine ⟨4,by omega,by omega,r,a,c-2,T,hr,ha,?_,?_,d9,dW,by omega,JO dE⟩
    ·simpa [aN a ha,List.append_assoc] using aW
    ·exact ⟨j,by omega,hj,by simpa [dE] using hp⟩
theorem y6 (x:Finset (Fin n)) (p:Fin n) (r a j:ℕ)
    (u:List Bool) (T:List Sym) (hj:j<a)
    (hs: (sym x).rotate r=dk (bb a) ++ .free:: (T++dk u))
    (hp: ((r+j:ℕ) :Fin n) =p) :
    ∃ s,s<n∧ (sym x).rotate s=dk u++dk (bb a) ++ .free::T∧
      gK p s u.length (u.length+a) :=by
  let A:=dk (bb a) ++ .free::T
  have aW: (sym x).rotate r=A++dk u:=by simpa [A,List.append_assoc] using hs
  have hr:=bx x r A (dk u) aW
  have hl:A.length+u.length=n:=by
    have:=congrArg List.length aW
    simpa only [List.length_rotate,dq,List.length_append,b8] using this.symm
  refine ⟨(r+A.length)%n,Nat.mod_lt _ (Nat.pos_of_neZero n),?_,u.length+j,by omega,by omega,?_⟩
  ·simpa [A,List.append_assoc] using hr
  · rw [Nat.cast_add,f3,Nat.cast_add,Nat.cast_add]
    have hz: (A.length:Fin n) + (u.length:Fin n) =0:=by rw [←Nat.cast_add,hl];simp
    calc
      (r : Fin n) + (A.length:Fin n) + ((u.length:Fin n) + (j:Fin n)) =
          (r:Fin n) + ((A.length:Fin n) + (u.length:Fin n)) + (j:Fin n) :=by ring
      _=p:=by rw [hz,add_zero,←Nat.cast_add];exact hp
theorem CD (x:Finset (Fin n)) (r a b c e:ℕ)
    (ha:1≤a) (hb:1≤b)
    (hs: (sym x).rotate r=dk (bb a) ++ .free:: (F c++dk (bb b) ++F e)) :bm x=2:=by
  have h1:=au (bb a) (aV a)
  have h2:=af _ _ h1 aM
  have h3:=af _ _ h2 (cw c)
  have h4:=af _ _ h3 (au (bb b) (aV b))
  have h5:=af _ _ h4 (cw e)
  have aW: (sym x).rotate r=dk (bb a) ++ [.free] ++F c++dk (bb b) ++F e:=by
    simpa [List.append_assoc] using hs
  have hQ (s:ℕ) :Q s (aa.word x) = (a-s)+(b-s) :=by
    rw [cN x r _ aW h5 (by simp)]
    rw [aE _ _ _ h4,aE _ _ _ h3,aE _ _ _ h2,aE _ _ _ h1]
    simp
  change Q 0 (aa.word x) -Q 1 (aa.word x) =2
  rw [hQ,hQ];omega
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem oJ (u:List Bool) (hu:Dp u) : (dk u).getLast? =some .zero:=by
  obtain ⟨v,hv⟩ :=hu.1.shape hu.2
  rw [hv,dg,b7]
  change ((Sym.one::dk v) ++ [Sym.zero]).getLast? =some Sym.zero
  exact List.getLast?_concat
theorem y7 (e:ℕ) (u:List Bool) (hu:ah u)
    (he:nT (F e++dk u)) :u= [] :=by
  by_contra ax
  have hl: (F e++dk u).getLast? =some .zero:=by
    rw [List.getLast?_append,oJ u ⟨hu,ax⟩];rfl
  rcases he with he | he
  ·simp [he] at hl
  ·rw [he] at hl;cases hl
theorem wC (p:Fin n) (x:Finset (Fin n)) (r a c:ℕ)
    (u w:List Bool) (t:List Sym) (hn:2*x.card+3≤n)
    (hr:r<n) (hu:ah u) (ha:1≤a) (hw:Dp w) (ht:aU t) (il:nT t)
    (hs: (sym x).rotate r=dk u++dk (bb a) ++F c++ [.free] ++dk w++ [.free] ++t)
    (hp:gK p r u.length (u.length+a)) (dW:a=vv x 1) (gN:a%2=1)
    (qJ:a=1∨c≤1) : ∃i,2≤ i∧i≤9∧bd i p x:=by
  by_cases RX: ¬ (a=1∧c=0∧fy x∧u=bb (vv x 2))
  · by_cases RY: ¬ (a=1∧fy x∧w=bb (vv x 2)) ∨ (c=0∧w=[true,false])
    · exact ⟨5,by omega,by omega,r,u,a,c,w,t,hr,hu,ha,
        by simpa [aN a ha,List.append_assoc] using hs,hp,hw,il,dW,gN,qJ,RX,RY⟩
    · have hex:a=1∧fy x∧w=bb (vv x 2) :=by tauto
      have hnot: ¬ (c=0∧w=[true,false]) :=by tauto
      obtain ⟨rfl,hv,rfl⟩ :=hex
      let b:=vv x 2
      have hb:1≤b:=fb x (by omega) hv
      have kr:2≤b∨1≤c:=by
        by_contra hh
        have ua:b=1:=by omega
        have zM:c=0:=by omega
        exact hnot ⟨zM,by change bb b=_;rw [ua];rfl⟩
      rcases lA t ht with ⟨e,v,LC,JP⟩ | ⟨e,v,T,LC,hT,JP⟩
      · have TL:v=[] :=y7 e v LC (JP▸il)
        subst v
        simp only [tS,List.append_nil] at JP
        subst t
        have CE:u≠[] :=by
          intro B8
          have aW: (sym x).rotate r=dk (bb 1) ++ .free:: (F c++dk (bb b) ++F (e+1)) :=by
            have LD:F (e+1) = .free::F e:=by simp only [F,List.replicate_succ]
            simpa only [B8,tS,List.nil_append,b,List.append_assoc,List.cons_append,
              b3,LD] using hs
          have CF:=CD x r 1 b c (e+1) (by omega) hb aW
          have:=hv.1
          omega
        by_cases h8:2≤b∨c=1
        · refine ⟨8,by omega,by omega,r,u,c,b,e,hr,⟨hu,CE⟩,hb,?_,hp,hv,rfl,h8⟩
          simpa only [b,show dk (bb 1) = [.one,.zero] by rfl,aN _ hb,
            List.append_assoc,List.cons_append,List.nil_append,List.append_nil,b3,oC] using hs
        · have ua:b=1:=by omega
          have hc:2≤c:=by omega
          have xS:1<vv x 3:=by have:=hv.2;change b<vv x 3 at this;omega
          refine ⟨9,by omega,by omega,r,u,c-2,e,hr,⟨hu,CE⟩,?_,hp,hv.1,xS⟩
          have RZ:F c++ [.free] =F (c-2) ++F 3:=by
            rw [←JN];simp only [F,←List.replicate_succ'];congr 1;omega
          have aW:=hs
          change (sym x).rotate r=dk u++dk (bb 1) ++F c++ [.free] ++dk (bb b) ++ [.free] ++F e at aW
          rw [ua] at aW
          have LD: [.free] ++F e=F e++ [.free] :=by simpa using (oC e).symm
          have FH: (sym x).rotate r=dk u++ [.one,.zero] ++
              (F c++ [.free]) ++ [.one,.zero] ++ ([.free] ++F e) :=by
            simpa only [show dk (bb 1) = [.one,.zero] by rfl,List.append_assoc] using aW
          rw [RZ,LD] at FH
          simpa only [List.append_assoc] using FH
      · obtain ⟨j,iD,hj,Hb⟩ :=hp
        have hj:j=u.length:=by omega
        subst j
        let s:= (r+u.length)%n
        have aW: (sym x).rotate s= [.one,.zero] ++F c++ [.free] ++O b++Z b++
            F e++ [.free] ++dk v++ [.free] ++ (T++dk u) :=by
          have ij:=bx x r (dk u) _
            (by simpa only [List.append_assoc] using hs)
          simpa [s,b8,JP,Tail,bO,b,O,Z,List.append_assoc,b3] using ij
        refine ⟨7,by omega,by omega,s,c,b,e,v,T++dk u,Nat.mod_lt _ (Nat.pos_of_neZero n),aW,?_,LC,hv,rfl,kr⟩
        exact ⟨0,le_rfl,by omega,by simpa [s,Nat.add_zero,f3] using Hb⟩
  · have hex:a=1∧c=0∧fy x∧u=bb (vv x 2) :=by tauto
    obtain ⟨rfl,rfl,hv,rfl⟩ :=hex
    have hb:1≤vv x 2:=fb x (by omega) hv
    refine ⟨6,by omega,by omega,r,vv x 2,w,t,hr,hb,?_,?_,hw,il,hv,rfl⟩
    · simpa only [show dk (bb 1) = [.one,.zero] by rfl,aN _ hb,F,List.replicate_zero,
        List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using hs
    ·simpa [bb,two_mul] using hp
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
def fJ (p:Fin n) (a:ℕ) (z:Finset (Fin n)) :Prop:=
  ∃ st:Fin n,(∀j<a,st+ (j:Fin n) ∈z) ∧ (∀j<a,st+ ((a+j:ℕ) :Fin n) ∉z) ∧
    st+ ((2*a:ℕ) :Fin n) ∉z∧st+ ((2*a:ℕ) :Fin n) ∉fac z∧
    ∃j<a,p=st+ (((if a % 2=0 then a else 0) +j:ℕ) :Fin n)
theorem xV (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (d9:2≤bm x) (r8:fJ p (vv x 1) x) :
    ∃i,2≤ i∧i≤9∧bd i p x:=by
  obtain ⟨st,ho,hz,hf,Ha,j,hj,hp⟩ :=r8
  let a:=vv x 1
  have ha:1≤a:=by dsimp [a];omega
  obtain ⟨T,hs,hT⟩ :=ky x st a hn ho hz hf Ha
  have bl: ((st.val+(if a%2=0 then a else 0)+j:ℕ) :Fin n) =p:=by
    simpa only [Nat.cast_add,Fin.cast_val_eq_self,add_assoc] using hp.symm
  rcases lA T hT with ⟨c,u,hu,ht⟩ | ⟨c,w,R,hw,hR,ht⟩
  · have hc:=gd (by omega:2*x.card<n) hs
    have R0: (dk u).count .free=0:=List.count_eq_zero.mpr (aO u)
    rw [ht,List.count_append,R0,Nat.add_zero] at hc
    simp only [F,List.count_replicate_self] at hc
    have IF:3≤bw x:=by unfold bw;omega
    exact pR p x st.val a c j (dk u) st.isLt ha (by omega) hj
      (by simpa [ht] using hs) bl d9 rfl (by intro _;right;omega)
  · by_cases JQ:2≤c∧ (a%2=0∨a≠1)
    · apply pR p x st.val a c j (dk w++ .free::R) st.isLt ha JQ.1 hj
        (by simpa [ht,Tail,List.append_assoc] using hs) bl d9 rfl
      intro gN
      left
      have:=JQ.2
      omega
    · by_cases dE:a%2=0
      · have hc:c≤1:=by omega
        refine ⟨3,by omega,by omega,st.val,a,c,w,R,st.isLt,ha,?_,?_,rfl,dE,hc,hw⟩
        ·simpa [ht,Tail,aN a ha,List.append_assoc,b3] using hs
        ·exact ⟨a+j,by omega,by omega,by simpa [dE,Nat.add_assoc] using bl⟩
      · obtain ⟨t,u,LF,il,hu,R1⟩ :=A7 R hR
        have aW: (sym x).rotate st.val=dk (bb a) ++ .free:: (Tail c w t++dk u) :=by
          simpa [ht,R1,tail_append,Tail,List.append_assoc] using hs
        have kV: ((st.val+j:ℕ) :Fin n) =p:=by simpa [dE] using bl
        obtain ⟨r,hr,R2,cB⟩ :=y6 x p st.val a j u (Tail c w t) hj aW kV
        apply wC p x r a c u w t hn hr hu ha hw LF il
          (by simpa [Tail,List.append_assoc,b3] using R2) cB rfl
          (by omega) (by omega)
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem cr (x:Finset (Fin n)) (p:Fin n) (r:ℕ) (A B:List Sym)
    (hs: (sym x).rotate r=A++B) (hp:gK p r A.length (A.length+1)) :
    (sym x).rotate p.val=B++A:=by
  obtain ⟨j,iD,hj,hp⟩ :=hp
  have he:j=A.length:=by omega
  subst j
  have hh:=bx x r A B hs
  have Hc:=congrArg Fin.val hp
  simp only [Fin.val_natCast] at Hc
  rwa [Hc] at hh
theorem aB (x:Finset (Fin n)) (p:Fin n) (s:Sym) (T:List Sym)
    (hs: (sym x).rotate p.val=s::T) :bh x p=s:=by
  have hh:=dX x p.val _ hs 0 (by simp)
  simpa using hh
theorem lB (i:ℕ) (p:Fin n) (x:Finset (Fin n))
    (h:bd i p x) (hs:bh x p= .one) :
    ∃u a B,a%2=1∧kh x p u a B:=by
  obtain ⟨hi,zR⟩ :=dQ i p x h
  have i8:=jW i p x h
  interval_cases i
  ·simp [hs] at i8
  ·simp [hs] at i8
  ·simp [hs] at i8
  · obtain ⟨r,a,c,t,h⟩ :=h
    exact ⟨[],a,_,h.2.2.2.2.2.2.1,FF h⟩
  · obtain ⟨r,u,a,c,w,t,h⟩ :=h
    exact ⟨u,a,_,h.2.2.2.2.2.2.2.2.1,Br h⟩
  · obtain ⟨r,b,w,t,h⟩ :=h
    exact ⟨bb b,1,_,rfl,Bs h⟩
  · obtain ⟨r,c,b,e,w,t,h⟩ :=h
    exact ⟨[],1,_,rfl,xR h⟩
  · obtain ⟨r,u,c,b,e,h⟩ :=h
    exact ⟨u,1,_,rfl,uP h⟩
  · obtain ⟨r,u,c,e,h⟩ :=h
    exact ⟨u,1,_,rfl,uQ h⟩
theorem f4 (i:ℕ) (p:Fin n) (x:Finset (Fin n)) (B:List Sym)
    (hs: (sym x).rotate p.val= .free:: .free::B) : ¬bd i p x:=by
  intro h
  have r9:=aB x p .free _ hs
  have i8:=jW i p x h
  have hi:i=1:=by
    by_contra hi
    simp only [hi,ite_false] at i8
    split_ifs at i8<;>rw [r9] at i8<;>cases i8
  subst i
  obtain ⟨r,u,hr,hu,tW,hp⟩ :=h
  have hh:=cr x p r (dk u) (.free:: .one:: .zero::F (bw x-1))
    (by simpa [List.append_assoc] using tW) (by simpa [b8] using hp)
  have he:=congrArg (fun L:List Sym=>L.tail.head?) (hh.symm.trans hs)
  simp at he
theorem th (i:ℕ) (p:Fin n) (x:Finset (Fin n)) (B:List Sym)
    (hs: (sym x).rotate p.val= .one:: .zero:: .one::B) : ¬bd i p x:=by
  intro h
  obtain ⟨u,a,T,ha,hH⟩ :=lB i p x h (aB x p .one _ hs)
  obtain ⟨r,j,hj,hr,hp⟩ :=hH
  have hh:=a6 x p r a j (dk u) T hj hr (by simpa [b8] using hp)
  have hz:Z a= .zero::Z (a-1) :=by
    conv_lhs=>rw [show a=(a-1)+1 by omega]
    simp [Z,List.replicate_succ]
  have he:O (a-j) ++ .zero:: (Z (a-1) ++ .free:: (T++dk u++O j)) =
      O 1++ .zero:: .one::B:=by
    simpa [hz,O,List.append_assoc] using hh.symm.trans hs
  obtain ⟨_,he⟩ :=jV (a-j) 1 _ _ he
  have dV:=congrArg List.head? he
  cases hd:a-1 with
  | zero=>simp [hd,Z] at dV
  | succ d=>simp [hd,Z,List.replicate_succ] at dV
theorem nX (i:ℕ) (p:Fin n) (x:Finset (Fin n)) (B:List Sym)
    (hs: (sym x).rotate p.val= .one:: .zero:: .zero:: .free::B) : ¬bd i p x:=by
  intro h
  obtain ⟨u,a,T,ha,hH⟩ :=lB i p x h (aB x p .one _ hs)
  obtain ⟨r,j,hj,hr,hp⟩ :=hH
  have hh:=a6 x p r a j (dk u) T hj hr (by simpa [b8] using hp)
  have hz:Z a= .zero::Z (a-1) :=by
    conv_lhs=>rw [show a=(a-1)+1 by omega]
    simp [Z,List.replicate_succ]
  have he:O (a-j) ++ .zero:: (Z (a-1) ++ .free:: (T++dk u++O j)) =
      O 1++ .zero:: (Z 1++ .free::B) :=by
    simpa only [hz,show O 1= [Sym.one] by rfl,show Z 1= [Sym.zero] by rfl,
      List.append_assoc,List.cons_append,List.nil_append] using hh.symm.trans hs
  obtain ⟨_,he⟩ :=jV (a-j) 1 _ _ he
  have dy:= (eJ (a-1) 1 _ _ he).1
  omega
theorem fW (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (h:aa.al.Rel 6 v p x y) : ∃T,(sym y).rotate p.val= .one:: .zero:: .one::T:=by
  obtain ⟨r,b,w,t,hx,hy⟩ :=h
  let A:= [.free] ++O (b-1) ++Z (b-1) ++ [.free]
  have hA:A.length=2*b:=by simp [A,O,Z];have:=hx.2.1;omega
  have hh:=cr y p r A (.one:: .zero:: .one:: (dk w++ .zero::t))
    (by simpa [A,m8,List.append_assoc] using hy) (by rw [hA];exact hx.2.2.2.1)
  exact ⟨_,by simpa using hh⟩
theorem md (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (h:aa.al.Rel 7 v p x y) : ∃T,(sym y).rotate p.val= .free:: .free::T:=by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ :=h
  have hh:=cr y p r [] (iL c b e w t) (by simpa using hy) hx.2.2.1
  exact ⟨_,by simpa [iL,List.append_assoc] using hh⟩
theorem jX (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (h:aa.al.Rel 8 v p x y) : ∃T,(sym y).rotate p.val= .one:: .zero:: .zero:: .free::T:=by
  obtain ⟨r,u,c,b,e,hx,hy⟩ :=h
  have hh:=cr y p r (dk u)
    (.one:: .zero:: .zero:: .free:: (F c++O (b-1) ++Z (b-1) ++ [.free] ++F e++ [.one]))
    (by simpa [kK,List.append_assoc,b3] using hy)
    (by simpa [b8] using hx.2.2.2.2.1)
  exact ⟨_,by simpa [List.append_assoc] using hh⟩
theorem me (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (h:aa.al.Rel 9 v p x y) : ∃T,(sym y).rotate p.val= .free:: .free::T:=by
  obtain ⟨r,u,c,e,hx,hy⟩ :=h
  have hh:=cr y p r (dk u)
    (.free:: .free:: (F c++ [.one,.zero,.free] ++ [.one,.zero] ++F e++ [.free]))
    (by simpa [kg,List.append_assoc] using hy)
    (by simpa [b8] using hx.2.2.2.1)
  exact ⟨_,by simpa [List.append_assoc] using hh⟩
theorem y8 (j:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (h:aa.al.Rel 6 v p x y) : ¬bd j p y:=by
  obtain ⟨r,b,w,t,hx,hy⟩ :=h
  let A:= [.free] ++O (b-1) ++Z (b-1) ++ [.free]
  have hA:A.length=2*b:=by simp [A,O,Z];have:=hx.2.1;omega
  have hh:=cr y p r A (.one:: .zero:: .one:: (dk w++ .zero::t))
    (by simpa [A,m8,List.append_assoc] using hy) (by rw [hA];exact hx.2.2.2.1)
  exact th j p y _ (by simpa using hh)
theorem y9 (j:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (h:aa.al.Rel 7 v p x y) : ¬bd j p y:=by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ :=h
  have hh:=cr y p r [] (iL c b e w t) (by simpa using hy) hx.2.2.1
  exact f4 j p y _ (by simpa [iL,List.append_assoc] using hh)
theorem za (j:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (h:aa.al.Rel 8 v p x y) : ¬bd j p y:=by
  obtain ⟨r,u,c,b,e,hx,hy⟩ :=h
  have hh:=cr y p r (dk u)
    (.one:: .zero:: .zero:: .free:: (F c++O (b-1) ++Z (b-1) ++ [.free] ++F e++ [.one]))
    (by simpa [kK,List.append_assoc,b3] using hy)
    (by simpa [b8] using hx.2.2.2.2.1)
  exact nX j p y _ (by simpa [List.append_assoc] using hh)
theorem zb (j:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (h:aa.al.Rel 9 v p x y) : ¬bd j p y:=by
  obtain ⟨r,u,c,e,hx,hy⟩ :=h
  have hh:=cr y p r (dk u)
    (.free:: .free:: (F c++ [.one,.zero,.free] ++ [.one,.zero] ++F e++ [.free]))
    (by simpa [kg,List.append_assoc] using hy)
    (by simpa [b8] using hx.2.2.2.1)
  exact f4 j p y _ (by simpa [List.append_assoc] using hh)
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem u5 (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (hn:2*x.card+3≤n) (h:aa.al.Rel 7 v p x y)
    (h' :aa.al.Rel 9 v' p x' y) :False:=by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ :=h
  obtain ⟨r',u,c',e',cD,di⟩ :=h'
  have hh:=cr y p r [] (iL c b e w t) (by simpa using hy) hx.2.2.1
  have EH:=cr y p r' (dk u)
    (.free:: .free:: (F c' ++ [.one,.zero,.free] ++ [.one,.zero] ++F e' ++ [.free]))
    (by simpa [kg,List.append_assoc] using di) (by simpa [b8] using cD.2.2.2.1)
  have hs: (sym y).rotate p.val=F (c+3) ++ (dk (bb b) ++F e++ .one:: (dk w++ .zero::t)) :=by
    simp only [iL,List.append_nil,List.append_assoc,List.cons_append,List.nil_append,b3] at hh
    simpa only [bO,F,List.replicate_succ,List.append_assoc,List.cons_append] using hh
  have aW: (sym y).rotate p.val=F (c'+2) ++
      (dk (bb 1) ++ .free:: (dk (bb 1) ++F e' ++ .free::dk u)) :=by
    simpa only [show dk (bb 1) = [.one,.zero] by rfl,F,List.replicate_succ,
      List.append_assoc,List.cons_append,List.nil_append] using EH
  have hb:0<b:=by rw [hx.2.2.2.2.2.1];exact fb x (by omega) hx.2.2.2.2.1
  have head (D:List Bool) (hD:Dp D) (T:List Sym) :
      (dk D++T).head? =some .one:=by rw [List.head?_append,dM D hD];rfl
  obtain ⟨_,hM⟩ :=bH (c+3) (c'+2) _ _
    (by simpa only [List.append_assoc] using head (bb b) (jd b hb) _)
    (head (bb 1) (jd 1 (by omega)) _) (hs.symm.trans aW)
  obtain ⟨_,hT⟩ :=lU b 1 _ _ hb (by omega)
    (by simpa only [List.append_assoc] using hM)
  have JL:F e++ (.one:: (dk w++ .zero::t)) =
      F 1++ (.one:: .zero:: .free:: (F e' ++dk u)) :=by
    simpa only [show dk (bb 1) = [.one,.zero] by rfl,show F 1= [.free] by rfl,
      List.append_assoc,List.cons_append,List.nil_append,b3] using hT
  obtain ⟨_,hW⟩ :=bH e 1 _ _ rfl rfl JL
  have dV:=congrArg (fun L:List Sym=>L.tail.head?) hW
  have hw:=dM w hx.2.2.2.1
  simp [List.head?_append,hw] at dV
theorem ti (i j:ℕ) (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (hn:2*x.card+3≤n) (b6:2*x'.card+3≤n) (hi:6≤ i) (hj:6≤j)
    (h:aa.al.Rel i v p x y) (h' :aa.al.Rel j v' p x' y) :i=j:=by
  have zR:= (dQ i p x (ip i v p x y h)).2
  have JK:= (dQ j p x' (ip j v' p x' y h')).2
  wlog hij:i<j
  · by_cases he:i=j
    ·exact he
    ·exact (this j i v' v p x' x y b6 hn hj hi h' h JK zR (by omega)).symm
  exfalso
  interval_cases i<;>interval_cases j<;>try omega
  · obtain ⟨T,ht⟩ :=fW v p x y h
    obtain ⟨T',mF⟩ :=md v' p x' y h'
    have:=ht.symm.trans mF;simp at this
  · obtain ⟨T,ht⟩ :=fW v p x y h
    obtain ⟨T',mF⟩ :=jX v' p x' y h'
    have:=ht.symm.trans mF;simp at this
  · obtain ⟨T,ht⟩ :=fW v p x y h
    obtain ⟨T',mF⟩ :=me v' p x' y h'
    have:=ht.symm.trans mF;simp at this
  · obtain ⟨T,ht⟩ :=md v p x y h
    obtain ⟨T',mF⟩ :=jX v' p x' y h'
    have:=ht.symm.trans mF;simp at this
  ·exact u5 v v' p x x' y hn h h'
  · obtain ⟨T,ht⟩ :=jX v p x y h
    obtain ⟨T',mF⟩ :=me v' p x' y h'
    have:=ht.symm.trans mF;simp at this
end aa.cf
namespace aa.Top
open ak ag aa.ay Fin.CommRing
theorem tj (m:ℕ) :aX (List.replicate m false) =List.replicate m false:=by
  induction m with
  | zero=>simp
  | succ m ih=>simpa [List.replicate_succ] using congrArg (List.cons false) ih
theorem zc (k m:ℕ) :
    aX (List.replicate (k+1) true++List.replicate (m+1) false) =
      List.replicate k true++List.replicate m false:=by
  induction k with
  | zero=>simp [List.replicate_succ,tj]
  | succ k ih=>
      simpa only [List.replicate_succ,List.cons_append,gq] using
        congrArg (List.cons true) ih
theorem sa (k m:ℕ) :
    Q 0 (List.replicate (k+1) true++List.replicate (m+1) false) -
      Q 1 (List.replicate (k+1) true++List.replicate (m+1) false) =1:=by
  have dV: (List.replicate (k+1) true++List.replicate (m+1) false).head? ≠
      some false:=by simp [List.replicate_succ]
  simp [Q,jP _ dV,zc,List.count_replicate]
theorem mT {n k:ℕ} [NeZero n] (hk:k≤n) (i:Fin n) :
    (word (aa.bP n k i.val)).rotate i.val=
      List.replicate k true++List.replicate (n-k) false:=by
  rw [aa.fQ]
  apply List.ext_getElem (by simp;omega)
  intro j hj cR
  have sN:j<n:=by simpa using hj
  have hm:i+ ((j:ℕ) :Fin n) ∈aa.bP n k i.val↔j<k:=by
    simpa only [Nat.cast_add,Fin.cast_val_eq_self] using
      (aa.ly (i:=i.val) hk sN)
  have LG: ((j:ℕ) :Fin n) = ⟨j,sN⟩ :=by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt sN]
  rw [LG] at hm
  by_cases EL:j<k
  ·simpa [EL] using hm.mpr EL
  ·simpa [List.getElem_append,EL] using (mt hm.mp EL)
theorem oK {n k:ℕ} [NeZero n] (hk:1≤k) (gg:k<n)
    (i:Fin n) :
    Q 0 (word (aa.bP n k i.val)) -Q 1 (word (aa.bP n k i.val)) =1:=by
  have hr: (word (aa.bP n k i.val)) ~r
      (List.replicate k true++List.replicate (n-k) false) :=
    ⟨i.val,mT gg.le i⟩
  rw [ct 0 hr,ct 1 hr]
  have h1:k-1+1=k:=by omega
  have h2:n-k-1+1=n-k:=by omega
  simpa only [h1,h2] using sa (k-1) (n-k-1)
end aa.Top
namespace aa.Top
open ak ag aa.ay aa.Part Fin.CommRing
theorem eK {a:Bool} {l:List Bool}
    (h: (a::l).getLast? ≠some true) :l.getLast? ≠some true:=by
  intro he
  apply h
  simp [List.getLast?_cons,he]
theorem jE: ∀l:List Bool,l.getLast? ≠some true→
    l.count true= (aX l).count true→l=List.replicate l.length false
  | [],_,_=>by simp
  | [true],h,_=>by simp at h
  | false::t,h,he=>by
      have ht:=jE t (eK h) (by simpa using he)
      simpa [List.replicate_succ] using congrArg (List.cons false) ht
  | true::false::t,_,he=>by
      have hl:=dH t
      simp only [List.count_cons,qC] at he
      simp at he
      omega
  | true::true::t,h,he=>by
      have ht:=jE (true::t) (eK h) (by simpa using he)
      have hc:=congrArg (List.count true) ht
      simp [List.count_replicate] at hc
termination_by l=>l.length
theorem ng: ∀l:List Bool,l.getLast? ≠some true→
    l.count true= (aX l).count true+1→
    ∃ a b c,l=List.replicate a false++List.replicate (b+1) true++
      List.replicate (c+1) false
  | [],_,he=>by simp at he
  | [true],h,_=>by simp at h
  | false::t,h,he=>by
      obtain ⟨a,b,c,ht⟩ :=ng t (eK h) (by simpa using he)
      exact ⟨a+1,b,c,by simpa [List.replicate_succ] using congrArg (List.cons false) ht⟩
  | true::false::t,h,he=>by
      have hz:t.count true= (aX t).count true:=by simpa using he
      have ht:=jE t (eK (eK h)) hz
      refine ⟨0,0,t.length,?_⟩
      simpa [List.replicate_succ] using congrArg (fun u=>true::false::u) ht
  | true::true::t,h,he=>by
      obtain ⟨a,b,c,ht⟩ :=ng (true::t) (eK h) (by simpa using he)
      cases a with
      | zero=>
          refine ⟨0,b+1,c,?_⟩
          simpa [List.replicate_succ] using congrArg (List.cons true) ht
      | succ a=>simp [List.replicate_succ] at ht
termination_by l=>l.length
theorem zd {n:ℕ} [NeZero n] :
    Function.Injective (aa.word:Finset (Fin n) →List Bool) :=by
  intro x y he
  have hf:=List.ofFn_inj.mp he
  ext j
  have hj:=congrFun hf j
  simpa using hj
theorem pc {n:ℕ} [NeZero n]
    (x:Finset (Fin n)) (hx:2*x.card<n)
    (ke:Q 0 (aa.word x) -Q 1 (aa.word x) =1) :
    ∃i<n,x=aa.bP n x.card i:=by
  obtain ⟨JR,gV,ef⟩ :=aa.cI x hx
  obtain ⟨Ds,ax,hD,hw,_⟩ :=aa.dm x hx JR gV ef
  have hr:aa.word x ~r xU Ds:= ⟨JR.val,hw⟩
  have hlast: (xU Ds).getLast? ≠some true:=by
    have hh: (xU Ds).getLast? =some false:=by
      apply getLast_flatten _ (by simpa using ax)
      intro U hU
      obtain ⟨D,eD,rfl⟩ :=List.mem_map.mp hU
      exact (hD D eD).getLast
    simp [hh]
  rw [ct 0 hr,ct 1 hr] at ke
  have Qk: (xU Ds).count true= (aX (xU Ds)).count true+1:=by
    have hg: (xU Ds).count true- (aX (xU Ds)).count true=1:=by
      simpa [Q,jl _ hlast] using ke
    omega
  obtain ⟨a,b,c,CH⟩ :=ng (xU Ds) hlast Qk
  have hc: (xU Ds).count true=x.card:=by
    have hq:=ct 0 hr
    simpa [Q,nS] using hq.symm
  have hb:b+1=x.card:=by
    simpa [CH,List.count_replicate] using hc
  have hlen:a+ (b+1) + (c+1) =n:=by
    have hl:=congrArg List.length hw
    simpa [aa.word,CH,Nat.add_assoc] using hl.symm
  let i:Fin n:=JR+ (a:Fin n)
  have ij: (aa.word x).rotate i.val=
      List.replicate x.card true++List.replicate (n-x.card) false:=by
    rw [←mI x JR a,hw,CH,List.append_assoc]
    have ha:a= (List.replicate a false).length:=by simp
    conv_lhs=>arg 2;rw [ha]
    rw [List.rotate_append_length_eq]
    rw [List.append_assoc,←List.replicate_add,hb]
    congr 2
    omega
  refine ⟨i.val,i.isLt,zd (List.rotate_injective i.val ?_)⟩
  exact ij.trans (mT (by omega) i).symm
end aa.Top
namespace aa.Top
theorem qY (k:ℕ) :
    {p:List ℕ | (∀j∈p,0<j) ∧p.sum≤k}.Finite:=by
  induction k with
  | zero=>
      apply (Set.finite_singleton ([] :List ℕ)).subset
      intro p hp
      have hlen:=List.length_le_sum_of_one_le p (fun j hj=>hp.1 j hj)
      have hsum:=hp.2
      have:p.length=0:=by omega
      simpa using List.length_eq_zero_iff.mp this
  | succ k ih=>
      apply ((Set.Finite.image2 List.cons (Set.finite_Iic (k+1)) ih).insert []).subset
      intro p hp
      cases p with
      | nil=>exact Set.mem_insert _ _
      | cons j p=>
          apply Set.mem_insert_of_mem
          refine ⟨j,?_,p,?_,rfl⟩
          · have:=hp.2
            simp only [List.sum_cons] at this
            exact Nat.le_of_add_right_le this
          · refine ⟨fun a ha=>hp.1 a (by simp [ha]),?_⟩
            have hj:=hp.1 j (by simp)
            have hs:=hp.2
            simp only [List.sum_cons] at hs
            omega
theorem qZ {α β:Type*} [LinearOrder β]
    (ψ:α→β) (top:β) (r4: (Set.range ψ).Finite)
    (R:α→α→Prop)
    (cx: ∀a,ψ a≠top→ ∃b,Relation.EqvGen R a b∧ψ a<ψ b) :
    ∀a,∃b,Relation.EqvGen R a b∧ψ b=top:=by
  classical
  intro a
  let S:Set β:= {p | ∃b,Relation.EqvGen R a b∧ψ b=p}
  have hS:S.Finite:=r4.subset (by
    rintro p ⟨b,_,rfl⟩
    exact ⟨b,rfl⟩)
  have ax:S.Nonempty:= ⟨ψ a,a,Relation.EqvGen.refl a,rfl⟩
  obtain ⟨p,hp,Ql⟩ :=hS.exists_maximal ax
  obtain ⟨b,hab,rfl⟩ :=hp
  refine ⟨b,hab,?_⟩
  by_contra h
  obtain ⟨c,kr,b4⟩ :=cx b h
  have hc:ψ c∈S:= ⟨c,hab.trans _ _ _ kr,rfl⟩
  exact (not_le_of_gt b4) (Ql hc (le_of_lt b4))
theorem nY {α:Type*} (k:ℕ) (ψ:α→List ℕ)
    (aH: ∀a j,j∈ψ a→0<j) (hsum: ∀a,(ψ a).sum=k)
    (R:α→α→Prop)
    (cx: ∀a,ψ a≠ [k] →
      ∃b,Relation.EqvGen R a b∧List.Lex (· < ·) (ψ a) (ψ b)) :
    ∀a,∃b,Relation.EqvGen R a b∧ψ b= [k] :=by
  have r4: (Set.range ψ).Finite:= (qY k).subset (by
    rintro p ⟨a,rfl⟩
    exact ⟨aH a,(hsum a).le⟩)
  exact qZ ψ [k] r4 R cx
theorem k7 (p:List ℕ) (k:ℕ) (hsum:p.sum=k) :
    p= [k] ↔p.length=1:=by
  constructor
  · rintro rfl
    rfl
  · intro h
    obtain ⟨j,rfl⟩ :=List.length_eq_one_iff.mp h
    simpa using hsum
open ak ag aa.Part Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem FI (x:Finset (Fin n)) (hk:1≤x.card) (hx:2*x.card<n) :
    bm x=1↔ ∃i<n,x=aa.bP n x.card i:=by
  constructor
  ·exact pc x hx
  · rintro ⟨i,hi,he⟩
    change Q 0 (aa.word x) -Q 1 (aa.word x) =1
    calc
      _ = Q 0 (aa.word (aa.bP n x.card i)) -
          Q 1 (aa.word (aa.bP n x.card i)) :=by rw [←he]
      _=1:=oK hk (by omega) ⟨i,hi⟩
theorem CI (x:Finset (Fin n)) (hk:1≤x.card) (hx:2*x.card<n) :
    aS x= [x.card] ↔bm x=1:=by
  have hsum:= (gJ x hx).2.2.2
  have hlen: (aS x).length=bm x:=by simp [aS,psi,Vl,bm]
  rw [k7 (aS x) x.card hsum,hlen]
theorem Hd {α:Type*} (k:ℕ) (ψ:α→List ℕ) (hP: ∀a,qL k (ψ a))
    (R:α→α→Prop) (cx: ∀a,ψ a≠ [k] → ∃b,Relation.EqvGen R a b∧fx (ψ a) (ψ b)) :
    ∀a,∃b,Relation.EqvGen R a b∧ψ b= [k] :=by
  exact nY k ψ (fun a=> (hP a).2.1)
    (fun a=> (hP a).2.2) R cx
theorem IG {k:ℕ} (hk:1≤k) (hn:2*k<n) (R:aa.V n k→aa.V n k→Prop)
    (cx: ∀v:aa.V n k,aS v.1≠ [k] → ∃w,Relation.EqvGen R v w∧fx (aS v.1) (aS w.1)) :
    ∀v:aa.V n k,∃i,Relation.EqvGen R v (aa.sv n k (by omega) i) :=by
  intro v
  have hP: ∀w:aa.V n k,qL k (aS w.1) :=by
    intro w
    simpa only [w.2] using (gJ w.1 (by simpa only [w.2] using hn)).2
  obtain ⟨w,R3,hw⟩ :=Hd k (fun w:aa.V n k=>aS w.1) hP R cx v
  have O0:1≤w.1.card:=by simpa only [w.2] using hk
  have O1:2*w.1.card<n:=by simpa only [w.2] using hn
  have d9:bm w.1=1:= (CI w.1 O0 O1).mp (by simpa only [w.2] using hw)
  obtain ⟨i,_,hi⟩ := (FI w.1 O0 O1).mp d9
  have he:w=aa.sv n k (by omega) i:=Subtype.ext (by simpa only [aa.sv,w.2] using hi)
  exact ⟨i,he▸R3⟩
end aa.Top
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem xW (x:Finset (Fin n)) (w:List Bool) (hw:Dp w)
    (a:ℕ) (ha:1≤a) (R:List Sym)
    (hQ: ∀s,Q s (aa.word x) =aa.bq s w+aa.bq s (bb a) +SQ s R) :
    2≤bm x:=by
  have h0:=hQ 0
  have h1:=hQ 1
  have dG:=fE w hw
  have hm:=jU 0 R
  simp only [Nat.zero_add] at hm
  simp only [mw,Nat.sub_zero] at h0 h1
  change 2≤Q 0 (aa.word x) -Q 1 (aa.word x)
  omega
theorem EM (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r a c:ℕ) (w:List Bool) (t:List Sym) (h:tM p x r a c w t) :2≤bm x:=by
  have hs:= (EB p x hn r a c w t h).2
  obtain ⟨_,ha,_,_,_,_,_,hw⟩ :=h
  exact xW x w hw a ha t hs
theorem mf (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (a c:ℕ) (w:List Bool) (t:List Sym)
    (h:kJ p x r u a c w t) :2≤bm x∧ (u≠ [] →3≤bm x) :=by
  have hs:= (uO p x hn r u a c w t h).2
  obtain ⟨_,hu,ha,_,_,hw,_⟩ :=h
  have h0:=hs 0
  have h1:=hs 1
  have dG:=fE w hw
  have hm:=jU 0 t
  have mR:=lk 0 u
  simp only [Nat.zero_add] at mR
  simp only [Nat.zero_add] at hm
  simp only [mw,Nat.sub_zero] at h0 h1
  change 2≤Q 0 (aa.word x) -Q 1 (aa.word x) ∧
    (u≠ [] →3≤Q 0 (aa.word x) -Q 1 (aa.word x))
  constructor
  ·omega
  · intro ax
    have:=fE u ⟨hu,ax⟩
    omega
theorem pS (i:ℕ) (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h:bd i p x) :2≤bm x:=by
  obtain ⟨CA,LA⟩ :=dQ i p x h
  interval_cases i
  · obtain ⟨r,u,h⟩ :=h
    have h0:=xD p x hn r u h 0
    have h1:=xD p x hn r u h 1
    have hu:=fE u h.2.1
    simp only [ite_true,ite_false,Nat.one_ne_zero] at h0 h1
    change 2≤Q 0 (aa.word x) -Q 1 (aa.word x)
    omega
  ·obtain ⟨r,a,t,_,_,_,_,h,_⟩ :=h;exact h
  ·obtain ⟨r,a,c,w,t,h⟩ :=h;exact EM p x hn r a c w t h
  ·obtain ⟨r,a,c,t,_,_,_,_,h,_⟩ :=h;exact h
  ·obtain ⟨r,u,a,c,w,t,h⟩ :=h;exact (mf p x hn r u a c w t h).1
  ·obtain ⟨r,b,w,t,_,_,_,_,_,_,hv,_⟩ :=h;have:=hv.1;omega
  ·obtain ⟨r,c,b,e,w,t,_,_,_,_,hv,_⟩ :=h;have:=hv.1;omega
  ·obtain ⟨r,u,c,b,e,_,_,_,_,_,hv,_⟩ :=h;have:=hv.1;omega
  ·obtain ⟨r,u,c,e,_,_,_,_,hv,_⟩ :=h;omega
theorem kE (x y:Finset (Fin n)) (A B:ℕ)
    (hQ: ∀s,Q s (aa.word y) + (if s≤A then 1 else 0) =
      Q s (aa.word x) + (if s≤B then 1 else 0)) :bm x≤bm y+1:=by
  have h0:=hQ 0
  have h1:=hQ 1
  simp only [Nat.zero_le,ite_true] at h0
  change Q 0 (aa.word x) -Q 1 (aa.word x) ≤
    Q 0 (aa.word y) -Q 1 (aa.word y) +1
  split_ifs at h1<;>omega
theorem xX (x y:Finset (Fin n)) (A B:ℕ) (hA:1≤A) (hB:1≤B)
    (hQ: ∀s,Q s (aa.word y) + (if s≤A then 1 else 0) =
      Q s (aa.word x) + (if s≤B then 1 else 0)) :bm y=bm x:=by
  have h0:=hQ 0
  have h1:=hQ 1
  simp only [Nat.zero_le,hA,hB,ite_true] at h0 h1
  change Q 0 (aa.word y) -Q 1 (aa.word y) =Q 0 (aa.word x) -Q 1 (aa.word x)
  omega
theorem u6 (i:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (hn:2*x.card+3≤n) (h:aa.al.Rel i v p x y) (CJ:bm y=1) :
    i=1∨i=5:=by
  have hp:=ip i v p x y h
  obtain ⟨CA,LA⟩ :=dQ i p x hp
  have vr:=pS i p x hn hp
  have hc:=dj i v p x y hn h
  have hlen (z:Finset (Fin n)) : (aS z).length=bm z:=by simp [aS,psi,Vl,bm]
  interval_cases i
  ·exact Or.inl rfl
  · obtain ⟨r,a,t,hx,hy⟩ :=h
    have hs:=e8 x y (by omega) r a t v hx.2.1
      (by simpa [aN a hx.2.1,F,List.append_assoc] using hx.2.2.1)
      (by simpa [m6,bO,List.append_assoc] using hy)
    have h0:=hs 0
    have h1:=hs 1
    have ha:=hx.2.1
    have dE:=hx.2.2.2.2.2.2
    simp only [Nat.zero_le,ite_true,show ¬ (1:ℕ) ≤0 by omega,ite_false] at h0 h1
    change Q 0 (aa.word y) -Q 1 (aa.word y) =1 at CJ
    change 2≤Q 0 (aa.word x) -Q 1 (aa.word x) at vr
    split_ifs at h1<;>omega
  · obtain ⟨r,a,c,w,t,hx,hy⟩ :=h
    have hs:=yR p x y hn r a c w t hx hy
    obtain ⟨_,ha,_,_,_,dE,_,hw⟩ :=hx
    have he:=xX x y (a-1) (cv w) (by omega) (height_pos w hw) hs
    omega
  · obtain ⟨r,a,c,t,hx,hy⟩ :=h
    have hs:=e8 x y (by omega) r a (F c++t) v hx.2.1
      (by simpa [aN a hx.2.1,F,List.append_assoc] using hx.2.2.1)
      (by simpa [l7,bO,List.append_assoc] using hy)
    have h0:=hs 0
    have h1:=hs 1
    simp only [Nat.zero_le,ite_true,show ¬ (1:ℕ) ≤0 by omega,ite_false] at h0 h1
    change Q 0 (aa.word y) -Q 1 (aa.word y) =1 at CJ
    change 2≤Q 0 (aa.word x) -Q 1 (aa.word x) at vr
    split_ifs at h1<;>omega
  ·exact Or.inr rfl
  · obtain ⟨r,b,w,t,hx,hy⟩ :=h
    have hh:=kE x y _ _ (EA p x y hn r b w t hx hy)
    obtain ⟨_,_,_,_,_,_,hv,_⟩ :=hx
    have:=hv.1
    omega
  · obtain ⟨r,c,b,e,w,t,hx,hy⟩ :=h
    have hh:=kE x y _ _ (yS p x y hn r c b e w t hx hy)
    obtain ⟨_,_,_,_,hv,_⟩ :=hx
    have:=hv.1
    omega
  · obtain ⟨r,u,c,b,e,hx,hy⟩ :=h
    have hh:=kE x y _ _ (EG p x y hn r u c b e hx hy)
    obtain ⟨_,_,_,_,_,hv,_⟩ :=hx
    have:=hv.1
    omega
  · have h' :aa.al.Rel 9 false p x y:=h
    have he:=congrArg List.length (Jr p x y hn h')
    rw [hlen,hlen] at he
    omega
theorem A8 (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r:ℕ) (u:List Bool) (a c:ℕ) (w:List Bool) (t:List Sym)
    (hx:kJ p x r u a c w t) (hy: (sym y).rotate r=jv u a c w t)
    (CJ:bm y=1) :a=1∧u= [] :=by
  have hs:=qS p x y hn r u a c w t hx hy
  have hb:=mf p x hn r u a c w t hx
  have hh:=kE x y _ _ hs
  obtain ⟨_,_,ha,_,_,hw,_⟩ :=hx
  have fp:a=1:=by
    by_contra h
    have he:=xX x y (a-1) (cv w) (by omega) (height_pos w hw) hs
    omega
  refine ⟨fp,?_⟩
  by_contra hu
  have:=hb.2 hu
  omega
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem q4 (s t:Sym) (B2:t≠s) (a b:ℕ) (X Y:List Sym)
    (h:List.replicate a s++t::X=List.replicate b s++t::Y) :a=b∧X=Y:=by
  induction a generalizing b with
  | zero=>
    cases b with
    | zero=>simpa using h
    | succ b=>
      have hh:=congrArg List.head? h
      simp [List.replicate_succ] at hh
      exact absurd hh B2
  | succ a ih=>
    cases b with
    | zero=>
      have hh:=congrArg List.head? h
      simp [List.replicate_succ] at hh
      exact absurd hh.symm B2
    | succ b=>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨h1,h2⟩ :=ih b h
      exact ⟨by omega,h2⟩
theorem wD (j j' :ℕ) (X Y:List Sym)
    (h:X++ .one::Z j=Y++ .one::Z j') :j=j' :=by
  have h' :List.replicate j Sym.zero++Sym.one::X.reverse=
      List.replicate j' Sym.zero++Sym.one::Y.reverse:=by
    have hr:=congrArg List.reverse h
    simpa [Z,List.reverse_append,List.append_assoc] using hr
  exact (q4 .zero .one (by decide) j j' _ _ h').1
theorem He (a:ℕ) (ha:1≤a) :O a=O (a-1) ++ [.one] :=by
  conv_lhs=>rw [show a= (a-1) +1 by omega]
  simp [O,List.replicate_succ']
theorem aO (u:List Bool) :Sym.free∉dk u:=by
  simp only [dk,List.mem_map,not_exists,not_and]
  intro b _;cases b<;>simp
theorem q5 {u v:List Bool} (h:dk u=dk v) :u=v:=by
  have hi:Function.Injective (fun b:Bool=>if b then Sym.one else Sym.zero) :=by
    intro a b hab;cases a<;>cases b<;>simp_all
  exact (List.map_injective_iff.mpr hi) h
theorem u7 (m:ℕ) :dk (List.replicate m true) =O m:=by simp [dk,O]
theorem ub (m:ℕ) :dk (List.replicate m false) =Z m:=by simp [dk,Z]
theorem A9 (P H:List Sym) (m:ℕ) (q:List Bool) (hH:H.head? =some .one)
    (h:P++H=F m++dk q) : ∃c d,q=c++d∧dk d=H:=by
  rcases List.append_eq_append_iff.mp h with ⟨as,h1,h2⟩ | ⟨bs,h1,h2⟩
  · cases as with
    | nil=>exact ⟨[],q,rfl,by simpa using h2.symm⟩
    | cons s as=>
      have hs:s∈F m:=by rw [h1];simp
      have aW:s= .free:=List.eq_of_mem_replicate hs
      rw [h2,aW] at hH
      simp at hH
  · obtain ⟨l1,l2,hq,-,zL⟩ :=List.map_eq_append_iff.mp h2
    exact ⟨l1,l2,hq,zL⟩
theorem ir (A B T:List Sym) (m:ℕ) (hT:Sym.free∉T)
    (h:A++ .free::B=F m++T) :A=F A.length:=by
  rcases List.append_eq_append_iff.mp h with ⟨as,h1,h2⟩ | ⟨bs,h1,h2⟩
  · apply List.eq_replicate_iff.mpr
    refine ⟨rfl,fun b hb=> ?_⟩
    have:b∈F m:=by rw [h1];simp [hb]
    exact List.eq_of_mem_replicate this
  ·exact absurd (by rw [h2];simp:Sym.free∈T) hT
theorem vs (E:List Bool) (h: ∀b∈E,b=true) :ht E=E.length:=by
  induction E with
  | nil=>simp
  | cons b E ih=>
    have hb:=h b (by simp)
    subst hb
    rw [c3,ih (fun c hc=>h c (by simp [hc]))]
    simp;ring
theorem uc (E:List Bool) (h: ∀b∈E,b=false) :ht E= -(E.length:ℤ) :=by
  induction E with
  | nil=>simp
  | cons b E ih=>
    have hb:=h b (by simp)
    subst hb
    rw [c3,ih (fun c hc=>h c (by simp [hc]))]
    simp
theorem ze (u c:List Bool) (hu:ah u) (a:ℕ) (ha:1≤a)
    (h:true::u=c++ (List.replicate a true++List.replicate (a-1) false)) :
    u=bb (a-1) :=by
  cases c with
  | nil=>
    rw [show a= (a-1) +1 by omega,List.replicate_succ] at h
    simp only [List.nil_append,List.cons_append,List.cons.injEq,true_and] at h
    simpa [bb] using h
  | cons b c=>
    simp only [List.cons_append,List.cons.injEq] at h
    obtain ⟨-,h⟩ :=h
    have h0:=hu.1
    have hp:=hu.2 c.length
    rw [h] at h0 hp
    rw [List.take_left' rfl] at hp
    rw [bB,bB,vs _ (fun b hb=>List.eq_of_mem_replicate hb),
      uc _ (fun b hb=>List.eq_of_mem_replicate hb)] at h0
    simp at h0
    omega
theorem iN (w w' :List Bool) (hw:ah w) (dG:ah w')
    (X Y:List Sym) (h:dk w++ .zero::X=dk w' ++ .zero::Y) :w=w' ∧X=Y:=by
  have key (w w' :List Bool) (hw:ah w) (dG:ah w') (X Y:List Sym) (as:List Sym)
      (h1:dk w' =dk w++as) (h2:Sym.zero::X=as++Sym.zero::Y) :as= [] :=by
    obtain ⟨l1,l2,he,GO,zL⟩ :=List.map_eq_append_iff.mp h1
    have IH:l1=w:=q5 GO
    subst IH
    cases l2 with
    | nil=>simpa using zL.symm
    | cons e E=>
      exfalso
      have R4:e=false:=by
        have hh:=congrArg List.head? h2
        rw [←zL] at hh
        cases e<;>simp [dk] at hh ⊢
      subst R4
      have hp:=dG.2 (l1++ [false]).length
      rw [he,show l1++false::E= (l1++ [false]) ++E by simp,List.take_left' rfl] at hp
      rw [bB,hw.1] at hp
      simp at hp
  rcases List.append_eq_append_iff.mp h with ⟨as,h1,h2⟩ | ⟨bs,h1,h2⟩
  · have ha:=key w w' hw dG X Y as h1 h2
    subst ha
    have:=q5 (by simpa using h1)
    exact ⟨this.symm,by simpa using h2⟩
  · have hb:=key w' w dG hw Y X bs h1 h2
    subst hb
    have:=q5 (by simpa using h1)
    exact ⟨this,by simpa using h2.symm⟩
theorem zf (E u:List Bool) (m:ℕ) (hu:ah u) (h:E++u=bb m) :
    u= [] ∨u=bb m:=by
  rcases List.append_eq_append_iff.mp h with ⟨as,h1,h2⟩ | ⟨bs,h1,h2⟩
  ·
    have hE: ∀b∈E,b=true:=fun b hb=>
      List.eq_of_mem_replicate (by rw [h1];simp [hb] :b∈List.replicate m true)
    have h0:=hu.1
    have hb:=congrArg ht h
    rw [bB,h0,vs E hE] at hb
    have xO:ht (bb m) =0:= (aV m).1
    rw [xO] at hb
    have ud:E= [] :=List.length_eq_zero_iff.mp (by omega)
    subst ud
    right;simpa using h
  · have hU: ∀b∈u,b=false:=fun b hb=>
      List.eq_of_mem_replicate (by rw [h2];simp [hb] :b∈List.replicate m false)
    have h0:=hu.1
    rw [uc u hU] at h0
    left;exact List.length_eq_zero_iff.mp (by omega)
theorem oL (x:Finset (Fin n)) (hx:2*x.card<n) (r:ℕ) (L:List Sym)
    (h: (sym x).rotate r= .free::L) :aU (.free::L) :=by
  obtain ⟨Ds,-,hD,he⟩ :=mP x hx r L h
  rw [he];exact zI Ds hD
theorem mU (x:Finset (Fin n)) (hx:2*x.card<n) (r a m:ℕ) (ha:1≤a)
    (hs: (sym x).rotate r= .free:: (F m++dk (bb a))) :bm x=1:=by
  have hg:=oL x hx r _ hs
  have hQ (s:ℕ) :Q s (aa.word x) =a-s:=by
    rw [cN x r _ hs hg (by simp),d3,aE _ _ _ (cw m),tT,
      cY,mw]
    simp
  change Q 0 (aa.word x) -Q 1 (aa.word x) =1
  rw [hQ,hQ];omega
theorem vt (x:Finset (Fin n)) (hx:2*x.card<n) (r:ℕ) (w:List Bool)
    (hw:Dp w) (R:List Sym) (hs: (sym x).rotate r= .free:: (dk w++R)) :
    vv x 1≤cv w:=by
  have hg:=oL x hx r _ hs
  have hg' :aU (dk w++R) := (cF _).mp hg
  have hR:aU R:= (jR (dk w) R hg' (by rw [Js];exact hw.1.1)).2
  apply f9 x hx w hw R hR
  intro s
  rw [cN x r _ hs hg (by simp),d3,aE _ _ _ (au w hw.1),cY]
theorem Hf (x:Finset (Fin n)) (hx:2*x.card<n) (r:ℕ) (R:List Sym)
    (hs: (sym x).rotate r= .free:: .one:: .zero::R) :vv x 1≤1:=by
  have h:=vt x hx r (bb 1) (jd 1 (by omega)) R (by simpa [bb,dk] using hs)
  simpa using h
theorem pT (x:Finset (Fin n)) (hx:2*x.card<n) (s:ℕ) :
    (dA (Vl (aa.word x))).countP (fun v=>decide (s<v)) =bc (aa.word x) s:=by
  have hc:=List.Perm.countP_eq (fun v=>decide (s<v))
    (List.mergeSort_perm (Vl (aa.word x)) (fun a b=>decide (a≤b)))
  change (dA (Vl (aa.word x))).countP _=_ at hc
  rw [hc]
  exact i1 _ (cp x hx) s
theorem vu (x:Finset (Fin n)) (hx:2*x.card<n) (m:ℕ) (hm:1≤ m)
    (hN:3≤bm x) (h1:bm x≤bc (aa.word x) (m-1) +1)
    (h2:bc (aa.word x) m+2=bm x) :fy x∧vv x 2=m:=by
  have hlen: (dA (Vl (aa.word x))).length=bm x:=by simp [dA,bm]
  have e2:=fI x hx 1 (by omega)
  have e3:=fI x hx 2 (by omega)
  have hp: (dA (Vl (aa.word x))).Pairwise (· ≤ ·) :=List.pairwise_mergeSort' _ _
  have c1:=pT x hx (m-1)
  have c2:=pT x hx m
  cases he:dA (Vl (aa.word x)) with
  | nil=>simp [he] at hlen;omega
  | cons a as=>
    cases as with
    | nil=>simp [he] at hlen;omega
    | cons b bs=>
      cases bs with
      | nil=>simp [he] at hlen;omega
      | cons c cs=>
        rw [he] at hp hlen c1 c2 e2 e3
        simp only [List.getD_cons_succ,List.getD_cons_zero,Nat.reduceAdd] at e2 e3
        have hab:a≤b:= (List.pairwise_cons.mp hp).1 b (by simp)
        have kr:b≤c:= (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
        have kW: ∀d∈cs,c≤d:= (List.pairwise_cons.mp
          (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1
        simp only [List.length_cons] at hlen
        simp only [List.countP_cons,decide_eq_true_eq] at c1 c2
        have k1:=List.countP_le_length (p:=fun v=>decide (m-1<v)) (l:=cs)
        have k2:=List.countP_le_length (p:=fun v=>decide (m<v)) (l:=cs)
        have UR:b≤ m:=by
          by_contra hh
          have fL:cs.countP (fun v=>decide (m<v)) =cs.length:=
            List.countP_eq_length.mpr (fun d hd=>by have:=kW d hd;simp;omega)
          split_ifs at c2<;>omega
        have US:m<c:=by
          by_contra hh
          split_ifs at c2<;>omega
        have vh:m≤b:=by
          by_contra hh
          split_ifs at c1<;>omega
        refine ⟨⟨hN,?_⟩,?_⟩
        ·rw [←e2,←e3];omega
        ·rw [←e2];omega
theorem oM (x:Finset (Fin n)) (hx:2*x.card<n) (h2:2≤bm x)
    (s:ℕ) (hs:s<vv x 2) :bm x≤bc (aa.word x) s+1:=by
  have hlen: (dA (Vl (aa.word x))).length=bm x:=by simp [dA,bm]
  have e2:=fI x hx 1 (by omega)
  have hp: (dA (Vl (aa.word x))).Pairwise (· ≤ ·) :=List.pairwise_mergeSort' _ _
  have c:=pT x hx s
  cases he:dA (Vl (aa.word x)) with
  | nil=>simp [he] at hlen;omega
  | cons a as=>
    cases as with
    | nil=>simp [he] at hlen;omega
    | cons b bs=>
      rw [he] at hp hlen c e2
      simp only [List.getD_cons_succ,List.getD_cons_zero,Nat.reduceAdd] at e2
      have EJ: ∀d∈bs,b≤d:= (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1
      have fL:bs.countP (fun v=>decide (s<v)) =bs.length:=
        List.countP_eq_length.mpr (fun d hd=>by have:=EJ d hd;simp;omega)
      simp only [List.length_cons] at hlen
      simp only [List.countP_cons,decide_eq_true_eq] at c
      split_ifs at c<;>omega
theorem zh (x:Finset (Fin n)) (hx:2*x.card<n) (h1:1≤bm x)
    (s:ℕ) (hs:vv x 1≤ s) :bc (aa.word x) s+1≤bm x:=by
  have hlen: (dA (Vl (aa.word x))).length=bm x:=by simp [dA,bm]
  have e1:=fI x hx 0 (by omega)
  have c:=pT x hx s
  cases he:dA (Vl (aa.word x)) with
  | nil=>simp [he] at hlen;omega
  | cons a as=>
    rw [he] at hlen c e1
    simp only [List.getD_cons_zero,Nat.reduceAdd] at e1
    have k:=List.countP_le_length (p:=fun v=>decide (s<v)) (l:=as)
    simp only [List.length_cons] at hlen
    simp only [List.countP_cons,decide_eq_true_eq] at c
    split_ifs at c<;>omega
theorem sb (x y:Finset (Fin n)) (A B:ℕ)
    (hQ: ∀s,Q s (aa.word y) + (if s≤A then 1 else 0) =
      Q s (aa.word x) + (if s≤B then 1 else 0)) (s:ℕ) :
    bc (aa.word y) s+ (if s=A then 1 else 0) =
      bc (aa.word x) s+ (if s=B then 1 else 0) :=by
  have h0:=hQ s
  have h1:=hQ (s+1)
  have my:=mL (aa.word y) s
  have mx:=mL (aa.word x) s
  simp only [bc]
  split_ifs at h0 h1 ⊢ <;>omega
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem ue (x:Finset (Fin n)) (p:Fin n) (r:ℕ) (A B:List Sym)
    (hs: (sym x).rotate r=A++B) (hp: ((r+A.length:ℕ) :Fin n) =p) :
    (sym x).rotate p.val=B++A:=by
  have hh:=bx x r A B hs
  have Hc:=congrArg Fin.val hp
  simp only [Fin.val_natCast] at Hc
  rwa [Hc] at hh
theorem zi (a j:ℕ) (hj:j≤a) :Z a=Z j++Z (a-j) :=by
  simp only [Z,←List.replicate_add];congr 1;omega
theorem zS (a:ℕ) (ha:1≤a) :
    [Sym.one] ++O (a-1) ++Z (a-1) ++ [Sym.zero] =O a++Z a:=by
  rw [←bO,aN a ha]
theorem xY (m:ℕ) (hm:1≤ m) :F m= .free::F (m-1) :=by
  conv_lhs=>rw [show m= (m-1) +1 by omega]
  simp [F,List.replicate_succ]
theorem Bt {v:Bool} {p:Fin n} {x y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (h:aa.al.Rel 1 v p x y) :
    ∃u,Dp u∧ (sym y).rotate p.val= .zero:: (F (bw x) ++ .one::dk u) :=by
  obtain ⟨r,u,⟨hr,hu,hs,hp⟩,hy⟩ :=h
  have hh:=cr y p r (dk u) (.zero:: .free:: .free:: (F (bw x-2) ++ [.one]))
    (by simpa [ju,List.append_assoc] using hy) (by simpa [b8] using hp)
  have hl:3≤bw x:=by unfold bw;omega
  have hF:F (bw x) = .free:: .free::F (bw x-2) :=by
    conv_lhs=>rw [show bw x= (bw x-2) +1+1 by omega]
    simp [F,List.replicate_succ]
  refine ⟨u,hu,?_⟩
  rw [hh,hF];simp [List.append_assoc]
theorem uf (y:Finset (Fin n)) (p:Fin n) (r a:ℕ) (R:List Sym) (ha:1≤a)
    (hy: (sym y).rotate r= [.free] ++O (a-1) ++Z (a-1) ++ [.free] ++R)
    (hp:gK p r a (2*a)) :
    (∃ m j,1≤ m∧m+j=a-1∧
        (sym y).rotate p.val=Z m++ .free:: (R++ .free:: (O (a-1) ++Z j))) ∨
      (sym y).rotate p.val= .free:: (R++ .free:: (O (a-1) ++Z (a-1))) :=by
  obtain ⟨j,iD,nC,hp⟩ :=hp
  by_cases hj:j+1<2*a
  · left
    refine ⟨a-1- (j-a),j-a,by omega,by omega,?_⟩
    have hh:=ue y p r ([.free] ++O (a-1) ++Z (j-a))
      (Z (a-1- (j-a)) ++ .free::R)
      (by rw [hy,zi (a-1) (j-a) (by omega)];simp [List.append_assoc])
      (by convert hp using 3;simp [O,Z];omega)
    rw [hh];simp [List.append_assoc]
  · right
    have hh:=ue y p r ([.free] ++O (a-1) ++Z (a-1)) (.free::R)
      (by rw [hy];simp [List.append_assoc])
      (by convert hp using 3;simp [O,Z];omega)
    rw [hh];simp [List.append_assoc]
theorem pU {v:Bool} {p:Fin n} {x y:Finset (Fin n)} (h:aa.al.Rel 2 v p x y) :
    ∃ r a t,Cc p x r a t∧
      ((∃m j,1≤ m∧m+j=a-1∧
        (sym y).rotate p.val=Z m++ .free:: ((bo v++t) ++ .free:: (O (a-1) ++Z j))) ∨
       (sym y).rotate p.val= .free:: ((bo v++t) ++ .free:: (O (a-1) ++Z (a-1)))) :=by
  obtain ⟨r,a,t,hx,hy⟩ :=h
  exact ⟨r,a,t,hx,uf y p r a (bo v++t) hx.2.1
    (by rw [hy];simp [m6,List.append_assoc]) hx.2.2.2.1⟩
theorem pV {v:Bool} {p:Fin n} {x y:Finset (Fin n)} (h:aa.al.Rel 3 v p x y) :
    ∃ r a c w t,tM p x r a c w t∧
      ((∃m j,1≤ m∧m+j=a-1∧
        (sym y).rotate p.val=Z m++ .free::
          ((F c++ .one:: (dk w++ .zero::t)) ++ .free:: (O (a-1) ++Z j))) ∨
       (sym y).rotate p.val= .free::
          ((F c++ .one:: (dk w++ .zero::t)) ++ .free:: (O (a-1) ++Z (a-1)))) :=by
  obtain ⟨r,a,c,w,t,hx,hy⟩ :=h
  exact ⟨r,a,c,w,t,hx,uf y p r a _ hx.2.1
    (by rw [hy];simp [m7,List.append_assoc]) hx.2.2.2.1⟩
theorem wE (y:Finset (Fin n)) (p:Fin n) (r a:ℕ) (U R:List Sym) (ha:1≤a)
    (hy: (sym y).rotate r=U++ [.free] ++O (a-1) ++Z (a-1) ++ [.free] ++R)
    (hp:gK p r U.length (U.length+a)) :
    (sym y).rotate p.val= .free:: (O (a-1) ++Z (a-1) ++ .free:: (R++U)) ∨
      ∃ j,j<a-1∧ (sym y).rotate r= (U++ [.free]) ++dk (bb (a-1)) ++ .free::R∧
        ((r+ (U++ [Sym.free]).length+j:ℕ) :Fin n) =p:=by
  obtain ⟨j,iD,nC,hp⟩ :=hp
  by_cases hj:j=U.length
  · left
    subst hj
    have hh:=ue y p r U (.free:: (O (a-1) ++Z (a-1) ++ .free::R))
      (by rw [hy];simp [List.append_assoc]) hp
    rw [hh];simp [List.append_assoc]
  · right
    refine ⟨j-U.length-1,by omega,by rw [hy,bO];simp [List.append_assoc],?_⟩
    convert hp using 2;simp;omega
theorem nZ {v:Bool} {p:Fin n} {x y:Finset (Fin n)} (h:aa.al.Rel 4 v p x y) :
    ∃ r a c t,wj p x r a c t∧
      ((sym y).rotate p.val= .free:: (O (a-1) ++Z (a-1) ++ .free:: (bo v++F c++t)) ∨
      ∃ j,j<a-1∧ (sym y).rotate r= [.free] ++dk (bb (a-1)) ++ .free:: (bo v++F c++t) ∧
        ((r+ [Sym.free].length+j:ℕ) :Fin n) =p) :=by
  obtain ⟨r,a,c,t,hx,hy⟩ :=h
  refine ⟨r,a,c,t,hx,?_⟩
  have hd:=wE y p r a [] (bo v++F c++t) hx.2.1
    (by rw [hy];simp [l7,List.append_assoc]) (by simpa using hx.2.2.2.1)
  simpa [List.append_assoc] using hd
theorem FJ {v:Bool} {p:Fin n} {x y:Finset (Fin n)} (h:aa.al.Rel 5 v p x y) :
    ∃ r u a c w t,kJ p x r u a c w t∧
      ((sym y).rotate p.val= .free:: (O (a-1) ++Z (a-1) ++ .free::
          ((F c++ .one:: (dk w++ .zero::t)) ++dk u)) ∨
      ∃ j, j<a-1∧ (sym y).rotate r= (dk u++ [.free]) ++dk (bb (a-1)) ++ .free::
          (F c++ .one:: (dk w++ .zero::t)) ∧
        ((r+ (dk u++ [Sym.free]).length+j:ℕ) :Fin n) =p) :=by
  obtain ⟨r,u,a,c,w,t,hx,hy⟩ :=h
  refine ⟨r,u,a,c,w,t,hx,?_⟩
  exact wE y p r a (dk u) _ hx.2.2.1
    (by rw [hy];simp [jv,List.append_assoc]) (by simpa [b8] using hx.2.2.2.2.1)
theorem ug {p:Fin n} {y:Finset (Fin n)} (h:bd 1 p y) :
    ∃u,Dp u∧ (sym y).rotate p.val= .free:: .one:: .zero:: (F (bw y-1) ++dk u) :=by
  obtain ⟨r,u,hr,hu,hs,hp⟩ :=h
  have hh:=cr y p r (dk u) (.free:: .one:: .zero::F (bw y-1))
    (by simpa [List.append_assoc] using hs) (by simpa [b8] using hp)
  exact ⟨u,hu,by rw [hh];simp⟩
theorem xZ {p:Fin n} {y:Finset (Fin n)} (hn:2*y.card+3≤n)
    (h:bd 2 p y∨bd 3 p y) :
    ∃ a j P,1≤a∧j<a∧a % 2=0∧2≤bm y∧
      (sym y).rotate p.val=Z (a-j) ++ .free:: (P++O a++Z j) :=by
  rcases h with h | h
  · have d9:=pS 2 p y hn h
    obtain ⟨r,a,t,hr,ha,hs,⟨j,iD,nC,hp⟩,_,_,dE⟩ :=h
    refine ⟨a,j-a,F 2++t,ha,by omega,dE,d9,?_⟩
    have hh:=ue y p r (O a++Z (j-a)) (Z (a- (j-a)) ++F 3++t)
      (by rw [←List.append_assoc,←List.append_assoc,List.append_assoc (O a),
            ←zi a (j-a) (by omega),←zS a ha]
          simpa [List.append_assoc] using hs)
      (by convert hp using 3;simp [O,Z];omega)
    rw [hh];simp [F,List.append_assoc,List.replicate_succ]
  · have d9:=pS 3 p y hn h
    obtain ⟨r,a,c,w,t,hr,ha,hs,⟨j,iD,nC,hp⟩,_,dE,_,_⟩ :=h
    refine ⟨a,j-a,F c++dk w++ .free::t,ha,by omega,dE,d9,?_⟩
    have hh:=ue y p r (O a++Z (j-a))
      (Z (a- (j-a)) ++F c++ [.free] ++dk w++ [.free] ++t)
      (by rw [show O a++Z (j-a) ++ (Z (a- (j-a)) ++F c++ [.free] ++dk w++ [.free] ++t)
            = O a++ (Z (j-a) ++Z (a- (j-a))) ++F c++ [.free] ++dk w++ [.free] ++t by
              simp [List.append_assoc],
            ←zi a (j-a) (by omega),←zS a ha]
          simpa [List.append_assoc] using hs)
      (by convert hp using 3;simp [O,Z];omega)
    rw [hh];simp [List.append_assoc,b3]
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem qw (j:ℕ) (p:Fin n) (y:Finset (Fin n)) (hj:bd j p y)
    (hs:bh y p= .zero) :bd 2 p y∨bd 3 p y:=by
  have i8:=jW j p y hj
  obtain ⟨h1,h9⟩ :=dQ j p y hj
  rw [hs] at i8
  by_cases j1:j=1
  ·subst j1;simp at i8
  by_cases j3:j≤3
  · rcases (by omega:j=2∨j=3) with rfl | rfl
    ·exact Or.inl hj
    ·exact Or.inr hj
  ·simp [j1,j3] at i8
theorem mB (j:ℕ) (p:Fin n) (y:Finset (Fin n)) (hj:bd j p y)
    (hs:bh y p= .free) :bd 1 p y:=by
  have i8:=jW j p y hj
  rw [hs] at i8
  by_cases j1:j=1
  ·subst j1;exact hj
  ·by_cases j3:j≤3<;>simp [j1,j3] at i8
theorem gC (m:ℕ) (hm:1≤ m) (L:List Sym) : ∃T,Z m++L= .zero::T:=by
  obtain ⟨k,rfl⟩ : ∃k,m=k+1:= ⟨m-1,by omega⟩
  exact ⟨List.replicate k .zero++L,by simp [Z,List.replicate_succ]⟩
theorem f5 (m:ℕ) (hm:1≤ m) (L:List Sym) : ∃T,O m++L= .one::T:=by
  obtain ⟨k,rfl⟩ : ∃k,m=k+1:= ⟨m-1,by omega⟩
  exact ⟨List.replicate k .one++L,by simp [O,List.replicate_succ]⟩
theorem eE (w:List Bool) (hw:Dp w) : ∃T,dk w= .one::T:=by
  have hh:=dM w hw
  cases JM:dk w with
  | nil=>simp [JM] at hh
  | cons s T=>simp [JM] at hh;exact ⟨T,by rw [hh]⟩
theorem oN (y:Finset (Fin n)) (p:Fin n) (CL:2*y.card+3≤n)
    (m j a:ℕ) (R:List Sym) (ha:2≤a) (dE:a % 2=0)
    (hd: (sym y).rotate p.val=Z m++ .free:: (R++ .free:: (O (a-1) ++Z j)))
    (mV:m+j=a-1) (na:bd 2 p y∨bd 3 p y) :False:=by
  obtain ⟨a',jj,P,eg,eV,GX,-,vq⟩ :=xZ CL na
  obtain ⟨hm,et⟩ :=eJ m (a' -jj) _ _ (hd.symm.trans vq)
  have e2: (R++ .free::O (a-1-1)) ++ .one::Z j= (P++O (a' -1)) ++ .one::Z jj:=by
    rw [He (a-1) (by omega),He a' eg] at et
    simpa [List.append_assoc] using et
  have:=wD j jj _ _ e2
  omega
theorem pW (y:Finset (Fin n)) (p:Fin n) (a:ℕ) (ha:1≤a) (gN:a % 2=1)
    (R:List Sym) (hd: (sym y).rotate p.val= .free:: (O (a-1) ++Z (a-1) ++ .free::R))
    (h1:bd 1 p y) :False:=by
  by_cases fp:a=1
  · subst fp
    exact f4 1 p y R (by simpa [O,Z] using hd) h1
  · obtain ⟨u,-,vq⟩ :=ug h1
    obtain ⟨k,hk⟩ : ∃k,a-1=k+2:= ⟨a-3,by omega⟩
    rw [hk] at hd
    have e:=hd.symm.trans vq
    simp [O,List.replicate_succ] at e
theorem q6 (y:Finset (Fin n)) (p:Fin n) (r a j:ℕ) (U R:List Sym)
    (gN:a % 2=1) (hj:j<a-1)
    (hs: (sym y).rotate r=U++dk (bb (a-1)) ++ .free::R)
    (hp: ((r+U.length+j:ℕ) :Fin n) =p) (i:ℕ) (hi:bd i p y) :False:=by
  have hh:=a6 y p r (a-1) j U R hj hs hp
  obtain ⟨T,hT⟩ :=f5 (a-1-j) (by omega) (Z (a-1) ++ .free:: (R++U++O j))
  have IJ:=aB y p .one T (by rw [hh,List.append_assoc,hT])
  obtain ⟨u',a',B',se,r',j',cR,aW,bl⟩ :=lB i p y hi IJ
  obtain ⟨he,-,-⟩ :=jC y p r r' (a-1) a' j j' U (dk u') R B' hj cR hs aW hp
    (by simpa [b8] using bl)
  omega
theorem D1 (i j:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (hn:2*x.card+3≤n) (hi:i≤5) (h:aa.al.Rel i v p x y) : ¬bd j p y:=by
  intro hj
  have CL:2*y.card+3≤n:=by rw [dj i v p x y hn h];exact hn
  have hy:2*y.card<n:=by omega
  have hx:2*x.card<n:=by omega
  obtain ⟨je,-⟩ :=dQ i p x (ip i v p x y h)
  interval_cases i
  ·
    obtain ⟨u,hu,hd⟩ :=Bt hn h
    have hz:=qw j p y hj (aB y p _ _ hd)
    obtain ⟨a,jj,P,ha,eV,-,d9,vq⟩ :=xZ CL hz
    have hl:3≤bw x:=by unfold bw;omega
    have e:Z 1++ .free:: (F (bw x-1) ++ .one::dk u) =
        Z (a-jj) ++ .free:: (P++O a++Z jj) :=by
      rw [←vq,hd,xY (bw x) (by omega)];rfl
    obtain ⟨h1,et⟩ :=eJ 1 (a-jj) _ _ e
    obtain ⟨c,d,kW,R5⟩ :=A9 P (O a++Z jj) (bw x-1) (true::u)
      (by obtain ⟨T,hT⟩ :=f5 a ha (Z jj);rw [hT];rfl)
      (by rw [←List.append_assoc,←et];rfl)
    have Jj:d=List.replicate a true++List.replicate (a-1) false:=by
      apply q5
      rw [R5,b7,u7,ub,show jj=a-1 by omega]
    rw [Jj] at kW
    have R6:=ze u c hu.1 a ha kW
    have ij:=bx y p.val [.zero] (F (bw x) ++ .one::dk u)
      (by rw [hd];rfl)
    have h1:=mU y hy _ a (bw x-1) ha
      (by rw [ij,R6,xY (bw x) (by omega),aN a ha,bO]
          simp [List.append_assoc])
    omega
  ·
    obtain ⟨r,a,t,lC,hC | hD⟩ :=pU h
    · obtain ⟨hr,ha,hs,hp,d9,dW,dE⟩ :=lC
      obtain ⟨m,jj,hm,mV,hd⟩ :=hC
      obtain ⟨T,hT⟩ :=gC m hm (.free:: ((bo v++t) ++ .free:: (O (a-1) ++Z jj)))
      have hz:=qw j p y hj (aB y p .zero T (by rw [hd,hT]))
      exact oN y p CL m jj a _ (by omega) dE hd mV hz
    · obtain ⟨hr,ha,hs,hp,d9,dW,dE⟩ :=lC
      have h1:=mB j p y hj (aB y p .free _ hD)
      cases v
      · obtain ⟨u',mR,vq⟩ :=ug h1
        have e:Sym.free::t++Sym.free:: (O (a-1) ++Z (a-1)) =
            F (bw y-1) ++dk u' :=by
          have:=hD.symm.trans vq
          simpa [bo,List.append_assoc] using this
        have ht:=ir (Sym.free::t) _ (dk u') (bw y-1) (aO u') e
        obtain ⟨k,hk⟩ : ∃k,t=F k:= ⟨t.length,by
          simp only [F,List.length_cons,List.replicate_succ,List.cons.injEq,true_and] at ht
          exact ht⟩
        subst hk
        have qH: (sym x).rotate r=dk (bb a) ++ (F 3++F k) :=by
          rw [hs,aN a ha];simp [List.append_assoc]
        have ij:=bx x r _ _ qH
        have qV:=mU x hx _ a (2+k) ha
          (by rw [ij];simp only [F,←List.replicate_add]
              rw [show 3+k= (2+k) +1 by omega,List.replicate_succ];rfl)
        omega
      · exact f4 1 p y (.one:: .zero:: (t++ .free:: (O (a-1) ++Z (a-1))))
          (by rw [hD];simp [bo]) h1
  ·
    obtain ⟨r,a,c,w,t,jF,hC | hD⟩ :=pV h
    · obtain ⟨hr,ha,hs,hp,dW,dE,hc,hw⟩ :=jF
      obtain ⟨m,jj,hm,mV,hd⟩ :=hC
      obtain ⟨T,hT⟩ :=gC m hm (.free:: ((F c++ .one:: (dk w++ .zero::t)) ++
        .free:: (O (a-1) ++Z jj)))
      have hz:=qw j p y hj (aB y p .zero T (by rw [hd,hT]))
      exact oN y p CL m jj a _ (by omega) dE hd mV hz
    · obtain ⟨hr,ha,hs,hp,dW,dE,hc,hw⟩ :=jF
      have h1:=mB j p y hj (aB y p .free _ hD)
      by_cases zM:c=0
      · subst zM
        obtain ⟨u',-,vq⟩ :=ug h1
        obtain ⟨T,hT⟩ :=eE w hw
        have e:=hD.symm.trans vq
        rw [hT] at e
        simp [F] at e
      ·exact f4 1 p y _ (by rw [hD,xY c (by omega)];rfl) h1
  ·
    obtain ⟨r,a,c,t,nE,hA | ⟨jj,eV,hs,hp⟩⟩ :=nZ h
    · obtain ⟨hr,ha,-,-,-,-,gN,-⟩ :=nE
      exact pW y p a ha gN _ hA
        (mB j p y hj (aB y p .free _ hA))
    · obtain ⟨hr,ha,-,-,-,-,gN,-⟩ :=nE
      exact q6 y p r a jj _ _ gN eV hs hp j hj
  ·
    obtain ⟨r,u,a,c,w,t,kz,hA | ⟨jj,eV,hs,hp⟩⟩ :=FJ h
    · obtain ⟨hr,hu,ha,-,-,-,-,-,gN,-⟩ :=kz
      exact pW y p a ha gN _ hA
        (mB j p y hj (aB y p .free _ hA))
    · obtain ⟨hr,hu,ha,-,-,-,-,-,gN,-⟩ :=kz
      exact q6 y p r a jj _ _ gN eV hs hp j hj
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem ei {y:Finset (Fin n)} {p:Fin n} {s s' :Sym} {T T' :List Sym}
    (h1: (sym y).rotate p.val=s::T) (h2: (sym y).rotate p.val=s' ::T')
    (ax:s≠s') :False:=
  ax (List.cons.inj (h1.symm.trans h2)).1
theorem IK (m:ℕ) (hm:3≤ m) :F m= .free:: .free:: .free::F (m-3) :=by
  conv_lhs=>rw [show m= (m-3) +1+1+1 by omega]
  simp [F,List.replicate_succ]
theorem CM (x:Finset (Fin n)) (hx:2*x.card<n) (r:ℕ) (A T:List Sym)
    (hs: (sym x).rotate r=A++ .free:: .one:: .zero::T) :vv x 1≤1:=by
  have hh:=bx x r A _ hs
  exact Hf x hx _ (T++A) (by rw [hh];simp)
theorem Hg {p:Fin n} {x:Finset (Fin n)} {r a:ℕ} (hx:2*x.card<n)
    (h:Cc p x r a (F k)) :False:=by
  obtain ⟨hr,ha,hs,hp,d9,dW,dE⟩ :=h
  have qH: (sym x).rotate r=dk (bb a) ++ (F 3++F k) :=by
    rw [hs,aN a ha];simp [List.append_assoc]
  have ij:=bx x r _ _ qH
  have h1:=mU x hx _ a (2+k) ha
    (by rw [ij];simp only [F,←List.replicate_add]
        rw [show 3+k= (2+k) +1 by omega,List.replicate_succ];rfl)
  omega
theorem FK {v:Bool} {p:Fin n} {x y:Finset (Fin n)} (h:aa.al.Rel 7 v p x y) :
    ∃ r c b e w t,tN p x r c b e w t∧ (sym y).rotate p.val=
      .free:: .free:: (F c++ .free:: (O b++Z b++F e++ .one:: (dk w++ .zero::t))) :=by
  obtain ⟨r,c,b,e,w,t,hx,hy⟩ :=h
  have hh:=cr y p r [] (iL c b e w t) (by simpa using hy) hx.2.2.1
  exact ⟨r,c,b,e,w,t,hx,by rw [hh];simp [iL,List.append_assoc]⟩
theorem JS {v:Bool} {p:Fin n} {x y:Finset (Fin n)} (h:aa.al.Rel 8 v p x y) :
    ∃u T,Dp u∧ (sym y).rotate p.val= .one:: .zero:: .zero:: .free:: (T++dk u) :=by
  obtain ⟨r,u,c,b,e,hx,hy⟩ :=h
  have hh:=cr y p r (dk u)
    (.one:: .zero:: .zero:: .free:: (F c++O (b-1) ++Z (b-1) ++ [.free] ++F e++ [.one]))
    (by simpa [kK,List.append_assoc,b3] using hy)
    (by simpa [b8] using hx.2.2.2.2.1)
  exact ⟨u,F c++O (b-1) ++Z (b-1) ++ [.free] ++F e++ [.one],hx.2.1,by rw [hh];rfl⟩
theorem Bu {v:Bool} {p:Fin n} {x y:Finset (Fin n)} (h:aa.al.Rel 9 v p x y) :
    ∃ u c e,Dp u∧ (sym y).rotate p.val= .free:: .free::
      (F c++ .one:: .zero:: .free:: .one:: .zero:: (F e++ .free::dk u)) :=by
  obtain ⟨r,u,c,e,hx,hy⟩ :=h
  have hh:=cr y p r (dk u)
    (.free:: .free:: (F c++ [.one,.zero,.free] ++ [.one,.zero] ++F e++ [.free]))
    (by simpa [kg,List.append_assoc] using hy)
    (by simpa [b8] using hx.2.2.2.1)
  exact ⟨u,c,e,hx.2.1,by rw [hh];simp [List.append_assoc]⟩
theorem i3 (i:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h:aa.al.Rel i v p x y) :
    (bh y p= .zero→i≤3) ∧ (bh y p= .one→4≤ i∧i≠7∧i≠9) ∧
      (bh y p= .free→2≤ i∧i≠6∧i≠8) :=by
  obtain ⟨je,zR⟩ :=dQ i p x (ip i v p x y h)
  interval_cases i
  · obtain ⟨u,hu,hd⟩ :=Bt hn h
    rw [aB y p _ _ hd];simp
  · obtain ⟨r,a,t,lC,⟨m,jj,hm,mV,hd⟩ | hd⟩ :=pU h
    · obtain ⟨T,hT⟩ :=gC m hm (.free:: ((bo v++t) ++ .free:: (O (a-1) ++Z jj)))
      rw [aB y p .zero T (by rw [hd,hT])];simp
    ·rw [aB y p _ _ hd];simp
  · obtain ⟨r,a,c,w,t,jF,⟨m,jj,hm,mV,hd⟩ | hd⟩ :=pV h
    · obtain ⟨T,hT⟩ :=gC m hm (.free:: ((F c++ .one:: (dk w++ .zero::t)) ++
        .free:: (O (a-1) ++Z jj)))
      rw [aB y p .zero T (by rw [hd,hT])];simp
    ·rw [aB y p _ _ hd];simp
  · obtain ⟨r,a,c,t,nE,hd | ⟨jj,eV,hs,hp⟩⟩ :=nZ h
    ·rw [aB y p _ _ hd];simp
    · have hh:=a6 y p r (a-1) jj _ _ eV hs hp
      obtain ⟨T,hT⟩ :=f5 (a-1-jj) (by omega)
        (Z (a-1) ++ .free:: ((bo v++F c++t) ++ [.free] ++O jj))
      rw [aB y p .one T (by rw [hh,List.append_assoc,hT])];simp
  · obtain ⟨r,u,a,c,w,t,kz,hd | ⟨jj,eV,hs,hp⟩⟩ :=FJ h
    ·rw [aB y p _ _ hd];simp
    · have hh:=a6 y p r (a-1) jj _ _ eV hs hp
      obtain ⟨T,hT⟩ :=f5 (a-1-jj) (by omega)
        (Z (a-1) ++ .free:: ((F c++ .one:: (dk w++ .zero::t)) ++ (dk u++ [.free]) ++O jj))
      rw [aB y p .one T (by rw [hh,List.append_assoc,hT])];simp
  · obtain ⟨T,hT⟩ :=fW v p x y h
    rw [aB y p _ _ hT];simp
  · obtain ⟨T,hT⟩ :=md v p x y h
    rw [aB y p _ _ hT];simp
  · obtain ⟨T,hT⟩ :=jX v p x y h
    rw [aB y p _ _ hT];simp
  · obtain ⟨T,hT⟩ :=me v p x y h
    rw [aB y p _ _ hT];simp
theorem FL (i j:ℕ) (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (hn:2*x.card+3≤n) (b6:2*x'.card+3≤n)
    (h:aa.al.Rel i v p x y) (h' :aa.al.Rel j v' p x' y) :
    (i ≤3∧j≤3) ∨ (4≤ i∧i≠7∧i≠9∧4≤j∧j≠7∧j≠9) ∨
      (2≤ i∧i≠6∧i≠8∧2≤j∧j≠6∧j≠8) :=by
  have A:=i3 i v p x y hn h
  have B:=i3 j v' p x' y b6 h'
  cases hs:bh y p
  ·have a:=A.2.1 hs;have b:=B.2.1 hs;omega
  ·have a:=A.1 hs;have b:=B.1 hs;omega
  ·have a:=A.2.2 hs;have b:=B.2.2 hs;omega
theorem NG {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (h:aa.al.Rel 1 v p x y) (h' :aa.al.Rel 2 v' p x' y) :False:=by
  obtain ⟨u,hu,hd⟩ :=Bt hn h
  have hl:3≤bw x:=by unfold bw;omega
  obtain ⟨r,a,t,lC,⟨m,jj,hm,mV,hC⟩ | hD⟩ :=pU h'
  · have e:Z 1++ .free:: ((.free:: .free::F (bw x-3)) ++ .one::dk u) =
        Z m++ .free:: ((bo v' ++t) ++ .free:: (O (a-1) ++Z jj)) :=by
      rw [←hC,hd,IK (bw x) hl];rfl
    obtain ⟨-,et⟩ :=eJ 1 m _ _ e
    cases v' <;>simp [bo] at et
  ·exact ei hd hD (by decide)
theorem NH {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (h:aa.al.Rel 1 v p x y) (h' :aa.al.Rel 3 v' p x' y) :False:=by
  obtain ⟨u,hu,hd⟩ :=Bt hn h
  have hl:3≤bw x:=by unfold bw;omega
  obtain ⟨r,a,c,w,t,jF,⟨m,jj,hm,mV,hC⟩ | hD⟩ :=pV h'
  · have e:Z 1++ .free:: (F (bw x-1) ++ .one::dk u) =
        Z m++ .free:: ((F c++ .one:: (dk w++ .zero::t)) ++ .free:: (O (a-1) ++Z jj)) :=by
      rw [←hC,hd,xY (bw x) (by omega)];rfl
    obtain ⟨-,et⟩ :=eJ 1 m _ _ e
    have e2:F (bw x-1) ++ .one::dk u=
        F c++ .one:: (dk w++ .zero:: (t++ .free:: (O (a-1) ++Z jj))) :=by
      simpa [List.append_assoc] using et
    have hc:= (bH _ _ _ _ rfl rfl e2).1
    have:=jF.2.2.2.2.2.2.1
    omega
  ·exact ei hd hD (by decide)
theorem sR (v:Bool) (c:ℕ) (hc:c≤1) (w:List Bool) (hw:Dp w) (X Y:List Sym)
    (h:bo v++X=F c++ .one:: (dk w++Y)) :False:=by
  obtain ⟨T,hT⟩ :=eE w hw
  rw [hT] at h
  interval_cases c<;>cases v<;>simp [bo,F] at h
theorem NI {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)}
    (h:aa.al.Rel 2 v p x y) (h' :aa.al.Rel 3 v' p x' y) :False:=by
  obtain ⟨r,a,t,lC,⟨m,jj,hm,mV,hC⟩ | hD⟩ :=pU h
  · obtain ⟨r',a',c,w,t',jF,⟨m',CN,nt,Qn,LJ⟩ | mD⟩ :=pV h'
    · obtain ⟨-,et⟩ :=eJ m m' _ _ (hC.symm.trans LJ)
      exact sR v c jF.2.2.2.2.2.2.1 w jF.2.2.2.2.2.2.2 _ _
        (by simpa [List.append_assoc] using et)
    · obtain ⟨T,hT⟩ :=gC m hm (.free:: ((bo v++t) ++ .free:: (O (a-1) ++Z jj)))
      exact ei (hC.trans hT) mD (by decide)
  · obtain ⟨r',a',c,w,t',jF,⟨m',CN,nt,Qn,LJ⟩ | mD⟩ :=pV h'
    · obtain ⟨T,hT⟩ :=gC m' nt (.free:: ((F c++ .one:: (dk w++ .zero::t')) ++
        .free:: (O (a' -1) ++Z CN)))
      exact ei hD (LJ.trans hT) (by decide)
    · have et:= (List.cons.inj (hD.symm.trans mD)).2
      exact sR v c jF.2.2.2.2.2.2.1 w jF.2.2.2.2.2.2.2 _ _
        (by simpa [List.append_assoc] using et)
theorem oO (v:Bool) (a' :ℕ) (eg:1≤a') (gN:a' % 2=1) (fp:a' ≠1)
    (X R:List Sym) (h:bo v++X=O (a' -1) ++Z (a' -1) ++ .free::R) :False:=by
  obtain ⟨k,hk⟩ : ∃k,a' -1=k+2:= ⟨a' -3,by omega⟩
  rw [hk] at h
  cases v<;>simp [bo,O,List.replicate_succ] at h
theorem NJ {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (b6:2*x'.card+3≤n)
    (h:aa.al.Rel 2 v p x y) (h' :aa.al.Rel 4 v' p x' y) :False:=by
  have hx:2*x.card<n:=by omega
  obtain ⟨r,a,t,lC,⟨m,jj,hm,mV,hC⟩ | hD⟩ :=pU h
  · obtain ⟨T,hT⟩ :=gC m hm (.free:: ((bo v++t) ++ .free:: (O (a-1) ++Z jj)))
    have hz:=aB y p .zero T (hC.trans hT)
    have:= (i3 4 v' p x' y b6 h').1 hz
    omega
  · obtain ⟨r',a',c',t',nE,hA | ⟨jj,eV,hs,hp⟩⟩ :=nZ h'
    · obtain ⟨cW,eg,aW,bl,IL,el,se,zT⟩ :=nE
      have et:= (List.cons.inj (hD.symm.trans hA)).2
      by_cases fp:a' =1
      · subst fp
        cases v
        ·simp [bo,O,Z] at et
        · cases v'
          ·
            have zU:t++ .free:: (O (a-1) ++Z (a-1)) =F (c' +1) ++t' :=by
              simpa [bo,O,Z,F,List.replicate_succ,List.append_assoc] using et
            have hc' :c' =bw x' -3:=by omega
            have qX:=gd (x:=x') (r:=r') (a:=1)
              (T:=F 2++F c' ++t') (by omega)
              (by rw [aW];simp [O,Z,bb,dk,F,List.replicate_succ,List.append_assoc])
            have hl:3≤bw x' :=by unfold bw;omega
            simp [F,List.count_append,List.count_replicate] at qX
            have r9:Sym.free∉t' :=by
              intro hm;have:=List.count_pos_iff.mpr hm;omega
            have ht:=ir t _ t' (c' +1) r9 zU
            rw [ht] at lC
            exact Hg hx lC
          ·simp [bo,O,Z] at et
      · cases v<;>exact oO _ a' eg se fp _ _
          (by simpa [List.append_assoc] using et)
    · have hh:=a6 y p r' (a' -1) jj _ _ eV hs hp
      obtain ⟨T,hT⟩ :=f5 (a' -1-jj) (by omega)
        (Z (a' -1) ++ .free:: ((bo v' ++F c' ++t') ++ [.free] ++O jj))
      exact ei hD (hh.trans (by rw [List.append_assoc,hT])) (by decide)
theorem NK {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (b6:2*x'.card+3≤n)
    (h:aa.al.Rel 2 v p x y) (h' :aa.al.Rel 5 v' p x' y) :False:=by
  obtain ⟨r,a,t,lC,⟨m,jj,hm,mV,hC⟩ | hD⟩ :=pU h
  · obtain ⟨T,hT⟩ :=gC m hm (.free:: ((bo v++t) ++ .free:: (O (a-1) ++Z jj)))
    have hz:=aB y p .zero T (hC.trans hT)
    have:= (i3 5 v' p x' y b6 h').1 hz
    omega
  · obtain ⟨r',u',a',c',w',t',kz,hA | ⟨jj,eV,hs,hp⟩⟩ :=FJ h'
    · obtain ⟨cW,mR,eg,aW,bl,dG,Cm,el,se,-⟩ :=kz
      have et:= (List.cons.inj (hD.symm.trans hA)).2
      by_cases fp:a' =1
      · subst fp
        obtain ⟨T,hT⟩ :=eE w' dG
        rw [hT] at et
        cases v<;>rcases c' with _ | _ | c' <;>simp [bo,O,Z,F,List.replicate_succ] at et
      · cases v<;>exact oO _ a' eg se fp _ _
          (by simpa [List.append_assoc] using et)
    · have hh:=a6 y p r' (a' -1) jj _ _ eV hs hp
      obtain ⟨T,hT⟩ :=f5 (a' -1-jj) (by omega)
        (Z (a' -1) ++ .free:: ((F c' ++ .one:: (dk w' ++ .zero::t')) ++ (dk u' ++ [.free]) ++
          O jj))
      exact ei hD (hh.trans (by rw [List.append_assoc,hT])) (by decide)
theorem jY (c:ℕ) (X:List Sym) : ∃T,F c++ .free::X= .free::T:=by
  cases c with
  | zero=>exact ⟨X,rfl⟩
  | succ c=>exact ⟨F c++ .free::X,by simp [F,List.replicate_succ]⟩
theorem NL {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (b6:2*x'.card+3≤n)
    (h:aa.al.Rel 2 v p x y) (h' :aa.al.Rel 7 v' p x' y) :False:=by
  obtain ⟨r,a,t,lC,⟨m,jj,hm,mV,hC⟩ | hD⟩ :=pU h
  · obtain ⟨T,hT⟩ :=gC m hm (.free:: ((bo v++t) ++ .free:: (O (a-1) ++Z jj)))
    have hz:=aB y p .zero T (hC.trans hT)
    have:= (i3 7 v' p x' y b6 h').1 hz
    omega
  · obtain ⟨r',c,b,e,w,t',zV,uh⟩ :=FK h'
    obtain ⟨T,hT⟩ :=jY c (O b++Z b++F e++ .one:: (dk w++ .zero::t'))
    rw [hT] at uh
    have et:=hD.symm.trans uh
    cases v<;>simp [bo] at et
theorem NM {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (b6:2*x'.card+3≤n)
    (h:aa.al.Rel 2 v p x y) (h' :aa.al.Rel 9 v' p x' y) :False:=by
  have hx:2*x.card<n:=by omega
  obtain ⟨r,a,t,lC,⟨m,jj,hm,mV,hC⟩ | hD⟩ :=pU h
  · obtain ⟨T,hT⟩ :=gC m hm (.free:: ((bo v++t) ++ .free:: (O (a-1) ++Z jj)))
    have hz:=aB y p .zero T (hC.trans hT)
    have:= (i3 9 v' p x' y b6 h').1 hz
    omega
  · obtain ⟨u9,c9,e9,LK,x3⟩ :=Bu h'
    have et:=hD.symm.trans x3
    cases v
    ·simp [bo] at et
    · rcases c9 with _ | c9
      · obtain ⟨hr,ha,hs,hp,d9,dW,dE⟩ :=lC
        have zU:t++ .free:: (O (a-1) ++Z (a-1)) =
            .free:: .one:: .zero:: (F e9++ .free::dk u9) :=by
          simpa [bo,F,List.append_assoc] using et
        rcases t with _ | ⟨s1,_ | ⟨s2,_ | ⟨s3,t3⟩⟩⟩
        · simp only [List.nil_append,List.cons.injEq,true_and] at zU
          have hm:Sym.free∈O (a-1) ++Z (a-1) :=by rw [zU];simp
          simp [O,Z,List.mem_replicate] at hm
        ·simp at zU
        ·simp at zU
        · simp only [List.cons_append,List.cons.injEq] at zU
          obtain ⟨rfl,rfl,rfl,-⟩ :=zU
          have hv:=CM x hx r ([.one] ++O (a-1) ++Z (a-1) ++ [.zero] ++F 3) t3
            (by rw [hs];try simp [List.append_assoc])
          omega
      ·simp [bo,F,List.replicate_succ] at et
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem LM {v:Bool} {p:Fin n} {x y:Finset (Fin n)} (h:aa.al.Rel 3 v p x y) :
    ∃ r a c w t,tM p x r a c w t∧ (sym y).rotate r=m7 a c w t∧
      ((∃m j,1≤ m∧m+j=a-1∧
        (sym y).rotate p.val=Z m++ .free::
          ((F c++ .one:: (dk w++ .zero::t)) ++ .free:: (O (a-1) ++Z j))) ∨
       (sym y).rotate p.val= .free::
          ((F c++ .one:: (dk w++ .zero::t)) ++ .free:: (O (a-1) ++Z (a-1)))) :=by
  obtain ⟨r,a,c,w,t,hx,hy⟩ :=h
  exact ⟨r,a,c,w,t,hx,hy,uf y p r a _ hx.2.1
    (by rw [hy];simp [m7,List.append_assoc]) hx.2.2.2.1⟩
theorem q7 {v:Bool} {p:Fin n} {x y:Finset (Fin n)} (h:aa.al.Rel 5 v p x y) :
    ∃ r u a c w t,kJ p x r u a c w t∧ (sym y).rotate r=jv u a c w t∧
      ((sym y).rotate p.val= .free:: (O (a-1) ++Z (a-1) ++ .free::
          ((F c++ .one:: (dk w++ .zero::t)) ++dk u)) ∨
      ∃ j, j<a-1∧ (sym y).rotate r= (dk u++ [.free]) ++dk (bb (a-1)) ++ .free::
          (F c++ .one:: (dk w++ .zero::t)) ∧
        ((r+ (dk u++ [Sym.free]).length+j:ℕ) :Fin n) =p) :=by
  obtain ⟨r,u,a,c,w,t,hx,hy⟩ :=h
  exact ⟨r,u,a,c,w,t,hx,hy,wE y p r a (dk u) _ hx.2.2.1
    (by rw [hy];simp [jv,List.append_assoc]) (by simpa [b8] using hx.2.2.2.2.1)⟩
theorem ui (m:ℕ) (hm:1≤ m) (R:List Sym) :
    O m++Z m++R= .one:: (dk (bb (m-1)) ++ .zero::R) :=by
  rw [←bO,ma m hm];simp [dk,List.append_assoc]
theorem CQ (t t' :List Sym) (u' :List Bool) (mR:ah u') (m:ℕ) (hm:1≤ m)
    (il:nT t') (h:t++ .free:: (O m++Z m) =t' ++dk u') :u' =bb m:=by
  have h' : (t++ [.free]) ++dk (bb m) =t' ++dk u' :=by
    rw [bO];simpa [List.append_assoc] using h
  rcases List.append_eq_append_iff.mp h' with ⟨as,h1,h2⟩ | ⟨bs,h1,h2⟩
  · obtain ⟨l1,l2,hb,GO,zL⟩ :=List.map_eq_append_iff.mp h2
    have Qp:l2=u' :=q5 zL
    subst Qp
    rcases zf l1 l2 m mR hb.symm with h0 | h0
    · subst h0
      exfalso
      have IH:l1=bb m:=by simpa using hb.symm
      rcases il with il | il
      ·rw [h1] at il;simp at il
      · have hl:as=dk (bb m) :=by rw [←GO,IH];rfl
        rw [h1,hl,List.getLast?_append,oJ (bb m) (jd m (by omega))] at il
        simp at il
    ·exact h0
  · cases bs with
    | nil=>exact (q5 (by simpa using h2)).trans rfl
    | cons s R7=>
      exfalso
      have hlast: (s::R7).getLast? =some .free:=by
        have hh:=congrArg List.getLast? h1
        simp [List.getLast?_append] at hh
        simpa [List.getLast?_cons] using hh.symm
      obtain ⟨A',oQ⟩ :=List.getLast?_eq_some_iff.mp hlast
      have hm:Sym.free∈dk u' :=by rw [h2,oQ];simp
      exact aO u' hm
theorem NN {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (b6:2*x'.card+3≤n)
    (h:aa.al.Rel 3 v p x y) (h' :aa.al.Rel 4 v' p x' y) :False:=by
  have hx:2*x.card<n:=by omega
  have cD:2*x'.card<n:=by omega
  obtain ⟨r,a,c,w,t,jF,⟨m,jj,hm,mV,hC⟩ | hD⟩ :=pV h
  · obtain ⟨T,hT⟩ :=gC m hm (.free:: ((F c++ .one:: (dk w++ .zero::t)) ++
      .free:: (O (a-1) ++Z jj)))
    have:= (i3 4 v' p x' y b6 h').1 (aB y p .zero T (hC.trans hT))
    omega
  obtain ⟨hr,ha,hs,hp,dW,dE,hc,hw⟩ :=jF
  obtain ⟨r',a',c',t',nE,hA | ⟨jj,eV,mW,sS⟩⟩ :=nZ h'
  swap
  · have hh:=a6 y p r' (a' -1) jj _ _ eV mW sS
    obtain ⟨T,hT⟩ :=f5 (a' -1-jj) (by omega)
      (Z (a' -1) ++ .free:: ((bo v' ++F c' ++t') ++ [.free] ++O jj))
    exact ei hD (hh.trans (by rw [List.append_assoc,hT])) (by decide)
  obtain ⟨cW,eg,aW,bl,IL,el,se,zT⟩ :=nE
  have et:= (List.cons.inj (hD.symm.trans hA)).2
  obtain ⟨T,hT⟩ :=eE w hw
  have qU: ∀A T,(sym x).rotate r=A++ .free:: .one:: .zero::T→False:=by
    intro A T hA
    have:=CM x hx r A T hA
    omega
  interval_cases c
  · by_cases fp:a' =1
    ·subst fp;rw [hT] at et;simp [F,O,Z] at et
    · have e1:Sym.one:: (dk w++ .zero:: (t++ .free:: (O (a-1) ++Z (a-1)))) =
          Sym.one:: (dk (bb (a' -1-1)) ++ .zero:: (.free:: (bo v' ++F c' ++t'))) :=by
        rw [←ui (a' -1) (by omega)];simpa [F,List.append_assoc] using et
      obtain ⟨-,eO⟩ :=iN w _ hw.1 (aV _) _ _ (List.cons.inj e1).2
      rcases t with _ | ⟨s1,t2⟩
      · simp only [List.nil_append,List.cons.injEq,true_and] at eO
        cases v'
        · have hm:Sym.free∈O (a-1) ++Z (a-1) :=by rw [eO];simp [bo]
          simp [O,Z,List.mem_replicate] at hm
        · obtain ⟨T2,Hh⟩ :=f5 (a-1) (by omega) (Z (a-1))
          rw [Hh] at eO;simp [bo] at eO
      · simp only [List.cons_append,List.cons.injEq] at eO
        obtain ⟨rfl,eO⟩ :=eO
        cases v'
        · rcases t2 with _ | ⟨s2,_ | ⟨s3,t4⟩⟩
          ·simp [bo] at eO
          ·simp [bo] at eO
          · simp only [bo,List.cons_append,List.cons.injEq,if_false,Bool.false_eq_true] at eO
            obtain ⟨rfl,rfl,-⟩ :=eO
            exact qU ([.one] ++O (a-1) ++Z (a-1) ++ [.zero] ++F 0++ [.free] ++dk w++
              [.free]) t4
              (by rw [hs];try simp [List.append_assoc])
        · rcases t2 with _ | ⟨s2,t3⟩
          · simp only [bo,if_true,List.nil_append,List.cons_append,List.cons.injEq,
              true_and] at eO
            by_cases Ev:a=2
            · subst Ev
              simp [O,Z,F] at eO
              obtain ⟨zM,kO⟩ :=eO
              subst zM;subst kO
              have qH: (sym x').rotate r' =dk (bb a') ++F 3:=by
                rw [aW,aN a' eg];simp [F,List.append_assoc]
              have ij:=bx x' r' _ _ qH
              have h1:=mU x' cD _ a' 2 eg
                (by rw [ij];simp [F,List.replicate_succ])
              omega
            · obtain ⟨k,hk⟩ : ∃k,a-1=k+2:= ⟨a-3,by omega⟩
              rw [hk] at eO;simp [O,List.replicate_succ] at eO
          · simp only [bo,if_true,List.cons_append,List.cons.injEq] at eO
            obtain ⟨rfl,EN⟩ :=eO
            rcases t3 with _ | ⟨s3,_ | ⟨s4,t5⟩⟩
            ·simp at EN
            ·simp at EN
            · simp only [List.cons_append,List.cons.injEq] at EN
              obtain ⟨rfl,rfl,-⟩ :=EN
              exact qU ([.one] ++O (a-1) ++Z (a-1) ++ [.zero] ++F 0++ [.free] ++dk w++
                [.free,.free]) t5 (by rw [hs];simp [List.append_assoc])
  · rw [hT] at et
    by_cases fp:a' =1
    ·subst fp;cases v' <;>simp [F,O,Z,bo] at et
    · obtain ⟨k,hk⟩ : ∃k,a' -1=k+2:= ⟨a' -3,by omega⟩
      rw [hk] at et;simp [F,O,List.replicate_succ] at et
theorem NO {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (b6:2*x'.card+3≤n)
    (h:aa.al.Rel 3 v p x y) (h' :aa.al.Rel 5 v' p x' y) :False:=by
  have hx:2*x.card<n:=by omega
  have cD:2*x'.card<n:=by omega
  obtain ⟨r,a,c,w,t,jF,R9,⟨m,jj,hm,mV,hC⟩ | hD⟩ :=LM h
  · obtain ⟨T,hT⟩ :=gC m hm (.free:: ((F c++ .one:: (dk w++ .zero::t)) ++
      .free:: (O (a-1) ++Z jj)))
    have:= (i3 5 v' p x' y b6 h').1 (aB y p .zero T (hC.trans hT))
    omega
  have O4:=yR p x y hn r a c w t jF R9
  have d9:=EM p x hn r a c w t jF
  obtain ⟨hr,ha,hs,hp,dW,dE,hc,hw⟩ :=jF
  obtain ⟨r',u',a',c',w',t',kz,CR,hA | ⟨jj,eV,pX,sT⟩⟩ :=q7 h'
  swap
  · have hh:=a6 y p r' (a' -1) jj _ _ eV pX sT
    obtain ⟨T,hT⟩ :=f5 (a' -1-jj) (by omega)
      (Z (a' -1) ++ .free:: ((F c' ++ .one:: (dk w' ++ .zero::t')) ++ (dk u' ++ [.free]) ++
        O jj))
    exact ei hD (hh.trans (by rw [List.append_assoc,hT])) (by decide)
  have JT:=qS p x' y b6 r' u' a' c' w' t' kz CR
  have IL:= (mf p x' b6 r' u' a' c' w' t' kz).1
  obtain ⟨cW,mR,eg,aW,bl,dG,Cm,el,se,Ub,wt,Fu⟩ :=kz
  have et:= (List.cons.inj (hD.symm.trans hA)).2
  have Hi: ∀s,s<a→bc (aa.word x) s=bm x:=fun s hs=>
    nb x hx (by omega) s (by omega)
  obtain ⟨T,hT⟩ :=eE w hw
  interval_cases c
  ·
    by_cases fp:a' =1
    ·subst fp;rw [hT] at et;simp [F,O,Z] at et
    have e1:Sym.one:: (dk w++ .zero:: (t++ .free:: (O (a-1) ++Z (a-1)))) =
        Sym.one:: (dk (bb (a' -1-1)) ++ .zero:: (.free::
          ((F c' ++ .one:: (dk w' ++ .zero::t')) ++dk u'))) :=by
      rw [←ui (a' -1) (by omega)];simpa [F,List.append_assoc] using et
    obtain ⟨Hj,-⟩ :=iN w _ hw.1 (aV _) _ _ (List.cons.inj e1).2
    have LN:cv w=a' -2:=by rw [Hj,gy];omega
    have qH: (sym x).rotate r=dk (bb a) ++ .free:: (dk w++ .free::t) :=by
      rw [hs,aN a ha];simp [F,List.append_assoc]
    have ij:=bx x r _ _ qH
    have hv:=vt x hx _ w hw (.free::t++dk (bb a)) (by rw [ij];simp)
    have aH:=height_pos w' dG
    have ga:=sb x y (a-1) (cv w) O4
    have gb:=sb x' y (a' -1) (cv w') JT
    have O5: ∀s,s<a' →bc (aa.word x') s=bm x' :=fun s hs=>
      nb x' cD (by omega) s (by omega)
    have a0:=ga 0
    have b0:=gb 0
    have a1:=ga (a-1)
    have b1:=gb (a-1)
    have x0:=Hi 0 (by omega)
    have x1:=Hi (a-1) (by omega)
    have y0:=O5 0 (by omega)
    have y1:=O5 (a-1) (by omega)
    change bc (aa.word x) 0=_ at x0
    rw [LN] at a0 a1
    split_ifs at a0 b0 a1 b1<;>omega
  ·
    by_cases fp:a' =1
    swap
    · obtain ⟨k,hk⟩ : ∃k,a' -1=k+2:= ⟨a' -3,by omega⟩
      rw [hk] at et;simp [F,O,List.replicate_succ] at et
    subst fp
    rcases c' with _ | c'
    swap
    ·simp [F,O,Z,List.replicate_succ] at et
    have e1:dk w++ .zero:: (t++ .free:: (O (a-1) ++Z (a-1))) =
        dk w' ++ .zero:: (t' ++dk u') :=by
      simpa [F,O,Z,List.append_assoc] using et
    obtain ⟨sO,eO⟩ :=iN w w' hw.1 dG.1 _ _ e1
    subst sO
    have NP:=CQ t t' u' mR (a-1) (by omega) Cm eO
    have Cv: ∀s,Q s (aa.word x') + (if s≤a-1 then 1 else 0) =
        Q s (aa.word x) + (if s≤0 then 1 else 0) :=by
      intro s
      have h3:=O4 s
      have h5:=JT s
      simp only [Nat.sub_self] at h5
      split_ifs at h3 h5 ⊢ <;>omega
    have hg:=sb x x' (a-1) 0 Cv
    have g0:=hg 0
    have g1:=hg (a-1-1)
    have g2:=hg (a-1)
    have x0:=Hi 0 (by omega)
    have x1:=Hi (a-1-1) (by omega)
    have x2:=Hi (a-1) (by omega)
    have UT:bm x' =bm x+1:=by
      change bc (aa.word x') 0=bc (aa.word x) 0+1
      split_ifs at g0<;>omega
    obtain ⟨IM,q8⟩ :=vu x' cD (a-1) (by omega) (by omega)
      (by split_ifs at g1<;>omega) (by split_ifs at g2<;>omega)
    exact wt ⟨rfl,rfl,IM,by rw [q8,NP]⟩
theorem NQ {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (b6:2*x'.card+3≤n)
    (h:aa.al.Rel 3 v p x y) (h' :aa.al.Rel 7 v' p x' y) :False:=by
  obtain ⟨r,a,c,w,t,jF,⟨m,jj,hm,mV,hC⟩ | hD⟩ :=pV h
  · obtain ⟨T,hT⟩ :=gC m hm (.free:: ((F c++ .one:: (dk w++ .zero::t)) ++
      .free:: (O (a-1) ++Z jj)))
    have:= (i3 7 v' p x' y b6 h').1 (aB y p .zero T (hC.trans hT))
    omega
  · obtain ⟨r',c7,b,e,w7,t7,zV,uh⟩ :=FK h'
    obtain ⟨T,hT⟩ :=jY c7 (O b++Z b++F e++ .one:: (dk w7++ .zero::t7))
    rw [hT] at uh
    have et:=hD.symm.trans uh
    obtain ⟨T2,Hh⟩ :=eE w jF.2.2.2.2.2.2.2
    have hc:=jF.2.2.2.2.2.2.1
    rw [Hh] at et
    interval_cases c<;>simp [F] at et
theorem NR {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (b6:2*x'.card+3≤n)
    (h:aa.al.Rel 3 v p x y) (h' :aa.al.Rel 9 v' p x' y) :False:=by
  obtain ⟨r,a,c,w,t,jF,⟨m,jj,hm,mV,hC⟩ | hD⟩ :=pV h
  · obtain ⟨T,hT⟩ :=gC m hm (.free:: ((F c++ .one:: (dk w++ .zero::t)) ++
      .free:: (O (a-1) ++Z jj)))
    have:= (i3 9 v' p x' y b6 h').1 (aB y p .zero T (hC.trans hT))
    omega
  · obtain ⟨u9,c9,e9,LK,x3⟩ :=Bu h'
    have et:=hD.symm.trans x3
    obtain ⟨T2,Hh⟩ :=eE w jF.2.2.2.2.2.2.2
    have hc:=jF.2.2.2.2.2.2.1
    rw [Hh] at et
    interval_cases c<;>rcases c9 with _ | c9<;>simp [F,List.replicate_succ] at et
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem vw (v:Bool) (c:ℕ) (w:List Bool) (hw:Dp w) (X Y:List Sym)
    (h:bo v++X=F c++ .one:: (dk w++Y)) :False:=by
  obtain ⟨T,hT⟩ :=eE w hw
  rw [hT] at h
  rcases c with _ | _ | c<;>cases v<;>simp [bo,F,List.replicate_succ] at h
theorem wF (m m' :ℕ) (X Y:List Sym)
    (h:O m++Z m++ .free::X=O m' ++Z m' ++ .free::Y) :X=Y:=by
  rcases m with _ | m<;>rcases m' with _ | m'
  ·simpa [O,Z] using h
  ·simp [O,Z,List.replicate_succ] at h
  ·simp [O,Z,List.replicate_succ] at h
  · have h' :List.replicate (m+1) Sym.one++Sym.zero:: (Z m++ .free::X) =
        List.replicate (m' +1) Sym.one++Sym.zero:: (Z m' ++ .free::Y) :=by
      have e1:O (m+1) ++Z (m+1) ++ .free::X=
          List.replicate (m+1) Sym.one++Sym.zero:: (Z m++ .free::X) :=by
        simp [O,Z,List.replicate_succ,List.append_assoc]
      have e2:O (m' +1) ++Z (m' +1) ++ .free::Y=
          List.replicate (m' +1) Sym.one++Sym.zero:: (Z m' ++ .free::Y) :=by
        simp [O,Z,List.replicate_succ,List.append_assoc]
      rw [←e1,←e2];exact h
    obtain ⟨hm,Sa⟩ :=q4 .one .zero (by decide) _ _ _ _ h'
    have:m=m' :=by omega
    subst this
    simpa using Sa
theorem vx (k m:ℕ) (hk:1≤k) (hm:2≤ m) (X Y:List Sym)
    (h:O k++Z m++X= .one:: .zero:: .one::Y) :False:=by
  obtain ⟨k',rfl⟩ : ∃k',k=k' +1:= ⟨k-1,by omega⟩
  obtain ⟨m',rfl⟩ : ∃m',m=m' +2:= ⟨m-2,by omega⟩
  rcases k' with _ | k' <;>simp [O,Z,List.replicate_succ] at h
theorem x5 (k m j:ℕ) (B U:List Sym) (hU:U.getLast? =some .free) (u:List Bool)
    (hu:Dp u) (T:List Sym)
    (h:O k++Z m++ .free:: (B++U++O j) = .one:: .zero:: .zero:: .free:: (T++dk u)) :
    False:=by
  have h1:=congrArg List.getLast? h
  have r1: (Sym.one:: .zero:: .zero:: .free:: (T++dk u)).getLast? =some .zero:=by
    rw [show Sym.one::Sym.zero::Sym.zero::Sym.free:: (T++dk u) =
      ([.one,.zero,.zero,.free] ++T) ++dk u by simp,List.getLast?_append,oJ u hu]
    simp
  have l1: (O k++Z m++ .free:: (B++U++O j)).getLast? ≠some .zero:=by
    rw [show O k++Z m++ .free:: (B++U++O j) = (O k++Z m++ .free::B++U) ++O j by
      simp [List.append_assoc]]
    rcases j with _ | j
    ·rw [show O 0= [] from rfl,List.append_nil,List.getLast?_append,hU];simp
    ·rw [List.getLast?_append];simp [O,List.getLast?_replicate]
  exact l1 (h1.trans r1)
theorem x6 {p:Fin n} {x:Finset (Fin n)} {r c:ℕ} {t:List Sym}
    (hn:2*x.card+3≤n) (h:wj p x r 1 c t) :Sym.free∉t:=by
  obtain ⟨cW,eg,aW,bl,IL,el,se,zT⟩ :=h
  have hc' :c=bw x-3:=by omega
  have qX:=gd (x:=x) (r:=r) (a:=1)
    (T:=F 2++F c++t) (by omega)
    (by rw [aW];simp [O,Z,bb,dk,F,List.replicate_succ,List.append_assoc])
  have hl:3≤bw x:=by unfold bw;omega
  simp [F,List.count_append,List.count_replicate] at qX
  intro hm;have:=List.count_pos_iff.mpr hm;omega
theorem Ba (c:ℕ) (X:List Sym) :F c++ .free::X=F (c+1) ++X:=by
  simp [F,List.replicate_succ']
theorem NS {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)}
    (h:aa.al.Rel 4 v p x y) (h' :aa.al.Rel 5 v' p x' y) :False:=by
  obtain ⟨r,a,c,t,nE,hA | ⟨jj,eV,mW,sS⟩⟩ :=nZ h<;>
  obtain ⟨r',u',a',c',w',t',kz,CR,oQ | ⟨CN,LO,pX,sT⟩⟩ :=q7 h'
  · have et:=wF _ _ _ _ (List.cons.inj (hA.symm.trans oQ)).2
    exact vw v c' w' kz.2.2.2.2.2.1 (F c++t) (.zero:: (t' ++dk u'))
      (by simpa [List.append_assoc] using et)
  · have hh:=a6 y p r' (a' -1) CN _ _ LO pX sT
    obtain ⟨T,hT⟩ :=f5 (a' -1-CN) (by omega)
      (Z (a' -1) ++ .free:: ((F c' ++ .one:: (dk w' ++ .zero::t')) ++ (dk u' ++ [.free]) ++
        O CN))
    exact ei hA (hh.trans (by rw [List.append_assoc,hT])) (by decide)
  · have hh:=a6 y p r (a-1) jj _ _ eV mW sS
    obtain ⟨T,hT⟩ :=f5 (a-1-jj) (by omega)
      (Z (a-1) ++ .free:: ((bo v++F c++t) ++ [.free] ++O jj))
    exact ei oQ (hh.trans (by rw [List.append_assoc,hT])) (by decide)
  · obtain ⟨-,-,e⟩ :=jC y p r r' (a-1) (a' -1) jj CN [.free]
      (dk u' ++ [.free]) _ _ eV LO mW pX sS sT
    exact vw v c' w' kz.2.2.2.2.2.1 (F c++ (t++ [.free]))
      (.zero:: (t' ++ (dk u' ++ [.free]))) (by simpa [List.append_assoc] using e)
theorem NU {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)}
    (h:aa.al.Rel 4 v p x y) (h' :aa.al.Rel 6 v' p x' y) :False:=by
  obtain ⟨T6,Hk⟩ :=fW v' p x' y h'
  obtain ⟨r,a,c,t,nE,hA | ⟨jj,eV,mW,sS⟩⟩ :=nZ h
  ·exact ei hA Hk (by decide)
  · have hh:=a6 y p r (a-1) jj _ _ eV mW sS
    have gN:=nE.2.2.2.2.2.2.1
    exact vx (a-1-jj) (a-1) (by omega) (by omega) _ _ (hh.symm.trans Hk)
theorem NV {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)}
    (h:aa.al.Rel 4 v p x y) (h' :aa.al.Rel 7 v' p x' y) :False:=by
  obtain ⟨r7,c7,b,e,w7,t7,zV,uh⟩ :=FK h'
  obtain ⟨r,a,c,t,nE,hA | ⟨jj,eV,mW,sS⟩⟩ :=nZ h
  swap
  · have hh:=a6 y p r (a-1) jj _ _ eV mW sS
    obtain ⟨T,hT⟩ :=f5 (a-1-jj) (by omega)
      (Z (a-1) ++ .free:: ((bo v++F c++t) ++ [.free] ++O jj))
    exact ei uh (hh.trans (by rw [List.append_assoc,hT])) (by decide)
  have et:= (List.cons.inj (hA.symm.trans uh)).2
  by_cases fp:a=1
  swap
  · obtain ⟨k,hk⟩ : ∃k,a-1=k+1:= ⟨a-2,by have:=nE.2.1;omega⟩
    rw [hk] at et;simp [O,List.replicate_succ] at et
  subst fp
  have eO:= (List.cons.inj (show Sym.free:: (bo v++F c++t) =Sym.free::
    (F c7++ .free:: (O b++Z b++F e++ .one:: (dk w7++ .zero::t7))) from et)).2
  cases v
  · obtain ⟨T,hT⟩ :=jY c7 (O b++Z b++F e++ .one:: (dk w7++ .zero::t7))
    rw [hT] at eO;simp [bo] at eO
  · rcases c7 with _ | c7
    · have hb:2≤b:=by have:=zV.2.2.2.2.2.2;omega
      obtain ⟨k,rfl⟩ : ∃k,b=k+2:= ⟨b-2,by omega⟩
      simp [bo,F,O,List.replicate_succ] at eO
    · obtain ⟨T,hT⟩ :=jY c7 (O b++Z b++F e++ .one:: (dk w7++ .zero::t7))
      rw [show F (c7+1) = .free::F c7 by simp [F,List.replicate_succ],List.cons_append,hT]
        at eO
      simp [bo] at eO
theorem NX {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)}
    (h:aa.al.Rel 4 v p x y) (h' :aa.al.Rel 8 v' p x' y) :False:=by
  obtain ⟨u8,T8,LP,Hl⟩ :=JS h'
  obtain ⟨r,a,c,t,nE,hA | ⟨jj,eV,mW,sS⟩⟩ :=nZ h
  ·exact ei hA Hl (by decide)
  · have hh:=a6 y p r (a-1) jj _ _ eV mW sS
    exact x5 _ _ jj _ [.free] rfl u8 LP T8 (hh.symm.trans Hl)
theorem NY {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (h:aa.al.Rel 4 v p x y) (h' :aa.al.Rel 9 v' p x' y) :False:=by
  obtain ⟨u9,c9,e9,LK,x3⟩ :=Bu h'
  obtain ⟨r,a,c,t,nE,hA | ⟨jj,eV,mW,sS⟩⟩ :=nZ h
  swap
  · have hh:=a6 y p r (a-1) jj _ _ eV mW sS
    obtain ⟨T,hT⟩ :=f5 (a-1-jj) (by omega)
      (Z (a-1) ++ .free:: ((bo v++F c++t) ++ [.free] ++O jj))
    exact ei x3 (hh.trans (by rw [List.append_assoc,hT])) (by decide)
  have et:= (List.cons.inj (hA.symm.trans x3)).2
  by_cases fp:a=1
  swap
  · obtain ⟨k,hk⟩ : ∃k,a-1=k+1:= ⟨a-2,by have:=nE.2.1;omega⟩
    rw [hk] at et;simp [O,List.replicate_succ] at et
  subst fp
  have O6:=x6 hn nE
  have eO:= (List.cons.inj (show Sym.free:: (bo v++F c++t) =Sym.free::
    (F c9++ .one:: .zero:: .free:: .one:: .zero:: (F e9++ .free::dk u9)) from et)).2
  cases v<;>rcases c9 with _ | _ | c9
  · have e3:F c++t=Sym.one::Sym.zero:: (F e9++Sym.free::dk u9) :=by
      simpa [bo,F,List.append_assoc] using eO
    have h2:=ir (Sym.one::Sym.zero::F e9) (dk u9) t c O6 (by rw [e3];rfl)
    simp [F,List.replicate_succ] at h2
  ·simp [bo,F] at eO
  ·simp [bo,F,List.replicate_succ] at eO
  ·simp [bo,F] at eO
  · have e3:F c++t=Sym.free::Sym.one::Sym.zero:: (F e9++Sym.free::dk u9) :=by
      simpa [bo,F,List.append_assoc] using eO
    have h2:=ir (Sym.free::Sym.one::Sym.zero::F e9) (dk u9) t c O6
      (by rw [e3];rfl)
    simp [F,List.replicate_succ] at h2
  ·simp [bo,F,List.replicate_succ] at eO
theorem NZ {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)}
    (h:aa.al.Rel 5 v p x y) (h' :aa.al.Rel 6 v' p x' y) :False:=by
  obtain ⟨T6,Hk⟩ :=fW v' p x' y h'
  obtain ⟨r,u,a,c,w,t,kz,CR,hA | ⟨jj,eV,pX,sT⟩⟩ :=q7 h
  ·exact ei hA Hk (by decide)
  · have hh:=a6 y p r (a-1) jj _ _ eV pX sT
    have gN:=kz.2.2.2.2.2.2.2.2.1
    exact vx (a-1-jj) (a-1) (by omega) (by omega) _ _ (hh.symm.trans Hk)
theorem N0 {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)}
    (h:aa.al.Rel 5 v p x y) (h' :aa.al.Rel 8 v' p x' y) :False:=by
  obtain ⟨u8,T8,LP,Hl⟩ :=JS h'
  obtain ⟨r,u,a,c,w,t,kz,CR,hA | ⟨jj,eV,pX,sT⟩⟩ :=q7 h
  ·exact ei hA Hl (by decide)
  · have hh:=a6 y p r (a-1) jj _ _ eV pX sT
    exact x5 _ _ jj _ (dk u++ [.free]) (by simp) u8 LP T8 (hh.symm.trans Hl)
theorem N1 {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)}
    (h:aa.al.Rel 5 v p x y) (h' :aa.al.Rel 9 v' p x' y) :False:=by
  obtain ⟨u9,c9,e9,LK,x3⟩ :=Bu h'
  obtain ⟨r,u,a,c,w,t,kz,CR,hA | ⟨jj,eV,pX,sT⟩⟩ :=q7 h
  swap
  · have hh:=a6 y p r (a-1) jj _ _ eV pX sT
    obtain ⟨T,hT⟩ :=f5 (a-1-jj) (by omega)
      (Z (a-1) ++ .free:: ((F c++ .one:: (dk w++ .zero::t)) ++ (dk u++ [.free]) ++O jj))
    exact ei x3 (hh.trans (by rw [List.append_assoc,hT])) (by decide)
  have et:= (List.cons.inj (hA.symm.trans x3)).2
  by_cases fp:a=1
  swap
  · obtain ⟨k,hk⟩ : ∃k,a-1=k+1:= ⟨a-2,by have:=kz.2.2.1;omega⟩
    rw [hk] at et;simp [O,List.replicate_succ] at et
  subst fp
  have eO:= (List.cons.inj (show Sym.free:: ((F c++ .one:: (dk w++ .zero::t)) ++dk u) =
    Sym.free:: (F c9++ .one:: .zero:: .free:: .one:: .zero:: (F e9++ .free::dk u9))
    from et)).2
  have e3:F c++ .one:: (dk w++ .zero:: (t++dk u)) =
      F c9++ .one:: (.zero:: .free:: .one:: .zero:: (F e9++ .free::dk u9)) :=by
    simpa [List.append_assoc] using eO
  have e4:= (List.cons.inj (bH c c9 _ _ rfl rfl e3).2).2
  obtain ⟨T,hT⟩ :=eE w kz.2.2.2.2.2.1
  rw [hT] at e4
  simp at e4
theorem N2 {v v' :Bool} {p:Fin n} {x x' y:Finset (Fin n)} (hn:2*x.card+3≤n)
    (b6:2*x'.card+3≤n)
    (h:aa.al.Rel 5 v p x y) (h' :aa.al.Rel 7 v' p x' y) :False:=by
  have hx:2*x.card<n:=by omega
  have cD:2*x'.card<n:=by omega
  obtain ⟨r7,c7,b,e,w7,t7,zV,O7⟩ :=h'
  have uh: (sym y).rotate p.val= .free:: .free::
      (F c7++ .free:: (O b++Z b++F e++ .one:: (dk w7++ .zero::t7))) :=by
    have hh:=cr y p r7 [] (iL c7 b e w7 t7) (by simpa using O7) zV.2.2.1
    rw [hh];simp [iL,List.append_assoc]
  obtain ⟨r,u,a,c,w,t,kz,CR,hA | ⟨jj,eV,pX,sT⟩⟩ :=q7 h
  swap
  · have hh:=a6 y p r (a-1) jj _ _ eV pX sT
    obtain ⟨T,hT⟩ :=f5 (a-1-jj) (by omega)
      (Z (a-1) ++ .free:: ((F c++ .one:: (dk w++ .zero::t)) ++ (dk u++ [.free]) ++O jj))
    exact ei uh (hh.trans (by rw [List.append_assoc,hT])) (by decide)
  have JT:=qS p x y hn r u a c w t kz CR
  have Sb:=yS p x' y b6 r7 c7 b e w7 t7 zV O7
  have gP:=ED p x' b6 r7 c7 b e w7 t7 zV
  obtain ⟨hr,hu,ha,hs,hp,hw,il,dW,gN,qJ,wt,Fu⟩ :=kz
  obtain ⟨UU,UW,UX,LR,JU,O8,nw⟩ :=zV
  have et:= (List.cons.inj (hA.symm.trans uh)).2
  by_cases fp:a=1
  swap
  · obtain ⟨k,hk⟩ : ∃k,a-1=k+1:= ⟨a-2,by omega⟩
    rw [hk] at et;simp [O,List.replicate_succ] at et
  subst fp
  have Jx:0<b:=by rw [O8];exact fb x' cD JU
  obtain ⟨b',rfl⟩ : ∃b',b=b' +1:= ⟨b-1,by omega⟩
  have eO:= (List.cons.inj (show Sym.free:: ((F c++ .one:: (dk w++ .zero::t)) ++dk u) =
    Sym.free:: (F c7++ .free:: (O (b' +1) ++Z (b' +1) ++F e++ .one::
      (dk w7++ .zero::t7))) from et)).2
  rw [Ba,show O (b' +1) ++Z (b' +1) ++F e++Sym.one:: (dk w7++Sym.zero::t7) =
    Sym.one:: (dk (bb b') ++Sym.zero:: (F e++Sym.one:: (dk w7++Sym.zero::t7))) by
      rw [List.append_assoc,ui (b' +1) (by omega),Nat.add_sub_cancel]] at eO
  have e3:F c++ .one:: (dk w++ .zero:: (t++dk u)) =
      F (c7+1) ++ .one:: (dk (bb b') ++ .zero:: (F e++ .one:: (dk w7++ .zero::t7))) :=by
    simpa [List.append_assoc] using eO
  obtain ⟨tY,EN⟩ :=bH c (c7+1) _ _ rfl rfl e3
  obtain ⟨Hj,-⟩ :=iN w (bb b') hw.1 (aV b') _ _ (List.cons.inj EN).2
  have Qv:1≤b' :=by
    rcases b' with _ | b'
    · obtain ⟨T,hT⟩ :=eE w hw
      rw [Hj] at hT;simp [bb,dk] at hT
    ·omega
  have LN:cv w=b' :=by rw [Hj,gy]
  have hR:aU (dk w7++ (dk (bb (b' +1)) ++t7)) :=
    af _ _ (au _ LR.1) (af _ _ (au _ (aV _)) gP.1)
  have qU:vv x' 1≤1:=by
    have:=f9 x' cD (bb 1) (jd 1 (by omega)) _ hR (by
      intro s
      rw [aE _ _ _ (au _ LR.1),aE _ _ _ (au _ (aV _)),cY,
        cY,gP.2 s]
      ring)
    simpa using this
  have h3:=eB x' cD JU (b' +1) O8 w7 LR t7 gP.1 gP.2
  have Eu:=JU.2
  have UY:=JU.1
  have Cv: ∀s,Q s (aa.word x) + (if s≤b' then 1 else 0) =
      Q s (aa.word x') + (if s≤cv w7 then 1 else 0) :=by
    intro s
    have h5:=JT s
    have h7:=Sb s
    rw [LN] at h5
    split_ifs at h5 h7 ⊢ <;>omega
  have hg:=sb x' x b' (cv w7) Cv
  have g0:=hg 0
  have g1:=hg (b' -1)
  have g2:=hg b'
  have UZ:=oM x' cD (by omega) (b' -1) (by omega)
  have U0:=oM x' cD (by omega) b' (by omega)
  have nf:=zh x' cD (by omega) b' (by omega)
  have hN:bm x=bm x' :=by
    change bc (aa.word x) 0=bc (aa.word x') 0
    split_ifs at g0<;>omega
  obtain ⟨IM,q8⟩ :=vu x hx b' Qv (by omega)
    (by split_ifs at g1<;>omega) (by split_ifs at g2<;>omega)
  rcases Fu with h2 | h2
  ·exact h2 ⟨rfl,IM,by rw [q8,Hj]⟩
  ·omega
theorem CS (i j:ℕ) (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (hn:2*x.card+3≤n) (b6:2*x'.card+3≤n)
    (hi:i≤5) (hij:i<j) (h:aa.al.Rel i v p x y)
    (h' :aa.al.Rel j v' p x' y) :False:=by
  have hc:=FL i j v v' p x x' y hn b6 h h'
  obtain ⟨je,-⟩ :=dQ i p x (ip i v p x y h)
  obtain ⟨-,JK⟩ :=dQ j p x' (ip j v' p x' y h')
  interval_cases i<;>interval_cases j<;>first
    | omega
    | exact NG hn h h'
    | exact NH hn h h'
    | exact NI h h'
    | exact NJ hn b6 h h'
    | exact NK hn b6 h h'
    | exact NL hn b6 h h'
    | exact NM hn b6 h h'
    | exact NN hn b6 h h'
    | exact NO hn b6 h h'
    | exact NQ hn b6 h h'
    | exact NR hn b6 h h'
    | exact NS h h'
    | exact NU h h'
    | exact NV h h'
    | exact NX h h'
    | exact NY hn h h'
    | exact NZ h h'
    | exact N2 hn b6 h h'
    | exact N0 h h'
    | exact N1 h h'
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem x7 (i j:ℕ) (p:Fin n) (x:Finset (Fin n))
    (hn:2*x.card+3≤n) (zQ:4≤ i) (G9:4≤j)
    (hi:bd i p x) (hj:bd j p x) :i=j:=by
  exact y5 i j p x hn zQ G9 hi hj
theorem pd (i j:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (hn:2*x.card+3≤n) (hi:i≤5)
    (h:aa.al.Rel i v p x y) : ¬bd j p y:=
  D1 i j v p x y hn hi h
theorem tl (i j:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (hn:2*x.card+3≤n) (h:aa.al.Rel i v p x y) : ¬bd j p y:=by
  by_cases hi:i≤5
  ·exact pd i j v p x y hn hi h
  have zR:= (dQ i p x (ip i v p x y h)).2
  interval_cases i
  ·exact y8 j v p x y h
  ·exact y9 j v p x y h
  ·exact za j v p x y h
  ·exact zb j v p x y h
theorem oR (i j:ℕ) (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (hn:2*x.card+3≤n) (b6:2*x'.card+3≤n)
    (hi:i≤5) (hij:i<j) (h:aa.al.Rel i v p x y)
    (h' :aa.al.Rel j v' p x' y) :False:=
  CS i j v v' p x x' y hn b6 hi hij h h'
theorem sg (i j:ℕ) (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (hn:2*x.card+3≤n) (b6:2*x'.card+3≤n) (h:aa.al.Rel i v p x y)
    (h' :aa.al.Rel j v' p x' y) :i=j:=by
  wlog hij:i<j
  · by_cases he:i=j
    ·exact he
    ·exact (this j i v' v p x' x y b6 hn h' h (by omega)).symm
  by_cases hi:i≤5
  ·exact (oR i j v v' p x x' y hn b6 hi hij h h').elim
  ·exact ti i j v v' p x x' y hn b6 (by omega) (by omega) h h'
theorem wG (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n) (h2:2≤bm x)
    (r8:fJ p (vv x 1) x) : ∃i,2≤ i∧i≤9∧bd i p x:=by
  exact xV p x hn h2 r8
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem Hm (k m:ℕ) (hk:1≤k) (hn:k<n) :
    bm (aa.bP n k m) =1:=by
  have he:aa.bP n k (m % n) =aa.bP n k m:=by
    unfold aa.bP
    congr 1
    funext t
    rw [Nat.cast_add,Nat.cast_add,f3]
  have hh:=aa.Top.oK hk hn (m:Fin n)
  simpa only [Fin.val_natCast,he,bm,bc] using hh
theorem CT (k m:ℕ) (q:Fin n)
    (hq:q∈aa.bP n k m) (r6:q-1∉aa.bP n k m) :q= (m:Fin n) :=by
  obtain ⟨t,ht,hq⟩ :=Finset.mem_image.mp hq
  have mF:=Finset.mem_range.mp ht
  by_cases h0:t=0
  ·simpa only [h0,Nat.add_zero] using hq.symm
  apply False.elim
  apply r6
  apply Finset.mem_image.mpr
  refine ⟨t-1,Finset.mem_range.mpr (by omega),?_⟩
  rw [←hq,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega:1≤t)]
  ring
theorem q9 (k m r:ℕ) (A B:List Sym)
    (hs: (sym (aa.bP n k m)).rotate r=A++ [.free,.one] ++B) :
    ((r+A.length+1:ℕ) :Fin n) = (m:Fin n) :=by
  apply CT
  · apply (mM _ _).mp
    apply cS _ _ r 1 (A++ [.free]) B .one
    ·simpa [List.append_assoc] using hs
    ·refine ⟨A.length+1,by simp,by simp,rfl⟩
  · have aH: ((r+A.length+1:ℕ) :Fin n) -1= ((r+A.length:ℕ) :Fin n) :=by
      push_cast;ring
    rw [aH]
    apply (rV _ _).mp ?_ |>.1
    apply cS _ _ r 1 A (.one::B) .free
    ·simpa [List.append_assoc] using hs
    ·exact ⟨A.length,le_rfl,by omega,rfl⟩
theorem um (L:List Sym) :
    2* (ones L:ℤ) ≤ (L.length:ℤ) +sh L:=by
  induction L with
  | nil=>simp
  | cons a L ih=>
    cases a<;>simp [zG,Ey] <;>push_cast<;>omega
theorem oS (L:List Sym) (h:aU L) :2*ones L≤L.length:=by
  have hh:=um L
  rw [h.tot,add_zero] at hh
  exact_mod_cast hh
theorem x8 (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (r c:ℕ) (w:List Bool) (t:List Sym) (hx:kJ p x r [] 1 c w t) :c+2≤bw x:=by
  have ht:= (uO p x hn r [] 1 c w t hx).1
  obtain ⟨_,_,_,hs,_,hw,_⟩ :=hx
  have aW: (sym x).rotate r= [.one,.zero] ++F c++ [.free] ++dk w++ [.free] ++t:=by
    simpa [O,Z,dk] using hs
  have hl:=congrArg List.length aW
  have hc:=congrArg ones aW
  have TM:=oS (dk w) (au w hw.1)
  have Nd:=oS t ht
  simp only [List.length_append,List.length_cons,List.length_nil,F,List.length_replicate,
    List.length_rotate,dq] at hl
  simp only [qm,rW,DK,zG,KY,Iv,
    ite_true,show Sym.zero≠Sym.one by decide,show Sym.free≠Sym.one by decide,
    ite_false,Nat.zero_add,Nat.add_zero] at hc
  unfold bw
  omega
theorem CV (k m:ℕ) (hn:2*k+3≤n) (p:Fin n) (x:Finset (Fin n))
    (fC:x.card=k) (r:ℕ) (u:List Bool) (hx:rT p x r u)
    (hy: (sym (aa.bP n k m)).rotate r=ju x u) :
    ∃j<n-2*k,((p.val+2+j:ℕ) :Fin n) = (m:Fin n) :=by
  have he:3≤bw x:=by unfold bw;omega
  have r9:F (bw x-1) ++ [.free] = .free:: .free::F (bw x-2) :=by
    rw [oC]
    congr 1
    unfold F
    rw [show bw x-1= (bw x-2)+1 by omega,List.replicate_succ]
  let A:=dk u++ [.zero] ++F (bw x-1)
  have hi:ju x u=A++ [.free,.one] ++ [] :=by
    dsimp only [A,ju]
    have hh:=congrArg (fun L=>dk u++ [.zero] ++L++ [.one]) r9
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using hh.symm
  have hs:=q9 k m r A [] (hy.trans hi)
  have hl:A.length=u.length+bw x:=by simp [A,dk,F];omega
  rw [hl] at hs
  obtain ⟨j,iD,hj,hp⟩ :=hx.2.2.2
  have cR:j=u.length:=by omega
  subst j
  refine ⟨bw x-1,by unfold bw;omega,?_⟩
  calc
    ((p.val+2+(bw x-1) :ℕ) :Fin n) =p+ ((bw x+1:ℕ) :Fin n) :=by
      rw [show p.val+2+(bw x-1) =p.val+(bw x+1) by omega,
        Nat.cast_add,Fin.cast_val_eq_self]
    _= ((r+u.length+bw x+1:ℕ) :Fin n) :=by rw [←hp];push_cast;ring
    _= (m:Fin n) :=by simpa only [Nat.add_assoc] using hs
theorem CW (k m:ℕ) (hn:2*k+3≤n) (p:Fin n) (x:Finset (Fin n))
    (fC:x.card=k) (r c:ℕ) (w:List Bool) (t:List Sym)
    (hx:kJ p x r [] 1 c w t)
    (hy: (sym (aa.bP n k m)).rotate r=jv [] 1 c w t) :
    ∃j<n-2*k,((p.val+2+j:ℕ) :Fin n) = (m:Fin n) :=by
  have b6:2*x.card+3≤n:=by omega
  have hc:=x8 p x b6 r c w t hx
  have r9:F (c+1) ++ [.free] = .free:: .free::F c:=by
    rw [oC]
    simp [F,List.replicate_succ]
  have hi:jv [] 1 c w t=F (c+1) ++ [.free,.one] ++ (dk w++ [.zero] ++t) :=by
    have hh:=congrArg (fun L=>L++ [.one] ++dk w++ [.zero] ++t) r9
    simpa [jv,dk,O,Z,List.append_assoc] using hh.symm
  have hs:=q9 k m r (F (c+1)) (dk w++ [.zero] ++t) (hy.trans hi)
  simp only [F,List.length_replicate] at hs
  obtain ⟨j,iD,hj,hp⟩ :=hx.2.2.2.2.1
  have cR:j=0:=by simp only [List.length_nil,Nat.zero_add] at hj;omega
  subst j
  simp only [Nat.add_zero] at hp
  refine ⟨c,by unfold bw at hc;omega,?_⟩
  calc
    ((p.val+2+c:ℕ) :Fin n) =p+ ((c+2:ℕ) :Fin n) :=by
      rw [Nat.cast_add,Nat.cast_add,Fin.cast_val_eq_self];push_cast;ring
    _= ((r+(c+1)+1:ℕ) :Fin n) :=by rw [←hp];push_cast;ring
    _= (m:Fin n) :=hs
theorem tn (k m:ℕ) (hk:1≤k) (hn:2*k+3≤n) (p:Fin n)
    (h : (∃i,bd i p (aa.bP n k m)) ∨
      ∃i v x,x.card=k∧aa.al.Rel i v p x (aa.bP n k m)) :
    ∃j<n-2*k,((p.val+2+j:ℕ) :Fin n) = (m:Fin n) :=by
  have hs:=Hm (n:=n) k m hk (by omega)
  rcases h with ⟨i,hi⟩ | ⟨i,v,x,fC,rJ⟩
  · have hh:=pS i p (aa.bP n k m)
      (by rw [aa.mA _ (by omega)];exact hn) hi
    omega
  · have b6:2*x.card+3≤n:=by omega
    rcases u6 i v p x _ b6 rJ hs with rfl | rfl
    · obtain ⟨r,u,hx,hy⟩ :=rJ
      exact CV k m hn p x fC r u hx hy
    · obtain ⟨r,u,a,c,w,t,hx,hy⟩ :=rJ
      obtain ⟨rfl,rfl⟩ :=A8 p x _ b6 r u a c w t hx hy hs
      exact CW k m hn p x fC r c w t hx hy
end aa.cf
namespace aa.cf
open ak ag aa.Part aa.al Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem uo (i j:ℕ) (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (hi:bd i p x) (hj:bd j p x) :i=j:=by
  rcases qu i j p x hi hj with h | ⟨zQ,G9⟩
  ·exact h
  ·exact x7 i j p x hn zQ G9 hi hj
theorem D3 (i j:ℕ) (v:Bool) (p:Fin n) (x y:Finset (Fin n))
    (hn:2*x.card+3≤n) (h:aa.al.Rel i v p x y) : ¬bd j p y:=by
  exact tl i j v p x y hn h
theorem CX (i j:ℕ) (v v' :Bool) (p:Fin n) (x x' y:Finset (Fin n))
    (hn:2*x.card+3≤n) (b6:2*x'.card+3≤n) (h:aa.al.Rel i v p x y)
    (h' :aa.al.Rel j v' p x' y) :i=j:=by
  exact sg i j v v' p x x' y hn b6 h h'
theorem uq (k m:ℕ) (hk:1≤k) (hn:2*k+3≤n) (p:Fin n)
    (h : (∃i,bd i p (aa.bP n k m)) ∨
      ∃i v x,x.card=k∧aa.al.Rel i v p x (aa.bP n k m)) :
    ∃j<n-2*k,((p.val+2+j:ℕ) :Fin n) = (m:Fin n) :=by
  exact tn k m hk hn p h
theorem coverage (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n) (h2:2≤bm x)
    (r8:fJ p (vv x 1) x) : ∃i,2≤ i∧i≤9∧bd i p x:=by
  exact wG p x hn h2 r8
end aa.cf
namespace aa.Final
open ak ag aa.Part aa.al aa.cf Fin.CommRing
variable {n:ℕ} [NeZero n]
def O9 (x:Finset (Fin n)) :ℕ:=Q 0 (aa.word x) -Q 1 (aa.word x)
def Pa (x:Finset (Fin n)) :ℕ:=
  ((List.range n).filter fun s=>decide (Q s (aa.word x) -Q (s+1) (aa.word x) =O9 x)).length
def si:Prop:=
  ∀ (n:ℕ) [NeZero n] (k:ℕ),1≤k→2*k+3≤n→ ∀x:Finset (Fin n),x.card=k→
    ∀p:Fin n,2≤O9 x→ ∃t,fJ p (Pa x) (fac^[t] x)
def x9 (p:Fin n) (P0:List ℕ) (z:Finset (Fin n)) :Prop:=
  ∃i,(i=1∨i=3∨i=5∨i=6∨i=7∨i=8) ∧ ∃w,aa.al.Rel i false p z w∧fx P0 (aS w)
def aU (p:Fin n) (P0:List ℕ) (z:Finset (Fin n)) :Prop:=
  x9 p P0 z∨ ∃w,aa.al.Rel 9 false p z w∧ ∃t,x9 p P0 (fac^[t] w)
def O2:Prop:=
  ∀ (n:ℕ) [NeZero n] (i:ℕ) (x y y' :Finset (Fin n)),2*x.card+3≤n→ (i=2∨i=4) →
    aa.al.Rel i false 0 x y→aa.al.Rel i true 0 x y' →
      (∃t,aU 0 (aS x) (fac^[t] y)) ∨ ∃t,aU 0 (aS x) (fac^[t] y')
def O3:Prop:=
  ∀ (n:ℕ) [NeZero n] (x y:Finset (Fin n)),2*x.card+3≤n→aa.al.Rel 9 false 0 x y→
    ∃t,x9 0 (aS x) (fac^[t] y)
noncomputable def kA (p:Fin n) (x:Finset (Fin n)) :ℕ:=by
  classical
  exact if h: ∃i,bd i p x then Nat.find h else 0
noncomputable def ya (i:ℕ) (v:Bool) (p:Fin n) (x:Finset (Fin n)) :Finset (Fin n) :=by
  classical
  exact if h: ∃y,aa.al.Rel i v p x y then Classical.choose h else x
noncomputable def alpha (p:Fin n) (x:Finset (Fin n)) :Finset (Fin n) :=by
  classical
  exact if (kA p x=2∨kA p x=4) ∧
      ¬ ∃t,aU p (aS x) (fac^[t] (ya (kA p x) false p x)) then
    ya (kA p x) true p x else ya (kA p x) false p x
noncomputable def U (k:ℕ) (p:Fin n) :List (aa.V n k×aa.V n k) :=by
  classical
  exact ((Finset.univ:Finset (aa.V n k×aa.V n k)).filter
    fun q=> (∃i,bd i p q.1.1) ∧q.2.1=alpha p q.1.1).toList
end aa.Final
namespace aa.Final
open ak ag aa.Part aa.al aa.cf Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem sj (p:Fin n) (x:Finset (Fin n)) (hx: ∃i,bd i p x) :
    bd (kA p x) p x:=by
  classical
  simpa only [kA,dif_pos hx] using Nat.find_spec hx
theorem ra (i:ℕ) (v:Bool) (p:Fin n) (x:Finset (Fin n))
    (hn:2*x.card+3≤n) (hx:bd i p x) :aa.al.Rel i v p x (ya i v p x) :=by
  classical
  have he:=gO i v p x hn hx
  simpa only [ya,dif_pos he] using Classical.choose_spec he
theorem d4 (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (hx: ∃i,bd i p x) : ∃v,aa.al.Rel (kA p x) v p x (alpha p x) :=by
  classical
  unfold alpha
  split
  ·exact ⟨true,ra _ true p x hn (sj p x hx)⟩
  ·exact ⟨false,ra _ false p x hn (sj p x hx)⟩
theorem FQ (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (hx: ∃i,bd i p x) : (alpha p x).card=x.card:=by
  obtain ⟨v,hv⟩ :=d4 p x hn hx
  exact dj _ v p x (alpha p x) hn hv
@[simp] theorem uR {k:ℕ} (p:Fin n) (q:aa.V n k×aa.V n k) :
    q∈U k p↔ (∃i,bd i p q.1.1) ∧q.2.1=alpha p q.1.1:=by
  classical
  simp [U]
theorem Qw {k:ℕ} (hk:1≤k) (hn:2*k+3≤n) (p:Fin n) :
    ∀q∈U k p,Disjoint q.1.1 (fac q.2.1) ∧Disjoint q.2.1 (fac q.1.1) :=by
  intro q hq
  obtain ⟨hx,hy⟩ := (uR p q).mp hq
  have b6:2*q.1.1.card+3≤n:=by simpa only [q.1.2] using hn
  obtain ⟨v,hv⟩ :=d4 p q.1.1 b6 hx
  rw [hy]
  exact GJ _ v p _ _ b6 hv
theorem zW (i:ℕ) (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (hx:bd i p x) :kA p x=i:=
  uo _ i p x hn (sj p x ⟨i,hx⟩) hx
theorem zX (i:ℕ) (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (hx:bd i p x) : ∃v,aa.al.Rel i v p x (alpha p x) :=by
  simpa only [zW i p x hn hx] using d4 p x hn ⟨i,hx⟩
theorem vy (i:ℕ) (v v' :Bool) (p:Fin n) (x y:Finset (Fin n))
    (pY:i≠2) (zQ:i≠4) (h:aa.al.Rel i v p x y) :
    aa.al.Rel i v' p x y:=by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i<;>
    simp_all only [aa.al.Rel] <;>omega
theorem lD (i:ℕ) (p:Fin n) (x y:Finset (Fin n))
    (hn:2*x.card+3≤n) (pY:i≠2) (zQ:i≠4)
    (h:aa.al.Rel i false p x y) :alpha p x=y:=by
  obtain ⟨v,hv⟩ :=zX i p x hn (ip i false p x y h)
  exact DP i false p x _ y hn (vy i v false p x _ pY zQ hv) h
end aa.Final
namespace aa.Final
open ak ag aa.Part aa.al aa.cf Fin.CommRing
variable {n:ℕ} [NeZero n]
abbrev yb {k:ℕ} (σ:Equiv.Perm (aa.V n k)) (p:Fin n) :=
  Relation.EqvGen (fun a b=>σ.SameCycle a b∨ (a,b) ∈U k p)
theorem uS {k:ℕ} (σ:Equiv.Perm (aa.V n k))
    (iT: ∀s,(σ s).1=fac s.1) (t:ℕ) (v:aa.V n k) :
    ((σ^t) v).1=fac^[t] v.1:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [pow_succ',Equiv.Perm.mul_apply,iT,ih,Function.iterate_succ_apply']
theorem N3 {k:ℕ} (hn:2*k<n) (σ:Equiv.Perm (aa.V n k))
    (iT: ∀s,(σ s).1=fac s.1) (t:ℕ) (v:aa.V n k) (s:ℕ) :
    Q s (aa.word ((σ^t) v).1) =Q s (aa.word v.1) :=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [pow_succ',Equiv.Perm.mul_apply,iT,
      aa.iG _ (by simpa only [((σ^t) v).2] using hn),ih]
theorem FR {k:ℕ} (hn:2*k<n) (σ:Equiv.Perm (aa.V n k))
    (iT: ∀s,(σ s).1=fac s.1) (t:ℕ) (v:aa.V n k) :
    aS ((σ^t) v).1=aS v.1∧bm ((σ^t) v).1=bm v.1∧
      vv ((σ^t) v).1 1=vv v.1 1:=by
  have hq:=N3 hn σ iT t v
  have hl: (aa.word ((σ^t) v).1).length= (aa.word v.1).length:=by simp [aa.word]
  have hv:Vl (aa.word ((σ^t) v).1) =Vl (aa.word v.1) :=by
    simp only [Vl,bc,hl,hq]
    rfl
  have d9:bm ((σ^t) v).1=bm v.1:=by simp only [bm,bc,hq]
  exact ⟨congrArg psi hv,d9,by simp only [vv,hv,d9]⟩
theorem pZ {k:ℕ} (σ:Equiv.Perm (aa.V n k)) (p:Fin n)
    (v:aa.V n k) (t:ℕ) :yb σ p v ((σ^t) v) :=by
  apply Relation.EqvGen.rel
  exact Or.inl ((Equiv.Perm.SameCycle.refl σ v).pow_right)
theorem qx {k:ℕ} (hn:2*k+3≤n) (σ:Equiv.Perm (aa.V n k))
    (p:Fin n) (v:aa.V n k) (hv: ∃i,bd i p v.1) :
    ∃w:aa.V n k,w.1=alpha p v.1∧yb σ p v w:=by
  have b6:2*v.1.card+3≤n:=by simpa only [v.2] using hn
  let w:aa.V n k:= ⟨alpha p v.1,(FQ p v.1 b6 hv).trans v.2⟩
  exact ⟨w,rfl,Relation.EqvGen.rel _ _ ((uR p (v,w)).mpr ⟨hv,rfl⟩ |>Or.inr)⟩
theorem qy {k:ℕ} (hn:2*k+3≤n) (σ:Equiv.Perm (aa.V n k))
    (p:Fin n) (P0:List ℕ) (z:aa.V n k) (hz:x9 p P0 z.1) :
    ∃w:aa.V n k,yb σ p z w∧fx P0 (aS w.1) :=by
  obtain ⟨i,hi,y,hy,lE⟩ :=hz
  have b6:2*z.1.card+3≤n:=by simpa only [z.2] using hn
  have na:=ip i false p z.1 y hy
  have h2:i≠2:=by rcases hi with h | h | h | h | h | h<;>omega
  have h4:i≠4:=by rcases hi with h | h | h | h | h | h<;>omega
  have he:=lD i p z.1 y b6 h2 h4 hy
  obtain ⟨w,hw,hr⟩ :=qx hn σ p z ⟨i,na⟩
  exact ⟨w,hr,by simpa only [hw,he] using lE⟩
theorem FT {k:ℕ} (hn:2*k+3≤n) (σ:Equiv.Perm (aa.V n k))
    (iT: ∀s,(σ s).1=fac s.1) (p:Fin n) (P0:List ℕ)
    (z:aa.V n k) (hz:aU p P0 z.1) :
    ∃w:aa.V n k,yb σ p z w∧fx P0 (aS w.1) :=by
  rcases hz with hz | ⟨y,hy,t,ht⟩
  ·exact qy hn σ p P0 z hz
  have b6:2*z.1.card+3≤n:=by simpa only [z.2] using hn
  have he:=lD 9 p z.1 y b6 (by decide) (by decide) hy
  obtain ⟨a,ha,CY⟩ :=qx hn σ p z ⟨9,ip 9 false p z.1 y hy⟩
  have hb: ((σ^t) a).1=fac^[t] y:=by rw [uS σ iT,ha,he]
  obtain ⟨w,Ci,lE⟩ :=qy hn σ p P0 ((σ^t) a) (hb.symm▸ht)
  exact ⟨w,CY.trans _ _ _ ((pZ σ p a t).trans _ _ _ Ci),lE⟩
theorem wH (CZ:O2) (i:ℕ) (x:Finset (Fin n))
    (hn:2*x.card+3≤n) (hi:i=2∨i=4) (hx:bd i 0 x) :
    ∃t,aU 0 (aS x) (fac^[t] (alpha 0 x)) :=by
  classical
  have he:=zW i 0 x hn hx
  have h0:=ra i false 0 x hn hx
  have h1:=ra i true 0 x hn hx
  have ho:=CZ n i x (ya i false 0 x) (ya i true 0 x) hn hi h0 h1
  unfold alpha
  rw [he]
  by_cases h: ∃t,aU 0 (aS x) (fac^[t] (ya i false 0 x))
  ·simpa only [h,not_true_eq_false,and_false,ite_false] using h
  ·simpa only [h,not_false_eq_true,and_true,hi,ite_true] using ho.resolve_left h
theorem yc (i:ℕ) (p:Fin n) (x y:Finset (Fin n))
    (hn:2*x.card+3≤n) (hi:i=3∨i=5∨i=6∨i=7∨i=8)
    (h:aa.al.Rel i false p x y) :fx (aS x) (aS y) :=by
  rcases hi with rfl | rfl | Qx
  · obtain ⟨r,a,c,w,t,hx,hy⟩ :=h
    exact Ns p x y hn r a c w t hx hy
  · obtain ⟨r,u,a,c,w,t,hx,hy⟩ :=h
    exact (Jv p x y hn r u a c w t hx hy).1
  · obtain ⟨P,_,h1,h2⟩ :=mc i Qx p x y hn h
    exact List.lex_trans Nat.lt_trans h1 h2
theorem Bb (CZ:O2) (C2:O3) {k:ℕ} (hn:2*k+3≤n)
    (σ:Equiv.Perm (aa.V n k)) (iT: ∀s,(σ s).1=fac s.1)
    (z:aa.V n k) (hz: ∃i,2≤ i∧i≤9∧bd i 0 z.1) :
    ∃w:aa.V n k,yb σ 0 z w∧fx (aS z.1) (aS w.1) :=by
  obtain ⟨i,pY,zR,na⟩ :=hz
  have b6:2*z.1.card+3≤n:=by simpa only [z.2] using hn
  obtain ⟨a,ha,CY⟩ :=qx hn σ 0 z ⟨i,na⟩
  by_cases hi:i=2∨i=4
  · obtain ⟨t,ht⟩ :=wH CZ i z.1 b6 hi na
    have hb: ((σ^t) a).1=fac^[t] (alpha 0 z.1) :=by rw [uS σ iT,ha]
    obtain ⟨w,Ci,lE⟩ :=FT hn σ iT 0 (aS z.1) ((σ^t) a) (hb.symm▸ht)
    exact ⟨w,CY.trans _ _ _ ((pZ σ 0 a t).trans _ _ _ Ci),lE⟩
  by_cases iP:i=9
  · subst i
    have rJ:=ra 9 false 0 z.1 b6 na
    have he:=lD 9 0 z.1 _ b6 (by decide) (by decide) rJ
    obtain ⟨t,ht⟩ :=C2 n z.1 _ b6 rJ
    have hb: ((σ^t) a).1=fac^[t] (ya 9 false 0 z.1) :=by rw [uS σ iT,ha,he]
    obtain ⟨w,Ci,lE⟩ :=qy hn σ 0 (aS z.1) ((σ^t) a) (hb.symm▸ht)
    exact ⟨w,CY.trans _ _ _ ((pZ σ 0 a t).trans _ _ _ Ci),lE⟩
  · have Sc:i=3∨i=5∨i=6∨i=7∨i=8:=by omega
    obtain ⟨v,hv⟩ :=zX i 0 z.1 b6 na
    have LS:=vy i v false 0 z.1 _ (by omega) (by omega) hv
    refine ⟨a,CY,?_⟩
    rw [ha]
    exact yc i 0 z.1 _ b6 Sc LS
theorem step (LU:si) (CZ:O2) (C2:O3) {k:ℕ} (hk:1≤k) (hn:2*k+3≤n)
    (σ:Equiv.Perm (aa.V n k)) (iT: ∀s,(σ s).1=fac s.1) :
    ∀ v:aa.V n k,aS v.1≠ [k] →
      ∃ w,Relation.EqvGen (fun a b=>σ.SameCycle a b∨ (a,b) ∈U k 0) v w∧
        fx (aS v.1) (aS w.1) :=by
  intro v v7
  have LV:2*v.1.card<n:=by rw [v.2];omega
  have aH:0<bm v.1:=by
    have hs:= (gJ v.1 LV).2.2.2
    have hl: (aS v.1).length=bm v.1:=by simp [aS,psi,Vl,bm]
    by_contra h
    have hz:aS v.1= [] :=List.length_eq_zero_iff.mp (by omega)
    rw [hz,List.sum_nil,v.2] at hs
    omega
  have h2:2≤bm v.1:=by
    have hh:bm v.1≠1:=by
      intro h
      have ht:= (aa.Top.CI v.1 (by rw [v.2];exact hk) LV).mpr h
      exact v7 (by simpa only [v.2] using ht)
    omega
  obtain ⟨t,ht⟩ :=LU n k hk hn v.1 v.2 0 h2
  have qU:Pa v.1=vv v.1 1:= (sM v.1 LV aH).symm
  obtain ⟨rX,d9,q8⟩ :=FR (by omega) σ iT t v
  have r8:fJ 0 (vv ((σ^t) v).1 1) ((σ^t) v).1:=by
    rw [q8,uS σ iT]
    simpa only [qU] using ht
  have hc:=coverage 0 ((σ^t) v).1 (by rw [((σ^t) v).2];exact hn)
    (by omega) r8
  obtain ⟨w,hr,lE⟩ :=Bb CZ C2 hn σ iT ((σ^t) v) hc
  exact ⟨w,(pZ σ 0 v t).trans _ _ _ hr,by simpa only [rX] using lE⟩
end aa.Final
namespace aa.Final
open ak ag aa.Part aa.al aa.cf Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem nh (p:Fin n) (x:Finset (Fin n)) (hn:2*x.card+3≤n)
    (hx: ∃i,bd i p x) (j:ℕ) : ¬bd j p (alpha p x) :=by
  obtain ⟨v,hv⟩ :=d4 p x hn hx
  exact D3 _ j v p x _ hn hv
theorem Hn (p:Fin n) (x x' :Finset (Fin n))
    (hn:2*x.card+3≤n) (b6:2*x'.card+3≤n)
    (hx: ∃i,bd i p x) (cD: ∃i,bd i p x')
    (he:alpha p x=alpha p x') :x=x' :=by
  obtain ⟨v,hv⟩ :=d4 p x hn hx
  obtain ⟨v',nB⟩ :=d4 p x' b6 cD
  rw [←he] at nB
  have hi:=CX _ _ v v' p x x' _ hn b6 hv nB
  rw [←hi] at nB
  exact ID _ v v' p x x' _ hn b6 hv nB
theorem D4 {α:Type*} (L:List (α×α)) (hL:L.Nodup)
    (N4: ∀q∈L,q.1≠q.2)
    (LW: ∀q∈L,∀q' ∈L,q≠q' →List.Disjoint [q.1,q.2] [q'.1,q'.2]) :
    (L.flatMap fun q=> [q.1,q.2]).Nodup:=by
  apply List.nodup_flatMap.mpr
  constructor
  · intro q hq
    simpa using N4 q hq
  ·exact hL.pairwise_of_forall_ne LW
theorem vb {k:ℕ} (hn:2*k+3≤n) (p:Fin n) :
    ((U k p).flatMap fun q=> [q.1,q.2]).Nodup:=by
  classical
  apply D4
  ·exact Finset.nodup_toList _
  · intro q hq he
    obtain ⟨hx,hy⟩ := (uR p q).mp hq
    have b6:2*q.1.1.card+3≤n:=by simpa only [q.1.2] using hn
    obtain ⟨i,hi⟩ :=hx
    have mg:=congrArg Subtype.val he
    rw [hy] at mg
    exact nh p q.1.1 b6 ⟨i,hi⟩ i (mg▸hi)
  · intro q hq q' jc ax z hz gB
    obtain ⟨hx,hy⟩ := (uR p q).mp hq
    obtain ⟨cD,di⟩ := (uR p q').mp jc
    have Pb:2*q.1.1.card+3≤n:=by simpa only [q.1.2] using hn
    have CF:2*q'.1.1.card+3≤n:=by simpa only [q'.1.2] using hn
    have gP (he:q.1=q'.1) :False:=by
      apply ax
      apply Prod.ext he
      apply Subtype.ext
      rw [hy,di,he]
    have zN (he:q.1=q'.2) :False:=by
      obtain ⟨i,hi⟩ :=hx
      apply nh p q'.1.1 CF cD i
      rw [←di,←he]
      exact hi
    have Sd (he:q.2=q'.1) :False:=by
      obtain ⟨i,hi⟩ :=cD
      apply nh p q.1.1 Pb hx i
      rw [←hy,he]
      exact hi
    have Qy (he:q.2=q'.2) :False:=by
      apply gP
      apply Subtype.ext
      apply Hn p q.1.1 q'.1.1 Pb CF hx cD
      rw [←hy,←di,he]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz gB
    rcases hz with rfl | rfl<;>rcases gB with he | he
    ·exact gP he
    ·exact zN he
    ·exact Sd he
    ·exact Qy he
theorem C3 {k a b:ℕ} (hk:1≤k) (gg:k<n)
    (he:aa.bP n k a=aa.bP n k b) : (a:Fin n) = (b:Fin n) :=by
  have eD: (a:Fin n) ∈aa.bP n k b:=by
    rw [←he]
    simpa using (aa.ly (n:=n) (k:=k) (i:=a) (m:=0) (by omega) (by omega)).mpr hk
  obtain ⟨t,ht,C4⟩ :=Finset.mem_image.mp eD
  have U1:t<k:=Finset.mem_range.mp ht
  by_cases kO:t=0
  ·simpa only [kO,Nat.add_zero] using C4.symm
  have r6: ((a+ (n-1) :ℕ) :Fin n) ∈aa.bP n k a:=by
    rw [he]
    apply Finset.mem_image.mpr
    refine ⟨t-1,Finset.mem_range.mpr (by omega),?_⟩
    have wY: ((a+ (n-1) :ℕ) :Fin n) = (a:Fin n) -1:=by
      rw [Nat.cast_add,Nat.cast_sub (by omega:1≤n)]
      simp [sub_eq_add_neg]
    rw [wY,←C4,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega:1≤t)]
    ring
  have hh:= (aa.ly (n:=n) (k:=k) (i:=a) (m:=n-1)
    (by omega) (by omega)).mp r6
  omega
theorem sU {k:ℕ} (hn:2*k+3≤n) (p:Fin n) (e:ℕ) (he:e<2*k) :
    ¬ ∃j<n-2*k,((p.val+2+j:ℕ) :Fin n) =
      ((p.val+ (n-2*k) +2+e:ℕ) :Fin n) :=by
  rintro ⟨j,hj,hcast⟩
  have hc: ((p.val+2+j:ℕ) :Fin n) =
      ((p.val+2+ ((n-2*k)+e) :ℕ) :Fin n) :=by
    convert hcast using 1<;>congr 1<;>omega
  have hh:= (aa.fq (n:=n) (i:=p.val+2)
    (t:=j) (m:= (n-2*k)+e) (by omega) (by omega)).mp hc
  omega
theorem tp {k:ℕ} (hk:1≤k) (hn:2*k+3≤n)
    (p:Fin n) (e:ℕ) (he:e<2*k) (q:aa.V n k×aa.V n k) (hq:q∈U k p) :
    q.1.1≠aa.bP n k (p.val+(n-2*k)+2+e) ∧
      q.2.1≠aa.bP n k (p.val+(n-2*k)+2+e) :=by
  obtain ⟨hx,hy⟩ := (uR p q).mp hq
  have b6:2*q.1.1.card+3≤n:=by simpa only [q.1.2] using hn
  constructor
  · intro h
    apply sU hn p e he
    apply uq k _ hk hn p
    exact Or.inl (h▸hx)
  · intro h
    obtain ⟨v,hv⟩ :=d4 p q.1.1 b6 hx
    apply sU hn p e he
    apply uq k _ hk hn p
    exact Or.inr ⟨kA p q.1.1,v,q.1.1,q.1.2,(hy.symm.trans h) ▸hv⟩
def rb (n k:ℕ) :List ℕ:=
  (List.range (Nat.gcd n k-1)).flatMap fun j=> [j,j+k+1]
theorem ni {k:ℕ} (hk:1≤k) (e:ℕ) (he:e∈rb n k) :e<2*k:=by
  have hg:=Nat.gcd_le_right n (by omega:0<k)
  obtain ⟨j,hj,he⟩ :=List.mem_flatMap.mp he
  have cR:=List.mem_range.mp hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  omega
theorem Bc {k:ℕ} (hk:1≤k) : (rb n k).Nodup:=by
  have hg:=Nat.gcd_le_right n (by omega:0<k)
  apply List.nodup_flatMap.mpr
  constructor
  · intro j hj
    simp;omega
  · apply List.nodup_range.pairwise_of_forall_ne
    intro a ha b hb hab z hz gB
    have eg:=List.mem_range.mp ha
    have dZ:=List.mem_range.mp hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz gB
    omega
theorem wI {k:ℕ} (hk:1≤k) (hn:2*k+3≤n) (r:ℕ) :
    ((rb n k).map (aa.sv n k (by omega) ∘ (r+ ·))).Nodup:=by
  apply (Bc (n:=n) hk).map_on
  intro a ha b hb he
  have eg:=ni hk a ha
  have dZ:=ni hk b hb
  have hc:=C3 hk (by omega:k<n) (congrArg Subtype.val he)
  exact (aa.fq (n:=n) (i:=r) (by omega) (by omega)).mp hc
theorem pe {k:ℕ} (gg:k≤n) (r:ℕ) :
    (((List.range (Nat.gcd n k-1)).map fun j=>
      (aa.sv n k gg (r+j),aa.sv n k gg (r+j+k+1))).flatMap fun q=> [q.1,q.2]) =
      (rb n k).map (aa.sv n k gg∘ (r+ ·)) :=by
  simp [rb,List.flatMap_map,List.map_flatMap,Function.comp_def,Nat.add_assoc]
theorem Kp {k:ℕ} (hk:1≤k) (hn:2*k+3≤n) (p:Fin n) :
    ((U k p++ (List.range (Nat.gcd n k-1)).map fun j=>
        (aa.sv n k (by omega) (p.val+ (n-2*k) +2+j),
          aa.sv n k (by omega) (p.val+ (n-2*k) +2+j+k+1))).flatMap
        fun q=> [q.1,q.2]).Nodup:=by
  rw [List.flatMap_append,pe]
  apply List.nodup_append'.mpr
  refine ⟨vb hn p,wI hk hn _,?_⟩
  intro z hz gB
  obtain ⟨q,hq,hz⟩ :=List.mem_flatMap.mp hz
  obtain ⟨e,he,gB⟩ :=List.mem_map.mp gB
  have hb:=ni hk e he
  obtain ⟨h1,h2⟩ :=tp hk hn p e hb q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  have heq:z.1=aa.bP n k (p.val+(n-2*k)+2+e) :=
    (congrArg Subtype.val gB).symm
  rcases hz with rfl | rfl
  ·exact h1 heq
  ·exact h2 heq
end aa.Final
namespace aa.Final
open ak ag aa.Part aa.al aa.cf Fin.CommRing
theorem FU (LU:si) (CZ:O2) (C2:O3) :
    ∀n k:ℕ,1≤k→2*k+3≤n→ (ag.kneser n k).IsHamiltonian:=by
  intro n k hk hn
  letI:NeZero n:= ⟨by omega⟩
  obtain ⟨σ,iT,_⟩ :=Aq k hk (by omega:2*k<n)
  apply aa.oH hk (by omega) σ iT (U k 0)
    (Qw hk hn 0) (n-2*k+2)
  ·simpa only [Fin.val_zero,Nat.zero_add] using Kp hk hn (0:Fin n)
  ·exact aa.Top.IG hk (by omega) _ (step LU CZ C2 hk hn σ iT)
end aa.Final
namespace aa.aY
open ag ak aa.ay Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
def nu (x:Finset (Fin n)) :ℕ:=Q 0 (word x) -Q 1 (word x)
def v1 (x:Finset (Fin n)) :ℕ:=
  ((List.range n).filter fun s=>decide (Q s (word x) -Q (s+1) (word x) =nu x)).length
def av (x:Finset (Fin n)) (a:ℕ) (st:Fin n) :Prop:=
  ∃ g∈aL x,g.speed=a∧
    g.A= (List.range a).map (fun j:ℕ=>st+ (j:Fin n)) ∧
    g.B= (List.range a).map (fun j=>st+ ((a+j:ℕ) :Fin n))
def bn (a:ℕ) (st:Fin n) (z:Finset (Fin n)) :Prop:=
  (∀j<a,st+ (j:Fin n) ∈z) ∧
  (∀j<a,st+ ((a+j:ℕ) :Fin n) ∉z) ∧
  st+ ((2*a:ℕ) :Fin n) ∉z∧st+ ((2*a:ℕ) :Fin n) ∉fac z
def fc (x:Finset (Fin n)) :Prop:=
  ∀ st,av x (v1 x) st→
    av (fac x) (v1 x) st∨
      (av (fac x) (v1 x) (st+(v1 x:Fin n)) ∧
        (¬ av x (v1 x) (st+((2*v1 x:ℕ) :Fin n)) →
          bn (v1 x) (st+(v1 x:Fin n)) (fac x)))
def hZ (y:Finset (Fin n)) (i:Fin n) :ℤ:=
  (range (n+1)).sup' ⟨0,by simp⟩ (fun (d:ℕ) =>a8 y (i- (d:Fin n)) d)
def hY (y:Finset (Fin n)) (i:Fin n) :ℕ:= (hZ y i).toNat
theorem jZ (y:Finset (Fin n)) (i:Fin n) (d:ℕ) (hd:d≤n) :
    a8 y (i- (d:Fin n)) d≤hZ y i:=
  le_sup' (fun (d:ℕ) =>a8 y (i- (d:Fin n)) d) (mem_range.mpr (by omega:d<n+1))
theorem ur (y:Finset (Fin n)) (i:Fin n) :0≤hZ y i:=by
  have:=jZ y i 0 (Nat.zero_le _)
  rwa [ch] at this
theorem vz (y:Finset (Fin n)) (i:Fin n) :
    ∃d,d≤n∧a8 y (i- (d:Fin n)) d=hZ y i:=by
  obtain ⟨d,hd,he⟩ :=exists_mem_eq_sup' (s:=range (n+1)) ⟨0,by simp⟩
    (fun (d:ℕ) =>a8 y (i- (d:Fin n)) d)
  exact ⟨d,by have:=mem_range.mp hd;omega,he.symm⟩
theorem rd (y:Finset (Fin n)) (i:Fin n) (d:ℕ) :
    a8 y (i+1- ((d+1:ℕ) :Fin n)) (d+1) =a8 y (i- (d:Fin n)) d+dh y i:=by
  have h1:i+1- ((d+1:ℕ) :Fin n) =i- (d:Fin n) :=by push_cast;ring
  rw [h1,bC]
  congr 2
  ring
theorem Kq (y:Finset (Fin n)) (hy:2*y.card<n) (i:Fin n) :
    hZ y (i+1) =max 0 (hZ y i+dh y i) :=by
  apply le_antisymm
  · apply sup'_le
    intro d hd
    rcases d with _ | d
    ·simp [ch]
    · rw [rd]
      have:=jZ y i d (by have:=mem_range.mp hd;omega)
      exact le_max_of_le_right (by linarith)
  · apply max_le
    ·exact ur y (i+1)
    · obtain ⟨d,hd,he⟩ :=vz y i
      rcases Nat.lt_or_ge d n with b4 | lb
      · have:=jZ y (i+1) (d+1) (by omega)
        rw [rd,he] at this
        exact this
      · have Se:d=n:=by omega
        rw [Se,show ((n:ℕ) :Fin n) =0 by simp,sub_zero,mE] at he
        have h0:=ur y i
        omega
theorem dN (y:Finset (Fin n)) (hy:2*y.card<n) (p:Fin n) :
    hY y (p+1) =if p∈y then hY y p+1 else hY y p-1:=by
  have h:=Kq y hy p
  have h0:=ur y p
  unfold hY
  rw [h]
  unfold dh
  split_ifs<;>omega
theorem zk (y:Finset (Fin n)) (p:Fin n) (e:ℕ) :
    a8 y (p- ((e+1:ℕ) :Fin n)) (e+1) =
      dh y (p- ((e+1:ℕ) :Fin n)) +a8 y (p- (e:Fin n)) e:=by
  rw [show e+1=1+e by omega,lW]
  simp only [a8,range_one,sum_singleton,Nat.cast_zero,add_zero]
  congr 2
  push_cast;ring
theorem b9 (y:Finset (Fin n)) (hy:2*y.card<n) (p:Fin n)
    (hp:p∉y) :p∈fac y↔0<hY y p:=by
  classical
  constructor
  · intro hf
    simp only [fac,mem_image] at hf
    obtain ⟨i,hi,rfl⟩ :=hf
    obtain ⟨r2,Ov,r0,-⟩ :=fY y hy i hi
    have hlast:=bC y i (ret y i-1)
    rw [show ret y i-1+1=ret y i by omega,r0] at hlast
    have hm:i+ ((ret y i-1:ℕ) :Fin n) =cZ y i:=rfl
    have hnot:=tD y hy i hi
    rw [hm] at hlast
    simp only [dh,hnot,if_false] at hlast
    have tI:cZ y i- ((ret y i-1:ℕ) :Fin n) =i:=by
      rw [←hm];ring
    have:=jZ y (cZ y i) (ret y i-1) (by omega)
    rw [tI] at this
    unfold hY
    omega
  · intro aH
    obtain ⟨d,hd,he⟩ :=vz y p
    have hex: ∃e:ℕ,1≤a8 y (p- (e:Fin n)) e:= ⟨d,by unfold hY at aH;omega⟩
    obtain ⟨e,KF,b4⟩ : ∃e:ℕ,1≤a8 y (p- (e:Fin n)) e∧
        ∀t<e,a8 y (p- (t:Fin n)) t≤0:=
      ⟨Nat.find hex,Nat.find_spec hex,fun t ht=>by have:=Nat.find_min hex ht;omega⟩
    rcases e with _ | e'
    ·simp [ch] at KF
    have cx:=zk y p e'
    have r6:=b4 e' (by omega)
    have w9:=tC y (p- ((e' +1:ℕ) :Fin n))
    set i:=p- ((e' +1:ℕ) :Fin n) with FV
    have mg:a8 y (p- (e' :Fin n)) e' =0∧dh y i=1:=by
      rcases w9 with h | h<;>constructor<;>omega
    have hi:i∈y:=by
      have:=mg.2
      unfold dh at this
      split_ifs at this with h
      exact h
    have hw: ∀t,t≤e' +1→a8 y i t=1-a8 y (i+ (t:Fin n)) (e' +1-t) :=by
      intro t ht
      have:=lW y i t (e' +1-t)
      rw [show t+ (e' +1-t) =e' +1 by omega] at this
      have h1:a8 y i (e' +1) =1:=by
        rw [cx,mg.2,mg.1];norm_num
      omega
    have oT: ∀t,1≤t→t≤e' +1→
        a8 y (i+ (t:Fin n)) (e' +1-t) =a8 y (p- ((e' +1-t:ℕ) :Fin n)) (e' +1-t) :=by
      intro t _ ht
      congr 1
      rw [FV]
      have: ((e' +1:ℕ) :Fin n) = ((e' +1-t:ℕ) :Fin n) + (t:Fin n) :=by
        rw [←Nat.cast_add];congr 1;omega
      rw [this];ring
    have vW:ret y i=e' +2:=by
      apply fP y i (e' +2) (by omega)
      · rw [bC,hw (e' +1) le_rfl]
        simp only [Nat.sub_self,ch,sub_zero]
        have:i+ ((e' +1:ℕ) :Fin n) =p:=by rw [FV];ring
        rw [this]
        simp [dh,hp]
      · intro t h1 h2
        have:=hw t (by omega)
        rw [oT t h1 (by omega)] at this
        have:=b4 (e' +1-t) (by omega)
        omega
    simp only [fac,mem_image]
    refine ⟨i,hi,?_⟩
    simp only [cZ,vW]
    rw [FV]
    push_cast
    ring
end aa.aY
namespace aa.eP
open ag ak aa.aY Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
def sw (j:Fin n) (w:Finset (Fin n)) :Finset (Fin n) :=
  w.map (Equiv.swap j (j+1)).toEmbedding
theorem D5 (y:Finset (Fin n)) (hy:2*y.card<n) (K:Fin n→ℕ)
    (hK: ∀p,K (p+1) =if p∈y then K p+1 else K p-1) : ∃p,p∉y∧K p=0:=by
  by_contra ax
  push_neg at ax
  have step: ∀p,(K (p+1) :ℤ) =K p+dh y p:=by
    intro p
    rw [hK p]
    unfold dh
    by_cases hp:p∈y
    ·simp [hp]
    · have:=ax p hp
      simp only [hp,if_false]
      omega
  have hd: ∀d:ℕ,(K (0+ (d:Fin n)) :ℤ) =K 0+a8 y 0 d:=by
    intro d
    induction d with
    | zero=>simp [ch]
    | succ d ih=>
      have he: (0:Fin n) + ((d+1:ℕ) :Fin n) = (0+ (d:Fin n)) +1:=by push_cast;ring
      rw [he,step,ih,bC]
      ring
  have h:=hd n
  rw [mE,Fin.natCast_self,add_zero] at h
  omega
theorem Hp (y:Finset (Fin n)) (hy:2*y.card<n) (H:Fin n→ℕ)
    (hH: ∀p,H (p+1) =if p∈y then H p+1 else H p-1) : ∀i,H i=hY y i:=by
  have hG:=dN y hy
  obtain ⟨p0,-,kV⟩ :=D5 y hy (fun p=>max (H p) (hY y p)) (by
    intro p
    simp only [hH p,hG p]
    split_ifs<;>omega)
  have hm: ∀m:ℕ,H (p0+ (m:Fin n)) =hY y (p0+ (m:Fin n)) :=by
    intro m
    induction m with
    | zero=>simp only [Nat.cast_zero,add_zero];omega
    | succ m ih=>
      have he:p0+ ((m+1:ℕ) :Fin n) = (p0+ (m:Fin n)) +1:=by push_cast;ring
      rw [he,hH,hG,ih]
  intro i
  have h:=hm (i-p0).val
  rwa [Fin.cast_val_eq_self,add_sub_cancel] at h
theorem gQ (y:Finset (Fin n)) (hy:2*y.card<n) (p:Fin n) :
    p∈fac y↔p∉y∧0<hY y p:=by
  constructor
  · intro h
    have hp:p∉y:=fun hp=>Finset.disjoint_left.mp (bJ y hy) hp h
    exact ⟨hp,(b9 y hy p hp).mp h⟩
  · rintro ⟨hp,h⟩
    exact (b9 y hy p hp).mpr h
theorem db (j i:Fin n) (w:Finset (Fin n)) :i∈sw j w↔Equiv.swap j (j+1) i∈w:=by
  simp [sw,Finset.mem_map_equiv,Equiv.symm_swap]
theorem gn (j:Fin n) (w:Finset (Fin n)) : (sw j w).card=w.card:=by
  simp [sw]
theorem wJ (w' :Finset (Fin n)) (dG:2*w'.card<n) (H:Fin n→ℕ)
    (hH: ∀p,H (p+1) =if p∈w' then H p+1 else H p-1) (i:Fin n) :
    i∈fac w' ↔i∉w' ∧0<H i:=by
  rw [gQ w' dG,Hp w' dG H hH i]
theorem fe (hn:5≤n) (j:Fin n) (a b:ℕ) (ha:a≤4) (hb:b≤4) (hab:a≠b) :
    j+ (a:Fin n) ≠j+ (b:Fin n) :=by
  intro h
  have h' :=congrArg Fin.val (add_left_cancel h)
  simp only [Fin.val_natCast] at h'
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h'
  exact hab h'
theorem mX (hn:5≤n) (j:Fin n) :
    j ≠j+1∧j≠j+2∧j+1≠j+2∧j+1≠j+3∧j+2≠j+3∧j+1+1=j+2∧
      j+2+1=j+3:=by
  refine ⟨by simpa using fe hn j 0 1 (by omega) (by omega) (by omega),
    by simpa using fe hn j 0 2 (by omega) (by omega) (by omega),
    by simpa using fe hn j 1 2 (by omega) (by omega) (by omega),
    by simpa using fe hn j 1 3 (by omega) (by omega) (by omega),
    by simpa using fe hn j 2 3 (by omega) (by omega) (by omega),by ring,by ring⟩
theorem i4 (w:Finset (Fin n)) (hw:2*w.card<n) (hn:5≤n) (j:Fin n)
    (h0:j∈w) (h1:j+1∉w) (h2:j+2∉w) (jf:j+2∉fac w) :
    fac (sw j w) =sw (j+1) (fac w) :=by
  obtain ⟨kY,kZ,nF,zY,Hq,eQ,Hr⟩ :=mX hn j
  have hG:=dN w hw
  have dG:2* (sw j w).card<n:=by rw [gn];exact hw
  have y2:hY w (j+2) =0:=by
    by_contra h
    exact jf ((gQ w hw _).mpr ⟨h2,by omega⟩)
  have y1:hY w (j+2) =hY w (j+1) -1:=by rw [←eQ,hG];simp [h1]
  have y0:hY w (j+1) =hY w j+1:=by rw [hG];simp [h0]
  have y3:hY w (j+3) =0:=by rw [←Hr,hG];simp [h2,y2]
  let H:Fin n→ℕ:=fun i=>if i=j+1 then 0 else if i=j+2 then 1 else hY w i
  have JV:=kY.symm;have U2:=kZ.symm;have zZ:=nF.symm
  have Sf:=zY.symm;have Sg:=Hq.symm
  have hrec: ∀p,H (p+1) =if p∈sw j w then H p+1 else H p-1:=by
    intro p
    simp only [H,db]
    by_cases kV:p=j
    · subst kV
      simp only [Equiv.swap_apply_left,h1,if_false,if_true,kY,kZ,y0]
      omega
    by_cases kX:p=j+1
    · subst kX
      simp only [Equiv.swap_apply_right,h0,eQ,zZ,if_true,if_false]
    by_cases Hs:p=j+2
    · subst Hs
      rw [Equiv.swap_apply_of_ne_of_ne kZ.symm nF.symm,Hr]
      simp only [h2,Sf,Sg,zZ,y3,if_true,if_false]
    · have uu:p+1≠j+1:=fun h=>kV (add_right_cancel h)
      have LX:p+1≠j+2:=fun h=>kX (add_right_cancel (h.trans eQ.symm))
      rw [Equiv.swap_apply_of_ne_of_ne kV kX]
      simp only [uu,LX,kX,Hs,if_false]
      exact hG p
  ext i
  rw [wJ _ dG H hrec,db,db,gQ w hw]
  simp only [H]
  by_cases je:i=j+1
  · subst je
    rw [←eQ,Equiv.swap_apply_left,eQ]
    simp only [Equiv.swap_apply_right,h0,if_true,zZ,if_false,y2]
    simp
  by_cases pY:i=j+2
  · subst pY
    rw [←eQ,Equiv.swap_apply_right,eQ,Equiv.swap_apply_of_ne_of_ne kZ.symm nF.symm]
    simp only [h1,h2,zZ,if_true,if_false,y0,not_false_eq_true,true_and]
    omega
  by_cases z3:i=j
  · subst z3
    rw [←eQ,Equiv.swap_apply_of_ne_of_ne kY (eQ▸kZ),Equiv.swap_apply_left,eQ]
    have Sh:hY w i=0:=by omega
    simp only [h0,h1,kY,kZ,if_false,Sh,not_true_eq_false,false_and,lt_irrefl,and_false]
  · rw [←eQ,Equiv.swap_apply_of_ne_of_ne je (eQ▸pY),Equiv.swap_apply_of_ne_of_ne z3 je,eQ]
    simp only [je,pY,if_false]
theorem D6 (w:Finset (Fin n)) (hw:2*w.card<n) (hn:5≤n) (j:Fin n)
    (h0:j∈w) (h1:j+1∉w) (hh:0<hY w j) :
    fac (sw j w) =sw j (fac w) :=by
  obtain ⟨kY,kZ,nF,-,-,eQ,-⟩ :=mX hn j
  have JV:=kY.symm;have zZ:=nF.symm
  have hG:=dN w hw
  have dG:2* (sw j w).card<n:=by rw [gn];exact hw
  have y0:hY w (j+1) =hY w j+1:=by rw [hG];simp [h0]
  have y1:hY w (j+2) =hY w (j+1) -1:=by rw [←eQ,hG];simp [h1]
  let H:Fin n→ℕ:=fun i=>if i=j+1 then hY w j-1 else hY w i
  have hrec: ∀p,H (p+1) =if p∈sw j w then H p+1 else H p-1:=by
    intro p
    simp only [H,db]
    by_cases kV:p=j
    · subst kV
      simp only [Equiv.swap_apply_left,h1,if_false,if_true,kY]
    by_cases kX:p=j+1
    · subst kX
      simp only [Equiv.swap_apply_right,h0,eQ,zZ,if_true,if_false]
      omega
    · have uu:p+1≠j+1:=fun h=>kV (add_right_cancel h)
      rw [Equiv.swap_apply_of_ne_of_ne kV kX]
      simp only [uu,kX,if_false]
      exact hG p
  ext i
  rw [wJ _ dG H hrec,db,db,gQ w hw]
  simp only [H]
  by_cases z3:i=j
  · subst z3
    simp only [Equiv.swap_apply_left,h1,kY,if_false,y0,not_false_eq_true,true_and]
    omega
  by_cases je:i=j+1
  · subst je
    simp only [Equiv.swap_apply_right,h0,not_true_eq_false,false_and]
  · rw [Equiv.swap_apply_of_ne_of_ne z3 je]
    simp only [je,if_false]
theorem Bd (w:Finset (Fin n)) (hw:2*w.card<n) (hn:5≤n) (j:Fin n)
    (h0:j∈fac w) (h1:j+1∈w) :
    fac (sw j w) =sw j (fac w) :=by
  obtain ⟨kY,kZ,nF,-,-,eQ,-⟩ :=mX hn j
  have JV:=kY.symm;have zZ:=nF.symm
  obtain ⟨hj,hh⟩ := (gQ w hw j).mp h0
  have hG:=dN w hw
  have dG:2* (sw j w).card<n:=by rw [gn];exact hw
  have y0:hY w (j+1) =hY w j-1:=by rw [hG];simp [hj]
  have y1:hY w (j+2) =hY w (j+1) +1:=by rw [←eQ,hG];simp [h1]
  let H:Fin n→ℕ:=fun i=>if i=j+1 then hY w j+1 else hY w i
  have hrec: ∀p,H (p+1) =if p∈sw j w then H p+1 else H p-1:=by
    intro p
    simp only [H,db]
    by_cases kV:p=j
    · subst kV
      simp only [Equiv.swap_apply_left,h1,if_false,if_true,kY]
    by_cases kX:p=j+1
    · subst kX
      simp only [Equiv.swap_apply_right,hj,eQ,zZ,if_true,if_false]
      omega
    · have uu:p+1≠j+1:=fun h=>kV (add_right_cancel h)
      rw [Equiv.swap_apply_of_ne_of_ne kV kX]
      simp only [uu,kX,if_false]
      exact hG p
  ext i
  rw [wJ _ dG H hrec,db,db,gQ w hw]
  simp only [H]
  by_cases z3:i=j
  · subst z3
    simp only [Equiv.swap_apply_left,h1,not_true_eq_false,false_and]
  by_cases je:i=j+1
  · subst je
    simp only [Equiv.swap_apply_right,hj,if_true,not_false_eq_true,true_and]
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne z3 je]
    simp only [je,if_false]
end aa.eP
namespace aa.eP
open ag ak Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem eR (x:Finset (Fin n)) (hx:2*x.card<n) (t:ℕ) :
    (fac^[t] x).card=x.card:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [Function.iterate_succ_apply',c0 _ (by omega),ih]
theorem C5 {a b:Finset (Fin n)} (ha:2*a.card<n) (hb:2*b.card<n) (t:ℕ)
    (h:fac^[t] a=fac^[t] b) :a=b:=by
  induction t generalizing a b with
  | zero=>exact h
  | succ t ih=>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at h
    exact qF ha hb (ih (by rw [c0 _ ha];exact ha) (by rw [c0 _ hb];exact hb) h)
theorem kj (x:Finset (Fin n)) (hx:2*x.card<n) :
    ∃T:ℕ,0<T∧fac^[T] x=x:=by
  classical
  let S:= {z:Finset (Fin n) //z.card=x.card}
  let f:S→S:=fun z=> ⟨fac z.val,
    (c0 _ (by rw [z.property];exact hx)).trans z.property⟩
  let y:S:= ⟨x,rfl⟩
  have hi:Function.Injective f:=by
    intro z w h
    apply Subtype.ext
    exact qF (by rw [z.property];exact hx) (by rw [w.property];exact hx)
      (congrArg Subtype.val h)
  have Gh: ∀t,(f^[t] y).val=fac^[t] x:=by
    intro t
    induction t with
    | zero=>rfl
    | succ t ih=>
      simp only [Function.iterate_succ_apply']
      change fac ((f^[t] y).val) =fac (fac^[t] x)
      rw [ih]
  have hp:=hi.mem_periodicPts y
  refine ⟨Function.minimalPeriod f y,Function.minimalPeriod_pos_of_mem_periodicPts hp,?_⟩
  have he:=congrArg Subtype.val (Function.iterate_minimalPeriod (f:=f) (x:=y))
  simpa only [Gh] using he
theorem f6 (x:Finset (Fin n)) (p:Fin n)
    (hp:p∈x) (hq:p+1∉x) :p+1∈fac x:=by
  have hr:ret x p=2:=by
    apply fP x p 2 (by omega)
    · rw [show (2:ℕ) =0+1+1 from rfl,bC,bC,ch]
      simp [dh,hp,hq]
    · intro t ht j5
      have:t=1:=by omega
      subst t
      simp [lX x p hp]
  exact Finset.mem_image.mpr ⟨p,hp,by simp [cZ,hr]⟩
theorem f7 (P:ℕ→Fin n→Prop) (T:ℕ) (hT:0<T)
    (rf: ∀t p,P (t+T) p↔P t p)
    (fN: ∀t p,P t p→ ¬P (t+1) p)
    (oU: ∀t p,P t p→ ¬P t (p+1) →P (t+1) (p+1))
    (p:Fin n) (hp: ∀t,P t p∨P (t+1) p) :
    ∀t,P t (p+1) ∨P (t+1) (p+1) :=by
  intro t
  by_contra h
  push_neg at h
  have kV: ¬P t p:=fun ht=>h.2 (oU t p ht h.1)
  have kX:P (t+1) p:= (hp t).resolve_left kV
  have uv: ∀s,P s p→ ¬P s (p+1) →
      P (s+2) p∧ ¬P (s+2) (p+1) :=by
    intro s hs hq
    have hn:=fN s p hs
    have lF:= (hp (s+1)).resolve_left hn
    have LY:=oU s p hs hq
    exact ⟨by simpa [Nat.add_assoc] using lF,
      by simpa [Nat.add_assoc] using fN (s+1) (p+1) LY⟩
  have fL: ∀m,P (t+1+2*m) p∧ ¬P (t+1+2*m) (p+1) :=by
    intro m
    induction m with
    | zero=>simpa using And.intro kX h.2
    | succ m ih=>
      have he:t+1+2* (m+1) = (t+1+2*m) +2:=by omega
      rw [he]
      exact uv _ ih.1 ih.2
  have hm:=fL (T-1)
  have hlast:=oU (t+1+2* (T-1)) p hm.1 hm.2
  have he:t+1+2* (T-1) +1= (t+T) +T:=by omega
  rw [he] at hlast
  exact h.1 ((rf t (p+1)).mp ((rf (t+T) (p+1)).mp hlast))
theorem f8 (x:Finset (Fin n)) (hx:2*x.card<n)
    (p:Fin n) : ∃t,p∉fac^[t] x∧p∉fac (fac^[t] x) :=by
  classical
  obtain ⟨T,hT,C6⟩ :=kj x hx
  let P:ℕ→Fin n→Prop:=fun t q=>q∈fac^[t] x
  have Cw: ∀t q,P (t+T) q↔P t q:=by
    intro t q
    dsimp [P]
    rw [Function.iterate_add_apply,C6]
  have fN: ∀t q,P t q→ ¬P (t+1) q:=by
    intro t q hq
    have hc:2* (fac^[t] x).card<n:=by rw [eR x hx];exact hx
    exact fun h=>Finset.disjoint_left.mp (bJ _ hc) hq
      (by simpa only [P,Function.iterate_succ_apply'] using h)
  have oU: ∀t q,P t q→ ¬P t (q+1) →P (t+1) (q+1) :=by
    intro t q hq hn
    simpa only [P,Function.iterate_succ_apply'] using f6 (fac^[t] x) q hq hn
  by_contra h
  have hp: ∀t,P t p∨P (t+1) p:=by
    intro t
    by_cases ht:P t p
    ·exact Or.inl ht
    · right
      by_contra qE
      exact h ⟨t,ht,by simpa only [P,Function.iterate_succ_apply'] using qE⟩
  have fL: ∀ (m t:ℕ),P t (p+ (m:Fin n)) ∨P (t+1) (p+ (m:Fin n)) :=by
    intro m
    induction m with
    | zero=>simpa using hp
    | succ m ih=>
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using
        f7 P T hT Cw fN oU (p+ (m:Fin n)) ih
  obtain ⟨q,hq,LZ⟩ :=aa.cI x hx
  have hf:=fL (q-p).val 0
  have he:p+ ((q-p).val:Fin n) =q:=by simp
  rw [he] at hf
  exact hf.elim hq (by simpa [P] using LZ)
theorem vc (x:Finset (Fin n)) (hx:2*x.card<n) (p:Fin n) (s:ℕ) :
    ∃t,s≤t∧p∉fac^[t] x∧p∉fac (fac^[t] x) :=by
  have hc:2* (fac^[s] x).card<n:=by rw [eR x hx];exact hx
  obtain ⟨t,ht,il⟩ :=f8 (fac^[s] x) hc p
  exact ⟨t+s,by omega,by simpa only [Function.iterate_add_apply] using ht,
    by simpa only [Function.iterate_add_apply] using il⟩
end aa.eP
namespace aa.eP
open ag ak aa.aY Finset Fin.CommRing
def N5:Prop:=
  ∀ (n:ℕ) [NeZero n] (y:Finset (Fin n)),2*y.card<n→ ∀ (a:ℕ),0<a→ ∀t:Fin n,
    hY y t=0→ (∀j<a,t+ (j:Fin n) ∈y) → (∀j<a,t+ ((a+j:ℕ) :Fin n) ∉y) →
      av y a t
def N6:Prop:=
  ∀ (n:ℕ) [NeZero n] (x:Finset (Fin n)),2*x.card<n→0<x.card→ ∀st:Fin n,
    av x (v1 x) st→st∈x→hY (fac x) (st+ (v1 x:Fin n)) =0→
      av (fac x) (v1 x) (st+ (v1 x:Fin n)) ∧
        (¬ av x (v1 x) (st+ ((2*v1 x:ℕ) :Fin n)) →
          bn (v1 x) (st+ (v1 x:Fin n)) (fac x))
def N7:Prop:=
  ∀ (n:ℕ) [NeZero n] (x:Finset (Fin n)),2*x.card<n→0<x.card→ ∀st:Fin n,
    av x (v1 x) st→ ¬ (st∈x∧hY (fac x) (st+ (v1 x:Fin n)) =0) →
      av (fac x) (v1 x) st
def N8:Prop:=
  ∀ (n:ℕ) [NeZero n] (x:Finset (Fin n)),2*x.card<n→0<x.card→ ∀t:Fin n,
    av (fac x) (v1 x) t→ ∃s,av x (v1 x) s∧ (t=s∨t=s+ (v1 x:Fin n))
def mh:Prop:=N5∧N6∧N7∧N8
variable {n:ℕ} [NeZero n]
def cV (w:Finset (Fin n)) :ℕ:=
  (Q 0 (aa.word w) -Q 1 (aa.word w)) - (Q 1 (aa.word w) -Q 2 (aa.word w))
def S1 (w w' :Finset (Fin n)) (s:Fin n) :Prop:=
  s∈w∧s+1∉w∧s+2∉w∧s+2∉fac w∧w' =sw s w
def S2 (w w' :Finset (Fin n)) (s:Fin n) :Prop:=
  s∉w∧s+1∈w∧s+2∉w∧0<hY w (s+1) ∧w' =sw (s+1) w
def S3 (w w' :Finset (Fin n)) (s:Fin n) :Prop:=
  s∈w∧s+1∉w∧s+2∈w∧w' =sw (s+1) w
def mY (w w' :Finset (Fin n)) (s:Fin n) :Prop:=S1 w w' s∨S2 w w' s∨S3 w w' s
def Rm (w:Finset (Fin n)) (s:Fin n) :Prop:=av w 1 s∧ ¬av w 1 (s+2)
def kF (w:Finset (Fin n)) (L:Fin n) :Prop:=
  av w 1 L∧av w 1 (L+2) ∧
    ((L∈w∧L+1∈fac w∧L+2∈w∧L+3∈fac w) ∨
      (L∈fac w∧L+1∈w∧L+2∈fac w∧L+3∈w))
end aa.eP
namespace aa.eP
open ag ak aa.aY Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem ee {w:Finset (Fin n)} {a:ℕ} {s:Fin n} (hs:av w a s)
    (hw:2*w.card<n) (j:ℕ) (hj:j<2*a) :s+ (j:Fin n) ∈w∨s+ (j:Fin n) ∈fac w:=by
  obtain ⟨g,hg,-,hA,hB⟩ :=hs
  apply ((aa.ay.cM w hw).2 _).mp
  apply List.mem_flatMap.mpr
  refine ⟨g,hg,?_⟩
  by_cases gX:j<a
  · apply List.mem_append_left
    rw [hA]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr gX,rfl⟩
  · apply List.mem_append_right
    rw [hB]
    refine List.mem_map.mpr ⟨j-a,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_cancel' (by omega:a≤j)]
theorem rg {w:Finset (Fin n)} {s:Fin n} (hw:2*w.card<n) (hn:5≤n)
    (h:av w 1 s) (h' :av w 1 (s+1)) :False:=by
  obtain ⟨g,hg,-,hA,hB⟩ :=h
  obtain ⟨g',hg',-,oQ,C7⟩ :=h'
  have z4:g.B= [s+1] :=by rw [hB];simp
  have Ht:g'.A= [s+1] :=by rw [oQ];simp
  have uw:g.A= [s] :=by rw [hA];simp
  have ax:g≠g' :=by
    intro he
    rw [he,Ht] at uw
    have:=List.head_eq_of_cons_eq uw
    exact (mX (by omega) s).1 this.symm
  have gW:= (aa.ay.cM w hw).1
  rw [List.nodup_flatMap] at gW
  haveI:Std.Symm (Function.onFun List.Disjoint fun g:aa.ay.dr n=>g.A++g.B) :=
    ⟨fun a b h=>List.Disjoint.symm h⟩
  have fN:=gW.2.forall hg hg' ax
  have N9:List.Disjoint (g.A++g.B) (g'.A++g'.B) :=fN
  exact (List.disjoint_left.mp N9) (show s+1∈g.A++g.B by rw [z4];simp)
    (show s+1∈g'.A++g'.B by rw [Ht];simp)
theorem L0 (w:Finset (Fin n)) (hw:2*w.card<n) :v1 (fac w) =v1 w:=by
  unfold v1 nu
  simp only [aa.iG w hw]
theorem n3 (w:Finset (Fin n)) (hw:2*w.card<n) (a b c:Fin n)
    (ha:av w 1 a) (hb:av w 1 b) (hc:av w 1 c)
    (hab:a≠b) (qJ:a≠c) (kr:b≠c) :3≤cV w:=by
  have h0:=aa.ay.dn w hw 0
  have h1:=aa.ay.dn w hw 1
  have split: ∀l:List (aa.ay.dr n),(l.filter fun g=>decide (0<g.speed)).length=
      (l.filter fun g=>decide (1<g.speed)).length+
        (l.filter fun g=>decide (g.speed=1)).length:=by
    intro l
    induction l with
    | nil=>rfl
    | cons g l ih=>
      simp only [List.filter_cons]
      rcases Nat.lt_trichotomy g.speed 1 with h | h | h
      · have: ¬0<g.speed:=by omega
        simp [this,show ¬1<g.speed by omega,show g.speed≠1 by omega,ih]
      ·simp [h,ih];omega
      ·simp [show 0<g.speed by omega,h,show g.speed≠1 by omega,ih];omega
  have fG:=split (aa.ay.aL w)
  set G:=aa.ay.aL w
  have key: ∀t,av w 1 t→ ∃g∈G.filter (fun g=>decide (g.speed=1)),g.A= [t] :=by
    rintro t ⟨g,hg,hs,hA,-⟩
    exact ⟨g,List.mem_filter.mpr ⟨hg,by simp [hs]⟩,by rw [hA];simp⟩
  obtain ⟨ga,Cj,Hu⟩ :=key a ha
  obtain ⟨gb,K7,JW⟩ :=key b hb
  obtain ⟨gc,U3,Lx⟩ :=key c hc
  have ne: ∀ {g g' :aa.ay.dr n} {t t' :Fin n},g.A= [t] → g'.A= [t'] →t≠t' →
      g≠g' :=by
    intro g g' t t' h h' ax he
    rw [he,h'] at h
    exact ax (List.head_eq_of_cons_eq h).symm
  have gW: [ga,gb,gc].Nodup:=by
    simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,
      not_or,List.nodup_nil,and_true]
    exact ⟨⟨ne Hu JW hab,ne Hu Lx qJ⟩,ne JW Lx kr,not_false⟩
  have jr: [ga,gb,gc] ⊆G.filter (fun g=>decide (g.speed=1)) :=by
    intro g hg
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl<;>assumption
  have hle:=gW.length_le_of_subset jr
  simp only [List.length_cons,List.length_nil] at hle
  have e0: (0:ℕ) +1=1:=rfl
  have e1: (1:ℕ) +1=2:=rfl
  rw [e0] at h0
  rw [e1] at h1
  unfold cV
  rw [←h0,←h1]
  omega
theorem Hv (hN:mh) (w w' :Finset (Fin n)) (hw:2*w.card<n) (aH:0<w.card)
    (hn:5≤n) (hv:v1 w=1) (s:Fin n) (hR:Rm w s) (hP:mY w w' s) :
    (Rm (fac w) s∧mY (fac w) (fac w') s) ∨
      (Rm (fac w) (s+1) ∧S1 (fac w) (fac w') (s+1)) :=by
  obtain ⟨-,Bv,FW,Oa⟩ :=hN
  obtain ⟨kY,kZ,nF,zY,Hq,eQ,Hr⟩ :=mX hn s
  have kp: ((v1 w:ℕ) :Fin n) =1:=by rw [hv];simp
  have tE: ((2*v1 w:ℕ) :Fin n) =2:=by rw [hv];simp
  have EO:2* (fac w).card<n:=by rw [c0 w hw];exact hw
  have fN:=bJ w hw
  obtain ⟨hB,Pc⟩ :=hR
  have Pd:av w (v1 w) s:=by rw [hv];exact hB
  have move:s∈w→hY (fac w) (s+1) =0→Rm (fac w) (s+1) ∧s+1∈fac w∧
      s+1+1∉fac w∧s+1+2∉fac w∧s+1+2∉fac (fac w) :=by
    intro h0 hh
    obtain ⟨hb,ho⟩ :=Bv _ w hw aH s Pd h0 (by rw [kp];exact hh)
    rw [kp,hv] at hb
    have Hw:=ho (by rw [tE,hv];exact Pc)
    rw [kp,hv] at Hw
    obtain ⟨o1,o2,o3,o4⟩ :=Hw
    have Si:s+1∈fac w:=by simpa using o1 0 (by omega)
    have vA:s+1+1∉fac w:=by simpa using o2 0 (by omega)
    have Pe:s+1+2∉fac w:=by simpa using o3
    have Pf:s+1+2∉fac (fac w) :=by simpa using o4
    refine ⟨⟨hb,fun h3=> ?_⟩,Si,vA,Pe,Pf⟩
    rcases ee h3 EO 0 (by omega) with h | h
    ·exact Pe (by simpa using h)
    ·exact Pf (by simpa using h)
  have IS:av (fac w) 1 s→Rm (fac w) s:=by
    intro hb
    refine ⟨hb,fun h3=> ?_⟩
    have zT:av (fac w) (v1 w) (s+2) :=by rw [hv];exact h3
    obtain ⟨u,hu,he | he⟩ :=Oa _ w hw aH (s+2) zT
    ·rw [hv] at hu;exact Pc (he▸hu)
    · rw [hv] at hu
      rw [kp] at he
      have xH:u=s+1:=by
        apply add_right_cancel (b:= (1:Fin n));rw [←he,eQ]
      rw [xH] at hu
      exact rg hw hn hB hu
  have FX: ¬ (s∈w∧hY (fac w) (s+1) =0) →av (fac w) 1 s:=by
    intro L6
    have:=FW _ w hw aH s Pd (by rw [kp];exact L6)
    rwa [hv] at this
  rcases hP with ⟨h0,h1,h2,jf,dG⟩ | ⟨h0,h1,h2,hh,dG⟩ | ⟨h0,h1,h2,dG⟩
  ·
    have hf' :fac w' =sw (s+1) (fac w) :=dG▸i4 w hw hn s h0 h1 h2 jf
    have z5:s+1∈fac w:=f6 w s h0 h1
    by_cases hc:s∈w∧hY (fac w) (s+1) =0
    · obtain ⟨L7,o1,o2,o3,o4⟩ :=move hc.1 hc.2
      exact Or.inr ⟨L7,o1,o2,o3,o4,hf'⟩
    · refine Or.inl ⟨IS (FX hc),Or.inr (Or.inl ⟨Finset.disjoint_left.mp fN h0,z5,
        jf,?_,hf'⟩)⟩
      by_contra hz
      exact hc ⟨h0,by omega⟩
  ·
    have qV:s+1+1∉w:=by rwa [eQ]
    have hf' :fac w' =sw (s+1) (fac w) :=dG▸D6 w hw hn (s+1) h1 qV hh
    have hb:=FX (fun h=>h0 h.1)
    have Sj:s∈fac w:=by
      rcases ee hB hw 0 (by omega) with h | h
      ·exact (h0 (by simpa using h)).elim
      ·simpa using h
    have jf:s+2∈fac w:=by
      rw [gQ w hw]
      refine ⟨h2,?_⟩
      rw [←eQ,dN w hw]
      simp [h1]
    refine Or.inl ⟨IS hb,Or.inr (Or.inr ⟨Sj,fun h=>Finset.disjoint_left.mp fN h1 h,jf,
      hf'⟩)⟩
  ·
    have z5:s+1∈fac w:=f6 w s h0 h1
    have pO:s+1+1∈w:=by rwa [eQ]
    have hf' :fac w' =sw (s+1) (fac w) :=dG▸Bd w hw hn (s+1) z5 pO
    by_cases hc:s∈w∧hY (fac w) (s+1) =0
    · obtain ⟨L7,o1,o2,o3,o4⟩ :=move hc.1 hc.2
      exact Or.inr ⟨L7,o1,o2,o3,o4,hf'⟩
    · refine Or.inl ⟨IS (FX hc),Or.inr (Or.inl ⟨Finset.disjoint_left.mp fN h0,z5,
        fun h=>Finset.disjoint_left.mp fN h2 h,?_,hf'⟩)⟩
      by_contra hz
      exact hc ⟨h0,by omega⟩
theorem zl (w:Finset (Fin n)) (hw:2*w.card<n) (t:ℕ) :v1 (fac^[t] w) =v1 w:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [Function.iterate_succ_apply',L0 _ (by rw [eR w hw];exact hw),ih]
theorem z6 (hN:mh) (y y' :Finset (Fin n)) (hy:2*y.card<n) (aH:0<y.card)
    (hn:5≤n) (hv:v1 y=1) (t:ℕ) (s:Fin n) (hR:Rm (fac^[t] y) s)
    (hP:mY (fac^[t] y) (fac^[t] y') s) :
    (Rm (fac^[t+1] y) s∧mY (fac^[t+1] y) (fac^[t+1] y') s) ∨
      (Rm (fac^[t+1] y) (s+1) ∧S1 (fac^[t+1] y) (fac^[t+1] y') (s+1)) :=by
  have h:=Hv hN (fac^[t] y) (fac^[t] y') (by rw [eR y hy];exact hy)
    (by rw [eR y hy];exact aH) hn (by rw [zl y hy];exact hv) s hR hP
  simpa only [Function.iterate_succ_apply'] using h
theorem IT (hN:mh) (y y' :Finset (Fin n)) (hy:2*y.card<n) (aH:0<y.card)
    (hn:5≤n) (hv:v1 y=1) (q:Fin n) (hR:Rm y q) (hS:S1 y y' q) :
    ∀t,∃s,Rm (fac^[t] y) s∧mY (fac^[t] y) (fac^[t] y') s:=by
  intro t
  induction t with
  | zero=>exact ⟨q,hR,Or.inl hS⟩
  | succ t ih=>
    obtain ⟨s,z7,JX⟩ :=ih
    rcases z6 hN y y' hy aH hn hv t s z7 JX with h | h
    ·exact ⟨s,h⟩
    ·exact ⟨s+1,h.1,Or.inl h.2⟩
theorem C8 (hN:mh) (y y' :Finset (Fin n)) (hy:2*y.card<n) (aH:0<y.card)
    (hn:5≤n) (hv:v1 y=1) (q:Fin n) (hR:Rm y q) (hS:S1 y y' q) (p:Fin n) :
    ∃t,Rm (fac^[t] y) p∧S1 (fac^[t] y) (fac^[t] y') p:=by
  have key: ∀m:ℕ,∃t,Rm (fac^[t] y) (q+ (m:Fin n)) ∧
      S1 (fac^[t] y) (fac^[t] y') (q+ (m:Fin n)) :=by
    intro m
    induction m with
    | zero=>exact ⟨0,by simpa using hR,by simpa using hS⟩
    | succ m ih=>
      obtain ⟨t0,Sk,vo⟩ :=ih
      have he:q+ ((m+1:ℕ) :Fin n) =q+ (m:Fin n) +1:=by push_cast;ring
      rw [he]
      by_contra H
      have fL: ∀k,Rm (fac^[t0+k] y) (q+ (m:Fin n)) ∧
          mY (fac^[t0+k] y) (fac^[t0+k] y') (q+ (m:Fin n)) :=by
        intro k
        induction k with
        | zero=>exact ⟨Sk,Or.inl vo⟩
        | succ k Pg=>
          rcases z6 hN y y' hy aH hn hv (t0+k) _ Pg.1 Pg.2 with h | h
          ·exact h
          ·exact (H ⟨t0+k+1,h⟩).elim
      obtain ⟨t,ht,h1,h2⟩ :=vc y hy (q+ (m:Fin n)) t0
      have hk:= (fL (t-t0)).1.1
      rw [Nat.add_sub_cancel' ht] at hk
      rcases ee hk (by rw [eR y hy];exact hy) 0 (by omega) with h | h
      ·exact h1 (by simpa using h)
      ·exact h2 (by simpa using h)
  obtain ⟨t,h⟩ :=key (p-q).val
  rw [Fin.cast_val_eq_self,add_sub_cancel] at h
  exact ⟨t,h⟩
theorem z8 (w:Finset (Fin n)) (hw:2*w.card<n) (t:ℕ) :
    cV (fac^[t] w) =cV w:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have key: ∀z:Finset (Fin n),2*z.card<n→cV (fac z) =cV z:=by
      intro z hz
      unfold cV
      simp only [aa.iG z hz]
    rw [Function.iterate_succ_apply',key _ (by rw [eR w hw];exact hw),ih]
theorem FY (hN:mh) (w:Finset (Fin n)) (hw:2*w.card<n) (aH:0<w.card)
    (hn:5≤n) (hv:v1 w=1) (hc:cV w≤2) (L:Fin n) (hT:kF w L) :
    kF (fac w) L∨kF (fac w) (L+1) :=by
  obtain ⟨-,Bv,FW,-⟩ :=hN
  have kp: ((v1 w:ℕ) :Fin n) =1:=by rw [hv];simp
  have tE: ((2*v1 w:ℕ) :Fin n) =2:=by rw [hv];simp
  have EO:2* (fac w).card<n:=by rw [c0 w hw];exact hw
  have fN:=bJ w hw
  have nd: ∀ {a:Fin n},a∈w→a∉fac w:=fun h=>Finset.disjoint_left.mp fN h
  have e1: ∀a:Fin n,a+1+1=a+2:=fun a=>by ring
  have e2: ∀a:Fin n,a+2+1=a+3:=fun a=>by ring
  have e3: ∀a:Fin n,a+2+2=a+4:=fun a=>by ring
  have e4:L+1+2=L+3:=by ring
  have e5:L+1+3=L+4:=by ring
  obtain ⟨Ph,Pj,EP⟩ :=hT
  have IU:av w (v1 w) L:=by rw [hv];exact Ph
  have IV:av w (v1 w) (L+2) :=by rw [hv];exact Pj
  have Bw: ∀a,av w (v1 w) a→ ¬ (a∈w∧hY (fac w) (a+1) =0) →
      av (fac w) 1 a:=by
    intro a ha L6
    have:=FW _ w hw aH a ha (by rw [kp];exact L6)
    rwa [hv] at this
  have mi: ∀a b,av (fac w) 1 a→b=a∨b=a+1→b∉fac w→
      b∈fac (fac w) :=by
    intro a b ha hb b6
    rcases hb with rfl | rfl
    · rcases ee ha EO 0 (by omega) with h | h
      ·exact (b6 (by simpa using h)).elim
      ·simpa using h
    · rcases ee ha EO 1 (by omega) with h | h
      ·exact (b6 (by simpa using h)).elim
      ·simpa using h
  rcases EP with ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩
  ·
    have hh:hY (fac w) (L+3) =hY (fac w) (L+1) :=by
      have pO:L+1+1∉fac w:=by rw [e1];exact nd h2
      rw [←e2,dN _ EO,←e1,dN _ EO]
      simp [h1,pO]
    by_cases hz:hY (fac w) (L+1) =0
    · right
      obtain ⟨ua,-⟩ :=Bv _ w hw aH L IU h0 (by rw [kp];exact hz)
      obtain ⟨Ew,ho⟩ :=Bv _ w hw aH (L+2) IV h2 (by rw [kp,e2,hh];exact hz)
      rw [kp,hv] at ua Ew
      rw [e2] at Ew
      have Sl: ¬av w 1 (L+4) :=by
        intro h4
        have:=n3 w hw L (L+2) (L+4) Ph Pj h4
          (by simpa using fe hn L 0 2 (by omega) (by omega) (by omega))
          (by simpa using fe hn L 0 4 (by omega) (by omega) (by omega))
          (fe hn L 2 4 (by omega) (by omega) (by omega))
        omega
      have Hw:=ho (by rw [tE,hv,e3];exact Sl)
      rw [kp,hv,e2] at Hw
      obtain ⟨-,o2,-,-⟩ :=Hw
      have e6:L+3+1=L+4:=by ring
      have vA:L+4∉fac w:=by simpa [e6] using o2 0 (by omega)
      refine ⟨ua,by rw [e4];exact Ew,Or.inl ⟨h1,?_,by rw [e4];exact h3,?_⟩⟩
      ·rw [e1];exact mi (L+1) (L+2) ua (Or.inr (e1 L).symm) (fun h=>nd h2 h)
      ·rw [e5];exact mi (L+3) (L+4) Ew (Or.inr e6.symm) vA
    · left
      have Ck:=Bw L IU (fun h=>hz h.2)
      have sP:=Bw (L+2) IV (fun h=>hz (by rw [←hh,←e2];exact h.2))
      refine ⟨Ck,sP,Or.inr ⟨mi L L Ck (Or.inl rfl) (fun h=>nd h0 h),h1,
        mi (L+2) (L+2) sP (Or.inl rfl) (fun h=>nd h2 h),h3⟩⟩
  ·
    left
    have Ck:=Bw L IU (fun h=>nd h.1 h0 |>.elim)
    have sP:=Bw (L+2) IV (fun h=>nd h.1 h2 |>.elim)
    refine ⟨Ck,sP,Or.inl ⟨h0,?_,h2,?_⟩⟩
    ·exact mi L (L+1) Ck (Or.inr rfl) (fun h=>nd h1 h)
    ·rw [←e2];exact mi (L+2) (L+2+1) sP (Or.inr rfl) (fun h=>nd h3 (e2 L▸h))
theorem z9 (hN:mh) (w:Finset (Fin n)) (hw:2*w.card<n) (aH:0<w.card)
    (hn:5≤n) (hv:v1 w=1) (hc:cV w≤2) (L:Fin n) (hT:kF w L) :
    ∀t,∃L',kF (fac^[t] w) L' :=by
  intro t
  induction t with
  | zero=>exact ⟨L,hT⟩
  | succ t ih=>
    obtain ⟨L',Sn⟩ :=ih
    have kT:2* (fac^[t] w).card<n:=by rw [eR w hw];exact hw
    have hc' :cV (fac^[t] w) ≤2:=by rw [z8 w hw];exact hc
    rcases FY hN (fac^[t] w) kT (by rw [eR w hw];exact aH) hn
      (by rw [zl w hw];exact hv) hc' L' Sn with h | h
    ·exact ⟨L',by rw [Function.iterate_succ_apply'];exact h⟩
    ·exact ⟨L' +1,by rw [Function.iterate_succ_apply'];exact h⟩
end aa.eP
namespace aa.eP
open ag ak aa.aY aa.Part aa.al Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem L9 (x:Finset (Fin n)) (hx:2*x.card<n) :
    Vl (aa.word (fac x)) =Vl (aa.word x) :=by
  have hg: ∀s,bc (aa.word (fac x)) s=bc (aa.word x) s:=fun s=>by
    simp only [bc,aa.iG x hx]
  have hl: (aa.word (fac x)).length= (aa.word x).length:=by simp [aa.word]
  unfold Vl
  simp only [hg,hl]
theorem EQ (w:Finset (Fin n)) (hw:2*w.card<n) (t:ℕ) :
    Vl (aa.word (fac^[t] w)) =Vl (aa.word w) :=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [Function.iterate_succ_apply',L9 _ (by rw [eR w hw];exact hw),ih]
theorem wL (w:Finset (Fin n)) (hw:2*w.card<n) (t:ℕ) :
    bm (fac^[t] w) =bm w:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [Function.iterate_succ_apply',←ih]
    simp only [bm,bc,aa.iG (fac^[t] w) (by rw [eR w hw];exact hw)]
theorem oW (w:Finset (Fin n)) (hw:2*w.card<n) (t:ℕ) :
    (fac^[t] w).card=w.card∧aS (fac^[t] w) =aS w∧cV (fac^[t] w) =cV w∧
      v1 (fac^[t] w) =v1 w∧bm (fac^[t] w) =bm w∧ (fy (fac^[t] w) ↔fy w) ∧
      vv (fac^[t] w) 1=vv w 1:=by
  have q8: ∀j,vv (fac^[t] w) j=vv w j:=fun j=>by
    simp only [vv,EQ w hw t,wL w hw t]
  refine ⟨eR w hw t,by simp only [aS,EQ w hw t],z8 w hw t,
    zl w hw t,wL w hw t,?_,q8 1⟩
  simp only [fy,q8,wL w hw t]
end aa.eP
namespace aa.eP
open ag ak aa.aY aa.Part aa.al aa.cf Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem Be (hn:5≤n) (k:Fin n) (hk:3≤k.val) :k≠0∧k≠1∧k≠2:=by
  have v1: ((1:Fin n) :ℕ) =1:=by
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have v2: ((2:Fin n) :ℕ) =2:=by
    rw [show (2:Fin n) = ((2:ℕ) :Fin n) by simp,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h=> ?_,fun h=> ?_,fun h=> ?_⟩
  ·rw [h,Fin.val_zero] at hk;omega
  ·rw [h,v1] at hk;omega
  ·rw [h,v2] at hk;omega
theorem D7 (z:Finset (Fin n)) (hz:2*z.card<n) (hn:5≤n) (h0: (0:Fin n) ∈z)
    (h1: (1:Fin n) ∉z) (h2: (2:Fin n) ∉z) (jf: (2:Fin n) ∉fac z) (L:List Sym)
    (hs:sym z= [.one,.zero,.free] ++L) :sym (sw 0 z) = [.free,.one,.zero] ++L:=by
  have hf:fac (sw 0 z) =sw 1 (fac z) :=by
    simpa using i4 z hz hn 0 h0 (by simpa using h1) (by simpa using h2) (by simpa using jf)
  have fN:=bJ z hz
  have z5: (1:Fin n) ∈fac z:=by simpa using f6 z 0 h0 (by simpa using h1)
  have hlen:L.length+3=n:=by
    have:=congrArg List.length hs;simp at this;omega
  obtain ⟨kY,kZ,nF,-,-,-,Hr⟩ :=mX hn 0
  simp only [zero_add] at kY kZ nF Hr
  have eQ: (1:Fin n) +1=2:=by ring
  have v1: ((1:Fin n) :ℕ) =1:=by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have v2: ((2:Fin n) :ℕ) =2:=by
    rw [show (2:Fin n) = ((2:ℕ) :Fin n) by simp,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  apply List.ext_getElem?
  intro k
  have gs: ∀x:Finset (Fin n),
      (sym x)[k]? =if h:k<n then some (bh x ⟨k,h⟩) else none:=by
    intro x;simp [sym,List.getElem?_ofFn]
  by_cases gg:k<n
  · rw [gs,dif_pos gg]
    by_cases So:3≤k
    · obtain ⟨n0,n1,n2⟩ :=Be hn ⟨k,gg⟩ So
      have Bq:bh (sw 0 z) ⟨k,gg⟩ =bh z ⟨k,gg⟩ :=by
        simp only [bh,hf,db,zero_add,eQ]
        rw [Equiv.swap_apply_of_ne_of_ne n0 n1,Equiv.swap_apply_of_ne_of_ne n1 n2]
      have h' :some (bh z ⟨k,gg⟩) = (sym z)[k]? :=by rw [gs,dif_pos gg]
      rw [Bq,h',hs,List.getElem?_append_right (by simp;omega),
        List.getElem?_append_right (by simp;omega)]
      simp
    · interval_cases k
      · have e: (⟨0,gg⟩ :Fin n) =0:=rfl
        have a1: (0:Fin n) ∉sw 0 z:=by
          rw [db,zero_add,Equiv.swap_apply_left];exact h1
        have a2: (0:Fin n) ∉fac (sw 0 z) :=by
          rw [hf,db,eQ,Equiv.swap_apply_of_ne_of_ne kY kZ]
          exact Finset.disjoint_left.mp fN h0
        rw [e];simp [bh,a1,a2]
      · have e: (⟨1,gg⟩ :Fin n) =1:=Fin.ext v1.symm
        have a1: (1:Fin n) ∈sw 0 z:=by
          rw [db,zero_add,Equiv.swap_apply_right];exact h0
        rw [e];simp [bh,a1]
      · have e: (⟨2,gg⟩ :Fin n) =2:=Fin.ext v2.symm
        have a1: (2:Fin n) ∉sw 0 z:=by
          rw [db,zero_add,Equiv.swap_apply_of_ne_of_ne kZ.symm nF.symm];exact h2
        have a2: (2:Fin n) ∈fac (sw 0 z) :=by
          rw [hf,db,eQ,Equiv.swap_apply_right];exact z5
        rw [e];simp [bh,a1,a2]
  ·rw [gs,dif_neg gg,eq_comm,List.getElem?_eq_none (by simp;omega)]
theorem Aa (z z' :Finset (Fin n)) (hn:2*z.card+3≤n) (h5:5≤n) (hv:v1 z=1)
    (d9:2≤bm z) (hS:S1 z z' 0) :
    (bd 4 0 z∧bd 1 0 z') ∨bd 5 0 z∨bd 6 0 z∨bd 7 0 z∨bd 8 0 z∨bd 9 0 z:=by
  obtain ⟨h0,h1,h2,jf,rfl⟩ :=hS
  have hz:2*z.card<n:=by omega
  have q8:vv z 1=1:=by rw [gw z hz ⟨0,h0⟩];exact hv
  have qV: (1:Fin n) ∉z:=by simpa using h1
  have pO: (2:Fin n) ∉z:=by simpa using h2
  have Ma: (2:Fin n) ∉fac z:=by simpa using jf
  have hA: ∀j:ℕ,j<1→ (0:Fin n) + (j:Fin n) ∈z:=fun j hj=>by
    interval_cases j;simpa using h0
  have hB: ∀j:ℕ,j<1→ (0:Fin n) + ((1+j:ℕ) :Fin n) ∉z:=fun j hj=>by
    interval_cases j;simpa using qV
  have hC: (0:Fin n) + ((2*1:ℕ) :Fin n) ∉z:=by simpa using pO
  have hD: (0:Fin n) + ((2*1:ℕ) :Fin n) ∉fac z:=by simpa using Ma
  obtain ⟨T,hs,hT⟩ :=ky z 0 1 hn hA hB hC hD
  have IW:=gd hz hs
  have pM:sym z= [.one,.zero,.free] ++T:=by
    simpa [show dk (bb 1) = [.one,.zero] from rfl] using hs
  rcases lA T hT with ⟨c,u,hu,ht⟩ | ⟨c,w,R,hw,hR,ht⟩
  · left
    subst ht
    have hc:c+1=bw z:=by
      simpa [F,List.count_append,List.count_eq_zero.mpr (al.aO u)] using IW
    have IF:3≤bw z:=by unfold bw;omega
    have hlen:3+c+u.length=n:=by
      have:=congrArg List.length pM;simp [F,dk] at this;omega
    have CE:u≠ [] :=by
      rintro rfl
      have hr: (sym z).rotate 2= .free:: (F c++dk (bb 1)) :=by
        rw [pM]
        have:=List.rotate_append_length_eq [Sym.one,.zero] (.free::F c)
        simpa [show dk (bb 1) = [.one,.zero] from rfl] using this
      have:=mU z hz 2 1 c le_rfl hr
      omega
    have TN:0<u.length:=List.length_pos_iff.mpr CE
    constructor
    · refine ⟨0,1,bw z-3,dk u,NeZero.pos n,le_rfl,?_,⟨0,le_rfl,by omega,by simp⟩,
        d9,q8.symm,rfl,Or.inr rfl⟩
      have hF:F 3++F (bw z-3) = .free::F c:=by
        simp only [F,←List.replicate_add,←List.replicate_succ]
        congr 1;omega
      rw [List.rotate_zero,pM]
      simp only [O,Z,Nat.sub_self,List.replicate_zero,List.append_nil,List.append_assoc,
        ←List.append_assoc (F 3),hF]
      simp
    · have aW:=D7 z hz h5 h0 qV pO Ma _ pM
      refine ⟨3+c,u,by omega,⟨hu,CE⟩,?_,⟨u.length,le_rfl,by omega,?_⟩⟩
      · have he:bw (sw 0 z) -1=c:=by unfold bw;rw [gn];unfold bw at hc;omega
        rw [aW,he]
        have:=List.rotate_append_length_eq ([Sym.free,.one,.zero] ++F c) (dk u)
        simp only [List.length_append,List.length_cons,List.length_nil,F,
          List.length_replicate] at this
        rw [show 3+c=0+1+1+1+c by omega]
        simpa [F,List.append_assoc] using this
      ·rw [show 3+c+u.length=n by omega];simp
  · right
    have r8:fJ 0 (vv z 1) z:=by
      rw [q8]
      exact ⟨0,hA,hB,hC,hD,0,by omega,by simp⟩
    obtain ⟨i,pY,zR,hP⟩ :=coverage 0 z hn d9 r8
    interval_cases i
    · obtain ⟨r,a,t,-,-,-,-,-,dW,gN⟩ :=hP
      omega
    · obtain ⟨r,a,c',w',t,-,-,-,-,dW,gN,-⟩ :=hP
      omega
    · exfalso
      obtain ⟨r,a,c',t,hr,-,mW,⟨j,iD,nC,p3⟩,-,dW,-,JO⟩ :=hP
      have ha:a=1:=by omega
      subst ha
      have hj:j=0:=by omega
      subst hj
      have Hy:r=0:=by
        have:=congrArg Fin.val p3
        simp only [Nat.add_zero,Fin.val_natCast,Fin.val_zero] at this
        rwa [Nat.mod_eq_of_lt hr] at this
      subst Hy
      have hc' :c' =bw z-3:=by omega
      rw [List.rotate_zero,pM,ht] at mW
      simp only [O,Z,Nat.sub_self,List.replicate_zero,List.append_nil,Tail] at mW
      have heq: .free:: (F c++dk w++ .free::R) =F (3+c') ++t:=by
        simp only [F,List.replicate_add] at mW ⊢
        simpa [List.append_assoc] using mW
      have kT:=congrArg (List.count Sym.free) heq
      rw [ht] at IW
      simp only [Tail,F,List.count_append,List.count_cons_self,List.count_replicate_self] at kT IW
      have IF:3≤bw z:=by unfold bw;omega
      have kO:Sym.free∉t:=List.count_eq_zero.mp (by omega)
      have Sq:=ir (.free:: (F c++dk w)) R t (3+c') kO
        (by simpa [List.append_assoc] using heq)
      obtain ⟨b,w',rfl⟩ :=List.exists_cons_of_ne_nil hw.2
      have hm: (if b then Sym.one else Sym.zero) ∈ (.free:: (F c++dk (b::w'))) :=by
        simp [dk]
      rw [Sq] at hm
      have:=List.eq_of_mem_replicate hm
      cases b<;>simp at this
    ·exact Or.inl hP
    ·exact Or.inr (Or.inl hP)
    ·exact Or.inr (Or.inr (Or.inl hP))
    ·exact Or.inr (Or.inr (Or.inr (Or.inl hP)))
    ·exact Or.inr (Or.inr (Or.inr (Or.inr hP)))
end aa.eP
namespace aa.aY
open ak ag aa.ay
def ar (a:ℕ) :List Bool:=List.replicate a true++List.replicate a false
@[simp] theorem bI (a:ℕ) : (ar a).length=2*a:=by
  simp [ar];omega
theorem kk (a:ℕ) (b:Bool) :
    ht (List.replicate a b) =if b then (a:ℤ) else-(a:ℤ) :=by
  induction a with
  | zero=>simp
  | succ a ih=>cases b<;>simp [List.replicate_succ,ih] <;>omega
theorem bF (a t:ℕ) :
    aA (ar a) t= ((min t a:ℕ) :ℤ) - ((min (t-a) a:ℕ) :ℤ) :=by
  simp [ar,aA,List.take_append,bB,kk,sub_eq_add_neg]
theorem eo (a:ℕ) :ah (ar a) :=by
  constructor
  · have hh:=bF a (2*a)
    rw [←bI a,ca] at hh
    rw [bI] at hh
    simpa [show 2*a-a=a by omega,Nat.min_eq_right (by omega:a≤2*a)] using hh
  · intro t
    change 0≤aA (ar a) t
    rw [bF]
    omega
theorem d5 (a t:ℕ) (ht:0<t) (b4:t<2*a) :
    0<aA (ar a) t:=by
  rw [bF];omega
theorem ep (a:ℕ) :aD (ar a) =a:=by
  have kt:=cP (ar a) (t:=a) (by simp;omega)
  rw [bF] at kt
  have pE:= (ba (ar a)).2
  rw [bF] at pE
  omega
theorem fu (a j:ℕ) (hj:j<2*a) :
    (ar a).getD j false=decide (j<a) :=by
  by_cases h:j<a
  · rw [ar,List.getD_append _ _ _ _ (by simpa using h)]
    simp [h]
  · rw [ar,List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp [h]
theorem dt (a:ℕ) :
    b5 (ar a) =List.range a∧
    bz (ar a) = (List.range a).map (a+·) :=by
  have hu: ∀j<a,aG (ar a) (j+1) =j:=by
    intro j hj
    have hs:=bg (ar a) (by omega:1≤j+1)
      (by rw [ep];omega)
    have hb:aG (ar a) (j+1) <2*a:=by
      have:= (ba (ar a)).1
      rw [bI] at this
      omega
    rw [fu a _ hb] at hs
    have hh:=hs.2.2.1
    rw [bF] at hh
    have:=of_decide_eq_true hs.2.1
    omega
  have hd: ∀j<a,aq (ar a) (j+1) =2*a-(j+1) :=by
    intro j hj
    have hs:=aQ (ar a) (eo a).1
      (by omega:1≤j+1) (by rw [ep];omega)
    have hb:aq (ar a) (j+1) <2*a:=by simpa using hs.2.1
    have C9: (ar a).getD (aq (ar a) (j+1)) false=false:=by
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hs.2.1,
        Option.getD_some] using hs.2.2.1
    rw [fu a _ hb] at C9
    have hh:=hs.2.2.2.1
    rw [bF] at hh
    have:=of_decide_eq_false C9
    omega
  constructor
  · simp only [b5,ep]
    apply List.ext_getElem
    ·simp
    · intro i hi hj
      simpa using hu i (by simpa using hj)
  · simp only [bz,ep]
    apply List.ext_getElem
    ·simp
    · intro i hi hj
      simp only [List.length_map,List.length_reverse,List.length_range] at hi hj
      simp only [List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range]
      rw [hd _ (by omega)]
      omega
theorem fk (xs:List ℕ) (hs:xs.Pairwise (· < ·))
    {a b:ℕ} (ha:a∈xs) (hb:b∈xs) (hab:a<b)
    (ke: ∀c∈xs,a<c→c<b→False) : (a,b) ∈xs.zip xs.tail:=by
  induction xs with
  | nil=>simp at ha
  | cons c xs ih=>
    have hp:=List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha
    · cases xs with
      | nil=>simp at hb;omega
      | cons d ds=>
        have kW:=hp.1 d (by simp)
        have KK:d=b:=by
          rcases List.mem_cons.mp hb with he | hb
          ·omega
          rcases List.mem_cons.mp hb with he | hb
          ·exact he.symm
          · have b4:= (List.pairwise_cons.mp hp.2).1 b hb
            exact (ke d (by simp) kW b4).elim
        subst b
        simp
    · have dZ:b∈xs:= (List.mem_cons.mp hb).resolve_left (by
        intro he;have:=hp.1 a ha;omega)
      have hh:=ih hp.2 ha dZ (fun c hc=>ke c (by simp [hc]))
      cases xs with
      | nil=>simp at ha
      | cons d ds=>exact List.mem_cons_of_mem _ hh
theorem ye (P H S:List Bool) (hP:ah P) (hH:ah H)
    (ax:H≠ []) (cB: ∀t,0<t→t<H.length→0<aA H t) :
    (P.length,H) ∈bY (P++H++S) :=by
  let zs:= (List.range ((P++H++S).length+1)).filter fun t=>decide (aA (P++H++S) t=0)
  have height: ∀t,t≤H.length→aA (P++H++S) (P.length+t) =aA H t:=by
    intro t ht
    simp only [aA,List.append_assoc,List.take_append,
      List.take_of_length_le (by omega:P.length≤P.length+t),
      Nat.add_sub_cancel_left,bB,hP.1,zero_add,
      Nat.sub_eq_zero_of_le ht,List.take_zero,qD,add_zero]
  have ha:P.length∈zs:=by
    simp only [zs,List.mem_filter,List.mem_range,decide_eq_true_eq]
    refine ⟨by simp only [List.length_append];omega,?_⟩
    simpa [aA] using height 0 (Nat.zero_le _)
  have hb:P.length+H.length∈zs:=by
    simp only [zs,List.mem_filter,List.mem_range,decide_eq_true_eq]
    refine ⟨by simp only [List.length_append];omega,?_⟩
    rw [height _ le_rfl,ca,hH.1]
  have jA:=fk zs (List.pairwise_lt_range.filter _) ha hb
    (by have:=List.length_pos_iff.mpr ax;omega) ?_
  · apply List.mem_map.mpr
    refine ⟨(P.length,P.length+H.length),jA,?_⟩
    simp [aR,List.drop_append,List.take_append]
  · intro c hc GF nw
    have hz:aA (P++H++S) c=0:=by simpa [zs] using (List.mem_filter.mp hc).2
    have hc' :c=P.length+ (c-P.length) :=by omega
    rw [hc',height _ (by omega)] at hz
    have:=cB (c-P.length) (by omega) (by omega)
    omega
theorem tq (P S:List Bool) (hP:ah P) (a:ℕ) (ha:0<a) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length∈
      gamma (P++ar a++S) :=by
  unfold gamma
  rw [cC]
  apply List.mem_flatMap.mpr
  refine ⟨(P.length,ar a),ye P (ar a) S hP (eo a)
    (by intro he;have:=congrArg List.length he;simp at this;omega)
    (by intro t ht b4;exact d5 a t ht (by simpa using b4)),?_⟩
  apply List.mem_map.mpr
  refine ⟨⟨b5 (ar a),bz (ar a)⟩,List.mem_cons_self,?_⟩
  rw [(dt a).1,(dt a).2]
end aa.aY
namespace aa.aY
open ak ag aa.ay Fin.CommRing
theorem kB (P X:List Bool) (hD:ah (P++X)) (h0:ht P=0) :
    ah P:=by
  refine ⟨h0,fun t=> ?_⟩
  by_cases ht:t≤P.length
  ·simpa [List.take_append,Nat.sub_eq_zero_of_le ht] using hD.2 t
  ·simpa only [List.take_of_length_le (by omega:P.length≤t),h0] using (le_refl (0:ℤ))
theorem gR (P S:List Bool) (hD:ah (P++S)) (h0:ht P=0) :
    ah S:=by
  refine ⟨by have:=hD.1;rw [bB,h0,zero_add] at this;exact this,fun t=> ?_⟩
  have:=hD.2 (P.length+t)
  rwa [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,bB,
    h0,zero_add] at this
variable {n:ℕ} [NeZero n]
theorem sV (a:ℕ) (ha:0<a) :
    ∀ (Ds:List (List Bool)) (_: ∀D∈Ds,ah D) (c:Fin n) (L1 L2:List Bool),
    xU Ds=L1++ar a++L2→ (∀i,ht (L1.drop i) ≤0) →
    ((List.range a).map (fun j:ℕ=>c+ ((L1.length+j:ℕ) :Fin n)),
     (List.range a).map (fun j:ℕ=>c+ ((L1.length+a+j:ℕ) :Fin n))) ∈cu Ds c
  | [],_,c,L1,L2,h,_=>by
    exfalso
    have:=congrArg List.length h
    simp [xU] at this
    omega
  | D::Ds,hD,c,L1,L2,h,oT=>by
    have yf:=hD D (by simp)
    have sG: ∀E∈Ds,ah E:=fun E hE=>hD E (by simp [hE])
    rw [cb] at h
    rcases L1 with _ | ⟨b,L1⟩
    · exfalso
      cases a with
      | zero=>omega
      | succ a=>simp [ar,List.replicate_succ] at h
    simp only [List.cons_append,List.cons.injEq] at h
    obtain ⟨-,h⟩ :=h
    rw [List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨a',h1,h2⟩ | ⟨c',h1,h2⟩
    ·
      have hrec:=sV a ha Ds sG (c+ ((D.length+1:ℕ) :Fin n)) a' L2
        (by rw [←List.append_assoc] at h2;exact h2)
        (fun i=>by
          have:=oT (1+D.length+i)
          rwa [h1,List.drop_cons (by omega),show 1+D.length+i-1=D.length+i by omega,
            List.drop_append,List.drop_of_length_le (by omega),List.nil_append,
            show D.length+i-D.length=i by omega] at this)
      simp only [cu]
      apply List.mem_append_right
      have hl: (b::L1).length=1+D.length+a'.length:=by rw [h1];simp;omega
      convert hrec using 3<;>funext j<;>rw [hl] <;>push_cast<;>ring
    ·
      have ux:ht L1=0:=by
        have qV:=oT 1
        simp only [List.drop_succ_cons,List.drop_zero] at qV
        have pO:=yf.2 L1.length
        rw [h1,List.take_left' rfl] at pO
        omega
      have hP:ah L1:=kB L1 c' (h1▸yf) ux
      have hc' :ah c' :=gR L1 c' (h1▸yf) ux
      have IX:c' ≠ [] :=by
        rintro rfl
        rw [List.nil_append] at h2
        cases Ds with
        | nil=>
          have:=congrArg List.length h2
          simp [xU] at this;omega
        | cons E Es=>
          rw [cb] at h2
          cases a with
          | zero=>omega
          | succ a=>simp [ar,List.replicate_succ] at h2
      obtain ⟨S,rfl⟩ : ∃S,c' =ar a++S:=by
        rcases List.append_eq_append_iff.mp h2 with ⟨m',h3,-⟩ | ⟨Hz,h3,-⟩
        ·exact ⟨m',h3⟩
        · rcases Hz with _ | ⟨d,Hz⟩
          ·exact ⟨[],by simpa using h3.symm⟩
          · exfalso
            have cB:=d5 a c'.length
              (List.length_pos_iff.mpr IX)
              (by have:=congrArg List.length h3;simp at this;omega)
            have hh:aA (ar a) c'.length=ht c' :=by
              rw [h3];simp [aA,List.take_left' rfl]
            rw [hh,hc'.1] at cB
            omega
      have hS:ah S:=gR (ar a) S hc' (eo a).1
      have hg:=tq L1 S hP a ha
      simp only [cu]
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨_,h1▸ (List.append_assoc L1 (ar a) S).symm▸hg,?_⟩
      simp only [Gl.shift,List.map_map,Function.comp_def,List.length_cons]
      congr 1<;>apply List.map_congr_left<;>intro j _<;>push_cast<;>ring
theorem Od (y:Finset (Fin n)) (hy:2*y.card<n) (t:Fin n) (a:ℕ)
    (h1: ∀j<a,t+ (j:Fin n) ∈y) : ∀j≤a,hY y (t+ (j:Fin n)) =hY y t+j:=by
  intro j
  induction j with
  | zero=>intro _;simp
  | succ j ih=>
    intro hj
    rw [Nat.cast_succ,←add_assoc,dN y hy,if_pos (h1 j (by omega)),ih (by omega)]
    rfl
theorem Kr (y:Finset (Fin n)) (hy:2*y.card<n) (s:Fin n) (a:ℕ)
    (hz: ∀j<a,s+ (j:Fin n) ∉y) : ∀j≤a,hY y (s+ (j:Fin n)) =hY y s-j:=by
  intro j
  induction j with
  | zero=>intro _;simp
  | succ j ih=>
    intro hj
    rw [Nat.cast_succ,←add_assoc,dN y hy,if_neg (hz j (by omega)),ih (by omega)]
    omega
theorem vB (y:Finset (Fin n)) (hy:2*y.card<n) (a:ℕ) (t:Fin n)
    (h0:hY y t=0) (h1: ∀j<a,t+ (j:Fin n) ∈y)
    (hz: ∀j<a,t+ ((a+j:ℕ) :Fin n) ∉y) :
    (∀ j≤a,hY y (t+ (j:Fin n)) =j) ∧
      ∀j≤a,hY y (t+ ((a+j:ℕ) :Fin n)) =a-j:=by
  have hu:=Od y hy t a h1
  refine ⟨fun j hj=>by rw [hu j hj,h0,zero_add],fun j hj=> ?_⟩
  have gB: ∀j<a,(t+ (a:Fin n)) + (j:Fin n) ∉y:=by
    intro j hj;rw [add_assoc,←Nat.cast_add];exact hz j hj
  have hd:=Kr y hy (t+ (a:Fin n)) a gB j hj
  rw [add_assoc,←Nat.cast_add,hu a le_rfl,h0,zero_add] at hd
  exact hd
theorem dO (y:Finset (Fin n)) (hy:2*y.card<n) (a:ℕ) (ha:0<a)
    (t:Fin n) (h0:hY y t=0) (h1: ∀j<a,t+ (j:Fin n) ∈y)
    (hz: ∀j<a,t+ ((a+j:ℕ) :Fin n) ∉y) :av y a t:=by
  classical
  have hH:=vB y hy a t h0 h1 hz
  have Sr: ∀j<a,t+ ((a+j:ℕ) :Fin n) ∈fac y:=by
    intro j hj
    rw [b9 y hy _ (hz j hj),hH.2 j hj.le]
    omega
  obtain ⟨c,hc,ef⟩ :=aa.cI y hy
  obtain ⟨Ds,ax,hD,bD,-⟩ :=dm y hy c hc ef
  set o:=off c t with ho
  have kT:c+ (o:Fin n) =t:=fT c t
  have KZ:o<n:=og c t
  have zn:o+2*a≤n:=by
    by_contra b4
    have hj:n-o<2*a:=by omega
    have he:t+ ((n-o:ℕ) :Fin n) =c:=by
      rw [←kT,add_assoc,←Nat.cast_add,show o+ (n-o) =n by omega,Fin.natCast_self,
        add_zero]
    by_cases gX:n-o<a
    ·exact hc (he▸h1 _ gX)
    · have:=Sr (n-o-a) (by omega)
      rw [show a+ (n-o-a) =n-o by omega,he] at this
      exact ef this
  set L:= (word y).rotate c.val with hL
  have hlen:L.length=n:=by simp [L,word]
  have hM: (L.drop o).take (2*a) =ar a:=by
    apply List.ext_getElem
    ·simp only [List.length_take,List.length_drop,hlen,bI];omega
    · intro j hj cR
      have oI:j<2*a:=by simpa only [bI] using cR
      have hh:=cJ y c (o+j) (by omega)
      rw [Nat.cast_add,←add_assoc,kT] at hh
      have cd:decide (t+ (j:Fin n) ∈y) =decide (j<a) :=by
        by_cases gX:j<a
        ·simp [h1 j gX,gX]
        · have hh:=hz (j-a) (by omega)
          rw [Nat.add_sub_cancel' (by omega:a≤j)] at hh
          simp [hh,gX]
      have HA: ((L.drop o).take (2*a)).getD j false= (ar a).getD j false:=by
        rw [fu a j oI,←cd,←hh]
        simp [List.getD_eq_getElem?_getD,List.getElem?_take,List.getElem?_drop,oI,L]
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem cR,Option.getD_some] using HA
  have fG:xU Ds=L.take o++ar a++L.drop (o+2*a) :=by
    rw [←bD,←hM,List.append_assoc,←List.drop_drop,List.take_append_drop,
      List.take_append_drop]
  have oT: ∀i,ht ((L.take o).drop i) ≤0:=by
    intro i
    by_cases hi:o≤ i
    ·rw [List.drop_of_length_le (by simp;omega)];simp
    · rw [List.drop_take]
      have hw:=aa.nM y c i (o-i) (by omega)
      rw [←hL] at hw
      rw [←hw]
      have Ac:c+ (i:Fin n) =t- ((o-i:ℕ) :Fin n) :=by
        rw [←kT,Nat.cast_sub (by omega)];ring
      rw [Ac]
      have:=jZ y t (o-i) (by omega)
      have HB:hZ y t≤0:=by unfold hY at h0;omega
      omega
  have hm:=sV a ha Ds hD c _ _ fG oT
  have kt: (L.take o).length=o:=by simp;omega
  rw [kt,←l5 Ds hD,←bD] at hm
  have ms:=kc y hy c hc ef
  have nt:=ms.mem_iff.mp hm
  obtain ⟨g,hg,Da⟩ :=List.mem_map.mp nt
  have hp:=Prod.mk.inj Da
  refine ⟨g,hg,?_,?_,?_⟩
  ·simp only [dr.speed,hp.1,List.length_map,List.length_range]
  · rw [hp.1];apply List.map_congr_left;intro j _
    rw [Nat.cast_add,←add_assoc,kT]
  · rw [hp.2];apply List.map_congr_left;intro j _
    rw [Nat.add_assoc,Nat.cast_add,←add_assoc,kT]
end aa.aY
namespace aa.eP
open ag ak aa.aY aa.Part aa.al aa.cf Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem lG (w:Finset (Fin n)) (hw:2*w.card<n) (a b:Fin n)
    (ha:av w 1 a) (hb:av w 1 b) (hab:a≠b) :2≤cV w:=by
  have h0:=aa.ay.dn w hw 0
  have h1:=aa.ay.dn w hw 1
  have split: ∀l:List (aa.ay.dr n),(l.filter fun g=>decide (0<g.speed)).length=
      (l.filter fun g=>decide (1<g.speed)).length+
        (l.filter fun g=>decide (g.speed=1)).length:=by
    intro l
    induction l with
    | nil=>rfl
    | cons g l ih=>
      simp only [List.filter_cons]
      rcases Nat.lt_trichotomy g.speed 1 with h | h | h
      · have: ¬0<g.speed:=by omega
        simp [this,show ¬1<g.speed by omega,show g.speed≠1 by omega,ih]
      ·simp [h,ih];omega
      ·simp [show 0<g.speed by omega,h,show g.speed≠1 by omega,ih];omega
  have fG:=split (aa.ay.aL w)
  set G:=aa.ay.aL w
  have key: ∀t,av w 1 t→ ∃g∈G.filter (fun g=>decide (g.speed=1)),g.A= [t] :=by
    rintro t ⟨g,hg,hs,hA,-⟩
    exact ⟨g,List.mem_filter.mpr ⟨hg,by simp [hs]⟩,by rw [hA];simp⟩
  obtain ⟨ga,Cj,Hu⟩ :=key a ha
  obtain ⟨gb,K7,JW⟩ :=key b hb
  have ax:ga≠gb:=by
    intro he
    rw [he,JW] at Hu
    exact hab (List.head_eq_of_cons_eq Hu).symm
  have gW: [ga,gb].Nodup:=by simp [ax]
  have jr: [ga,gb] ⊆G.filter (fun g=>decide (g.speed=1)) :=by
    intro g hg
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl<;>assumption
  have hle:=gW.length_le_of_subset jr
  simp only [List.length_cons,List.length_nil] at hle
  have e0: (0:ℕ) +1=1:=rfl
  have e1: (1:ℕ) +1=2:=rfl
  rw [e0] at h0
  rw [e1] at h1
  unfold cV
  rw [←h0,←h1]
  omega
theorem gD (w:Finset (Fin n)) (hw:2*w.card<n) (b:Fin n)
    (hf:b-1∉w) (Ha:b-1∉fac w) (h0:b∈w) (h1:b+1∉w) :av w 1 b:=by
  have hz:hY w (b-1) =0:=by
    by_contra h
    exact Ha ((b9 w hw _ hf).mpr (Nat.pos_of_ne_zero h))
  have hb:hY w b=0:=by
    have:=dN w hw (b-1)
    rw [sub_add_cancel,if_neg hf,hz] at this
    exact this
  apply dO w hw 1 one_pos b hb
  ·intro j hj;interval_cases j;simpa using h0
  ·intro j hj;interval_cases j;simpa using h1
theorem k0 (w:Finset (Fin n)) (hw:2*w.card<n) (b:Fin n) (h0:b∈w)
    (h1:b+1∉w) (h2:b+2∉w) (jf:b+2∉fac w) :hY w b=0∧av w 1 b:=by
  have hz:hY w (b+2) =0:=by
    by_contra h
    exact jf ((b9 w hw _ h2).mpr (Nat.pos_of_ne_zero h))
  have e:b+1+1=b+2:=by ring
  have hb:hY w b=0:=by
    have s1:=dN w hw b
    have s2:=dN w hw (b+1)
    rw [if_pos h0] at s1
    rw [if_neg h1,s1,e] at s2
    omega
  refine ⟨hb,dO w hw 1 one_pos b hb ?_ ?_⟩
  ·intro j hj;interval_cases j;simpa using h0
  ·intro j hj;interval_cases j;simpa using h1
theorem IY (x:Finset (Fin n)) (r m:ℕ) (L:List Sym) (he: (sym x).rotate r=L)
    (h0: ((r+m:ℕ) :Fin n) =0) (k:ℕ) (hk:m+k<L.length) :
    bh x (k:Fin n) =L[m+k] :=by
  rw [←dX x r L he (m+k) hk]
  congr 1
  rw [←add_assoc,Nat.cast_add (r+m),h0,zero_add]
theorem er {x:Finset (Fin n)} {j:Fin n} (h:bh x j= .free) :
    j∉x∧j∉fac x:=by
  unfold bh at h
  split_ifs at h with h1 h2
  exact ⟨h1,h2⟩
theorem fv {x:Finset (Fin n)} {j:Fin n} (h:bh x j= .one) :j∈x:=by
  unfold bh at h
  split_ifs at h with h1 h2
  exact h1
theorem gp {x:Finset (Fin n)} {j:Fin n} (h:bh x j= .zero) :
    j∉x∧j∈fac x:=by
  unfold bh at h
  split_ifs at h with h1 h2
  exact ⟨h1,h2⟩
theorem jG (x:Finset (Fin n)) (r m:ℕ) (A B:List Sym)
    (he: (sym x).rotate r=A++B) (h0: ((r+m:ℕ) :Fin n) =0) (k k' :ℕ)
    (Ss:m+k=A.length+k') (OX:k' <B.length) :bh x (k:Fin n) =B[k'] :=by
  rw [IY x r m (A++B) he h0 k (by simp;omega)]
  simp only [Ss]
  rw [List.getElem_append_right (by omega)]
  simp
theorem Bf (z:Finset (Fin n)) (hz:2*z.card<n) (hn:5≤n)
    (hS:S1 z (sw 0 z) 0) (h3: (3:Fin n) ∉z) (St: (3:Fin n) ∉fac z) :
    (0 :Fin n) ∉sw 0 z∧ (0:Fin n) ∉fac (sw 0 z) ∧ (3:Fin n) ∉sw 0 z∧
      (3:Fin n) ∉fac (sw 0 z) ∧av (sw 0 z) 1 1:=by
  obtain ⟨h0,h1,h2,jf,-⟩ :=hS
  have qV: (1:Fin n) ∉z:=by simpa using h1
  have hf:fac (sw 0 z) =sw 1 (fac z) :=by
    simpa using i4 z hz hn 0 h0 h1 h2 jf
  obtain ⟨kY,kZ,nF,zY,Hq,-,-⟩ :=mX hn 0
  simp only [zero_add] at kY kZ nF zY Hq
  have eQ: (1:Fin n) +1=2:=by ring
  have ER: (1:Fin n) +2=3:=by ring
  have Mb: (0:Fin n) ≠3:=by
    simpa using fe hn 0 0 3 (by omega) (by omega) (by omega)
  have fN:=bJ z hz
  have a0: (0:Fin n) ∉sw 0 z:=by rw [db,zero_add,Equiv.swap_apply_left];exact qV
  have HC: (0:Fin n) ∉fac (sw 0 z) :=by
    rw [hf,db,eQ,Equiv.swap_apply_of_ne_of_ne kY kZ]
    exact Finset.disjoint_left.mp fN h0
  have a3: (3:Fin n) ∉sw 0 z:=by
    rw [db,zero_add,Equiv.swap_apply_of_ne_of_ne Mb.symm zY.symm];exact h3
  have JY: (3:Fin n) ∉fac (sw 0 z) :=by
    rw [hf,db,eQ,Equiv.swap_apply_of_ne_of_ne zY.symm Hq.symm];exact St
  have a1: (1:Fin n) ∈sw 0 z:=by rw [db,zero_add,Equiv.swap_apply_right];exact h0
  have a2: (1:Fin n) +1∉sw 0 z:=by
    rw [eQ,db,zero_add,Equiv.swap_apply_of_ne_of_ne kZ.symm nF.symm];simpa using h2
  have gB:2* (sw 0 z).card<n:=by rw [gn];exact hz
  refine ⟨a0,HC,a3,JY,(k0 _ gB 1 a1 a2 ?_ ?_).2⟩
  ·rw [ER];exact a3
  ·rw [ER];exact JY
end aa.eP
namespace aa.eP
open ag ak aa.aY aa.Part aa.al aa.cf Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem j0 (w:Finset (Fin n)) (r:ℕ) (A X:List Sym) (he: (sym w).rotate r=A++X)
    (i:ℕ) (hi:i<X.length) :
    bh w (((r+A.length:ℕ) :Fin n) + (i:Fin n)) =X[i] :=by
  have h:=dX w r (A++X) he (A.length+i) (by simp;omega)
  have e: ((r+ (A.length+i) :ℕ) :Fin n) = ((r+A.length:ℕ) :Fin n) + (i:Fin n) :=by
    push_cast;ring
  rw [e] at h
  rw [h,List.getElem_append_right (by omega)]
  simp
theorem zo (r j k:ℕ) (hj:j<n) (hk:k<n) (EL:j≠k) :
    ((r+j:ℕ) :Fin n) ≠ ((r+k:ℕ) :Fin n) :=by
  intro h
  have h' :=congrArg Fin.val h
  simp only [Fin.val_natCast] at h'
  have:=Nat.ModEq.add_left_cancel' r h'
  rw [Nat.ModEq,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] at this
  exact EL this
theorem uy (z:Finset (Fin n)) (hz:2*z.card<n) (hn:5≤n) (q:Fin n)
    (h0:q∈z) (h1:q+1∉z) (h2:q+2∉z) (jf:q+2∉fac z) (p:Fin n)
    (p0:p≠q) (p1:p≠q+1) (p2:p≠q+2) :bh (sw q z) p=bh z p:=by
  have hf:=i4 z hz hn q h0 h1 h2 jf
  have e:q+1+1=q+2:=by ring
  simp only [bh,hf,db,e]
  rw [Equiv.swap_apply_of_ne_of_ne p0 p1,Equiv.swap_apply_of_ne_of_ne p1 p2]
theorem sW (z:Finset (Fin n)) (hz:2*z.card<n) (hn:5≤n) (q:Fin n)
    (h0:q∈z) (h1:q+1∉z) (h2:q+2∉z) (jf:q+2∉fac z) :
    bh (sw q z) q= .free∧bh (sw q z) (q+1) = .one∧bh (sw q z) (q+2) = .zero:=by
  have hf:=i4 z hz hn q h0 h1 h2 jf
  obtain ⟨kY,kZ,nF,-,-,eQ,-⟩ :=mX hn q
  have fN:=bJ z hz
  have z5:q+1∈fac z:=f6 z q h0 h1
  have a0:q∉sw q z:=by rw [db,Equiv.swap_apply_left];exact h1
  have HC:q∉fac (sw q z) :=by
    rw [hf,db,eQ,Equiv.swap_apply_of_ne_of_ne kY kZ]
    exact Finset.disjoint_left.mp fN h0
  have a1:q+1∈sw q z:=by rw [db,Equiv.swap_apply_right];exact h0
  have a2:q+2∉sw q z:=by
    rw [db,Equiv.swap_apply_of_ne_of_ne kZ.symm nF.symm];exact h2
  have Su:q+2∈fac (sw q z) :=by
    rw [hf,db,eQ,Equiv.swap_apply_right];exact z5
  refine ⟨?_,?_,?_⟩ <;>simp [bh,a0,HC,a1,a2,Su]
theorem rh (z:Finset (Fin n)) (r:ℕ) (A B:List Sym)
    (hs: (sym z).rotate r=A++ ([.one,.zero,.free] ++B)) :
    ((r+A.length:ℕ) :Fin n) ∈z∧ ((r+A.length:ℕ) :Fin n) +1∉z∧
      ((r+A.length:ℕ) :Fin n) +2∉z∧ ((r+A.length:ℕ) :Fin n) +2∉fac z:=by
  have g0:=j0 z r A _ hs 0 (by simp)
  have g1:=j0 z r A _ hs 1 (by simp)
  have g2:=j0 z r A _ hs 2 (by simp)
  simp only [Nat.cast_zero,add_zero,Nat.cast_one,Nat.cast_ofNat] at g0 g1 g2
  simp only [List.cons_append,List.getElem_cons_zero,List.getElem_cons_succ] at g0 g1 g2
  exact ⟨fv g0,(gp g1).1,(er g2).1,(er g2).2⟩
theorem uz (z:Finset (Fin n)) (hz:2*z.card<n) (hn:5≤n) (r:ℕ) (A B:List Sym)
    (hs: (sym z).rotate r=A++ ([.one,.zero,.free] ++B)) :
    (sym (sw ((r+A.length:ℕ) :Fin n) z)).rotate r=A++ ([.free,.one,.zero] ++B) :=by
  set q:Fin n:= ((r+A.length:ℕ) :Fin n) with hq
  obtain ⟨h0,h1,h2,jf⟩ :=rh z r A B hs
  have hlen:A.length+3+B.length=n:=by
    have:=congrArg List.length hs;simp at this;omega
  obtain ⟨s0,s1,s2⟩ :=sW z hz hn q h0 h1 h2 jf
  have I0: ∀i:ℕ,((r+ (A.length+i) :ℕ) :Fin n) =q+ (i:Fin n) :=by
    intro i;rw [hq];push_cast;ring
  apply List.ext_getElem (by simp;omega)
  intro j nC oI
  rw [←dX (sw q z) r _ rfl j nC]
  have sN:j<n:=by simpa using nC
  by_cases hA:j<A.length
  · have Pk:=dX z r _ hs j (by simp;omega)
    rw [List.getElem_append_left hA] at Pk ⊢
    rw [←Pk]
    have ne: ∀i:ℕ,i<3→ ((r+j:ℕ) :Fin n) ≠q+ (i:Fin n) :=fun i hi=>by
      rw [←I0];exact zo r j _ sN (by omega) (by omega)
    apply uy z hz hn q h0 h1 h2 jf
    ·simpa using ne 0 (by omega)
    ·simpa using ne 1 (by omega)
    ·simpa using ne 2 (by omega)
  · by_cases hB:A.length+3≤j
    · have ne: ∀i:ℕ,i<3→ ((r+j:ℕ) :Fin n) ≠q+ (i:Fin n) :=fun i hi=>by
        rw [←I0];exact zo r j _ sN (by omega) (by omega)
      rw [uy z hz hn q h0 h1 h2 jf _ (by simpa using ne 0 (by omega))
        (by simpa using ne 1 (by omega)) (by simpa using ne 2 (by omega)),
        dX z r _ hs j (by simp;omega)]
      obtain ⟨k,rfl⟩ : ∃k,j=A.length+ (k+3) := ⟨j-A.length-3,by omega⟩
      simp [List.getElem_append]
    · obtain ⟨i,rfl⟩ : ∃i,j=A.length+i:= ⟨j-A.length,by omega⟩
      rw [I0,List.getElem_append_right (by omega)]
      have hi:i<3:=by omega
      interval_cases i
      ·simpa using s0
      ·simpa using s1
      ·simpa using s2
end aa.eP
namespace aa.eP
open ag ak aa.aY aa.Part aa.al aa.cf Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem mC (w:Finset (Fin n)) :
    cV w=bc (aa.word w) 0-bc (aa.word w) 1:=rfl
theorem D8 (w:Finset (Fin n)) (hw:2*w.card<n) (d9:3≤bm w)
    (xS:1<vv w 3) :cV w≤2:=by
  rw [mC]
  have zq:Antitone (bc (aa.word w)) :=antitone_nat_of_succ_le (cp w hw)
  have hG:bm w=bc (aa.word w) 0:=rfl
  unfold vv Vl at xS
  rw [hG,List.getD_eq_getElem _ _ (by simp;omega)] at xS
  rw [hG] at d9
  simp only [List.getElem_map,List.getElem_range] at xS
  by_contra hc
  have jr: ((List.range (aa.word w).length).filter
      (fun s=>decide (bc (aa.word w) 0-3<bc (aa.word w) s))) ⊆ [0] :=by
    intro s hs
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq] at hs
    have:s=0:=by
      by_contra h
      have:=zq (show 1≤ s by omega)
      omega
    simp [this]
  have:= (List.nodup_range.filter _).length_le_of_subset jr
  simp only [List.length_cons,List.length_nil] at this
  omega
theorem p4 (w:Finset (Fin n)) (hw:2*w.card<n) (h:1≤cV w) :v1 w=1:=by
  rw [mC] at h
  have zq:Antitone (bc (aa.word w)) :=antitone_nat_of_succ_le (cp w hw)
  unfold v1 nu
  have hr:List.range n=0:: (List.range (n-1)).map Nat.succ:=by
    have:=List.range_succ_eq_map (n:=n-1)
    rwa [Nat.sub_add_cancel (NeZero.one_le)] at this
  rw [hr,List.filter_cons,if_pos (by simp),List.length_cons,List.filter_eq_nil_iff.mpr]
  ·rfl
  intro s hs
  simp only [List.mem_map,List.mem_range] at hs
  obtain ⟨a,-,rfl⟩ :=hs
  have:=zq (show 1≤a+1 by omega)
  unfold bc at this h
  simp only [decide_eq_true_eq,Nat.succ_eq_add_one,Nat.zero_add] at this h ⊢
  omega
theorem fa:aU [Sym.one,.zero] :=au (bb 1) (aV 1)
theorem Db (s:ℕ) :SQ s [Sym.one,.zero] =1-s:=by
  show SQ s (dk (bb 1)) =1-s
  rw [cY,mw]
@[simp] theorem M1 (s:ℕ) (L:List Sym) :SQ s (.one:: .zero::L) = (1-s) +SQ s L:=by
  rw [show (Sym.one:: .zero::L) = [.one,.zero] ++L from rfl,aE _ _ _ fa,Db]
@[simp] theorem M2 (s m:ℕ) (L:List Sym) :SQ s (F m++L) =SQ s L:=by
  rw [aE _ _ _ (cw m),tT,zero_add]
theorem jH:aU [Sym.one,.zero,.free] :=af _ _ fa aM
theorem Ad:aU [Sym.free,.one,.zero] := (cF _).mpr fa
theorem ES (s:ℕ) :SQ s [Sym.one,.zero,.free] =1-s:=by
  show SQ s ([.one,.zero] ++ [.free]) =_
  rw [aE _ _ _ fa,Db];simp
theorem Ks (s:ℕ) :SQ s [Sym.free,.one,.zero] =1-s:=by
  rw [d3,Db]
theorem zr (w:Finset (Fin n)) (hw:2*w.card<n) (a:Fin n)
    (ha:av w 1 a) :1≤cV w:=by
  have h0:=aa.ay.dn w hw 0
  have h1:=aa.ay.dn w hw 1
  have split: ∀l:List (aa.ay.dr n),(l.filter fun g=>decide (0<g.speed)).length=
      (l.filter fun g=>decide (1<g.speed)).length+
        (l.filter fun g=>decide (g.speed=1)).length:=by
    intro l
    induction l with
    | nil=>rfl
    | cons g l ih=>
      simp only [List.filter_cons]
      rcases Nat.lt_trichotomy g.speed 1 with h | h | h
      · have: ¬0<g.speed:=by omega
        simp [this,show ¬1<g.speed by omega,show g.speed≠1 by omega,ih]
      ·simp [h,ih];omega
      ·simp [show 0<g.speed by omega,h,show g.speed≠1 by omega,ih];omega
  have fG:=split (aa.ay.aL w)
  obtain ⟨g,hg,hs,-,-⟩ :=ha
  have eD:g∈ (aa.ay.aL w).filter (fun g=>decide (g.speed=1)) :=
    List.mem_filter.mpr ⟨hg,by simp [hs]⟩
  have hle:=List.length_pos_of_mem eD
  have e0: (0:ℕ) +1=1:=rfl
  have e1: (1:ℕ) +1=2:=rfl
  rw [e0] at h0
  rw [e1] at h1
  unfold cV
  rw [←h0,←h1]
  omega
theorem Ae (y:Finset (Fin n)) (lH:2*y.card<n) (nG:5≤n) (r:ℕ)
    (A T:List Sym) (p5:aU A) (JZ:aU T)
    (sX: (sym y).rotate r=A++ ([.one,.zero,.free] ++ ([.one,.zero,.free] ++T)))
    (q:Fin n) (hq:q= ((r+A.length:ℕ) :Fin n)) :
    q ∈y∧Rm y q∧S1 y (sw q y) q∧kF (sw q y) (q+1) ∧2≤cV y∧
      2≤cV (sw q y) ∧ ∀s,Q s (aa.word (sw q y)) =Q s (aa.word y) :=by
  have J0:=uz y lH nG r A _ sX
  rw [←hq] at J0
  have oX:2* (sw q y).card<n:=by rw [gn];exact lH
  have ry: ∀ (i:ℕ) (hi:i<5),bh y (q+ (i:Fin n)) =
      ([Sym.one,.zero,.free] ++ ([.one,.zero,.free] ++T))[i]'(by simp;omega) :=
    fun i hi=>by subst hq;exact j0 y r A _ sX i _
  have rs: ∀ (i:ℕ) (hi:i<5),bh (sw q y) (q+ (i:Fin n)) =
      ([Sym.free,.one,.zero] ++ ([.one,.zero,.free] ++T))[i]'(by simp;omega) :=
    fun i hi=>by rw [hq] at J0 ⊢;exact j0 (sw _ y) r A _ J0 i _
  have y0:q∈y:=fv (by simpa using ry 0 (by omega))
  have y1:q+1∉y:= (gp (by simpa using ry 1 (by omega))).1
  have y2:q+2∉y∧q+2∉fac y:=by simpa using ry 2 (by omega)
  have y3:q+3∈y:=fv (by simpa using ry 3 (by omega))
  have y4:q+4∉y:= (gp (by simpa using ry 4 (by omega))).1
  have s0:q∉sw q y∧q∉fac (sw q y) :=by simpa using rs 0 (by omega)
  have s1:q+1∈sw q y:=fv (by simpa using rs 1 (by omega))
  have s2:q+2∉sw q y∧q+2∈fac (sw q y) :=by simpa using rs 2 (by omega)
  have s3:q+3∈sw q y:=fv (by simpa using rs 3 (by omega))
  have s4:q+4∉sw q y∧q+4∈fac (sw q y) :=by simpa using rs 4 (by omega)
  have Pl:q+1-1=q:=by ring
  have ER:q+1+1=q+2:=by ring
  have Pm:q+1+2=q+3:=by ring
  have Sv:q+1+3=q+4:=by ring
  have Pn:q+3-1=q+2:=by ring
  have Sw:q+2+1=q+3:=by ring
  have Po:q+3+1=q+4:=by ring
  have HG:= (k0 y lH q y0 y1 y2.1 y2.2).2
  have Sx:=gD y lH (q+3) (by rw [Pn];exact y2.1) (by rw [Pn];exact y2.2) y3
    (by rw [Po];exact y4)
  have Pp:=gD (sw q y) oX (q+1) (by rw [Pl];exact s0.1)
    (by rw [Pl];exact s0.2) s1 (by rw [ER];exact s2.1)
  have Pq:av (sw q y) 1 (q+3) :=by
    have hz:hY (sw q y) q=0:=by
      by_contra h
      exact s0.2 ((b9 _ oX _ s0.1).mpr (Nat.pos_of_ne_zero h))
    have g1:=dN (sw q y) oX q
    have g2:=dN (sw q y) oX (q+1)
    have g3:=dN (sw q y) oX (q+2)
    rw [if_neg s0.1,hz] at g1
    rw [if_pos s1,g1,ER] at g2
    rw [if_neg s2.1,g2,Sw] at g3
    apply dO (sw q y) oX 1 one_pos (q+3) (by rw [g3])
    ·intro j hj;interval_cases j;simpa using s3
    ·intro j hj;interval_cases j;simpa [Po] using s4.1
  have Mb:q≠q+3:=by simpa using fe nG q 0 3 (by omega) (by omega) (by omega)
  have zY:q+1≠q+3:=by simpa using fe nG q 1 3 (by omega) (by omega) (by omega)
  refine ⟨y0,⟨HG,fun hb=> ?_⟩,⟨y0,y1,y2.1,y2.2,rfl⟩,
    ⟨Pp,(by rw [Pm];exact Pq),Or.inl ⟨s1,(by rw [ER];exact s2.2),(by rw [Pm];exact s3),
      (by rw [Sv];exact s4.2)⟩⟩,lG y lH q (q+3) HG Sx Mb,
    lG (sw q y) oX (q+1) (q+3) Pp Pq zY,fun s=> ?_⟩
  · rcases ee hb lH 0 (by norm_num) with h | h
    ·exact y2.1 (by simpa using h)
    ·exact y2.2 (by simpa using h)
  · rw [cN (sw q y) r _ J0 (af _ _ p5 (af _ _ Ad
      (af _ _ jH JZ))) (by simp) s,cN y r _ sX (af _ _ p5
      (af _ _ jH (af _ _ jH JZ))) (by simp) s]
    rw [aE _ _ _ p5,aE _ _ _ p5,aE _ _ _ Ad,
      aE _ _ _ jH,ES,Ks]
    simp only [aE _ _ _ jH,ES]
end aa.eP
namespace aa.eP
open ag ak aa.aY aa.Part aa.al aa.cf Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem HI (hN:mh) (x y:Finset (Fin n)) (hn:2*x.card+3≤n)
    (h:Rel 9 false 0 x y) :
    y.card=x.card∧0<x.card∧v1 y=1∧aS y=aS x∧2≤bm y∧cV y=2∧
      ∃ q,Rm y q∧S1 y (sw q y) q∧kF (sw q y) (q+1) ∧cV (sw q y) =2∧
        (sw q y).card=x.card∧v1 (sw q y) =1:=by
  have ld:=dj 9 false 0 x y hn h
  have hψ:=Jr 0 x y hn h
  obtain ⟨r,u,c,e,⟨-,hu,hs,-,QC,xS⟩,hy⟩ :=h
  have lC:2*x.card<n:=by omega
  have lH:2*y.card<n:=by omega
  have J1:aU (dk u) :=au u hu.1
  have Sy:F e++ [Sym.free] = .free::F e:=by
    simp only [F,←List.replicate_succ',List.replicate_succ]
  set A:List Sym:=dk u++ [.free,.free] ++F c with hA
  have sX: (sym y).rotate r=A++ ([.one,.zero,.free] ++ ([.one,.zero,.free] ++F e)) :=by
    rw [hy,hA];simp [kg,Sy]
  have hlen:A.length+6+e=n:=by
    have:=congrArg List.length sX;simp [F] at this;omega
  have Md:2≤A.length:=by rw [hA];simp [F];omega
  have nG:5≤n:=by omega
  have p5:aU A:=af _ _ (af _ _ J1 (by simp)) (cw c)
  obtain ⟨y0,hR,hS,hT,U4,Sz,SA⟩ :=
    Ae y lH nG r A (F e) p5 (cw e) sX _ rfl
  set q:Fin n:= ((r+A.length:ℕ) :Fin n)
  have oX:2* (sw q y).card<n:=by rw [gn];exact lH
  have SB: ∀s,Q s (aa.word x) =aa.bq s u+ ((1-s) + (1-s)) :=by
    intro s
    rw [cN x r _ hs (af _ _ (af _ _ (af _ _ (af _ _
      (af _ _ (af _ _ J1 fa) (cw c)) (cw 3)) fa) (cw e))
      aM) (by simp) s]
    simp [List.append_assoc,aE _ _ _ J1]
  have Me: ∀s,Q s (aa.word y) =Q s (aa.word x) :=by
    intro s
    rw [cN y r _ sX (af _ _ p5 (af _ _ jH
      (af _ _ jH (cw e)))) (by simp) s,SB,hA]
    simp [List.append_assoc,aE _ _ _ J1]
  have tE:=D8 x lC QC xS
  have cy:cV y=cV x:=by simp only [cV,Me]
  have cs:cV (sw q y) =cV x:=by simp only [cV,SA,Me]
  refine ⟨ld,ld▸Finset.card_pos.mpr ⟨q,y0⟩,p4 y lH (by omega),hψ,?_,by omega,
    q,hR,hS,hT,by omega,by rw [gn,ld],p4 (sw q y) oX (by omega)⟩
  have:bm y=bm x:=by simp only [bm,bc,Me]
  omega
end aa.eP
namespace aa.eP
open ag ak aa.aY aa.Part aa.al aa.cf Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem Bg (l:List ℕ) (p q:ℕ→Bool) (hpq: ∀x∈l,p x=true→q x=true)
    (x:ℕ) (hx:x∈l) (Dc:q x=true) (Lv:p x=false) :
    (l.filter p).length< (l.filter q).length:=by
  induction l with
  | nil=>simp at hx
  | cons a l ih=>
    have yW: ∀y∈l,p y=true→q y=true:=fun y hy hp=>hpq y (List.mem_cons_of_mem _ hy) hp
    have hle: (l.filter p).length≤ (l.filter q).length:=by
      rw [←List.countP_eq_length_filter,←List.countP_eq_length_filter]
      exact List.countP_mono_left (fun y hy hp=>yW y hy hp)
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | cD
    ·simp [Dc,Lv];omega
    · have:=ih yW cD
      by_cases wY:p a=true
      ·simp [wY,hpq a (by simp) wY];omega
      ·by_cases Mf:q a=true<;>simp [wY,Mf] <;>omega
theorem yg (w:Finset (Fin n)) (h3:3≤bc (aa.word w) 0) (s:ℕ) (Ow:s<n)
    (hg:bc (aa.word w) s+2=bc (aa.word w) 0) :fy w:=by
  have hG:bm w=bc (aa.word w) 0:=rfl
  refine ⟨by rw [hG];exact h3,?_⟩
  unfold vv Vl
  rw [hG,List.getD_eq_getElem _ _ (by simp;omega),List.getD_eq_getElem _ _ (by simp;omega)]
  simp only [List.getElem_map,List.getElem_range]
  apply Bg _ _ _ (fun t _ ht=>by simp only [decide_eq_true_eq] at ht ⊢;omega) s
    (by simp [aa.word];omega) (by simp only [decide_eq_true_eq];omega)
  simp only [decide_eq_false_iff_not];omega
theorem Kt (w:Finset (Fin n)) (hw:2*w.card<n) (ax:w.Nonempty) (s:ℕ)
    (hs:s<vv w 1) :bc (aa.word w) s=bc (aa.word w) 0:=by
  rw [gw w hw ax] at hs
  have zq:Antitone (bc (aa.word w)) :=antitone_nat_of_succ_le (cp w hw)
  have hG:bm w=bc (aa.word w) 0:=rfl
  by_contra tB
  have b4:bc (aa.word w) s<bc (aa.word w) 0:=
    lt_of_le_of_ne (zq (Nat.zero_le s)) tB
  have jr: ((List.range n).filter
      (fun t=>decide (bc (aa.word w) t=bm w))) ⊆List.range s:=by
    intro t ht
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,hG] at ht
    simp only [List.mem_range]
    by_contra h
    have:=zq (show s≤t by omega)
    omega
  have:= (List.nodup_range.filter _).length_le_of_subset jr
  simp only [List.length_range] at this
  omega
end aa.eP
namespace aa.eP
open ag ak aa.aY aa.Part aa.al aa.cf Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem sY (x y y' :Finset (Fin n)) (hn:2*x.card+3≤n) (r a:ℕ)
    (T:List Sym) (ha:1≤a) (dW:a=vv x 1) (d9:2≤bm x)
    (ld:y.card=x.card) (uA:y'.card=x.card)
    (hs: (sym x).rotate r=dk (bb a) ++ [.free,.free,.free] ++T)
    (hy: (sym y).rotate r= [.free] ++dk (bb (a-1)) ++ [.free] ++bo false++T)
    (di: (sym y').rotate r= [.free] ++dk (bb (a-1)) ++ [.free] ++bo true++T) :
    0 <x.card∧v1 y=1∧v1 y' =1∧aS y' =aS y∧2≤bm y∧ ∃q,Rm y q∧S1 y y' q∧
      (2 ≤a→fy y∧fy y' ∧ (cV y=1∨
        (cV y=2∧Rm y (q-3) ∧S1 y (sw (q-3) y) (q-3) ∧
          kF (sw (q-3) y) (q-2) ∧cV (sw (q-3) y) =2∧
          (sw (q-3) y).card=x.card∧v1 (sw (q-3) y) =1∧sw (q-3) y≠y'))) :=by
  have lC:2*x.card<n:=by omega
  have lH:2*y.card<n:=by omega
  have JZ:aU T:=by
    have hh:=fo x lC r (dk (bb a)) (.free:: .free::T) (au _ (aV a))
      (by simpa [List.append_assoc] using hs)
    simpa using hh
  set A:List Sym:= [.free] ++dk (bb (a-1)) ++ [.free] with hA
  have Md:A.length=2*a:=by rw [hA];simp [bb,dk];omega
  have sX: (sym y).rotate r=A++ ([.one,.zero,.free] ++T) :=by
    rw [hy,hA];simp [bo]
  have Mg: (sym y').rotate r=A++ ([.free,.one,.zero] ++T) :=by
    rw [di,hA];simp [bo]
  have hlen:A.length+3+T.length=n:=by
    have:=congrArg List.length sX;simp at this;omega
  have nG:5≤n:=by omega
  set q:Fin n:= ((r+A.length:ℕ) :Fin n) with hq
  obtain ⟨y0,y1,y2,Mh⟩ :q∈y∧q+1∉y∧q+2∉y∧q+2∉fac y:=
    rh y r A T sX
  have SC:=uz y lH nG r A T sX
  have Of:y' =sw q y:=sym_injective (List.rotate_injective r (Mg.trans SC.symm))
  have HG:= (k0 y lH q y0 y1 y2 Mh).2
  have hR:Rm y q:=by
    refine ⟨HG,fun hb=> ?_⟩
    rcases ee hb lH 0 (by norm_num) with h | h
    ·exact y2 (by simpa using h)
    ·exact Mh (by simpa using h)
  have hQ:=e8 x y lC r a T false ha hs hy
  have Cv:=e8 x y' lC r a T true ha hs di
  have FZ: ∀s,Q s (aa.word y') =Q s (aa.word y) :=fun s=>by
    have:=hQ s;have:=Cv s;omega
  have F0: ∀s,bc (aa.word y') s=bc (aa.word y) s:=fun s=>by
    simp only [bc,FZ]
  have qU:v1 y=1:=p4 y lH (zr y lH q HG)
  have Dd:v1 y' =1:=by
    have:v1 y' =v1 y:=by simp only [v1,nu,FZ];rfl
    omega
  have q0:=hQ 0
  rw [if_pos (Nat.zero_le _),if_pos le_rfl] at q0
  have QD:2≤bm y:=by
    have:bm x=Q 0 (aa.word x) -Q 1 (aa.word x) :=rfl
    show 2≤Q 0 (aa.word y) -Q 1 (aa.word y)
    have q1:=hQ 1
    rw [if_neg (by omega: ¬1≤0)] at q1
    split_ifs at q1<;>omega
  refine ⟨ld▸Finset.card_pos.mpr ⟨q,y0⟩,qU,Dd,
    l8 _ _ (by simp [aa.word]) FZ,QD,q,hR,⟨y0,y1,y2,Mh,Of⟩,?_⟩
  intro Ev
  have ax:x.Nonempty:=by
    rw [←Finset.card_pos,←ld];exact Finset.card_pos.mpr ⟨q,y0⟩
  have B6:=Kt x lC ax
  rw [←dW] at B6
  have U5:bm x=Q 0 (aa.word x) -Q 1 (aa.word x) :=rfl
  have Mi:=B6 (a-1) (by omega)
  have J2:=B6 1 (by omega)
  have qa:=hQ a
  rw [if_neg (by omega: ¬a≤a-1),if_neg (by omega: ¬a≤0)] at qa
  have SD:=hQ (a-1)
  rw [if_pos le_rfl,if_neg (by omega: ¬a-1≤0)] at SD
  have q1:=hQ 1
  rw [if_pos (by omega:1≤a-1),if_neg (by omega: ¬1≤0)] at q1
  unfold bc at Mi J2
  simp only [zero_add] at Mi J2
  rw [show a-1+1=a by omega] at Mi
  have SE:bc (aa.word y) 0=bm x+1:=by
    simp only [bc,zero_add];omega
  have Pr:bc (aa.word y) (a-1) +2=bc (aa.word y) 0:=by
    rw [SE];simp only [bc];rw [show a-1+1=a by omega]
    omega
  have V:fy y:=yg y (by omega) (a-1) (by omega) Pr
  have V' :fy y' :=yg y' (by rw [F0];omega) (a-1) (by omega)
    (by rw [F0,F0];exact Pr)
  refine ⟨V,V',?_⟩
  rcases Nat.lt_or_ge 2 a with K6 | Ul
  · left
    have q2:=hQ 2
    rw [if_pos (by omega:2≤a-1),if_neg (by omega: ¬2≤0)] at q2
    simp only [Nat.reduceAdd] at J2
    rw [mC];simp only [bc,zero_add,Nat.reduceAdd]
    omega
  · right
    have F1:a=2:=by omega
    have q2:=hQ 2
    rw [if_neg (by omega: ¬2≤a-1),if_neg (by omega: ¬2≤0)] at q2
    simp only [Nat.reduceAdd] at J2
    have tE:cV y=2:=by
      rw [mC];simp only [bc,zero_add,Nat.reduceAdd];omega
    have Ps: (sym y).rotate r=
        [.free] ++ ([.one,.zero,.free] ++ ([.one,.zero,.free] ++T)) :=by
      rw [sX,hA,F1];simp [bb,dk]
    obtain ⟨-,Mk,Ml,Mm,-,Sz,SF⟩ :=
      Ae y lH nG r [.free] T aM JZ Ps _ rfl
    have SH:q-3= ((r+ [Sym.free].length:ℕ) :Fin n) :=by
      rw [hq,Md,F1];simp only [List.length_singleton];push_cast;ring
    have Hs:q-2= ((r+ [Sym.free].length:ℕ) :Fin n) +1:=by
      rw [hq,Md,F1];simp only [List.length_singleton];push_cast;ring
    rw [SH,Hs]
    have oX:2* (sw ((r+ [Sym.free].length:ℕ) :Fin n) y).card<n:=by
      rw [gn];exact lH
    refine ⟨tE,Mk,Ml,Mm,?_,by rw [gn,ld],p4 _ oX (by omega),?_⟩
    · have:cV (sw ((r+ [Sym.free].length:ℕ) :Fin n) y) =cV y:=by
        simp only [cV,SF]
      omega
    · intro he
      have h1:=uz y lH nG r [.free] _ Ps
      rw [he,Mg,hA,F1] at h1
      simp [bb,dk] at h1
end aa.eP
namespace aa.eP
open ag ak aa.aY aa.Part aa.al aa.cf Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem F2 (hN:mh) (i:ℕ) (hi:i=2∨i=4) (x y y' :Finset (Fin n))
    (hn:2*x.card+3≤n) (h:Rel i false 0 x y) (h' :Rel i true 0 x y') :
    y.card=x.card∧y'.card=x.card∧0<x.card∧v1 y=1∧v1 y' =1∧aS y' =aS y∧
      2 ≤bm y∧ ∃q,Rm y q∧S1 y y' q∧
        (aS y=aS x∨
          (Succ x.card (aS y) (aS x) ∧fy y∧fy y' ∧
            (cV y=1∨
              (cV y=2∧Rm y (q-3) ∧S1 y (sw (q-3) y) (q-3) ∧
                kF (sw (q-3) y) (q-2) ∧cV (sw (q-3) y) =2∧
                (sw (q-3) y).card=x.card∧v1 (sw (q-3) y) =1∧sw (q-3) y≠y')))) :=by
  rcases hi with rfl | rfl
  · have ld:=dj 2 false 0 x y hn h
    have uA:=dj 2 true 0 x y' hn h'
    obtain ⟨r,a,t,hx,hy⟩ :=h
    obtain ⟨r',a',t',cD,di⟩ :=h'
    have hψ:=Np false 0 x y hn r a t hx hy
    obtain ⟨hr,ha,hs,hp,hv,dW,Lf⟩ :=hx
    obtain ⟨cW,eg,aW,bl,-,el,-⟩ :=cD
    have pL:a=a' :=dW.trans el.symm
    clear el
    subst pL
    have hS: (sym x).rotate r=dk (bb a) ++ .free:: .free:: .free::t:=by
      simpa [aN a ha,F,List.append_assoc] using hs
    have eb: (sym x).rotate r' =dk (bb a) ++ .free:: .free:: .free::t' :=by
      simpa [aN a ha,F,List.append_assoc] using aW
    obtain ⟨j,-,hj,Hb⟩ :=hp
    obtain ⟨j',-,cR,I1⟩ :=bl
    have iR:=fB x 0 r r' a _ _ hr cW hS eb j j' hj cR Hb I1
    subst r'
    have mQ:t=t' :=by simpa using List.append_cancel_left (hS.symm.trans eb)
    subst t'
    obtain ⟨hk,qU,Dd,ET,d9,q,hR,Mn,I2⟩ :=sY x y y' hn r a t ha dW hv
      ld uA
      (by simpa only [aN a ha,F,List.replicate_succ,List.replicate_zero,
        List.append_assoc] using hs)
      (by simpa only [m6,bO,List.append_assoc] using hy)
      (by simpa only [m6,bO,List.append_assoc] using di)
    obtain ⟨V,V',hc⟩ :=I2 (by omega)
    exact ⟨ld,uA,hk,qU,Dd,ET,d9,q,hR,Mn,Or.inr ⟨hψ,V,V',hc⟩⟩
  · have ld:=dj 4 false 0 x y hn h
    have uA:=dj 4 true 0 x y' hn h'
    obtain ⟨r,a,c,t,hx,hy⟩ :=h
    obtain ⟨r',a',c',t',cD,di⟩ :=h'
    have hψ:=Nq false 0 x y hn r a c t hx hy
    obtain ⟨hr,ha,hs,hp,hv,dW,gN,-⟩ :=hx
    obtain ⟨cW,eg,aW,bl,-,el,-⟩ :=cD
    have pL:a=a' :=dW.trans el.symm
    clear el
    subst pL
    have hS: (sym x).rotate r=dk (bb a) ++ .free:: .free:: .free:: (F c++t) :=by
      simpa only [aN a ha,F,List.replicate_succ,List.replicate_zero,
        List.append_assoc,List.cons_append,List.nil_append] using hs
    have eb: (sym x).rotate r' =dk (bb a) ++ .free:: .free:: .free:: (F c' ++t') :=by
      simpa only [aN a ha,F,List.replicate_succ,List.replicate_zero,
        List.append_assoc,List.cons_append,List.nil_append] using aW
    obtain ⟨j,-,hj,Hb⟩ :=hp
    obtain ⟨j',-,cR,I1⟩ :=bl
    have iR:=fB x 0 r r' a _ _ hr cW hS eb j j' (by omega) (by omega) Hb I1
    subst r'
    have mQ:F c++t=F c' ++t' :=by simpa using List.append_cancel_left (hS.symm.trans eb)
    obtain ⟨hk,qU,Dd,ET,d9,q,hR,Mn,I2⟩ :=sY x y y' hn r a (F c++t)
      ha dW hv ld uA
      (by simpa only [aN a ha,F,List.replicate_succ,List.replicate_zero,
        List.append_assoc] using hs)
      (by simpa only [l7,bO,List.append_assoc] using hy)
      (by rw [mQ];simpa only [l7,bO,List.append_assoc] using di)
    refine ⟨ld,uA,hk,qU,Dd,ET,d9,q,hR,Mn,?_⟩
    rcases Nat.lt_or_ge a 2 with fp | K6
    ·exact Or.inl (hψ.2 (by omega))
    · obtain ⟨V,V',hc⟩ :=I2 K6
      exact Or.inr ⟨hψ.1 (by omega),V,V',hc⟩
end aa.eP
namespace aa.eP
open ag ak aa.aY aa.Part aa.al aa.cf Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem vC (i j:ℕ) (hi:i<n) (hj:j<n) (hij:i≠j) :
    (i:Fin n) ≠ (j:Fin n) :=by
  simpa using zo 0 i j hi hj hij
theorem uB (z uC:Finset (Fin n)) (jB:2*z.card<n) (r:ℕ) (P R:List Sym)
    (d:ℕ) (hs: (sym z).rotate r=P++ ([.one,.zero] ++F d++ [.free,.one,.zero,.free] ++R))
    (h0: ((r+P.length:ℕ) :Fin n) =0) (hS:S1 z (sw 0 z) 0) (s:Fin n) (pM:s≠0)
    (z7:Rm z s) (hP:mY z uC s) (EU:cV z=2) (hc:cV uC=2) (L:Fin n)
    (hT:kF uC L) :P.length+R.length=0:=by
  have hlen:P.length+d+6+R.length=n:=by
    have:=congrArg List.length hs;simp [F] at this;omega
  have nG:5≤n:=by omega
  set k:Fin n:= ((d+3:ℕ) :Fin n) with hk
  have kv: ∀i:ℕ,k+ (i:Fin n) = ((d+3+i:ℕ) :Fin n) :=by
    intro i;rw [hk];push_cast;ring
  have aW: (sym z).rotate r=
      (P++ ([.one,.zero] ++F d)) ++ ([.free,.one,.zero,.free] ++R) :=by
    rw [hs];simp [List.append_assoc]
  have base: ((r+ (P++ ([Sym.one,.zero] ++F d)).length:ℕ) :Fin n) =k-1:=by
    have e: (P++ ([Sym.one,.zero] ++F d)).length=P.length+ (d+2) :=by
      simp [F] <;>omega
    rw [e,←add_assoc,Nat.cast_add,h0,zero_add,hk];push_cast;ring
  have rq:=fun (i:ℕ) (hi:i< ([Sym.free,.one,.zero,.free] ++R).length) =>
    j0 z r _ _ aW i hi
  simp only [base] at rq
  have zm:bh z (k-1) = .free:=by simpa using rq 0 (by simp)
  have z0:bh z k= .one:=by
    have:=rq 1 (by simp)
    rw [show k-1+ ((1:ℕ) :Fin n) =k by push_cast;ring] at this
    simpa using this
  have z1:bh z (k+1) = .zero:=by
    have:=rq 2 (by simp)
    rw [show k-1+ ((2:ℕ) :Fin n) =k+1 by push_cast;ring] at this
    simpa using this
  have z2:bh z (k+2) = .free:=by
    have:=rq 3 (by simp)
    rw [show k-1+ ((3:ℕ) :Fin n) =k+2 by push_cast;ring] at this
    simpa using this
  have J3:k∈z:=fv z0
  have uD:k+1∉z:= (gp z1).1
  have HK:k+2∉z∧k+2∉fac z:=er z2
  have Jn:k-1∉z∧k-1∉fac z:=er zm
  have Bk:av z 1 k:=gD z jB k Jn.1 Jn.2 J3 uD
  obtain ⟨Pt,Pu,Pv,Mp,-⟩ :=hS
  have B0:= (k0 z jB 0 Pt Pu Pv Mp).2
  have nk: ∀i:ℕ,i<3→ ∀j:ℕ,j<3→ (i:Fin n) ≠k+ (j:Fin n) :=by
    intro i hi j hj;rw [kv];exact vC i (d+3+j) (by omega) (by omega) (by omega)
  have SI: (0:Fin n) ≠k:=by simpa using nk 0 (by omega) 0 (by omega)
  have SJ:s=k:=by
    by_contra ax
    have:=n3 z jB 0 k s B0 Bk z7.1 SI (Ne.symm pM) (Ne.symm ax)
    omega
  subst SJ
  have QG:uC=sw k z:=by
    rcases hP with ⟨-,-,-,-,h⟩ | ⟨h,-⟩ | ⟨-,-,h,-⟩
    ·exact h
    ·exact (h J3).elim
    ·exact (HK.1 h).elim
  subst QG
  have oX:2* (sw k z).card<n:=by rw [gn];exact jB
  have hf:=i4 z jB nG k J3 uD HK.1 HK.2
  have eQ:k+1+1=k+2:=by ring
  have Mr: ∀i:ℕ,i<3→ ((i:Fin n) ∈sw k z↔ (i:Fin n) ∈z) ∧
      ((i:Fin n) ∈fac (sw k z) ↔ (i:Fin n) ∈fac z) :=by
    intro i hi
    have a:=nk i hi 0 (by omega)
    have b:=nk i hi 1 (by omega)
    have c:=nk i hi 2 (by omega)
    simp only [Nat.cast_zero,add_zero,Nat.cast_one,Nat.cast_ofNat] at a b c
    rw [hf,db,db,eQ,Equiv.swap_apply_of_ne_of_ne a b,
      Equiv.swap_apply_of_ne_of_ne b c]
    simp
  have f0:=Mr 0 (by omega)
  have f1:=Mr 1 (by omega)
  have f2:=Mr 2 (by omega)
  simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at f0 f1 f2
  have QI:= (k0 (sw k z) oX 0 (f0.1.mpr Pt) (by rw [zero_add,f1.1];simpa using Pu)
    (by rw [zero_add,f2.1];simpa using Pv) (by rw [zero_add,f2.2];simpa using Mp)).2
  obtain ⟨n0,n1,n2⟩ :=sW z jB nG k J3 uD HK.1 HK.2
  have QJ:=gD (sw k z) oX (k+1)
    (by rw [add_sub_cancel_right];exact (er n0).1)
    (by rw [add_sub_cancel_right];exact (er n0).2) (fv n1)
    (by rw [eQ];exact (gp n2).1)
  have JV: (0:Fin n) ≠k+1:=by simpa using nk 0 (by omega) 1 (by omega)
  have only: ∀b,av (sw k z) 1 b→b=0∨b=k+1:=by
    intro b hb
    by_contra ax
    push Not at ax
    have:=n3 (sw k z) oX 0 (k+1) b QI QJ hb JV (Ne.symm ax.1) (Ne.symm ax.2)
    omega
  obtain ⟨hL,De,-⟩ :=hT
  have dL:L≠L+2:=by simpa using fe nG L 0 2 (by omega) (by omega) (by omega)
  rcases only L hL with rfl | rfl<;>rcases only _ De with h | h
  ·exact (dL h.symm).elim
  · exfalso
    have h2: ((2:ℕ) :Fin n) = ((d+3+1:ℕ) :Fin n) :=by rw [←kv];simpa using h
    exact vC 2 (d+3+1) (by omega) (by omega) (by omega) h2
  · rw [show k+1+2=k+ ((3:ℕ) :Fin n) by push_cast;ring,kv] at h
    have hv:=congrArg Fin.val h
    rw [Fin.val_natCast,Fin.val_zero] at hv
    rcases Nat.lt_or_ge (d+3+3) n with hl | hl
    ·rw [Nat.mod_eq_of_lt hl] at hv;omega
    ·omega
  ·exact (dL h.symm).elim
end aa.eP
namespace aa.eP
open ag ak aa.aY aa.Part aa.al aa.Final Finset Fin.CommRing
variable {n:ℕ} [NeZero n]
def EV (z:Finset (Fin n)) :Prop:=
  ∃r u c t,kJ 0 z r u 1 c [true,false] t
theorem F3 (A:List ℕ) : ¬fx A A:=List.lt_irrefl A
theorem Af {A B C:List ℕ} (h1:fx A B) (h2:fx B C) :fx A C:=
  List.lt_trans h1 h2
theorem qz {k:ℕ} {A B:List ℕ} (h:rQ k A B) :fx A B:=by
  obtain ⟨r,-,h1,h2⟩ :=h
  exact Af h1 h2
theorem I3 {k:ℕ} {A P B:List ℕ} (hs:Succ k A P) (hg:rQ k A B) :fx P B:=by
  obtain ⟨r,hr,h1,h2⟩ :=hg
  have SN:fx P B∨P=B∨fx B P:=by
    rcases lt_trichotomy P B with h | h | h<;>simp_all [fx]
  rcases SN with h | rfl | h
  ·exact h
  ·exact (hs.2 r hr ⟨h1,h2⟩).elim
  ·exact (hs.2 r hr ⟨h1,Af h2 h⟩).elim
theorem k3 (z:Finset (Fin n)) (hn:2*z.card+3≤n) (aH:0<z.card)
    (hv:v1 z=1) (P0:List ℕ)
    (hP:aS z=P0∨ (Succ z.card (aS z) P0∧fy z)) (hW:aS z≠P0→ ¬EV z)
    (hz:bd 1 0 z∨bd 5 0 z∨bd 6 0 z∨bd 7 0 z∨bd 8 0 z) :x9 0 P0 z:=by
  have q8:vv z 1=1:=by
    rw [gw z (by omega) (Finset.card_pos.mp aH)];exact hv
  have hV:aS z≠P0→fy z:=fun ax=>by
    rcases hP with h | ⟨-,h⟩
    ·exact (ax h).elim
    ·exact h
  have fin: ∀w:Finset (Fin n),fx (aS z) (aS w) → (aS z≠P0→ rQ z.card (aS z) (aS w)) →
      fx P0 (aS w) :=by
    intro w h1 h2
    rcases hP with h | ⟨hs,-⟩
    ·exact h▸h1
    ·exact I3 hs (h2 (fun h=>F3 _ (h▸hs.1)))
  rcases hz with h | h | h | h | h
  · obtain ⟨w,hw⟩ :=gO 1 false 0 z hn h
    refine ⟨1,Or.inl rfl,w,hw,?_⟩
    obtain ⟨r,u,hx,hy⟩ :=hw
    have hp:=Nn 0 z w hn r u hx hy
    exact fin w hp.1 (fun ax=>hp.2 (hV ax))
  · obtain ⟨w,hw⟩ :=gO 5 false 0 z hn h
    refine ⟨5,by omega,w,hw,?_⟩
    obtain ⟨r,u,a,c,w',t,hx,hy⟩ :=hw
    have hp:=Jv 0 z w hn r u a c w' t hx hy
    refine fin w hp.1 (fun ax=>hp.2 ⟨by have:=hx.2.2.2.2.2.2.2.1;omega,hV ax,?_⟩)
    rintro rfl
    have ha:a=1:=by have:=hx.2.2.2.2.2.2.2.1;omega
    subst ha
    exact hW ax ⟨r,u,c,t,hx⟩
  · obtain ⟨w,hw⟩ :=gO 6 false 0 z hn h
    exact ⟨6,by omega,w,hw,fin w (qz (mc 6 (by omega) 0 z w hn hw))
      (fun _=>mc 6 (by omega) 0 z w hn hw)⟩
  · obtain ⟨w,hw⟩ :=gO 7 false 0 z hn h
    exact ⟨7,by omega,w,hw,fin w (qz (mc 7 (by omega) 0 z w hn hw))
      (fun _=>mc 7 (by omega) 0 z w hn hw)⟩
  · obtain ⟨w,hw⟩ :=gO 8 false 0 z hn h
    exact ⟨8,by omega,w,hw,fin w (qz (mc 8 (by omega) 0 z w hn hw))
      (fun _=>mc 8 (by omega) 0 z w hn hw)⟩
theorem yh (z:Finset (Fin n)) (hn:2*z.card+3≤n) (h:bd 1 0 z) :
    ¬EV z:=by
  rintro ⟨r,u,c,t,h5⟩
  have:=aa.cf.uo 1 5 0 z hn h ⟨r,u,1,c, [true,false],t,h5⟩
  omega
theorem I4 (z:Finset (Fin n)) (hn:2*z.card+3≤n) (hS:S1 z (sw 0 z) 0)
    (hz:bd 9 0 z∨EV z) :2≤cV z:=by
  have jB:2*z.card<n:=by omega
  obtain ⟨h0,h1,h2,jf,-⟩ :=hS
  have EW:= (k0 z jB 0 h0 h1 h2 jf).2
  have fin: ∀r m k:ℕ,∀A B:List Sym,(sym z).rotate r=A++ ([.free,.one,.zero] ++B) →
      ((r+m:ℕ) :Fin n) =0→m+ (k-1) =A.length→1≤k→k<n→2≤cV z:=by
    intro r m k A B hs hm hk uD gg
    have g0:=jG z r m A _ hs hm (k-1) 0 (by omega) (by simp)
    have g1:=jG z r m A _ hs hm k 1 (by omega) (by simp)
    have g2:=jG z r m A _ hs hm (k+1) 2 (by omega) (by simp)
    simp only [List.cons_append,List.getElem_cons_zero,List.getElem_cons_succ] at g0 g1 g2
    have ek: ((k-1:ℕ) :Fin n) = (k:Fin n) -1:=by
      rw [Nat.cast_sub uD];simp
    rw [ek] at g0
    push_cast at g2
    have hb:=gD z jB (k:Fin n) (er g0).1 (er g0).2
      (fv g1) (gp g2).1
    refine lG z jB 0 (k:Fin n) EW hb (fun h=> ?_)
    have:=congrArg Fin.val h
    rw [Fin.val_zero,Fin.val_natCast,Nat.mod_eq_of_lt gg] at this
    omega
  have hlen: ∀r:ℕ,((sym z).rotate r).length=n:=fun r=>by simp
  rcases hz with ⟨r,u,c,e,hr,hu,hs,⟨j,nC,oI,p3⟩,-,-⟩ | ⟨r,u,c,t,hr,hu,-,hs,
    ⟨j,nC,oI,p3⟩,-⟩
  · have hj:j=u.length:=by omega
    subst hj
    have aW: (sym z).rotate r= (dk u++ [.one,.zero] ++F c++ [.free,.free]) ++
        ([.free,.one,.zero] ++ (F e++ [.free])) :=by
      rw [hs];simp only [show F 3= [.free,.free,.free] from rfl,List.append_assoc,
        List.cons_append,List.nil_append]
    have hl:=hlen r
    rw [aW] at hl
    simp [F] at hl
    exact fin r u.length (5+c) _ _ aW p3 (by simp [F,dk];omega) (by omega) (by simp [dk] at hl;omega)
  · have hj:j=u.length:=by omega
    subst hj
    have aW: (sym z).rotate r= (dk u++ [.one,.zero] ++F c) ++
        ([.free,.one,.zero] ++ ([.free] ++t)) :=by
      rw [hs];simp only [O,Z,Nat.sub_self,List.replicate_zero,List.append_nil,
        show dk [true,false] = [.one,.zero] from rfl,List.append_assoc,List.cons_append,
        List.nil_append]
    have hl:=hlen r
    rw [aW] at hl
    simp [F] at hl
    exact fin r u.length (3+c) _ _ aW p3 (by simp [F,dk];omega) (by omega) (by simp [dk] at hl;omega)
theorem vd (hN:mh) (z uC:Finset (Fin n)) (hn:2*z.card+3≤n)
    (hz:bd 9 0 z∨EV z) (hV:fy z) (hS:S1 z (sw 0 z) 0) (s:Fin n) (hs:s≠0)
    (z7:Rm z s) (hP:mY z uC s) (EU:cV z=2) (hc:cV uC=2)
    (fC:uC.card=z.card) (L:Fin n) (hT:kF uC L) :False:=by
  have jB:2*z.card<n:=by omega
  rcases hz with ⟨r,u,c,e,hr,hu,SO,⟨j,nC,oI,p3⟩,-,-⟩ |
    ⟨r,u,c,t,hr,hu,-,pX,⟨j,nC,oI,p3⟩,-⟩
  · have hj:j=u.length:=by omega
    subst hj
    have aW: (sym z).rotate r=
        dk u++ ([.one,.zero] ++F (c+2) ++ [.free,.one,.zero,.free] ++F e) :=by
      rw [SO]
      simp only [F,List.replicate_add,List.append_assoc]
      simp [List.replicate_succ']
      rw [←List.replicate_succ',List.replicate_succ]
    have h:=uB z uC jB r (dk u) (F e) (c+2) aW (by simpa [b8] using p3)
      hS s hs z7 hP EU hc L hT
    simp only [b8] at h
    exact hu.2 (List.length_eq_zero_iff.mp (by omega))
  · have hj:j=u.length:=by omega
    subst hj
    have aW: (sym z).rotate r=
        dk u++ ([.one,.zero] ++F c++ [.free,.one,.zero,.free] ++t) :=by
      rw [pX];simp [O,Z,dk]
    have h:=uB z uC jB r (dk u) t c aW (by simpa [b8] using p3)
      hS s hs z7 hP EU hc L hT
    simp only [b8] at h
    have B8:u= [] :=List.length_eq_zero_iff.mp (by omega)
    have kO:t= [] :=List.length_eq_zero_iff.mp (by omega)
    subst B8 kO
    have hg:aU ([Sym.one,.zero] ++F c++ [.free,.one,.zero,.free]) :=
      af _ _ (af _ _ fa (cw c)) ((cF _).mpr
        (af _ _ fa aM))
    have FH: (sym z).rotate r= [Sym.one,.zero] ++F c++ [.free,.one,.zero,.free] :=by
      simpa using aW
    have hQ: ∀s,Q s (aa.word z) = (1-s) + (1-s) :=fun s=>by
      rw [cN z r _ FH hg (by simp) s]
      simp
    have h3:=hV.1
    have:bm z=Q 0 (aa.word z) -Q 1 (aa.word z) :=rfl
    rw [hQ,hQ] at this
    omega
theorem ri (z:Finset (Fin n)) (hn:2*z.card+3≤n) (hv:v1 z=1)
    (hS:S1 z (sw 0 z) 0) (hz:bd 4 0 z∨bd 9 0 z) (hc:cV (sw 0 z) =2) (L:Fin n)
    (hT:kF (sw 0 z) L) :False:=by
  have jB:2*z.card<n:=by omega
  have aH:0<z.card:=Finset.card_pos.mpr ⟨0,hS.1⟩
  have nG:5≤n:=by omega
  have q8:vv z 1=1:=by
    rw [gw z jB ⟨0,hS.1⟩];exact hv
  have h3:bh z ((3:ℕ) :Fin n) = .free:=by
    rcases hz with ⟨r,a,c,t,hr,-,hs,⟨j,nC,oI,p3⟩,-,dW,-,-⟩ |
      ⟨r,u,c,e,hr,hu,hs,⟨j,nC,oI,p3⟩,-,-⟩
    · have ha:a=1:=by omega
      subst ha
      have hj:j=0:=by omega
      subst hj
      have aW: (sym z).rotate r= [.one,.zero,.free] ++ ([.free,.free] ++F c++t) :=by
        rw [hs];simp only [O,Z,Nat.sub_self,List.replicate_zero,List.append_nil,
          show F 3= [.free,.free,.free] from rfl,List.append_assoc,List.cons_append,
          List.nil_append]
      have:=jG z r 0 _ _ aW p3 3 0 (by simp) (by simp)
      simpa using this
    · have hj:j=u.length:=by omega
      subst hj
      have hF:F c++F 3= [.free,.free] ++F (c+1) :=by
        simp only [F,←List.replicate_add]
        rw [show c+3=2+ (c+1) by omega,List.replicate_add];rfl
      have aW: (sym z).rotate r= (dk u++ [.one,.zero,.free]) ++
          ([.free] ++F (c+1) ++ [.one,.zero] ++F e++ [.free]) :=by
        rw [hs]
        simp only [List.append_assoc]
        rw [←List.append_assoc (F c) (F 3),hF]
        simp
      have:=jG z r u.length _ _ aW p3 3 0 (by simp [dk]) (by simp)
      simpa using this
  have zT:=er h3
  simp only [Nat.cast_ofNat] at zT
  obtain ⟨a0,HC,a3,JY,z4⟩ :=Bf z jB nG hS zT.1 zT.2
  obtain ⟨SP,SR,EP⟩ :=hT
  have gB:2* (sw 0 z).card<n:=by rw [gn];exact jB
  have nL:L≠1:=by
    rintro rfl
    rw [show (1:Fin n) +2=3 by ring] at EP
    rcases EP with ⟨-,-,h,-⟩ | ⟨-,-,h,-⟩
    ·exact a3 h
    ·exact JY h
  have nR:L+2≠1:=by
    intro h
    have e:L+1=0:=by rw [show L+1=L+2-1 by ring,h];ring
    rw [e] at EP
    rcases EP with ⟨-,h,-,-⟩ | ⟨-,h,-,-⟩
    ·exact HC h
    ·exact a0 h
  have:=n3 (sw 0 z) gB L (L+2) 1 SP SR z4
    (by simpa using fe nG L 0 2 (by omega) (by omega) (by omega)) nL nR
  omega
end aa.eP
namespace aa.eP
open ag ak aa.aY aa.Part aa.al aa.Final Finset Fin.CommRing
theorem J4 (hN:mh) :O3:=by
  intro n _ x y hn h
  obtain ⟨ld,hk,hv,hψ,d9,-,q,hR,hS,hT,Pw,SS,SU⟩ :=HI hN x y hn h
  have hy:2*y.card<n:=by omega
  obtain ⟨t,-,uE⟩ :=C8 hN y (sw q y) hy (by omega) (by omega) hv q hR hS 0
  obtain ⟨L,hL⟩ :=z9 hN (sw q y) (by omega) (by omega) (by omega) SU (by omega) (q+1) hT t
  obtain ⟨EU,EX,-,vD,I5,-,-⟩ :=oW y hy t
  obtain ⟨-,-,I6,-,-,-,-⟩ :=oW (sw q y) (by omega) t
  have gB:fac^[t] (sw q y) =sw 0 (fac^[t] y) :=uE.2.2.2.2
  rw [gB] at hL I6
  have p6:2* (fac^[t] y).card+3≤n:=by omega
  have hb:aS (fac^[t] y) =aS x:=EX.trans hψ
  have hG:=fun hz=>k3 _ p6 (by omega) (vD.trans hv) (aS x) (Or.inl hb) (fun h=> (h hb).elim) hz
  refine ⟨t,?_⟩
  rcases Aa _ _ p6 (by omega) (vD.trans hv) (I5▸d9) uE with ⟨h4,-⟩ | h5 | h6 | h7 | h8 | h9
  ·exact (ri _ p6 (vD.trans hv) (gB▸uE) (Or.inl h4) (I6.trans Pw) L hL).elim
  ·exact hG (Or.inr (Or.inl h5))
  ·exact hG (Or.inr (Or.inr (Or.inl h6)))
  ·exact hG (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  ·exact hG (Or.inr (Or.inr (Or.inr (Or.inr h8))))
  ·exact (ri _ p6 (vD.trans hv) (gB▸uE) (Or.inr h9) (I6.trans Pw) L hL).elim
theorem Oh (hN:mh) (C2:O3) :O2:=by
  intro n _ i x y y' hn hi h h'
  obtain ⟨ld,uA,hk,hv,nB,ET,d9,q,hR,hS,F4⟩ :=F2 hN i hi x y y' hn h h'
  have hy:2*y.card<n:=by omega
  have di:2*y'.card<n:=by omega
  obtain ⟨t,-,uE⟩ :=C8 hN y y' hy (by omega) (by omega) hv q hR hS 0
  obtain ⟨EU,EX,QK,vD,I5,Px,-⟩ :=oW y hy t
  obtain ⟨QL,Ms,-,QM,-,QN,-⟩ :=oW y' di t
  have gB:fac^[t] y' =sw 0 (fac^[t] y) :=uE.2.2.2.2
  have p6:2* (fac^[t] y).card+3≤n:=by omega
  have Mt:2* (fac^[t] y').card+3≤n:=by omega
  have hex:aS y≠aS x→ ¬ (bd 9 0 (fac^[t] y) ∨EV (fac^[t] y)) :=by
    intro ax hz
    rcases F4 with he | ⟨-,SV,-,h1 | ⟨h2,Mk,Ml,Mm,EY,SW,SX,QO⟩⟩
    ·exact ax he
    · have:=I4 _ p6 (gB▸uE) hz
      omega
    · obtain ⟨s,z7,JX⟩ :=IT hN y (sw (q-3) y) hy (by omega) (by omega) hv (q-3)
        Mk Ml t
      obtain ⟨L,hL⟩ :=z9 hN (sw (q-3) y) (by omega) (by omega) (by omega) SX (by omega) (q-2)
        Mm t
      obtain ⟨Uw,-,QP,-,-,-,-⟩ :=oW (sw (q-3) y) (by omega) t
      have pM:s≠0:=by
        rintro rfl
        have h1:fac^[t] (sw (q-3) y) =sw 0 (fac^[t] y) :=by
          rcases JX with hP | hP | hP
          ·exact hP.2.2.2.2
          ·exact (hP.1 uE.1).elim
          ·exact (uE.2.2.1 hP.2.2.1).elim
        exact QO (C5 (by omega) di t (h1.trans gB.symm))
      exact vd hN _ _ p6 hz (Px.mpr SV) (gB▸uE) s pM z7 JX (QK.trans h2)
        (QP.trans EY) (by omega) L hL
  have hP:aS (fac^[t] y) =aS x∨
      (Succ (fac^[t] y).card (aS (fac^[t] y)) (aS x) ∧fy (fac^[t] y)) :=by
    rcases F4 with he | ⟨hs,hV,-,-⟩
    ·exact Or.inl (EX.trans he)
    ·rw [EX,EU,ld];exact Or.inr ⟨hs,Px.mpr hV⟩
  have hW:aS (fac^[t] y) ≠aS x→ ¬EV (fac^[t] y) :=fun ax hw=>
    hex (by rwa [←EX]) (Or.inr hw)
  rcases Aa _ _ p6 (by omega) (vD.trans hv) (I5▸d9) uE with ⟨h4,h1⟩ | h5 | h6 | h7 | h8 | h9
  ·
    right
    refine ⟨t,Or.inl (k3 _ Mt (by omega) (QM.trans nB) (aS x) ?_ ?_ (Or.inl h1))⟩
    · rcases F4 with he | ⟨hs,hV,zF,-⟩
      ·exact Or.inl (Ms.trans (ET.trans he))
      · rw [Ms,ET,QL,uA]
        exact Or.inr ⟨hs,QN.mpr zF⟩
    ·exact fun _=>yh _ Mt h1
  all_goals left;refine ⟨t,?_⟩
  ·exact Or.inl (k3 _ p6 (by omega) (vD.trans hv) _ hP hW (Or.inr (Or.inl h5)))
  ·exact Or.inl (k3 _ p6 (by omega) (vD.trans hv) _ hP hW (Or.inr (Or.inr (Or.inl h6))))
  ·exact Or.inl (k3 _ p6 (by omega) (vD.trans hv) _ hP hW (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
  ·exact Or.inl (k3 _ p6 (by omega) (vD.trans hv) _ hP hW (Or.inr (Or.inr (Or.inr (Or.inr h8)))))
  ·
    by_cases he:aS y=aS x
    · obtain ⟨w,hw⟩ :=gO 9 false 0 _ p6 h9
      obtain ⟨t',mF⟩ :=C2 n _ w p6 hw
      exact Or.inr ⟨w,hw,t',by rwa [EX,he] at mF⟩
    ·exact (hex he (Or.inl h9)).elim
theorem Mu (hN:mh) :O2∧O3:= ⟨Oh hN (J4 hN),J4 hN⟩
end aa.eP
namespace aa.cT
open ak ag Fin.CommRing
variable {n:ℕ} [NeZero n]
def nu (x:Finset (Fin n)) :ℕ:=Q 0 (word x) -Q 1 (word x)
def v1 (x:Finset (Fin n)) :ℕ:=
  ((List.range n).filter fun s=>decide (Q s (word x) -Q (s+1) (word x) =nu x)).length
def fJ (p:Fin n) (a:ℕ) (z:Finset (Fin n)) :Prop:=
  ∃ st:Fin n,(∀j<a,st+ (j:Fin n) ∈z) ∧ (∀j<a,st+ ((a+j:ℕ) :Fin n) ∉z) ∧
    st+ ((2*a:ℕ) :Fin n) ∉z∧st+ ((2*a:ℕ) :Fin n) ∉fac z∧
    ∃j<a,p=st+ (((if a % 2=0 then a else 0) +j:ℕ) :Fin n)
theorem ff (x:Finset (Fin n)) (hx:2*x.card<n) (t:ℕ) :
    (fac^[t] x).card=x.card:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [Function.iterate_succ_apply',c0 _ (by omega),ih]
theorem nj (x:Finset (Fin n)) (hx:2*x.card<n) (s t:ℕ) :
    Q s (word (fac^[t] x)) =Q s (word x) :=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [Function.iterate_succ_apply',iG _ (by rw [ff x hx];exact hx),ih]
theorem rj (x:Finset (Fin n)) (hx:2*x.card<n) (t:ℕ) :
    nu (fac^[t] x) =nu x:=by
  simp only [nu,nj x hx]
theorem rk (x:Finset (Fin n)) (hx:2*x.card<n) (t:ℕ) :
    v1 (fac^[t] x) =v1 x:=by
  simp only [v1,nj x hx,rj x hx]
theorem iV (x:Finset (Fin n)) :0<v1 x:=by
  have eD:0∈ (List.range n).filter
      (fun s=>decide (Q s (word x) -Q (s+1) (word x) =nu x)) :=by
    simp [nu,NeZero.pos n]
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem eD)
def bn (a:ℕ) (st:Fin n) (z:Finset (Fin n)) :Prop:=
  (∀j<a,st+ (j:Fin n) ∈z) ∧
  (∀j<a,st+ ((a+j:ℕ) :Fin n) ∉z) ∧
  st+ ((2*a:ℕ) :Fin n) ∉z∧st+ ((2*a:ℕ) :Fin n) ∉fac z
theorem F5 (p:Fin n) (a:ℕ) (z:Finset (Fin n)) :
    fJ p a z↔ ∃st,bn a st z∧
      ∃j<a,p=st+ (((if a % 2=0 then a else 0) +j:ℕ) :Fin n) :=by
  simp only [fJ,bn,and_assoc]
theorem iu (a:ℕ) (ha:0<a) (st p:Fin n) (offset:ℕ) :
    ∃r>0,∃j<a,p=st+ ((r*a:ℕ) :Fin n) + ((offset+j:ℕ) :Fin n) :=by
  let q:Fin n:=p-st- (offset:Fin n)
  refine ⟨q.val/a+n,Nat.add_pos_right _ (NeZero.pos n),q.val % a,
    Nat.mod_lt _ ha,?_⟩
  have hdiv:=Nat.div_add_mod q.val a
  have heq: (q.val/a+n) *a+ (offset+q.val % a) =q.val+n*a+offset:=by
    nlinarith
  rw [add_assoc,←Nat.cast_add,heq]
  simp only [Nat.cast_add,Nat.cast_mul,Fin.natCast_self,zero_mul,add_zero,
    Fin.cast_val_eq_self]
  dsimp [q]
  abel
theorem oY (x:Finset (Fin n)) (a:ℕ) (ha:0<a)
    (st:Fin n)
    (p7: ∀r:ℕ,0<r→ ∃t,bn a
      (st+ ((r*a:ℕ) :Fin n)) (fac^[t] x)) (p:Fin n) :
    ∃t,fJ p a (fac^[t] x) :=by
  obtain ⟨r,hr,j,hj,hp⟩ :=iu a ha st p
    (if a % 2=0 then a else 0)
  obtain ⟨t,ht⟩ :=p7 r hr
  exact ⟨t,(F5 p a _).mpr ⟨_,ht,j,hj,hp⟩⟩
theorem n4 (c:ℕ→ℕ) (hzero:c 0=0)
    (cx: ∀t,c (t+1) =c t∨c (t+1) =c t+1)
    (sm: ∀r,∃t,r≤c t) (r:ℕ) (hr:0<r) :
    ∃t,c (t+1) =r∧c (t+1) =c t+1:=by
  let t:=Nat.find (sm r)
  have ht:r≤c t:=Nat.find_spec (sm r)
  have TO:0<t:=by
    by_contra h
    have:t=0:=by omega
    rw [this,hzero] at ht
    omega
  have r6: ¬r≤c (t-1) :=Nat.find_min (sm r) (by omega)
  have hs:=cx (t-1)
  have he:t-1+1=t:=by omega
  rw [he] at hs
  refine ⟨t-1,?_,?_⟩ <;>rw [he] <;>omega
def fX (x:Finset (Fin n)) (a:ℕ) :Prop:=
  ∃ st:Fin n,∃c:ℕ→ℕ,
    c 0=0∧
    (∀t,c (t+1) =c t∨c (t+1) =c t+1) ∧
    (∀r,∃t,r≤c t) ∧
    ∀ t,c (t+1) =c t+1→
      bn a (st+ ((c (t+1) *a:ℕ) :Fin n)) (fac^[t+1] x)
theorem eT (x:Finset (Fin n))
    (Mw:fX x (v1 x)) (p:Fin n) :
    ∃t,fJ p (v1 x) (fac^[t] x) :=by
  obtain ⟨st,c,hzero,cx,hu,ho⟩ :=Mw
  apply oY x (v1 x) (iV x) st ?_ p
  intro r hr
  obtain ⟨t,ht,lE⟩ :=n4 c hzero cx hu r hr
  refine ⟨t+1,?_⟩
  simpa only [ht] using ho t lE
end aa.cT
namespace aa.cT
open ak ag Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem vE (x:Finset (Fin n)) :Q 0 (word x) =x.card:=by
  classical
  simp only [Q,Function.iterate_zero,id_eq,word]
  rw [List.ofFn_eq_map,List.count_eq_countP,List.countP_map]
  simpa [Function.comp_def] using
    ((List.nodup_finRange n).card_eq_countP (P:=fun i=>i∈x)).symm
theorem sn (l:List Bool) (h:true∉l) :aX l=l:=by
  induction l with
  | nil=>simp
  | cons b l ih=>
    cases b
    ·simpa using congrArg (false:: ·) (ih (by simpa using h))
    ·simp at h
theorem tu (l:List Bool) (h:true∉l) :rc l=l:=by
  rw [jl l,sn l h]
  intro he
  exact h (List.mem_of_getLast? he)
theorem n5 (x:Finset (Fin n))
    (h:Q 1 (word x) =0) (s:ℕ) :Q (s+1) (word x) =0:=by
  have hzero: (rc (word x)).count true=0:=h
  have hf:=tu (rc (word x)) (List.count_eq_zero.mp hzero)
  have hi:rc^[s] (rc (word x)) =rc (word x) :=by
    induction s with
    | zero=>rfl
    | succ s ih=>rw [Function.iterate_succ_apply',ih,hf]
  simpa only [Q,Function.iterate_succ_apply,hi] using hzero
theorem pg (x:Finset (Fin n)) (hx:0<x.card)
    (h:Q 1 (word x) =0) :v1 x=1:=by
  have hn:nu x=x.card:=by simp [nu,vE,h]
  have he: ∀s,(Q s (word x) -Q (s+1) (word x) =nu x) ↔s=0:=by
    intro s
    cases s with
    | zero=>simp [nu]
    | succ s=>simp [n5 x h,hn,(Nat.ne_of_gt hx).symm]
  simp only [v1,he]
  rw [List.filter_eq]
  simp [List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr (NeZero.pos n))]
theorem qA (x:Finset (Fin n)) (hn:2≤n)
    (h:Q 1 (word x) =0) : ∀i∈x,i+1∉x:=by
  intro i hi lF
  let w:= (word x).rotate i.val
  have hlen:2≤w.length:=by simpa [w,word] using hn
  have lh:w[0]? =some true:=by
    simp [w,fQ,List.getElem?_ofFn,NeZero.pos n,hi]
  have EZ:w[1]? =some true:=by
    have he: (⟨1,show 1<n by omega⟩ :Fin n) =1:=by
      apply Fin.ext
      simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<n by omega)]
    simpa [w,fQ,List.getElem?_ofFn,show 1<n by omega,he] using lF
  have ij:Q 1 w=0:=by
    rw [←ct 1 (⟨i.val,rfl⟩ :word x ~r w)]
    exact h
  obtain ⟨u,hu⟩ : ∃u,w=true::true::u:=by
    cases hw:w with
    | nil=>simp [hw] at hlen
    | cons b l=>
      cases hl:l with
      | nil=>simp [hw,hl] at hlen
      | cons c l=>
        simp only [hw,hl,List.getElem?_cons_zero,Option.some.injEq] at lh
        simp only [hw,hl,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.some.injEq] at EZ
        exact ⟨l,by rw [lh,EZ]⟩
  rw [hu] at ij
  change (rc (true::true::u)).count true=0 at ij
  rw [jP _ (by simp),gq] at ij
  simp at ij
end aa.cT
namespace aa.cT
open ag ak aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
private theorem kl (xs:List ℕ) (ax:xs≠ [])
    (aH: ∀a∈xs,0<a) :
    xs.foldr (fun a b=>if b=0 then a else min a b) 0∈xs:=by
  induction xs with
  | nil=>contradiction
  | cons a xs ih=>
    by_cases he:xs= []
    ·subst xs;simp
    · have ht:=ih he (fun b hb=>aH b (by simp [hb]))
      have hp:=aH _ (List.mem_cons_of_mem a ht)
      rw [List.foldr_cons,if_neg (by omega)]
      rcases le_total a (xs.foldr (fun a b=>if b=0 then a else min a b) 0) with h | h
      ·rw [Nat.min_eq_left h];exact List.mem_cons_self
      ·rw [Nat.min_eq_right h];exact List.mem_cons_of_mem a ht
theorem wM (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) :aL x≠ [] :=by
  obtain ⟨p,hp⟩ :=Finset.card_pos.mp aH
  have hm:= (cM x hx).2 p |>.mpr (Or.inl hp)
  intro he
  simp [he] at hm
theorem sZ (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) : ∃g∈aL x,g.speed=qj x:=by
  have hn: (aL x).map dr.speed≠ [] :=by
    simpa using wM x hx aH
  have hp: ∀a∈ (aL x).map dr.speed,0<a:=by
    intro a ha
    obtain ⟨g,hg,rfl⟩ :=List.mem_map.mp ha
    exact (gu x hx g hg).2
  exact List.mem_map.mp (kl _ hn hp)
theorem ve (x:Finset (Fin n)) (hx:2*x.card<n)
    (g:dr n) (hg:g∈aL x) :g.speed≤n:=by
  have hd:= (List.nodup_flatMap.mp (cM x hx).1).1 g hg
  simpa only [dr.speed,Fintype.card_fin] using hd.of_append_left.length_le_card
theorem su (x:Finset (Fin n)) (hx:2*x.card<n) :
    (aL x).length=nu x:=by
  have hf: (aL x).filter (fun g=>decide (0<g.speed)) =aL x:=by
    apply List.filter_eq_self.mpr
    intro g hg
    exact decide_eq_true (gu x hx g hg).2
  simpa only [hf,nu] using dn x hx 0
private theorem gS (N m:ℕ) :
    ((List.range N).filter fun s=>decide (s< m)).length=min N m:=by
  induction N with
  | zero=>simp
  | succ N ih=>
    simp only [List.range_succ,List.filter_append,List.length_append,
      List.filter_cons,List.filter_nil]
    split_ifs<;>simp_all<;>omega
theorem yi (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) :v1 x=qj x:=by
  obtain ⟨g,hg,he⟩ :=sZ x hx aH
  have hbound:qj x≤n:=he▸ve x hx g hg
  have hh: ∀s,Q s (word x) -Q (s+1) (word x) =nu x↔s<qj x:=by
    intro s
    rw [←dn x hx s,←su x hx,
      List.length_filter_eq_length_iff]
    constructor
    · intro h
      have hs:=h g hg
      simpa only [decide_eq_true_eq,he] using hs
    · intro h q hq
      exact decide_eq_true (h.trans_le (uN x hx q hq))
  simp only [v1,hh]
  rw [gS,Nat.min_eq_right hbound]
def av (x:Finset (Fin n)) (a:ℕ) (st:Fin n) :Prop:=
  ∃ g∈aL x,g.speed=a∧
    g.A= (List.range a).map (fun j:ℕ=>st+ (j:Fin n)) ∧
    g.B= (List.range a).map (fun j=>st+ ((a+j:ℕ) :Fin n))
def bK (x:Finset (Fin n)) (a:ℕ) (st:Fin n) :Prop:=
  av x a st∧ ¬av x a (st+ ((2*a:ℕ) :Fin n))
theorem av.matched {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (hs:av x a st) (hx:2*x.card<n) (j:ℕ) (hj:j<2*a) :
    st+ (j:Fin n) ∈x∨st+ (j:Fin n) ∈fac x:=by
  obtain ⟨g,hg,_,hA,hB⟩ :=hs
  apply (cM x hx).2 _ |>.mp
  apply List.mem_flatMap.mpr
  refine ⟨g,hg,?_⟩
  by_cases gX:j<a
  · apply List.mem_append_left
    rw [hA]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr gX,rfl⟩
  · apply List.mem_append_right
    rw [hB]
    refine List.mem_map.mpr ⟨j-a,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_cancel' (by omega:a≤j)]
theorem wN (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) : ∃st,av x (v1 x) st:=by
  obtain ⟨g,hg,he⟩ :=sZ x hx aH
  obtain ⟨st,hA,hB⟩ :=sK x hx g hg he
  have hv:g.speed=v1 x:=he.trans (yi x hx aH).symm
  refine ⟨st,g,hg,hv,?_,?_⟩
  · change g.A= ((List.range g.speed).flatMap (fun j:ℕ=> [(j:Fin n)])).map
      (fun j=>st+j) at hA
    simpa only [hv,←List.map_eq_flatMap,List.map_map,Function.comp_def] using hA
  ·simpa only [hv] using hB
theorem sx (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) : ∃st,bK x (v1 x) st:=by
  classical
  obtain ⟨st,hs⟩ :=wN x hx aH
  let a:=v1 x
  have ha:0<a:=iV x
  by_contra h
  have lF: ∀q,av x a q→av x a (q+ ((2*a:ℕ) :Fin n)) :=by
    intro q hq
    by_contra hn
    exact h ⟨q,hq,hn⟩
  have fL: ∀r:ℕ,av x a (st+ ((r* (2*a) :ℕ) :Fin n)) :=by
    intro r
    induction r with
    | zero=>simpa using hs
    | succ r ih=>simpa only [Nat.succ_mul,Nat.cast_add,add_assoc] using lF _ ih
  obtain ⟨p,hp,Cz⟩ :=aa.cI x hx
  obtain ⟨r,_,j,hj,he⟩ :=iu (2*a) (by omega) st p 0
  have hm:= (fL r).matched hx j hj
  simp only [zero_add] at he
  rw [←he] at hm
  exact hm.elim hp Cz
end aa.cT
namespace aa.cT
open ag
variable {n:ℕ} [NeZero n]
theorem kj (x:Finset (Fin n)) (hx:2*x.card<n) :
    ∃T:ℕ,0<T∧T≤2^n∧fac^[T] x=x:=by
  classical
  let S:= {z:Finset (Fin n) //z.card=x.card}
  let f:S→S:=fun z=> ⟨fac z.val,
    (c0 _ (by rw [z.property];exact hx)).trans z.property⟩
  let y:S:= ⟨x,rfl⟩
  have hi:Function.Injective f:=by
    intro z w h
    apply Subtype.ext
    exact qF (by rw [z.property];exact hx) (by rw [w.property];exact hx)
      (congrArg Subtype.val h)
  have Gh: ∀t,(f^[t] y).val=fac^[t] x:=by
    intro t
    induction t with
    | zero=>rfl
    | succ t ih=>
      simp only [Function.iterate_succ_apply']
      change fac ((f^[t] y).val) =fac (fac^[t] x)
      rw [ih]
  have hp:=hi.mem_periodicPts y
  let T:=Function.minimalPeriod f y
  refine ⟨T,Function.minimalPeriod_pos_of_mem_periodicPts hp,?_,?_⟩
  · calc
      T≤Fintype.card S:=Function.minimalPeriod_le_card
      _ ≤Fintype.card (Finset (Fin n)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _=2^n:=by simp
  · have he:=congrArg Subtype.val (Function.iterate_minimalPeriod (f:=f) (x:=y))
    simpa only [Gh] using he
end aa.cT
namespace aa.cT
open ag Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem f6 (x:Finset (Fin n)) (p:Fin n)
    (hp:p∈x) (hq:p+1∉x) :p+1∈fac x:=by
  have hr:ret x p=2:=by
    apply fP x p 2 (by omega)
    · rw [show (2:ℕ) =0+1+1 from rfl,bC,bC,ch]
      simp [dh,hp,hq]
    · intro t ht j5
      have:t=1:=by omega
      subst t
      simp [lX x p hp]
  exact Finset.mem_image.mpr ⟨p,hp,by simp [cZ,hr]⟩
theorem f7 (P:ℕ→Fin n→Prop) (T:ℕ) (hT:0<T)
    (rf: ∀t p,P (t+T) p↔P t p)
    (fN: ∀t p,P t p→ ¬P (t+1) p)
    (oU: ∀t p,P t p→ ¬P t (p+1) →P (t+1) (p+1))
    (p:Fin n) (hp: ∀t,P t p∨P (t+1) p) :
    ∀t,P t (p+1) ∨P (t+1) (p+1) :=by
  intro t
  by_contra h
  push Not at h
  have kV: ¬P t p:=fun ht=>h.2 (oU t p ht h.1)
  have kX:P (t+1) p:= (hp t).resolve_left kV
  have uv: ∀s,P s p→ ¬P s (p+1) →
      P (s+2) p∧ ¬P (s+2) (p+1) :=by
    intro s hs hq
    have hn:=fN s p hs
    have lF:= (hp (s+1)).resolve_left hn
    have LY:=oU s p hs hq
    exact ⟨by simpa [Nat.add_assoc] using lF,
      by simpa [Nat.add_assoc] using fN (s+1) (p+1) LY⟩
  have fL: ∀m,P (t+1+2*m) p∧ ¬P (t+1+2*m) (p+1) :=by
    intro m
    induction m with
    | zero=>simpa using And.intro kX h.2
    | succ m ih=>
      have he:t+1+2* (m+1) = (t+1+2*m) +2:=by omega
      rw [he]
      exact uv _ ih.1 ih.2
  have hm:=fL (T-1)
  have hlast:=oU (t+1+2* (T-1)) p hm.1 hm.2
  have he:t+1+2* (T-1) +1= (t+T) +T:=by omega
  rw [he] at hlast
  exact h.1 ((rf t (p+1)).mp ((rf (t+T) (p+1)).mp hlast))
theorem f8 (x:Finset (Fin n)) (hx:2*x.card<n)
    (p:Fin n) : ∃t,p∉fac^[t] x∧p∉fac (fac^[t] x) :=by
  classical
  obtain ⟨T,hT,_,C6⟩ :=kj x hx
  let P:ℕ→Fin n→Prop:=fun t q=>q∈fac^[t] x
  have Cw: ∀t q,P (t+T) q↔P t q:=by
    intro t q
    dsimp [P]
    rw [Function.iterate_add_apply,C6]
  have fN: ∀t q,P t q→ ¬P (t+1) q:=by
    intro t q hq
    have hc:2* (fac^[t] x).card<n:=by rw [ff x hx];exact hx
    exact fun h=>Finset.disjoint_left.mp (bJ _ hc) hq
      (by simpa only [P,Function.iterate_succ_apply'] using h)
  have oU: ∀t q,P t q→ ¬P t (q+1) →P (t+1) (q+1) :=by
    intro t q hq hn
    simpa only [P,Function.iterate_succ_apply'] using f6 (fac^[t] x) q hq hn
  by_contra h
  have hp: ∀t,P t p∨P (t+1) p:=by
    intro t
    by_cases ht:P t p
    ·exact Or.inl ht
    · right
      by_contra qE
      exact h ⟨t,ht,by simpa only [P,Function.iterate_succ_apply'] using qE⟩
  have fL: ∀ (m t:ℕ),P t (p+ (m:Fin n)) ∨P (t+1) (p+ (m:Fin n)) :=by
    intro m
    induction m with
    | zero=>simpa using hp
    | succ m ih=>
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using
        f7 P T hT Cw fN oU (p+ (m:Fin n)) ih
  obtain ⟨q,hq,LZ⟩ :=aa.cI x hx
  have hf:=fL (q-p).val 0
  have he:p+ ((q-p).val:Fin n) =q:=by simp
  rw [he] at hf
  exact hf.elim hq (by simpa [P] using LZ)
theorem lI (x:Finset (Fin n)) (hx:2*x.card<n)
    (p:Fin n) (s:ℕ) : ∃t,s≤t∧p∉fac^[t] x∧p∉fac (fac^[t] x) :=by
  have hc:2* (fac^[s] x).card<n:=by rw [ff x hx];exact hx
  obtain ⟨t,ht,il⟩ :=f8 (fac^[s] x) hc p
  exact ⟨t+s,by omega,by simpa only [Function.iterate_add_apply] using ht,
    by simpa only [Function.iterate_add_apply] using il⟩
end aa.cT
namespace aa.cT
open ag Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem mj (x:Finset (Fin n)) (hx:2*x.card<n)
    (a:ℕ) (st:Fin n) (c:ℕ→ℕ) (hc:Monotone c)
    (hm: ∀t,st+ ((c t*a:ℕ) :Fin n) ∈fac^[t] x∨
      st+ ((c t*a:ℕ) :Fin n) ∈fac (fac^[t] x)) :
    ∀r,∃t,r≤c t:=by
  intro r
  induction r with
  | zero=>exact ⟨0,Nat.zero_le _⟩
  | succ r ih=>
    obtain ⟨s,hs⟩ :=ih
    obtain ⟨t,ia,ht,il⟩ :=lI x hx
      (st+ ((c s*a:ℕ) :Fin n)) s
    have hle:=hc ia
    have ax:c s≠c t:=by
      intro he
      have h:=hm t
      rw [←he] at h
      exact h.elim ht il
    exact ⟨t,by omega⟩
noncomputable def Df (x:Finset (Fin n))
    (R:Finset (Fin n) →Fin n→Prop) (a:ℕ) (st:Fin n) :ℕ→ℕ:=by
  classical
  exact fun t=>Nat.rec 0 (fun t c=>
    if R (fac^[t+1] x) (st+ ((c*a:ℕ) :Fin n)) then c else c+1) t
theorem ml (x:Finset (Fin n)) (hx:2*x.card<n)
    (a:ℕ) (R:Finset (Fin n) →Fin n→Prop) (st:Fin n) (tI:R x st)
    (jI: ∀t q,R (fac^[t] x) q→q∈fac^[t] x∨q∈fac (fac^[t] x))
    (cx: ∀t q,R (fac^[t] x) q→
      R (fac^[t+1] x) q∨
        (R (fac^[t+1] x) (q+ (a:Fin n)) ∧
          bn a (q+ (a:Fin n)) (fac^[t+1] x))) :
    fX x a:=by
  classical
  let c:=Df x R a st
  have hz:c 0=0:=rfl
  have hrec: ∀t,c (t+1) =
      if R (fac^[t+1] x) (st+ ((c t*a:ℕ) :Fin n)) then c t else c t+1:=by
    intro t
    rfl
  have lE: ∀t,c (t+1) =c t∨c (t+1) =c t+1:=by
    intro t
    rw [hrec]
    split_ifs<;>simp
  have we: ∀m:ℕ,st+ (((m+1)*a:ℕ) :Fin n) =
      (st+ ((m*a:ℕ) :Fin n)) + (a:Fin n) :=by
    intro m
    simp only [Nat.add_mul,one_mul,Nat.cast_add,add_assoc]
  have HL: ∀t,R (fac^[t] x) (st+ ((c t*a:ℕ) :Fin n)) :=by
    intro t
    induction t with
    | zero=>simpa only [hz,zero_mul,Nat.cast_zero,add_zero,Function.iterate_zero_apply] using tI
    | succ t ih=>
      rw [hrec]
      split_ifs with h
      ·exact h
      · rw [we]
        exact ((cx t _ ih).resolve_left h).1
  have p7: ∀t,c (t+1) =c t+1→
      bn a (st+ ((c (t+1)*a:ℕ) :Fin n)) (fac^[t+1] x) :=by
    intro t ht
    have hn: ¬R (fac^[t+1] x) (st+ ((c t*a:ℕ) :Fin n)) :=by
      intro h
      have he:=hrec t
      rw [if_pos h] at he
      omega
    rw [ht,we]
    exact ((cx t _ (HL t)).resolve_left hn).2
  have Ju:Monotone c:=monotone_nat_of_le_succ (fun t=>by
    rcases lE t with h | h<;>omega)
  exact ⟨st,c,hz,lE,
    mj x hx a st c Ju (fun t=>jI t _ (HL t)),p7⟩
end aa.cT
namespace aa.cT
open ag Fin.CommRing
variable {n:ℕ} [NeZero n]
def mm (x:Finset (Fin n)) :Prop:=
  ∀ st,bK x (v1 x) st→
    bK (fac x) (v1 x) st∨
      (bK (fac x) (v1 x) (st+ (v1 x:Fin n)) ∧
        bn (v1 x) (st+ (v1 x:Fin n)) (fac x))
theorem mZ (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) (cx: ∀t,mm (fac^[t] x)) :
    fX x (v1 x) :=by
  obtain ⟨st,ia⟩ :=sx x hx aH
  apply ml x hx (v1 x)
    (fun z q=>bK z (v1 x) q) st ia
  · intro t q hq
    have hc:2* (fac^[t] x).card<n:=by rw [ff x hx];exact hx
    have hm:=hq.1.matched hc 0 (by have:=iV x;omega)
    simpa only [Nat.cast_zero,add_zero] using hm
  · intro t q hq
    have hs:=cx t
    simp only [mm,rk x hx] at hs
    simpa only [Function.iterate_succ_apply'] using hs q hq
theorem oZ (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) (cx: ∀t,mm (fac^[t] x)) (p:Fin n) :
    ∃t,fJ p (v1 x) (fac^[t] x) :=
  eT x (mZ x hx aH cx) p
end aa.cT
namespace aa.cT
open ag Fin.CommRing
variable {n:ℕ} [NeZero n]
def translate (x:Finset (Fin n)) (q:Fin n) :Finset (Fin n) :=
  x.image (fun i=>i+q)
@[simp] theorem dJ (x:Finset (Fin n)) (i q:Fin n) :
    i+q∈translate x q↔i∈x:=by
  simp [translate]
@[simp] theorem translate_zero (x:Finset (Fin n)) :translate x 0=x:=by
  simp [translate]
theorem translate_add (x:Finset (Fin n)) (p q:Fin n) :
    translate (translate x p) q=translate x (p+q) :=by
  simp only [translate,Finset.image_image,Function.comp_def,add_assoc]
def iO (x:Finset (Fin n)) :Prop:= ∀i∈x,i+1∉x
theorem iO.translate {x:Finset (Fin n)} (h:iO x) (q:Fin n) :
    iO (translate x q) :=by
  intro i hi
  obtain ⟨j,hj,rfl⟩ :=Finset.mem_image.mp hi
  simpa [show j+q+1= (j+1) +q by abel] using h j hj
theorem lJ {x:Finset (Fin n)} (h:iO x) :
    fac x=translate x 1:=by
  classical
  apply Finset.image_congr
  intro i hi
  have hr:ret x i=2:=by
    apply fP x i 2 (by omega)
    · rw [show (2:ℕ) =1+1 by rfl,bC,lX x i hi]
      simp [dh,h i hi]
    · intro t ht j5
      have:t=1:=by omega
      rw [this,lX x i hi]
      decide
  simp [cZ,hr]
theorem ph {x:Finset (Fin n)} (h:iO x) (t:ℕ) :
    fac^[t] x=translate x (t:Fin n) :=by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw [Function.iterate_succ_apply',ih,lJ (h.translate _),translate_add]
    simp
theorem wO {x:Finset (Fin n)} (h:iO x)
    (hx:0<x.card) (hn:2*x.card<n) :
    ∃i∈x,i+2∉x:=by
  classical
  by_contra J5
  push Not at J5
  obtain ⟨i,hi⟩ :=Finset.card_pos.mp hx
  obtain ⟨c,gV,ef⟩ :=cI x hn
  have hm: ∀r:ℕ,i+ ((2*r:ℕ) :Fin n) ∈x:=by
    intro r
    induction r with
    | zero=>simpa using hi
    | succ r ih=>
      have:=J5 _ ih
      convert this using 1<;>push_cast<;>ring
  let d:= (c-i).val
  have he:c=i+ ((2* (d/2) :ℕ) :Fin n) + ((d % 2:ℕ) :Fin n) :=by
    rw [add_assoc,←Nat.cast_add,Nat.div_add_mod]
    simp [d]
  have hr:d % 2=0∨d % 2=1:=by omega
  rcases hr with hr | hr
  · apply gV
    rw [he,hr]
    simpa using hm (d/2)
  · apply ef
    rw [he,hr,lJ h]
    simpa using hm (d/2)
theorem lP {x:Finset (Fin n)} (h:iO x)
    {i:Fin n} (hi:i∈x) (hg:i+2∉x) :bn 1 i x:=by
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    have:j=0:=by omega
    simpa [this] using hi
  · intro j hj
    have:j=0:=by omega
    simpa [this] using h i hi
  ·simpa using hg
  · rw [lJ h]
    have he:i+ ((2*1:ℕ) :Fin n) = (i+1) +1:=by push_cast;ring
    rw [he,dJ]
    exact h i hi
theorem pj {x:Finset (Fin n)} (h:iO x)
    {i:Fin n} (hi:i∈x) (hg:i+2∉x) (q:Fin n) :
    bn 1 (i+q) (translate x q) :=by
  apply lP (h.translate q)
  ·exact (dJ x i q).mpr hi
  ·simpa [show i+q+2= (i+2) +q by abel] using hg
end aa.cT
namespace aa.cT.HM
open Finset
theorem n6 {m:ℕ} [NeZero m]
    (v c:Fin m→ℝ) (N T:ℝ)
    (hv:Monotone v) (lh:0<v 0)
    (yj:2* ∑j,v j<N)
    (heq: ∀i,N*c i=v i*T+
      ∑j,2*min (v i) (v j) * (c i-c j))
    (vF:c 0=0) :T=0:=by
  have Oi: (∑j,2*min (v 0) (v j) * (c 0-c j)) =
      -(2*v 0* ∑j,c j) :=by
    simp only [vF,zero_sub,
      min_eq_left (hv (Fin.zero_le _)),mul_neg,Finset.sum_neg_distrib,
      ←Finset.mul_sum]
  have Oj:=heq 0
  rw [Oi,vF,mul_zero] at Oj
  have hT:T=2* ∑j,c j:=by nlinarith
  have hc: ∀i,c i=0:=by
      have fL: ∀r:ℕ,∀i:Fin m,i.val<r→c i=0:=by
        intro r
        induction r with
        | zero=>intro i hi;omega
        | succ r Py=>
          intro i hi
          by_cases CA:i.val<r
          ·exact Py i CA
          have U6:i.val=r:=by omega
          have HN: (∑j,2*min (v i) (v j) *c j) =v i*T:=by
            rw [hT,←mul_assoc,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            by_cases Jm:j< i
            · rw [Py j (by change j.val< i.val at Jm;omega)]
              ring
            · have hij:i≤j:=le_of_not_gt Jm
              rw [min_eq_left (hv hij)]
              ring
          have hbound: (∑j,2*min (v i) (v j)) <N:=by
            calc
              _ ≤ ∑j,2*v j:=Finset.sum_le_sum fun j _=>by
                linarith [min_le_right (v i) (v j)]
              _=2* ∑j,v j:= (Finset.mul_sum _ _ _).symm
              _<N:=yj
          have I7:=heq i
          simp_rw [mul_sub] at I7
          rw [Finset.sum_sub_distrib,←Finset.sum_mul,HN] at I7
          have Ol: (N- ∑j,2*min (v i) (v j)) *c i=0:=by
            nlinarith [I7]
          exact (mul_eq_zero.mp Ol).resolve_left (ne_of_gt (sub_pos.mpr hbound))
      exact fun i=>fL m i i.isLt
  simp only [hc,Finset.sum_const_zero,mul_zero] at hT
  exact hT
theorem wP {m:ℕ} [NeZero m]
    (v c:Fin m→ℝ) (N T:ℝ)
    (hv:Monotone v) (lh:0<v 0)
    (yj:2* ∑j,v j<N) (hT:0<T) (hc:0≤c 0)
    (heq: ∀i,N*c i=v i*T+
      ∑j,2*min (v i) (v j) * (c i-c j)) :0<c 0:=by
  by_contra h
  have hz:c 0=0:=le_antisymm (le_of_not_gt h) hc
  have:=n6 v c N T hv lh yj heq hz
  linarith
end aa.cT.HM
namespace aa.cT
open ag Fin.CommRing
variable {n:ℕ} [NeZero n]
structure gE (x:Finset (Fin n)) (a:ℕ) where
  others:ℕ
  jJ:Fin (others+1) →ℕ
  mn:Fin (others+1) →ℕ
  sorted:Monotone jJ
  vG:jJ 0=a
  mass: ∑i,jJ i=x.card
  period:ℕ
  yk:0<period
  Ag : ∀i,(n:ℝ) * (mn i:ℝ) = (jJ i:ℝ) * (period:ℝ) +
    ∑j,2*min (jJ i:ℝ) (jJ j:ℝ) * ((mn i:ℝ) - (mn j:ℝ))
  start:Fin n
  gF:ℕ→ℕ
  zero:gF 0=0
  step: ∀t,gF (t+1) =gF t∨gF (t+1) =gF t+1
  Pz: ∀t,gF (t+period) =gF t+gF period
  uF:a*gF period=n*mn 0
  p8 : ∀t,gF (t+1) =gF t+1→
    bn a (start+ ((gF (t+1) *a:ℕ) :Fin n)) (fac^[t+1] x)
theorem o5 (c:ℕ→ℕ) (P:ℕ) (hzero:c 0=0)
    (aH:0<c P) (QQ: ∀t,c (t+P) =c t+c P) :
    ∀r,∃t,r≤c t:=by
  have hmul: ∀r,c (r*P) =r*c P:=by
    intro r
    induction r with
    | zero=>simpa using hzero
    | succ r ih=>rw [Nat.succ_mul,QQ,ih,Nat.succ_mul]
  intro r
  refine ⟨r*P,?_⟩
  rw [hmul]
  exact Nat.le_mul_of_pos_right r aH
theorem gE.HO {x:Finset (Fin n)} {a:ℕ}
    (D:gE x a) (hx:2*x.card<n) (ha:0<a) :
    fX x a:=by
  have lh: (0:ℝ) < (D.jJ 0:ℝ) :=by
    exact_mod_cast (D.vG▸ha)
  have yj: (2:ℝ) * ∑j,(D.jJ j:ℝ) < (n:ℝ) :=by
    have hn:2* (∑j,D.jJ j) <n:=by rw [D.mass];exact hx
    exact_mod_cast hn
  have Mx:=HM.wP
    (fun i=> (D.jJ i:ℝ)) (fun i=> (D.mn i:ℝ)) (n:ℝ) (D.period:ℝ)
    (fun i j hij=>Nat.cast_le.mpr (D.sorted hij)) lh yj
    (by exact_mod_cast D.yk) (Nat.cast_nonneg _) D.Ag
  have hw:0<D.mn 0:=by exact_mod_cast Mx
  have hm:0<D.gF D.period:=by
    have hd:=D.uF
    have hn:=NeZero.pos n
    by_contra h
    have hz:D.gF D.period=0:=by omega
    rw [hz,mul_zero] at hd
    have:=Nat.mul_pos hn hw
    omega
  exact ⟨D.start,D.gF,D.zero,D.step,
    o5 D.gF D.period D.zero hm D.Pz,D.p8⟩
theorem kC (x:Finset (Fin n)) (hx:2*x.card<n)
    (D:gE x (v1 x)) (p:Fin n) :
    ∃t,fJ p (v1 x) (fac^[t] x) :=
  eT x (D.HO hx (iV x)) p
end aa.cT
namespace aa.cT
open ak ag Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem iB (x:Finset (Fin n))
    (hx:0<x.card) (hn:2*x.card<n) (hq:Q 1 (word x) =0) :
    Nonempty (gE x (v1 x)) :=by
  have hs:iO x:=qA x (by omega) hq
  obtain ⟨i,hi,hg⟩ :=wO hs hx hn
  have fC:x.card-1+1=x.card:=by omega
  have ha:=pg x hx hq
  rw [ha]
  refine ⟨{
    others:=x.card-1
    jJ:=fun _=>1
    mn:=fun _=>1
    sorted:=fun _ _ _=>le_rfl
    vG:=rfl
    mass:=by simp [fC]
    period:=n
    yk:=NeZero.pos n
    Ag:=by intro j;simp
    start:=i
    gF:=id
    zero:=rfl
    step:=fun t=>Or.inr rfl
    Pz:=fun t=>rfl
    uF:=by simp
    p8:= ?_
  }⟩
  intro t ht
  simpa only [id_eq,mul_one,ph hs] using
    pj hs hi hg ((t+1:ℕ) :Fin n)
theorem n7 (x:Finset (Fin n))
    (hx:0<x.card) (hn:2*x.card<n) (hq:Q 1 (word x) =0) (p:Fin n) :
    ∃t,fJ p (v1 x) (fac^[t] x) :=by
  obtain ⟨D⟩ :=iB x hx hn hq
  exact kC x hn D p
theorem yl (x:Finset (Fin n)) :nu x≤x.card:=by
  simp only [nu,vE]
  exact Nat.sub_le _ _
end aa.cT
namespace aa.cT
open ag Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem rl (x:Finset (Fin n)) (q i:Fin n) (d:ℕ) :
    a8 (translate x q) (i+q) d=a8 x i d:=by
  unfold a8
  apply Finset.sum_congr rfl
  intro j hj
  simp only [show i+q+ (j:Fin n) = (i+ (j:Fin n)) +q by abel,
    dh,dJ]
theorem Bh (x:Finset (Fin n)) (q i:Fin n) :
    ret (translate x q) (i+q) =ret x i:=by
  have he:a8 (translate x q) (i+q) =a8 x i:=
    funext (rl x q i)
  unfold ret
  split_ifs with ht hx hx
  · apply Nat.find_congr'
    intro d
    rw [rl]
  ·exact False.elim (hx (by simpa only [he] using ht))
  ·exact False.elim (ht (by simpa only [he] using hx))
  ·rfl
theorem zt (x:Finset (Fin n)) (q i:Fin n) :
    cZ (translate x q) (i+q) =cZ x i+q:=by
  simp only [cZ,Bh]
  abel
theorem nm (x:Finset (Fin n)) (q:Fin n) :
    fac (translate x q) =translate (fac x) q:=by
  classical
  simp only [fac,translate,Finset.image_image,Function.comp_def]
  apply Finset.image_congr
  intro i hi
  exact zt x q i
theorem bn.translate {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (h:bn a st x) (q:Fin n) :
    bn a (st+q) (translate x q) :=by
  rcases h with ⟨hA,hB,hc,ef⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    simpa only [show st+q+ (j:Fin n) = (st+ (j:Fin n)) +q by abel,
      dJ] using hA j hj
  · intro j hj
    simpa only [show st+q+ ((a+j:ℕ) :Fin n) =
      (st+ ((a+j:ℕ) :Fin n)) +q by abel,dJ] using hB j hj
  · simpa only [show st+q+ ((2*a:ℕ) :Fin n) =
      (st+ ((2*a:ℕ) :Fin n)) +q by abel,dJ] using hc
  · simpa only [nm,show st+q+ ((2*a:ℕ) :Fin n) =
      (st+ ((2*a:ℕ) :Fin n)) +q by abel,dJ] using ef
theorem jK {x:Finset (Fin n)} {a:ℕ}
    (h:fac x=translate x (a:Fin n)) (t:ℕ) :
    fac^[t] x=translate x ((t*a:ℕ) :Fin n) :=by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw [Function.iterate_succ_apply',ih,nm,h,translate_add]
    congr 1
    push_cast
    ring
theorem m0 {x:Finset (Fin n)} {a:ℕ}
    (h:fac x=translate x (a:Fin n)) {st:Fin n}
    (ho:bn a st x) :fX x a:=by
  refine ⟨st,id,rfl,fun t=>Or.inr rfl,fun r=> ⟨r,le_rfl⟩,?_⟩
  intro t ht
  simpa only [id_eq,jK h] using
    ho.translate (((t+1)*a:ℕ) :Fin n)
end aa.cT
namespace aa.cT
open ag Fin.CommRing
variable {n:ℕ} [NeZero n]
def iv (x:Finset (Fin n)) (a:ℕ) (st:Fin n) :Prop:=
  (∀j<a,st+ (j:Fin n) ∈x) ∧
  (∀j<a,st+ ((a+j:ℕ) :Fin n) ∉x)
theorem iv.a8 {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (h:iv x a st) (t:ℕ) (ht:t≤2*a) :
    a8 x st t=if t≤a then (t:ℤ) else 2*(a:ℤ)-t:=by
  induction t with
  | zero=>simp [ch]
  | succ t ih=>
    rw [bC,ih (by omega)]
    by_cases C4:t<a
    · have hm:=h.1 t C4
      simp only [dh,if_pos hm,if_pos (by omega:t≤a),
        if_pos (by omega:t+1≤a),Nat.cast_add,Nat.cast_one]
    · have hn:=h.2 (t-a) (by omega)
      rw [Nat.add_sub_cancel' (by omega:a≤t)] at hn
      simp only [dh,if_neg hn,if_neg (by omega: ¬t+1≤a)]
      split_ifs<;>push_cast<;>omega
theorem iv.ret {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (h:iv x a st) (ha:0<a) :ret x st=2*a:=by
  apply fP x st (2*a) (by omega)
  · rw [h.a8 _ le_rfl,if_neg (by omega: ¬2*a≤a)]
    push_cast
    ring
  · intro t ht C4
    rw [h.a8 t (by omega)]
    split_ifs<;>omega
theorem iv.tail {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (h:iv x a st) (j:ℕ) (hj:j<a) :
    iv x (a-j) (st+ (j:Fin n)) :=by
  constructor
  · intro r hr
    simpa only [add_assoc,←Nat.cast_add] using h.1 (j+r) (by omega)
  · intro r hr
    have hh:=h.2 r (by omega)
    have he:j+ (a-j+r) =a+r:=by omega
    simpa only [add_assoc,←Nat.cast_add,he] using hh
theorem iv.cZ {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (h:iv x a st) (j:ℕ) (hj:j<a) :
    cZ x (st+ (j:Fin n)) =st+ ((a+(a-1-j) :ℕ) :Fin n) :=by
  have hr:= (h.tail j hj).ret (by omega)
  simp only [ag.cZ,hr,add_assoc,←Nat.cast_add]
  congr 2
  omega
theorem iv.kG {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (h:iv x a st) (j:ℕ) (hj:j<a) :
    st+ ((a+j:ℕ) :Fin n) ∈fac x:=by
  classical
  have hi:a-1-j<a:=by omega
  have hm:=h.cZ (a-1-j) hi
  have he:a-1-(a-1-j) =j:=by omega
  rw [he] at hm
  exact Finset.mem_image.mpr ⟨_,h.1 _ hi,hm⟩
end aa.cT
namespace aa.cT
open ag Fin.CommRing
variable {n:ℕ} [NeZero n]
def bU (a:ℕ) (x:Finset (Fin n)) :Prop:=
  ∀p∈x,∃st j,j<a∧p=st+ (j:Fin n) ∧iv x a st
theorem bU.fac {x:Finset (Fin n)} {a:ℕ}
    (h:bU a x) :fac x=translate x (a:Fin n) :=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ :=Finset.mem_image.mp hp
    obtain ⟨st,j,hj,rfl,hb⟩ :=h i hi
    rw [hb.cZ j hj]
    have hm:= (dJ x (st+ ((a-1-j:ℕ) :Fin n)) (a:Fin n)).mpr
      (hb.1 (a-1-j) (by omega))
    convert hm using 1<;>push_cast<;>ring
  · intro hp
    obtain ⟨i,hi,rfl⟩ :=Finset.mem_image.mp hp
    obtain ⟨st,j,hj,rfl,hb⟩ :=h i hi
    have hm:=hb.kG j hj
    convert hm using 1<;>push_cast<;>ring
theorem bU.translate {x:Finset (Fin n)} {a:ℕ}
    (h:bU a x) (q:Fin n) :bU a (translate x q) :=by
  intro p hp
  obtain ⟨i,hi,rfl⟩ :=Finset.mem_image.mp hp
  obtain ⟨st,j,hj,rfl,hb⟩ :=h i hi
  refine ⟨st+q,j,hj,by abel,?_,?_⟩
  · intro r hr
    simpa only [show st+q+(r:Fin n) = (st+(r:Fin n))+q by abel,
      dJ] using hb.1 r hr
  · intro r hr
    simpa only [show st+q+((a+r:ℕ) :Fin n) =
      (st+((a+r:ℕ) :Fin n))+q by abel,dJ] using hb.2 r hr
theorem bU.iterate {x:Finset (Fin n)} {a:ℕ}
    (h:bU a x) (t:ℕ) :bU a (ag.fac^[t] x) :=by
  rw [jK h.fac]
  exact h.translate _
theorem bU.next {x:Finset (Fin n)} {a:ℕ}
    (h:bU a x) (ha:0<a) {st:Fin n} (hb:iv x a st)
    (hm:st+ ((2*a:ℕ) :Fin n) ∈x) :
    iv x a (st+ ((2*a:ℕ) :Fin n)) :=by
  obtain ⟨q,j,hj,he,hq⟩ :=h _ hm
  have hz:j=0:=by
    by_contra hn
    have hp:=hq.1 (j-1) (by omega)
    have QR:=hb.2 (a-1) (by omega)
    apply QR
    have heq:st+ ((a+(a-1) :ℕ) :Fin n) =q+ ((j-1:ℕ) :Fin n) :=by
      apply add_right_cancel (b:= (1:Fin n))
      calc
        st + ((a+(a-1) :ℕ) :Fin n) +1=
            st+ ((a+(a-1)+1:ℕ) :Fin n) :=by push_cast;ring
        _=st+ ((2*a:ℕ) :Fin n) :=by congr 2;omega
        _=q+ (j:Fin n) :=he
        _=q+ ((j-1+1:ℕ) :Fin n) :=by congr 2;omega
        _=q+ ((j-1:ℕ) :Fin n) +1:=by push_cast;ring
    rwa [heq]
  simp only [hz,Nat.cast_zero,add_zero] at he
  rw [he]
  exact hq
theorem bU.exists_open {x:Finset (Fin n)} {a:ℕ}
    (h:bU a x) (ha:0<a) (hx:0<x.card)
    (hn:2*x.card<n) : ∃st,bn a st x:=by
  classical
  obtain ⟨p,hp⟩ :=Finset.card_pos.mp hx
  obtain ⟨st,j,hj,he,hb⟩ :=h p hp
  have p7: ∀q,iv x a q→q+ ((2*a:ℕ) :Fin n) ∉x→bn a q x:=by
    intro q hq ke
    refine ⟨hq.1,hq.2,ke,?_⟩
    rw [h.fac,show q+((2*a:ℕ) :Fin n) = (q+(a:Fin n))+(a:Fin n) by
      push_cast;ring,dJ]
    simpa only [Nat.add_zero] using hq.2 0 ha
  by_contra SY
  have lF: ∀q,iv x a q→iv x a (q+((2*a:ℕ) :Fin n)) :=by
    intro q hq
    apply h.next ha hq
    by_contra hg
    exact SY ⟨q,p7 q hq hg⟩
  have fL: ∀r:ℕ,iv x a (st+((r*(2*a) :ℕ) :Fin n)) :=by
    intro r
    induction r with
    | zero=>simpa using hb
    | succ r ih=>simpa only [Nat.succ_mul,Nat.cast_add,add_assoc] using lF _ ih
  obtain ⟨c,gV,ef⟩ :=aa.cI x hn
  obtain ⟨r,hr,i,hi,hc⟩ :=iu (2*a) (by omega) st c 0
  simp only [zero_add] at hc
  by_cases SZ:i<a
  ·exact gV (hc▸ (fL r).1 i SZ)
  · have hm:= (fL r).kG (i-a) (by omega)
    rw [Nat.add_sub_cancel' (by omega:a≤ i)] at hm
    exact ef (hc▸hm)
theorem lQ {x:Finset (Fin n)} {a:ℕ}
    (h:bU a x) (ha:0<a) (hx:0<x.card)
    (hn:2*x.card<n) :fX x a:=by
  obtain ⟨st,ho⟩ :=h.exists_open ha hx hn
  exact m0 h.fac ho
theorem nn (x:Finset (Fin n)) (hx:0<x.card)
    (hn:2*x.card<n) (h:bU (v1 x) x) (p:Fin n) :
    ∃t,fJ p (v1 x) (fac^[t] x) :=
  eT x (lQ h (iV x) hx hn) p
end aa.cT
namespace aa.cT
open ag Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem zu (x:Finset (Fin n)) (q:Fin n) :
    (translate x q).card=x.card:=by
  classical
  exact Finset.card_image_of_injective x (fun _ _ h=>add_right_cancel h)
theorem uG {x:Finset (Fin n)} {a:ℕ}
    (hx:2*x.card<n) (h:bU a (fac x)) :bU a x:=by
  have fC:2*(translate (fac x) (-(a:Fin n))).card<n:=by
    rw [zu,c0 x hx]
    exact hx
  have he:x=translate (fac x) (-(a:Fin n)) :=by
    apply qF hx fC
    rw [nm,h.fac,translate_add]
    simp
  rw [he]
  exact h.translate _
theorem pk (x:Finset (Fin n)) (hx:2*x.card<n)
    (a t:ℕ) :bU a (fac^[t] x) ↔bU a x:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    constructor
    · intro h
      apply ih.mp
      apply uG (by rw [ff x hx];exact hx)
      simpa only [Function.iterate_succ_apply'] using h
    · intro h
      exact h.iterate _
end aa.cT
namespace aa.ay
open ak
theorem Ah (D:List Bool) (hD:ah D) :
    (∀p∈b5 D,p<D.length∧D.getD p false=true) ∧
    (∀p∈bz D,p<D.length∧D.getD p false=false) :=by
  constructor
  · intro p hp
    obtain ⟨j,hj,rfl⟩ :=List.mem_map.mp hp
    have cR:=List.mem_range.mp hj
    have hs:=bg D (by omega:1≤j+1) (by omega)
    exact ⟨hs.1.trans_le (ba D).1,hs.2.1⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ :=List.mem_map.mp hp
    have cR:=List.mem_range.mp (List.mem_reverse.mp hj)
    have hs:=aQ D hD.1 (by omega:1≤j+1) (by omega)
    exact ⟨hs.2.1,by simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hs.2.1,Option.getD_some] using hs.2.2.1⟩
end aa.ay
namespace aa.ay
open ak
def ar (a:ℕ) :List Bool:=List.replicate a true++List.replicate a false
@[simp] theorem bI (a:ℕ) : (ar a).length=2*a:=by
  simp [ar];omega
theorem kk (a:ℕ) (b:Bool) :
    ht (List.replicate a b) =if b then (a:ℤ) else-(a:ℤ) :=by
  induction a with
  | zero=>simp
  | succ a ih=>cases b<;>simp [List.replicate_succ,ih] <;>omega
theorem bF (a t:ℕ) :
    aA (ar a) t= ((min t a:ℕ) :ℤ) - ((min (t-a) a:ℕ) :ℤ) :=by
  simp [ar,aA,List.take_append,bB,kk,sub_eq_add_neg]
theorem eo (a:ℕ) :ah (ar a) :=by
  constructor
  · have hh:=bF a (2*a)
    rw [←bI a,ca] at hh
    rw [bI] at hh
    simpa [show 2*a-a=a by omega,Nat.min_eq_right (by omega:a≤2*a)] using hh
  · intro t
    change 0≤aA (ar a) t
    rw [bF]
    omega
theorem d5 (a t:ℕ) (ht:0<t) (b4:t<2*a) :
    0<aA (ar a) t:=by
  rw [bF];omega
theorem ep (a:ℕ) :aD (ar a) =a:=by
  have kt:=cP (ar a) (t:=a) (by simp;omega)
  rw [bF] at kt
  have pE:= (ba (ar a)).2
  rw [bF] at pE
  omega
theorem fu (a j:ℕ) (hj:j<2*a) :
    (ar a).getD j false=decide (j<a) :=by
  by_cases h:j<a
  · rw [ar,List.getD_append _ _ _ _ (by simpa using h)]
    simp [h]
  · rw [ar,List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp [h]
theorem dt (a:ℕ) :
    b5 (ar a) =List.range a∧
    bz (ar a) = (List.range a).map (a+·) :=by
  have hu: ∀j<a,aG (ar a) (j+1) =j:=by
    intro j hj
    have hs:=bg (ar a) (by omega:1≤j+1)
      (by rw [ep];omega)
    have hb:aG (ar a) (j+1) <2*a:=by
      have:= (ba (ar a)).1
      rw [bI] at this
      omega
    rw [fu a _ hb] at hs
    have hh:=hs.2.2.1
    rw [bF] at hh
    have:=of_decide_eq_true hs.2.1
    omega
  have hd: ∀j<a,aq (ar a) (j+1) =2*a-(j+1) :=by
    intro j hj
    have hs:=aQ (ar a) (eo a).1
      (by omega:1≤j+1) (by rw [ep];omega)
    have hb:aq (ar a) (j+1) <2*a:=by simpa using hs.2.1
    have C9: (ar a).getD (aq (ar a) (j+1)) false=false:=by
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hs.2.1,
        Option.getD_some] using hs.2.2.1
    rw [fu a _ hb] at C9
    have hh:=hs.2.2.2.1
    rw [bF] at hh
    have:=of_decide_eq_false C9
    omega
  constructor
  · simp only [b5,ep]
    apply List.ext_getElem
    ·simp
    · intro i hi hj
      simpa using hu i (by simpa using hj)
  · simp only [bz,ep]
    apply List.ext_getElem
    ·simp
    · intro i hi hj
      simp only [List.length_map,List.length_reverse,List.length_range] at hi hj
      simp only [List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range]
      rw [hd _ (by omega)]
      omega
theorem fk (xs:List ℕ) (hs:xs.Pairwise (· < ·))
    {a b:ℕ} (ha:a∈xs) (hb:b∈xs) (hab:a<b)
    (ke: ∀c∈xs,a<c→c<b→False) : (a,b) ∈xs.zip xs.tail:=by
  induction xs with
  | nil=>simp at ha
  | cons c xs ih=>
    have hp:=List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha
    · cases xs with
      | nil=>simp at hb;omega
      | cons d ds=>
        have kW:=hp.1 d (by simp)
        have KK:d=b:=by
          rcases List.mem_cons.mp hb with he | hb
          ·omega
          rcases List.mem_cons.mp hb with he | hb
          ·exact he.symm
          · have b4:= (List.pairwise_cons.mp hp.2).1 b hb
            exact (ke d (by simp) kW b4).elim
        subst b
        simp
    · have dZ:b∈xs:= (List.mem_cons.mp hb).resolve_left (by
        intro he;have:=hp.1 a ha;omega)
      have hh:=ih hp.2 ha dZ (fun c hc=>ke c (by simp [hc]))
      cases xs with
      | nil=>simp at ha
      | cons d ds=>exact List.mem_cons_of_mem _ hh
theorem vH (P H:List Bool) (hP:ah P) (hH:ah H)
    (ax:H≠ []) (cB: ∀t,0<t→t<H.length→0<aA H t) :
    (P.length,H) ∈bY (P++H) :=by
  let zs:= (List.range ((P++H).length+1)).filter fun t=>decide (aA (P++H) t=0)
  have height: ∀t,aA (P++H) (P.length+t) =aA H t:=by
    intro t
    simp only [aA,List.take_append,List.take_of_length_le (by omega:P.length≤P.length+t),
      Nat.add_sub_cancel_left,bB,hP.1,zero_add]
  have ha:P.length∈zs:=by
    simp [zs,aA,List.take_append,hP.1]
  have hb: (P++H).length∈zs:=by
    simp [zs,height,ca,hH.1]
  have jA:=fk zs (List.pairwise_lt_range.filter _) ha hb
    (by have:=List.length_pos_iff.mpr ax;simp only [List.length_append];omega) ?_
  · apply List.mem_map.mpr
    refine ⟨(P.length,(P++H).length),jA,?_⟩
    simp [aR]
  · intro c hc GF nw
    have hz:aA (P++H) c=0:=by simpa [zs] using (List.mem_filter.mp hc).2
    have hc' :c=P.length+ (c-P.length) :=by omega
    rw [hc',height] at hz
    have:=cB (c-P.length) (by omega) (by simp only [List.length_append] at nw;omega)
    omega
theorem sy (P:List Bool) (hP:ah P) (a:ℕ) (ha:0<a) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length∈
      gamma (P++ar a) :=by
  unfold gamma
  rw [cC]
  apply List.mem_flatMap.mpr
  refine ⟨(P.length,ar a),vH P (ar a) hP (eo a)
    (by intro he;have:=congrArg List.length he;simp at this;omega)
    (by intro t ht b4;exact d5 a t ht (by simpa using b4)),?_⟩
  apply List.mem_map.mpr
  refine ⟨⟨b5 (ar a),bz (ar a)⟩,List.mem_cons_self,?_⟩
  rw [(dt a).1,(dt a).2]
end aa.ay
namespace aa.ay
open ak ag Fin.CommRing
theorem lR (L D:List Bool) (hD:ah D) (ax:D≠ [])
    (a:ℕ) (S0:D<:+L) (S4:ar a<:+L) :ar a<:+D:=by
  rcases List.suffix_or_suffix_of_suffix S4 S0 with h | h
  ·exact h
  · obtain ⟨P,hP⟩ :=h
    have hlen:=congrArg List.length hP
    have My:=congrArg ht hP
    rw [bB,hD.1,(eo a).1,add_zero] at My
    have hz:P= [] :=by
      by_contra hp
      have ht:aA (ar a) P.length=0:=by
        rw [←hP]
        simpa [aA] using My
      have aH:=List.length_pos_iff.mpr hp
      have J6:=List.length_pos_iff.mpr ax
      have cB:=d5 a P.length aH (by simp at hlen;omega)
      omega
    rw [hz,List.nil_append] at hP
    rw [hP]
theorem rm (P H:List Bool) (h:ah (P++H)) (hH:ah H) :
    ah P:=by
  have hz:ht P=0:=by have:=h.1;rw [bB,hH.1,add_zero] at this;exact this
  refine ⟨hz,?_⟩
  intro t
  by_cases ht:t≤P.length
  ·simpa [List.take_append,Nat.sub_eq_zero_of_le ht] using h.2 t
  ·simpa only [List.take_of_length_le (by omega:P.length≤t),hz] using (le_refl (0:ℤ))
theorem wQ (Ds:List (List Bool)) (ax:Ds≠ []) :
    ∃P D,Ds=P++ [D] :=by
  induction Ds with
  | nil=>contradiction
  | cons D Ds ih=>
    by_cases he:Ds= []
    ·subst Ds;exact ⟨[],D,rfl⟩
    · obtain ⟨P,E,hP⟩ :=ih he
      exact ⟨D::P,E,by simp [hP]⟩
theorem HP (P S:List (List Bool)) :fU (P++S) =fU P++fU S:=by
  simp [fU]
theorem tv (Ds:List (List Bool)) (ax:Ds≠ [])
    (hD: ∀D∈Ds,ah D) (a:ℕ)
    (hM:ar a<:+xU Ds)
    (jI: (fU Ds).getD ((xU Ds).length-1) false=true) :
    ∃P E,Ds=P++ [E++ar a] ∧ah E:=by
  obtain ⟨P,D,rfl⟩ :=wQ Ds ax
  have hd:=hD D (by simp)
  have QS:D≠ [] :=by
    intro he
    subst D
    have hf:fU (P++[[]]) =fU P++ [false] :=by simp [HP,i0,fU]
    have hl: (xU (P++[[]])).length= (fU P).length+1:=by
      rw [iC,Gw]
      simp [cb,show xU [] = [] from rfl]
    rw [hf,hl,Nat.add_sub_cancel] at jI
    rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self] at jI
    contradiction
  have hs:D<:+xU (P++[D]) :=by
    refine ⟨xU P++ [false],?_⟩
    simp [iC,cb,show xU [] = [] from rfl]
  obtain ⟨E,hE⟩ :=lR _ D hd QS a hs hM
  refine ⟨P,E,by rw [hE],?_⟩
  exact rm E (ar a) (hE▸hd) (eo a)
variable {n:ℕ} [NeZero n]
theorem rn (Ds:List (List Bool)) (ax:Ds≠ [])
    (hD: ∀D∈Ds,ah D) (a:ℕ) (ha:0<a) (c:Fin n)
    (hM:ar a<:+xU Ds)
    (jI: (fU Ds).getD ((xU Ds).length-1) false=true) :
    (((List.range a).map fun j:ℕ=>c+ (((xU Ds).length-2*a+j:ℕ) :Fin n)),
     ((List.range a).map fun j:ℕ=>c+ (((xU Ds).length-2*a+a+j:ℕ) :Fin n))) ∈
      mr (xU Ds) c:=by
  obtain ⟨P,E,S5,hE⟩ :=tv Ds ax hD a hM jI
  rw [l5 Ds hD,S5,js]
  apply List.mem_append_right
  rw [cu]
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨(Gl.mk (List.range a) ((List.range a).map (a+·))).shift E.length,
    sy E hE a ha,?_⟩
  have hl: (xU (P++ [E++ar a])).length= (xU P).length+1+E.length+2*a:=by
    simp [iC,cb,show xU [] = [] from rfl];omega
  dsimp [Gl.shift]
  simp only [List.map_map,Function.comp_def,hl]
  have he: (xU P).length+1+E.length+2*a-2*a= (xU P).length+1+E.length:=by omega
  rw [he]
  congr 1<;>apply List.map_congr_left<;>intro j hj<;>push_cast<;>ring
end aa.ay
namespace aa.cT
open ag aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem du (x:Finset (Fin n)) (hx:2*x.card<n)
    (g h:dr n) (hg:g∈aL x) (hh:h∈aL x) (p:Fin n)
    (S6:p∈g.A++g.B) (S7:p∈h.A++h.B) :g=h:=by
  classical
  by_contra ax
  have FC:= (List.nodup_flatMap.mp (cM x hx).1).2
  letI:Std.Symm (fun g h:dr n=>List.Disjoint (g.A++g.B) (h.A++h.B)) :=
    ⟨fun _ _ h=>h.symm⟩
  have hd:=FC.forall hg hh ax
  exact List.disjoint_left.mp hd S6 S7
theorem n8 (x:Finset (Fin n)) (hx:2*x.card<n)
    (a:ℕ) (ha:0<a) (st:Fin n) :
    ¬ (av x a st∧av x a (st+(a:Fin n))) :=by
  rintro ⟨⟨g,hg,zK,p5,Dg⟩,⟨h,hh,lK,S8,U7⟩⟩
  have PA:st+(a:Fin n) ∈g.B:=by
    rw [Dg]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr ha,by simp⟩
  have Mz:st+(a:Fin n) ∈h.A:=by
    rw [S8]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr ha,by simp⟩
  have he:=du x hx g h hg hh (st+(a:Fin n))
    (List.mem_append_right _ PA) (List.mem_append_left _ Mz)
  have hd:= (List.nodup_flatMap.mp (cM x hx).1).1 g hg
  rw [←he] at Mz
  exact List.disjoint_left.mp hd.disjoint Mz PA
theorem av.qB {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (hs:av x a st) (hx:2*x.card<n) (ha:0<a)
    (he:st+ ((2*a:ℕ) :Fin n) ∉x)
    (S9:st+ ((2*a:ℕ) :Fin n) ∉fac x) :bK x a st:=by
  refine ⟨hs,?_⟩
  intro lF
  have hm:=lF.matched hx 0 (by omega)
  simp only [Nat.cast_zero,add_zero] at hm
  exact hm.elim he S9
end aa.cT
namespace aa.cT
open ag ak aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem bn.length_lt {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (h:bn a st x) :2*a<n:=by
  have hb:iv x a st:= ⟨h.1,h.2.1⟩
  have hm: ∀j<2*a,st+(j:Fin n) ∈x∨st+(j:Fin n) ∈fac x:=by
    intro j hj
    by_cases cR:j<a
    ·exact Or.inl (h.1 j cR)
    · have hh:=hb.kG (j-a) (by omega)
      rw [Nat.add_sub_cancel' (by omega:a≤j)] at hh
      exact Or.inr hh
  by_contra hn
  have hj: (2*a)%n<2*a:= (Nat.mod_lt _ (NeZero.pos n)).trans_le (by omega)
  have hh:=hm ((2*a)%n) hj
  have hc: (((2*a)%n:ℕ) :Fin n) = ((2*a:ℕ) :Fin n) :=by
    apply Fin.ext
    simp only [Fin.val_natCast,Nat.mod_mod]
  rw [hc] at hh
  exact hh.elim h.2.2.1 h.2.2.2
theorem bn.F6 {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (h:bn a st x) :
    ar a<:+ (word x).rotate (st+((2*a:ℕ) :Fin n)).val:=by
  classical
  let c:Fin n:=st+((2*a:ℕ) :Fin n)
  let L:= (word x).rotate c.val
  have hl:L.length=n:=by simp [L,word]
  have hn:=h.length_lt
  have he: ∀j:ℕ,c+((n-2*a+j:ℕ) :Fin n) =st+(j:Fin n) :=by
    intro j
    dsimp [c]
    rw [add_assoc,←Nat.cast_add]
    have hh:2*a+(n-2*a+j) =n+j:=by omega
    rw [hh,Nat.cast_add,Fin.natCast_self,zero_add]
  have hd:L.drop (n-2*a) =ar a:=by
    apply List.ext_getElem
    ·simp only [List.length_drop,hl,bI];omega
    · intro j hj cR
      have oI:j<2*a:=by simpa only [bI] using cR
      have hh:=cJ x c (n-2*a+j) (by omega)
      rw [he] at hh
      have JJ: (L.drop (n-2*a)).getD j false=L.getD (n-2*a+j) false:=by
        simp [List.getD_eq_getElem?_getD,List.getElem?_drop]
      have cd:decide (st+(j:Fin n) ∈x) =decide (j<a) :=by
        by_cases gX:j<a
        ·simp [h.1 j gX,gX]
        · have hh:=h.2.1 (j-a) (by omega)
          rw [Nat.add_sub_cancel' (by omega:a≤j)] at hh
          simp [hh,gX]
      have HA: (L.drop (n-2*a)).getD j false= (ar a).getD j false:=by
        rw [JJ,show L= (word x).rotate c.val from rfl,hh,cd,fu a j oI]
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem cR,Option.getD_some] using HA
  refine ⟨L.take (n-2*a),?_⟩
  rw [←hd,List.take_append_drop]
theorem bn.HQ {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (h:bn a st x) (hx:2*x.card<n) (ha:0<a) :av x a st:=by
  classical
  let c:Fin n:=st+((2*a:ℕ) :Fin n)
  obtain ⟨Ds,ax,hD,bD,kb⟩ :=dm x hx c h.2.2.1 h.2.2.2
  have hlen: (xU Ds).length=n:=by rw [←bD];simp [word]
  have hM:ar a<:+xU Ds:=by rw [←bD];exact h.F6
  have jI: (fU Ds).getD ((xU Ds).length-1) false=true:=by
    rw [hlen,←kb,cJ _ c _ (by have:=NeZero.pos n;omega)]
    apply decide_eq_true
    have hb:iv x a st:= ⟨h.1,h.2.1⟩
    have hm:=hb.kG (a-1) (by omega)
    convert hm using 1
    have hn:=h.length_lt
    have he:c+((n-1:ℕ) :Fin n) =st+((a+(a-1) :ℕ) :Fin n) :=by
      dsimp [c]
      rw [add_assoc,←Nat.cast_add]
      have hh:2*a+(n-1) =n+(a+(a-1)) :=by omega
      rw [hh,Nat.cast_add,Fin.natCast_self,zero_add]
    exact he
  have hm:=rn Ds ax hD a ha c hM jI
  rw [hlen] at hm
  have he: ∀j:ℕ,c+((n-2*a+j:ℕ) :Fin n) =st+(j:Fin n) :=by
    intro j
    dsimp [c]
    rw [add_assoc,←Nat.cast_add]
    have hh:2*a+(n-2*a+j) =n+j:=by have:=h.length_lt;omega
    rw [hh,Nat.cast_add,Fin.natCast_self,zero_add]
  have MA: ∀j:ℕ,c+((n-2*a+a+j:ℕ) :Fin n) =st+((a+j:ℕ) :Fin n) :=by
    intro j;simpa only [Nat.add_assoc] using he (a+j)
  simp only [he,MA] at hm
  rw [←bD] at hm
  have ms:=kc x hx c h.2.2.1 h.2.2.2
  have nt:=ms.mem_iff.mp hm
  obtain ⟨g,hg,Da⟩ :=List.mem_map.mp nt
  have hp:=Prod.mk.inj Da
  refine ⟨g,hg,?_,hp.1,hp.2⟩
  simp only [dr.speed,hp.1,List.length_map,List.length_range]
theorem bn.np {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (h:bn a st x) (hx:2*x.card<n) (ha:0<a) :bK x a st:=
  (h.HQ hx ha).qB hx ha h.2.2.1 h.2.2.2
theorem jL (x:Finset (Fin n))
    (hx:2*x.card<n) (a:ℕ) (ha:0<a) (st:Fin n)
    (ho:bn a st (fac x) ∨bn a (st+(a:Fin n)) (fac x)) :
    bK (fac x) a st∨
      (bK (fac x) a (st+(a:Fin n)) ∧
        bn a (st+(a:Fin n)) (fac x)) :=by
  have hy:2*(fac x).card<n:=by rw [c0 x hx];exact hx
  rcases ho with ho | ho
  ·exact Or.inl (ho.np hy ha)
  ·exact Or.inr ⟨ho.np hy ha,ho⟩
theorem iw (x:Finset (Fin n)) (hx:2*x.card<n) :
    mm x↔ ∀st,bK x (v1 x) st→
      ¬bn (v1 x) (st+(v1 x:Fin n)) (fac x) →
      bK (fac x) (v1 x) st:=by
  constructor
  · intro hs st ia hm
    rcases hs st ia with hs | hs
    ·exact hs
    ·exact (hm hs.2).elim
  · intro hc st ia
    by_cases hm:bn (v1 x) (st+(v1 x:Fin n)) (fac x)
    ·exact jL x hx (v1 x) (iV x) st (Or.inr hm)
    exact Or.inl (hc st ia hm)
end aa.cT
namespace aa.ay
open ak ag Fin.CommRing
theorem jg {D H:List Bool} {o f:ℕ}
    (hh: (o,H) ∈bY D) :
    (Gl.mk (b5 H) (bz H)).shift o∈bE (f+1) D:=by
  rw [cC]
  exact List.mem_flatMap.mpr ⟨(o,H),hh,List.mem_map.mpr
    ⟨⟨b5 H,bz H⟩,List.mem_cons_self,rfl⟩⟩
variable {n:ℕ} [NeZero n]
def fm (c:Fin n) (o:ℕ) (g:Gl) :dr n:=
  ⟨g.A.map (fun j=>c+((o+j:ℕ) :Fin n)),
   g.B.map (fun j=>c+((o+j:ℕ) :Fin n))⟩
theorem jh {x:Finset (Fin n)} {oD:ℕ×List Bool} {g:Gl}
    (hD:oD∈blocks ((word x).rotate (bR x).val)) (hg:g∈gamma oD.2) :
    fm (bR x) oD.1 g∈aL x:=
  List.mem_flatMap.mpr ⟨oD,hD,List.mem_map.mpr ⟨g,hg,rfl⟩⟩
end aa.ay
namespace aa.cT
open ak ag aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem ix (x:Finset (Fin n)) (hx:2*x.card<n)
    (a:ℕ) (ha:0<a) (st:Fin n) (g:dr n) (hg:g∈aL x)
    (hp:st∈g.A++g.B) (hs:g.speed≠a) : ¬av x a st:=by
  rintro ⟨q,hq,Mf,hA,hB⟩
  have hpq:st∈q.A:=by
    rw [hA]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr ha,by simp⟩
  have he:=du x hx g q hg hq st hp
    (List.mem_append_left _ hpq)
  exact hs (he▸Mf)
end aa.cT
namespace aa.ay
open ak ag Fin.CommRing
theorem tw (H:List Bool) (hH:ah H) (ax:H≠ [])
    (u:ℕ) (E:List Bool) (hE: (u,E) ∈children H) :
    u+E.length∈b5 H++bz H:=by
  simp only [children,List.mem_append,List.mem_map,List.mem_singleton] at hE
  rcases hE with (hE | hE) | hE
  · obtain ⟨⟨l,r⟩,HR,he⟩ :=hE
    cases he
    have hr:r∈b5 H:=List.mem_of_mem_tail (List.of_mem_zip HR).2
    have b4:=d6 (om H) HR
    have hb:= (Ah H hH).1 r hr
    have he:l+1+(aR H (l+1) r).length=r:=by
      rw [iH H _ hb.1.le];omega
    rw [he]
    exact List.mem_append_left _ hr
  · obtain ⟨⟨l,r⟩,HR,he⟩ :=hE
    cases he
    have hr:r∈bz H:=List.mem_of_mem_tail (List.of_mem_zip HR).2
    have b4:=d6 (oo H hH.1) HR
    have hb:= (Ah H hH).2 r hr
    have he:l+1+((aR H (l+1) r).map not).length=r:=by
      rw [List.length_map,iH H _ hb.1.le];omega
    rw [he]
    exact List.mem_append_right _ hr
  · cases hE
    have aH:=cA hH ax
    have dV: (bz H).headD 0=aq H (aD H) :=by
      simpa [bz,List.map_reverse] using gr H aH
    have hs:=aQ H hH.1 aH le_rfl
    have he:aI H+((aR H (aI H) ((bz H).headD 0)).map not).length=
        aq H (aD H) :=by
      rw [dV,List.length_map,iH H _ hs.2.1.le];omega
    rw [he]
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨aD H-1,List.mem_reverse.mpr (List.mem_range.mpr (by omega)),by congr 1;omega⟩
theorem k8 (P:List Bool) (hP:ah P)
    (a f:ℕ) (ha:0<a) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length∈
      bE (f+1) (P++ar a) :=by
  have hh:=vH P (ar a) hP (eo a)
    (by intro he;have:=congrArg List.length he;simp at this;omega)
    (by intro t ht b4;exact d5 a t ht (by simpa using b4))
  simpa [(dt a).1,(dt a).2] using jg (f:=f) hh
theorem sA (P:List Bool) (hP:ah P) (a:ℕ) :
    a≤aD (P++ar a) :=by
  have hh:=cP (P++ar a) (t:=P.length+a) (by simp;omega)
  have he:aA (P++ar a) (P.length+a) =aA (ar a) a:=by
    simp only [aA,List.take_append,
      List.take_of_length_le (by omega:P.length≤P.length+a),
      Nat.add_sub_cancel_left,bB,hP.1,zero_add]
  rw [he,bF] at hh
  simp only [min_self,Nat.sub_self,Nat.zero_min,Nat.cast_zero,sub_zero] at hh
  exact_mod_cast hh
variable {n:ℕ} [NeZero n]
def vI (x:Finset (Fin n)) (a:ℕ) (st:Fin n) :Prop:=
  ∃ oD∈blocks ((word x).rotate (bR x).val),∃o H,
    (o,H) ∈bY oD.2∧ ∃u P,(u,P++ar a) ∈children H∧ah P∧
    st=bR x+ ((oD.1+o+u+P.length:ℕ) :Fin n)
end aa.ay
namespace aa.cT
open ak ag aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem n9 {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (hx:2*x.card<n) (ha:0<a) (hc:vI x a st) :
    bK x a st:=by
  obtain ⟨⟨d,D⟩,hD,o,H,hH,u,P,jM,hP,rfl⟩ :=hc
  have vi:=dx x hx (d,D) hD
  have hh:=bZ vi hH
  have BV:=dK H hh.1 hh.2 _ jM
  have xG:=kI H hh.1 hh.2 (cn vi hH) _ jM
  dsimp at BV xG
  have tJ:a<aD H:= (sA P hP a).trans_lt xG
  have hlen:H.length≤D.length:=c6 hH
  have xq: (Gl.mk (b5 H) (bz H)).shift o∈gamma D:=jg hH
  have Dh: (Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length∈
      bE D.length (P++ar a) :=by
    have J6:D.length≠0:=by
      simp only [List.length_append,bI] at BV
      omega
    obtain ⟨f,hf⟩ :=Nat.exists_eq_succ_of_ne_zero J6
    rw [hf]
    exact k8 P hP a f ha
  have E0:=eY hH jM Dh
  change (((Gl.mk (List.range a) ((List.range a).map (a+·))).shift P.length).shift u).shift o∈
    gamma D at E0
  have eD:=jh hD E0
  have wR:=jh hD xq
  have fD:=tw H hh.1 hh.2 u (P++ar a) jM
  simp only [List.length_append,bI] at fD
  constructor
  · refine ⟨_,eD,?_,?_,?_⟩
    ·simp [fm,Gl.shift,dr.speed]
    · simp only [fm,Gl.shift,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro j hj
      push_cast
      ring
    · simp only [fm,Gl.shift,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro j hj
      push_cast
      ring
  · apply ix x hx a ha _ _ wR
    · change _∈ ((b5 H).map (o+·)).map (fun j=>bR x+((d+j:ℕ) :Fin n)) ++
        ((bz H).map (o+·)).map (fun j=>bR x+((d+j:ℕ) :Fin n))
      rw [←List.map_append,←List.map_append]
      apply List.mem_map.mpr
      refine ⟨o+(u+(P.length+2*a)),List.mem_map.mpr ⟨_,fD,rfl⟩,?_⟩
      push_cast
      ring
    ·simpa [fm,Gl.shift,dr.speed,b5] using (ne_of_gt tJ)
end aa.cT
namespace aa.ay
open ak ag Fin.CommRing
variable {n:ℕ} [NeZero n]
def m1 (x:Finset (Fin n)) (a:ℕ) (st:Fin n) :Prop:=
  ∃ oD∈blocks ((word x).rotate (bR x).val),∃o H,
    (o,ar a) ∈bY oD.2∧
    (o+2*a,H) ∈bY oD.2∧a<aD H∧
    st=bR x+ ((oD.1+o:ℕ) :Fin n)
end aa.ay
namespace aa.cT
open ak ag aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem kL {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (hx:2*x.card<n) (ha:0<a) (hc:m1 x a st) :
    bK x a st:=by
  obtain ⟨⟨d,D⟩,hD,o,H,hM,hH,tJ,rfl⟩ :=hc
  have vi:=dx x hx (d,D) hD
  have hh:=bZ vi hH
  have xq: (Gl.mk (b5 H) (bz H)).shift (o+2*a) ∈gamma D:=
    jg hH
  have Dh: (Gl.mk (List.range a) ((List.range a).map (a+·))).shift o∈gamma D:=by
    simpa [gamma,(dt a).1,(dt a).2] using
      (jg (f:=D.length) hM)
  have eD:=jh hD Dh
  have wR:=jh hD xq
  have hzero:0∈b5 H:=by
    apply List.mem_map.mpr
    refine ⟨0,List.mem_range.mpr (by omega),?_⟩
    exact nP H hh.1 hh.2 (cn vi hH)
  constructor
  · refine ⟨_,eD,?_,?_,?_⟩
    ·simp [fm,Gl.shift,dr.speed]
    · simp only [fm,Gl.shift,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro j hj
      push_cast
      ring
    · simp only [fm,Gl.shift,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro j hj
      push_cast
      ring
  · apply ix x hx a ha _ _ wR
    · apply List.mem_append_left
      change _∈ ((b5 H).map (o+2*a+·)).map (fun j=>bR x+((d+j:ℕ) :Fin n))
      apply List.mem_map.mpr
      refine ⟨o+2*a,List.mem_map.mpr ⟨0,hzero,by simp⟩,?_⟩
      push_cast
      ring
    ·simpa [fm,Gl.shift,dr.speed,b5] using (ne_of_gt tJ)
def iy (x:Finset (Fin n)) (a:ℕ) (st:Fin n) :Prop:=
  vI (fac x) a st∨m1 (fac x) a st
theorem oa {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (hx:2*x.card<n) (ha:0<a) (hc:iy x a st) :
    bK (fac x) a st:=by
  have hy:2*(fac x).card<n:=by rw [c0 x hx];exact hx
  exact hc.elim (n9 hy ha) (kL hy ha)
end aa.cT
namespace aa.cT
open ag ak aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
def gT (g h:dr n) :Prop:=h=g∨h.A=g.B
theorem g8 (x:Finset (Fin n)) (hx:2*x.card<n)
    (g:dr n) (hg:g∈aL x) :g.B≠ [] :=by
  have hw:=gu x hx g hg
  intro he
  rw [he] at hw
  simp only [List.length_nil] at hw
  omega
theorem s5 (x:Finset (Fin n)) (hx:2*x.card<n) :
    (aL x).Nodup:=by
  have hp:= (List.nodup_flatMap.mp (cM x hx).1).2
  apply hp.imp_of_mem
  intro g h hg hh hd he
  subst h
  obtain ⟨p,hp⟩ :=List.exists_mem_of_ne_nil _ (g8 x hx g hg)
  exact List.disjoint_left.mp hd (List.mem_append_right _ hp) (List.mem_append_right _ hp)
theorem ro (x:Finset (Fin n)) (hx:2*x.card<n)
    (g j h:dr n) (hg:g∈aL x) (hj:j∈aL x)
    (hr:gT g h) (hs:gT j h) :g=j:=by
  rcases hr with hr | hr
  · subst h
    rcases hs with hs | hs
    ·exact hs
    · obtain ⟨p,hp⟩ :=List.exists_mem_of_ne_nil _ (g8 x hx j hj)
      exact du x hx g j hg hj p
        (List.mem_append_left _ (hs.symm▸hp)) (List.mem_append_right _ hp)
  · rcases hs with hs | hs
    · subst h
      obtain ⟨p,hp⟩ :=List.exists_mem_of_ne_nil _ (g8 x hx g hg)
      exact du x hx g j hg hj p
        (List.mem_append_right _ hp) (List.mem_append_left _ (hr.symm▸hp))
    · obtain ⟨p,hp⟩ :=List.exists_mem_of_ne_nil _ (g8 x hx g hg)
      have he:g.B=j.B:=hr.symm.trans hs
      exact du x hx g j hg hj p
        (List.mem_append_right _ hp) (List.mem_append_right _ (he▸hp))
theorem pl {α β:Type*} (xs:List α) (ys:List β)
    (oq:xs.Nodup) (Ta:ys.Nodup) (hlen:xs.length=ys.length)
    (R:α→β→Prop)
    (hinj: ∀g∈xs,∀j∈xs,∀h,R g h→R j h→ g=j)
    (hex: ∀g∈xs,∃h∈ys,R g h) :
    ∃ F: {g//g∈xs} → {h//h∈ys},
      Function.Bijective F∧ ∀g,R g.val (F g).val:=by
  classical
  let F: {g//g∈xs} → {h//h∈ys} :=fun g=>
    ⟨Classical.choose (hex g.val g.property),(Classical.choose_spec (hex g.val g.property)).1⟩
  have hF: ∀g,R g.val (F g).val:=fun g=>
    (Classical.choose_spec (hex g.val g.property)).2
  have hI:Function.Injective F:=by
    intro g j he
    apply Subtype.ext
    apply hinj g.val g.property j.val j.property (F g).val (hF g)
    rw [he]
    exact hF j
  have hc:Fintype.card {g//g∈xs} =Fintype.card {h//h∈ys} :=by
    rw [Fintype.card_of_subtype xs.toFinset (fun _=>List.mem_toFinset),
      Fintype.card_of_subtype ys.toFinset (fun _=>List.mem_toFinset),
      List.toFinset_card_of_nodup oq,List.toFinset_card_of_nodup Ta]
    exact hlen
  exact ⟨F,(Fintype.bijective_iff_injective_and_card F).mpr ⟨hI,hc⟩,hF⟩
noncomputable def dc (x:Finset (Fin n)) (a:ℕ) :List (dr n) :=by
  classical
  exact (aL x).filter (fun g=>decide (g.speed=a))
@[simp] theorem ey (x:Finset (Fin n)) (a:ℕ) (g:dr n) :
    g∈dc x a↔g∈aL x∧g.speed=a:=by
  classical
  simp [dc]
private theorem nH (gs:List (dr n)) (a:ℕ) (ha:0<a) :
    (gs.filter (fun g=>decide (g.speed=a))).length=
      (gs.filter (fun g=>decide (a-1<g.speed))).length-
      (gs.filter (fun g=>decide (a<g.speed))).length:=by
  have hc: (gs.filter (fun g=>decide (a-1<g.speed))).length=
      (gs.filter (fun g=>decide (g.speed=a))).length+
      (gs.filter (fun g=>decide (a<g.speed))).length:=by
    induction gs with
    | nil=>simp
    | cons g gs ih=>
      by_cases he:g.speed=a
      · have hl:a-1<g.speed:=by omega
        have hn: ¬a<g.speed:=by omega
        simp [he,hl,hn,ih,show a-1<a from by omega]
        omega
      · by_cases hl:a<g.speed
        · have MB:a-1<g.speed:=by omega
          simp [he,hl,MB,ih,Nat.add_assoc]
        · have MB: ¬a-1<g.speed:=by omega
          simp [he,hl,MB,ih]
  omega
theorem pn (x:Finset (Fin n)) (hx:2*x.card<n)
    (a:ℕ) (ha:0<a) : (dc x a).length= (dc (fac x) a).length:=by
  have hy:2*(fac x).card<n:=by rw [c0 x hx];exact hx
  unfold dc
  rw [nH _ a ha,nH _ a ha,
    dn x hx (a-1),dn x hx a,
    dn (fac x) hy (a-1),dn (fac x) hy a]
  simp only [iG x hx]
theorem o6 (x:Finset (Fin n)) (hx:2*x.card<n)
    (a:ℕ) (ha:0<a)
    (hex: ∀g∈dc x a,
      ∃h∈dc (fac x) a,gT g h)
    (h:dr n) (hh:h∈dc (fac x) a) :
    ∃g∈dc x a,gT g h:=by
  classical
  have hy:2*(fac x).card<n:=by rw [c0 x hx];exact hx
  obtain ⟨F,hF,hR⟩ :=pl (dc x a)
    (dc (fac x) a)
    ((s5 x hx).filter _) ((s5 _ hy).filter _)
    (pn x hx a ha) gT
    (fun g hg j hj h hr hs=>ro x hx g j h
      ((ey x a g).mp hg).1 ((ey x a j).mp hj).1 hr hs) hex
  obtain ⟨g,hg⟩ :=hF.2 ⟨h,hh⟩
  exact ⟨g.val,g.property,by simpa only [hg] using hR g⟩
end aa.cT
namespace aa.cT
open ag ak aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
def df (a:ℕ) (st:Fin n) :dr n:=
  ⟨(List.range a).map (fun j:ℕ=>st+(j:Fin n)),
   (List.range a).map (fun j=>st+((a+j:ℕ) :Fin n))⟩
@[simp] theorem g9 (a:ℕ) (st:Fin n) :
    (df a st).speed=a:=by simp [df,dr.speed]
theorem dY (x:Finset (Fin n)) (a:ℕ) (st:Fin n) :
    av x a st↔df a st∈aL x:=by
  constructor
  · rintro ⟨g,hg,_,hA,hB⟩
    have he:g=df a st:=by cases g;simp_all [df]
    exact he▸hg
  · intro h
    exact ⟨_,h,g9 a st,rfl,rfl⟩
theorem j7 (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) (g:dr n) (hg:g∈aL x)
    (ha:g.speed=v1 x) : ∃st,g=df (v1 x) st:=by
  obtain ⟨st,hA,hB⟩ :=sK x hx g hg (ha.trans (yi x hx aH))
  rw [ha] at hA hB
  change g.A= ((List.range (v1 x)).flatMap (fun j:ℕ=> [(j:Fin n)])).map
    (fun j=>st+j) at hA
  simp only [←List.map_eq_flatMap,List.map_map,Function.comp_def] at hA
  refine ⟨st,?_⟩
  cases g
  simp_all [df]
theorem j8 (a:ℕ) (ha:0<a) :
    Function.Injective (fun st:Fin n=> (df a st).A) :=by
  intro s t he
  have hh:=congrArg (fun L:List (Fin n) =>L[0]?) he
  simpa [df,List.getElem?_map,List.getElem?_range,ha] using hh
theorem s6 (a:ℕ) (st:Fin n) :
    (df a st).B= (df a (st+(a:Fin n))).A:=by
  simp [df,Nat.cast_add,add_assoc]
theorem k4 (a:ℕ) (ha:0<a) (s t:Fin n) :
    gT (df a s) (df a t) ↔
      t=s∨t=s+(a:Fin n) :=by
  constructor
  · rintro (he | he)
    ·exact Or.inl (j8 a ha (congrArg dr.A he))
    · rw [s6] at he
      exact Or.inr (j8 a ha he)
  · rintro (rfl | rfl)
    ·exact Or.inl rfl
    ·exact Or.inr (s6 a s).symm
def fc (x:Finset (Fin n)) :Prop:=
  ∀ st,av x (v1 x) st→
    av (fac x) (v1 x) st∨
      (av (fac x) (v1 x) (st+(v1 x:Fin n)) ∧
        (¬ av x (v1 x) (st+((2*v1 x:ℕ) :Fin n)) →
          bn (v1 x) (st+(v1 x:Fin n)) (fac x)))
theorem rp (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) (hf:fc x) :
    ∀ g∈dc x (v1 x),
      ∃h∈dc (fac x) (v1 x),gT g h:=by
  intro g hg
  obtain ⟨HS,Cj⟩ := (ey x (v1 x) g).mp hg
  obtain ⟨s,rfl⟩ :=j7 x hx aH g HS Cj
  have hs:= (dY x (v1 x) s).mpr HS
  rcases hf s hs with h | ⟨h,_⟩
  · exact ⟨_,(ey _ _ _).mpr
      ⟨(dY _ _ _).mp h,g9 _ _⟩,Or.inl rfl⟩
  · exact ⟨_,(ey _ _ _).mpr
      ⟨(dY _ _ _).mp h,g9 _ _⟩,
      (k4 _ (iV x) _ _).mpr (Or.inr rfl)⟩
theorem iW (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) (hf:fc x) (t:Fin n)
    (ht:av (fac x) (v1 x) t) :
    ∃s,av x (v1 x) s∧ (t=s∨t=s+(v1 x:Fin n)) :=by
  have hm:df (v1 x) t∈dc (fac x) (v1 x) :=
    (ey _ _ _).mpr
      ⟨(dY _ _ _).mp ht,g9 _ _⟩
  obtain ⟨g,hg,hr⟩ :=o6 x hx (v1 x) (iV x)
    (rp x hx aH hf) _ hm
  obtain ⟨HS,Cj⟩ := (ey _ _ _).mp hg
  obtain ⟨s,rfl⟩ :=j7 x hx aH g HS Cj
  exact ⟨s,(dY _ _ _).mpr HS,
    (k4 _ (iV x) _ _).mp hr⟩
theorem i9 (x:Finset (Fin n))
    (hx:2*x.card<n) (aH:0<x.card) (hf:fc x)
    (st:Fin n) (hs:bK x (v1 x) st)
    (ht:av (fac x) (v1 x) st) :bK (fac x) (v1 x) st:=by
  refine ⟨ht,?_⟩
  intro hn
  obtain ⟨q,hq,he | he⟩ :=iW x hx aH hf _ hn
  ·exact hs.2 (he.symm▸hq)
  · have QT:st+(v1 x:Fin n) =q:=by
      apply add_right_cancel (b:= (v1 x:Fin n))
      calc
        (st+(v1 x:Fin n))+(v1 x:Fin n) =st+((2*v1 x:ℕ) :Fin n) :=by push_cast;ring
        _=q+(v1 x:Fin n) :=he
    exact n8 x hx (v1 x) (iV x) st ⟨hs.1,QT.symm▸hq⟩
theorem nq (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) (hf:fc x) :mm x:=by
  intro st hs
  rcases hf st hs.1 with ht | ⟨ht,ho⟩
  ·exact Or.inl (i9 x hx aH hf st hs ht)
  · have p7:=ho hs.2
    exact Or.inr ⟨p7.np (by rw [c0 x hx];exact hx) (iV x),p7⟩
end aa.cT
namespace aa.aY
open ak ag aa.ay Fin.CommRing
theorem jN (D:List Bool) (o e j:ℕ) (hj:j< (aR D o e).length) :
    o+j<D.length∧ (aR D o e).getD j false=D.getD (o+j) false:=by
  have hh:=hj
  simp only [aR,List.length_take,List.length_drop] at hh
  refine ⟨by omega,?_⟩
  simp only [aR,List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by omega:j<e-o),List.getElem?_drop]
theorem fw (D:List Bool) {o:ℕ} {h:List Bool}
    (ho: (o,h) ∈bY D) (j:ℕ) (hj:j<h.length) :
    o+j<D.length∧h.getD j false=D.getD (o+j) false:=by
  obtain ⟨⟨b,e⟩,hb,he⟩ :=List.mem_map.mp ho
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  exact jN D b e j hj
theorem ob (D:List Bool) {o:ℕ} {h:List Bool}
    (ho: (o,h) ∈blocks D) (j:ℕ) (hj:j<h.length) :
    o+j<D.length∧h.getD j false=D.getD (o+j) false:=by
  obtain ⟨⟨b,e⟩,hb,he⟩ :=List.mem_map.mp ho
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  exact jN D (b+1) e j hj
theorem fR (D:List Bool) (o e j:ℕ) (hj:j< ((aR D o e).map not).length) :
    o+j<D.length∧ ((aR D o e).map not).getD j false=xor true (D.getD (o+j) false) :=by
  rw [List.length_map] at hj
  obtain ⟨h1,h2⟩ :=jN D o e j hj
  refine ⟨h1,?_⟩
  rw [←h2]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
theorem F7 (h:List Bool) (oE:ℕ×List Bool) (hE:oE∈children h) :
    ∃ fl:Bool,∀j<oE.2.length,
      oE.1+j<h.length∧oE.2.getD j false=xor fl (h.getD (oE.1+j) false) :=by
  simp only [children,List.mem_append,List.mem_map,List.mem_singleton] at hE
  rcases hE with (⟨ab,-,rfl⟩ | ⟨ab,-,rfl⟩) | rfl
  ·exact ⟨false,fun j hj=>by simpa using jN h _ _ j hj⟩
  ·exact ⟨true,fun j hj=>fR h _ _ j hj⟩
  ·exact ⟨true,fun j hj=>fR h _ _ j hj⟩
theorem Ai (D:List Bool) (hD:ah D) :
    (∀p∈b5 D,p<D.length∧D.getD p false=true) ∧
    (∀p∈bz D,p<D.length∧D.getD p false=false) :=by
  constructor
  · intro p hp
    obtain ⟨j,hj,rfl⟩ :=List.mem_map.mp hp
    have cR:=List.mem_range.mp hj
    have hs:=bg D (by omega:1≤j+1) (by omega)
    exact ⟨hs.1.trans_le (ba D).1,hs.2.1⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ :=List.mem_map.mp hp
    have cR:=List.mem_range.mp (List.mem_reverse.mp hj)
    have hs:=aQ D hD.1 (by omega:1≤j+1) (by omega)
    exact ⟨hs.2.1,by simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hs.2.1,Option.getD_some] using hs.2.2.1⟩
theorem D9 (c5:ℕ) : ∀ (D:List Bool),ah D→ ∀g∈bE c5 D,
    ∃ b:Bool,(∀p∈g.A,p<D.length∧D.getD p false=b) ∧
      (∀p∈g.B,p<D.length∧D.getD p false= !b) :=by
  induction c5 with
  | zero=>intro D _ g hg;simp [bE] at hg
  | succ c5 ih=>
    intro D hD g hg
    rw [cC] at hg
    obtain ⟨⟨o,h⟩,ho,wS⟩ :=List.mem_flatMap.mp hg
    obtain ⟨q,F8,rfl⟩ :=List.mem_map.mp wS
    have hh:=bZ hD ho
    obtain ⟨b,hA,hB⟩ : ∃b:Bool,(∀p∈q.A,p<h.length∧h.getD p false=b) ∧
        (∀p∈q.B,p<h.length∧h.getD p false= !b) :=by
      rcases List.mem_cons.mp F8 with rfl | jM
      ·exact ⟨true,(Ai h hh.1).1,(Ai h hh.1).2⟩
      · obtain ⟨oE,hE,F9⟩ :=List.mem_flatMap.mp jM
        obtain ⟨r,hr,rfl⟩ :=List.mem_map.mp F9
        obtain ⟨b',oQ,C7⟩ :=ih oE.2 (c4 h hh.1 hh.2 oE hE) r hr
        obtain ⟨fl,s7⟩ :=F7 h oE hE
        refine ⟨xor fl b',?_,?_⟩
        · intro p hp
          obtain ⟨p',bl,rfl⟩ :=List.mem_map.mp hp
          obtain ⟨h1,h2⟩ :=oQ p' bl
          obtain ⟨h3,h4⟩ :=s7 p' h1
          refine ⟨h3,?_⟩
          rw [←h2,h4];cases fl<;>simp
        · intro p hp
          obtain ⟨p',bl,rfl⟩ :=List.mem_map.mp hp
          obtain ⟨h1,h2⟩ :=C7 p' bl
          obtain ⟨h3,h4⟩ :=s7 p' h1
          refine ⟨h3,?_⟩
          rw [h4] at h2
          cases fl<;>cases b' <;>simp_all
    refine ⟨b,?_,?_⟩
    · intro p hp
      obtain ⟨p',bl,rfl⟩ :=List.mem_map.mp hp
      obtain ⟨h1,h2⟩ :=hA p' bl
      obtain ⟨h3,h4⟩ :=fw D ho p' h1
      exact ⟨h3,h4▸h2⟩
    · intro p hp
      obtain ⟨p',bl,rfl⟩ :=List.mem_map.mp hp
      obtain ⟨h1,h2⟩ :=hB p' bl
      obtain ⟨h3,h4⟩ :=fw D ho p' h1
      exact ⟨h3,h4▸h2⟩
variable {n:ℕ} [NeZero n]
theorem Ea (x:Finset (Fin n)) (hx:2*x.card<n) (g:dr n) (hg:g∈aL x) :
    ∃b:Bool,(∀p∈g.A,decide (p∈x) =b) ∧ (∀p∈g.B,decide (p∈x) = !b) :=by
  classical
  obtain ⟨oD,eM,wS⟩ :=List.mem_flatMap.mp hg
  obtain ⟨g0,vn,rfl⟩ :=List.mem_map.mp wS
  have pq:=dx x hx oD eM
  obtain ⟨b,hA,hB⟩ :=D9 _ oD.2 pq g0 vn
  have hlen: ((word x).rotate (bR x).val).length=n:=by simp [word]
  have key: ∀p,p<oD.2.length→decide (bR x+ ((oD.1+p:ℕ) :Fin n) ∈x) =
      oD.2.getD p false:=by
    intro p hp
    obtain ⟨h1,h2⟩ :=ob _ eM p hp
    rw [h2,cJ x _ _ (by omega)]
  refine ⟨b,?_,?_⟩
  · intro p hp
    obtain ⟨p',bl,rfl⟩ :=List.mem_map.mp hp
    rw [key p' (hA p' bl).1,(hA p' bl).2]
  · intro p hp
    obtain ⟨p',bl,rfl⟩ :=List.mem_map.mp hp
    rw [key p' (hB p' bl).1,(hB p' bl).2]
theorem av.bits {x:Finset (Fin n)} {a:ℕ} {st:Fin n} (hx:2*x.card<n)
    (hs:av x a st) (ha:0<a) :
    (st∈x∧ (∀j<a,st+ (j:Fin n) ∈x) ∧ ∀j<a,st+ ((a+j:ℕ) :Fin n) ∉x) ∨
    (st∉x∧ (∀j<a,st+ (j:Fin n) ∉x) ∧ ∀j<a,st+ ((a+j:ℕ) :Fin n) ∈x) :=by
  classical
  obtain ⟨g,hg,-,hA,hB⟩ :=hs
  obtain ⟨b,Tb,Tc⟩ :=Ea x hx g hg
  have oQ: ∀j<a,decide (st+ (j:Fin n) ∈x) =b:=fun j hj=>
    Tb _ (by rw [hA];exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  have C7: ∀j<a,decide (st+ ((a+j:ℕ) :Fin n) ∈x) = !b:=fun j hj=>
    Tc _ (by rw [hB];exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  have h0:=oQ 0 ha
  simp only [Nat.cast_zero,add_zero] at h0
  cases b
  · right
    refine ⟨by simpa using h0,fun j hj=>by simpa using oQ j hj,fun j hj=>by
      simpa using C7 j hj⟩
  · left
    refine ⟨by simpa using h0,fun j hj=>by simpa using oQ j hj,fun j hj=>by
      simpa using C7 j hj⟩
theorem av.Di {x:Finset (Fin n)} {a:ℕ} {st:Fin n}
    (hs:av x a st) (hx:2*x.card<n) (j:ℕ) (hj:j<2*a) :
    st+ (j:Fin n) ∈x∨st+ (j:Fin n) ∈fac x:=by
  obtain ⟨g,hg,_,hA,hB⟩ :=hs
  apply (cM x hx).2 _ |>.mp
  apply List.mem_flatMap.mpr
  refine ⟨g,hg,?_⟩
  by_cases gX:j<a
  · apply List.mem_append_left
    rw [hA]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr gX,rfl⟩
  · apply List.mem_append_right
    rw [hB]
    refine List.mem_map.mpr ⟨j-a,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_cancel' (by omega:a≤j)]
end aa.aY
namespace aa.aY
open ak ag aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem av.k5 {x:Finset (Fin n)} {a:ℕ} {st:Fin n} (hx:2*x.card<n)
    (hs:av x a st) :0<a:=by
  obtain ⟨g,hg,E1,-⟩ :=hs
  have:= (gu x hx g hg).2
  simp only [dr.speed] at E1
  omega
theorem ym (x:Finset (Fin n)) (hx:2*x.card<n) (a:ℕ)
    (st:Fin n) (hs:av x a st) (hi:st∉x)
    (h0:hY (fac x) st=0) :av (fac x) a st:=by
  have ha:=hs.k5 hx
  rcases hs.bits hx ha with ⟨h,-⟩ | ⟨-,hA,hB⟩
  ·exact absurd h hi
  have fC:2* (fac x).card<n:=by rw [c0 x hx];exact hx
  apply dO (fac x) fC a ha st h0
  · intro j hj
    have:= (hs.Di hx j (by omega)).resolve_left (hA j hj)
    exact this
  · intro j hj hf
    exact Finset.disjoint_left.mp (bJ x hx) (hB j hj) hf
end aa.aY
namespace aa.aY
open ak
def Dj (L:List Bool) (i a:ℕ) :Prop:=
  ∀j<a,j≤ i∧L.getD (i-j) false=L.getD i false
def E3 (L:List Bool) (i a:ℕ) :Prop:=
  ∀j<a,i+j<L.length∧L.getD (i+j) false=L.getD i false
def aU (a:ℕ) (L:List Bool) :Prop:=
  (∀ i,i+1<L.length→L.getD i false≠L.getD (i+1) false→
      Dj L i a∧E3 L (i+1) a) ∧
  (L= [] ∨ (E3 L 0 a∧Dj L (L.length-1) a))
theorem cH (L1 L2:List Bool) {i:ℕ} (h:i<L1.length) :
    (L1++L2).getD i false=L1.getD i false:=List.getD_append _ _ _ _ h
theorem cj (L1 L2:List Bool) {i:ℕ} (h:L1.length≤ i) :
    (L1++L2).getD i false=L2.getD (i-L1.length) false:=List.getD_append_right _ _ _ _ h
theorem aU.append {a:ℕ} {L1 L2:List Bool} (h1:aU a L1) (h2:aU a L2) :
    aU a (L1++L2) :=by
  obtain ⟨c1,e1⟩ :=h1
  obtain ⟨c2,e2⟩ :=h2
  have hlen: (L1++L2).length=L1.length+L2.length:=List.length_append
  constructor
  · intro i hi ax
    rw [hlen] at hi
    by_cases hA:i+1<L1.length
    · rw [cH _ _ (by omega),cH _ _ hA] at ax
      obtain ⟨hb,hf⟩ :=c1 i hA ax
      constructor
      · intro j hj
        obtain ⟨h1,h2⟩ :=hb j hj
        refine ⟨h1,?_⟩
        rw [cH _ _ (by omega),cH _ _ (by omega),h2]
      · intro j hj
        obtain ⟨h1,h2⟩ :=hf j hj
        refine ⟨by rw [hlen];omega,?_⟩
        rw [cH _ _ h1,cH _ _ hA,h2]
    by_cases hB:L1.length≤ i
    · rw [cj _ _ hB,cj _ _ (by omega)] at ax
      have iP:i-L1.length+1<L2.length:=by omega
      rw [show i+1-L1.length=i-L1.length+1 by omega] at ax
      obtain ⟨hb,hf⟩ :=c2 (i-L1.length) iP ax
      constructor
      · intro j hj
        obtain ⟨h1,h2⟩ :=hb j hj
        refine ⟨by omega,?_⟩
        rw [cj _ _ (by omega),cj _ _ hB,
          show i-j-L1.length=i-L1.length-j by omega,h2]
      · intro j hj
        obtain ⟨h1,h2⟩ :=hf j hj
        refine ⟨by rw [hlen];omega,?_⟩
        rw [cj _ _ (by omega),cj _ _ (by omega),
          show i+1+j-L1.length=i-L1.length+1+j by omega,
          show i+1-L1.length=i-L1.length+1 by omega,h2]
    ·
      have je:i+1=L1.length:=by omega
      have ux:L1≠ [] :=by intro h;simp [h] at je
      have De:L2≠ [] :=by intro h;simp [h] at hi;omega
      obtain ⟨-,hb⟩ :=e1.resolve_left ux
      obtain ⟨hf,-⟩ :=e2.resolve_left De
      constructor
      · intro j hj
        obtain ⟨h1,h2⟩ :=hb j hj
        refine ⟨by omega,?_⟩
        rw [cH _ _ (by omega),cH _ _ (by omega),
          show i=L1.length-1 by omega,h2]
      · intro j hj
        obtain ⟨h1,h2⟩ :=hf j hj
        refine ⟨by rw [hlen];omega,?_⟩
        rw [cj _ _ (by omega),cj _ _ (by omega),
          show i+1+j-L1.length=0+j by omega,
          show i+1-L1.length=0 by omega,h2]
  · by_cases ux:L1= []
    ·subst ux;simpa using e2
    by_cases De:L2= []
    ·subst De;simpa using e1
    right
    obtain ⟨Td,-⟩ :=e1.resolve_left ux
    obtain ⟨-,sP⟩ :=e2.resolve_left De
    have kX:=List.length_pos_iff.mpr ux
    have Hs:=List.length_pos_iff.mpr De
    constructor
    · intro j hj
      obtain ⟨h1,h2⟩ :=Td j hj
      refine ⟨by rw [hlen];omega,?_⟩
      rw [cH _ _ h1,cH _ _ kX,h2]
    · intro j hj
      obtain ⟨h1,h2⟩ :=sP j hj
      refine ⟨by rw [hlen];omega,?_⟩
      rw [hlen,cj _ _ (by omega),cj _ _ (by omega),
        show L1.length+L2.length-1-j-L1.length=L2.length-1-j by omega,
        show L1.length+L2.length-1-L1.length=L2.length-1 by omega,h2]
theorem fZ (a:ℕ) :aU a [] := ⟨fun i hi=>by simp at hi,Or.inl rfl⟩
theorem dv (L:List Bool) {i:ℕ} (h:i<L.length) :
    (L.map not).getD i false= !(L.getD i false) :=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
theorem aU.E4 {a:ℕ} {L:List Bool} (hg:aU a L) :aU a (L.map not) :=by
  obtain ⟨c,e⟩ :=hg
  have hl: (L.map not).length=L.length:=List.length_map _
  constructor
  · intro i hi ax
    rw [hl] at hi
    rw [dv _ (by omega),dv _ hi] at ax
    obtain ⟨hb,hf⟩ :=c i hi (by intro h;exact ax (by rw [h]))
    constructor
    · intro j hj
      obtain ⟨h1,h2⟩ :=hb j hj
      exact ⟨h1,by rw [dv _ (by omega),dv _ (by omega),h2]⟩
    · intro j hj
      obtain ⟨h1,h2⟩ :=hf j hj
      exact ⟨by rw [hl];exact h1,by rw [dv _ h1,dv _ hi,h2]⟩
  · by_cases hL:L= []
    ·left;simp [hL]
    rcases e with h | ⟨hf,hb⟩
    ·exact absurd h hL
    · right
      have hp:=List.length_pos_iff.mpr hL
      constructor
      · intro j hj
        obtain ⟨h1,h2⟩ :=hf j hj
        exact ⟨by rw [hl];exact h1,by rw [dv _ h1,dv _ (by omega),h2]⟩
      · intro j hj
        obtain ⟨h1,h2⟩ :=hb j hj
        refine ⟨by rw [hl];exact h1,?_⟩
        rw [hl,dv _ (by omega),dv _ (by omega),h2]
theorem mo {a r:ℕ} (hr:a≤r) (b:Bool) :aU a (List.replicate r b) :=by
  have lZ: ∀i,i<r→ (List.replicate r b).getD i false=b:=by
    intro i hi;simp [List.getD_eq_getElem?_getD,hi]
  constructor
  · intro i hi ax
    simp only [List.length_replicate] at hi
    exact absurd ((lZ i (by omega)).trans (lZ (i+1) hi).symm) ax
  · rcases Nat.eq_zero_or_pos r with h0 | h0
    ·left;simp [h0]
    · right
      simp only [List.length_replicate]
      constructor
      · intro j hj
        exact ⟨by simp;omega,by rw [lZ _ (by omega),lZ _ (by omega)]⟩
      · intro j hj
        exact ⟨by omega,by rw [lZ _ (by omega),lZ _ (by omega)]⟩
theorem aU.cons_same {a:ℕ} {L:List Bool} (hg:aU a L) (ax:L≠ [])
    (b:Bool) (hb:L.getD 0 false=b) :aU a (b::L) :=by
  have h:= (mo (r:=1) (a:=1) le_rfl b)
  obtain ⟨c,e⟩ :=hg
  obtain ⟨hf,Te⟩ :=e.resolve_left ax
  have hp:=List.length_pos_iff.mpr ax
  have gs: ∀i,(b::L).getD (i+1) false=L.getD i false:=by intro i;simp
  have g0: (b::L).getD 0 false=b:=by simp
  constructor
  · intro i hi tB
    simp only [List.length_cons] at hi
    rcases i with _ | i
    ·rw [g0,gs,hb] at tB;exact absurd rfl tB
    · rw [gs,gs] at tB
      obtain ⟨dZ,hf'⟩ :=c i (by omega) tB
      constructor
      · intro j hj
        obtain ⟨h1,h2⟩ :=dZ j hj
        refine ⟨by omega,?_⟩
        rw [show i+1-j= (i-j) +1 by omega,gs,gs,h2]
      · intro j hj
        obtain ⟨h1,h2⟩ :=hf' j hj
        refine ⟨by simp;omega,?_⟩
        rw [show i+1+1+j= (i+1+j) +1 by omega,gs,gs,h2]
  · right
    constructor
    · intro j hj
      rcases j with _ | j
      ·exact ⟨by simp,by simp⟩
      · obtain ⟨h1,h2⟩ :=hf j (by omega)
        refine ⟨by simp;omega,?_⟩
        rw [Nat.zero_add,gs];rw [Nat.zero_add] at h2;rw [h2,hb,g0]
    · intro j hj
      simp only [List.length_cons,Nat.add_sub_cancel]
      obtain ⟨h1,h2⟩ :=Te j hj
      refine ⟨by omega,?_⟩
      have e1:L.length-j= (L.length-1-j) +1:=by omega
      have e2:L.length= (L.length-1) +1:=by omega
      rw [e1,gs]
      conv_rhs=>rw [e2,gs]
      exact h2
end aa.aY
namespace aa.aY
open ak aa.ay
theorem i5: ∀ (f f' :ℕ) (D:List Bool),ah D→D.length<f→D.length<f' →
    bE f D=bE f' D
  | 0,_,_,_,h,_=>by omega
  | _,0,_,_,_,h=>by omega
  | f+1,f'+1,D,hD,h1,h2=>by
    rw [cC,cC]
    apply List.flatMap_congr
    intro oh ho
    have hh:=bZ hD ho
    have hl:=c6 ho
    congr 2
    apply List.flatMap_congr
    intro oE hE
    have hs:=dK oh.2 hh.1 hh.2 oE hE
    rw [i5 f f' oE.2 (c4 oh.2 hh.1 hh.2 oE hE) (by omega) (by omega)]
def k6 (a:ℕ) (W:List Bool) :Prop:= ∀g∈gamma W,a≤g.speed
theorem k6.child {a:ℕ} {W:List Bool} (hW:ah W) (hs:k6 a W) {o:ℕ}
    {h:List Bool} (ho: (o,h) ∈bY W) {oE:ℕ×List Bool} (hE:oE∈children h) :
    k6 a oE.2:=by
  intro g hg
  have hh:=bZ hW ho
  have vJ:=dK h hh.1 hh.2 oE hE
  have hl:=c6 ho
  unfold gamma at hg
  rw [i5 _ W.length _ (c4 h hh.1 hh.2 oE hE) (by omega) (by omega)] at hg
  have:=hs _ (eY ho hE hg)
  simpa using this
theorem rr {W:List Bool} {o:ℕ} {h:List Bool} (ho: (o,h) ∈bY W) :
    (Gl.mk (b5 h) (bz h)).shift o∈gamma W:=by
  unfold gamma
  rw [cC]
  exact List.mem_flatMap.mpr ⟨(o,h),ho,List.mem_map.mpr
    ⟨⟨b5 h,bz h⟩,List.mem_cons_self,rfl⟩⟩
theorem k6.Aj {a:ℕ} {W:List Bool} (hs:k6 a W) {o:ℕ}
    {h:List Bool} (ho: (o,h) ∈bY W) :a≤aD h:=by
  have:=hs _ (rr ho)
  simpa [Gl.speed,Gl.shift,b5] using this
theorem Dk {E:List Bool} (hE:ah E) (ax:E≠ []) : ∃o h,(o,h) ∈bY E:=by
  have hf:=m5 E hE
  rcases hh:bY E with _ | ⟨⟨o,h⟩,t⟩
  ·rw [hh] at hf;simp at hf;exact absurd hf ax
  ·exact ⟨o,h,by simp⟩
theorem k6.Ku {a:ℕ} {E:List Bool} (hE:ah E) (ax:E≠ [])
    (hs:k6 a E) :a≤aD E:=by
  obtain ⟨o,h,ho⟩ :=Dk hE ax
  exact (hs.Aj ho).trans (sJ E ho)
theorem p9 {E:List Bool} (hE:ah E) (ax:E≠ []) :E.getD 0 false=true:=by
  rcases E with _ | ⟨b,E⟩
  ·exact absurd rfl ax
  · have:=hE.2 1
    cases b<;>simp_all
theorem yo (a:ℕ) : ∀Us:List (List Bool),
    (∀U∈Us,U≠ [] →aU a U∧U.getD 0 false=true) →
    ∃ L r,eF Us=L++List.replicate r true∧
      ((L= [] ∧r=Us.length) ∨
        (L ≠ [] ∧aU a L∧L.getD 0 false=true∧
          ∃i,∃hi:i<Us.length,Us[i] ≠ [] ∧r=Us.length-1-i))
  | [],_=> ⟨[],0,by simp [eF],Or.inl ⟨rfl,rfl⟩⟩
  | U::Us,hU=>by
    obtain ⟨L,r,hr,hc⟩ :=yo a Us (fun V hV=>hU V (by simp [hV]))
    have Bx:eF (U::Us) =true:: (U++eF Us) :=by simp [eF]
    by_cases E5:U= []
    · subst E5
      rcases hc with ⟨rfl,Hy⟩ | ⟨hL,hg,h0,i,hi,ax,Tf⟩
      ·refine ⟨[],r+1,by rw [Bx,hr];simp [List.replicate_succ],Or.inl ⟨rfl,by simp [Hy]⟩⟩
      · refine ⟨true::L,r,by rw [Bx,hr];simp,Or.inr ⟨by simp,hg.cons_same hL true h0,
          by simp,i+1,by simp;omega,by simpa using ax,by simp;omega⟩⟩
    · obtain ⟨PC,PE⟩ :=hU U (by simp) E5
      rcases hc with ⟨rfl,Hy⟩ | ⟨hL,hg,h0,i,hi,ax,Tf⟩
      · refine ⟨true::U,r,by rw [Bx,hr];simp,Or.inr ⟨by simp,
          PC.cons_same E5 true PE,by simp,0,by simp,by simpa using E5,by simp [Hy]⟩⟩
      · have Tg: (U++L).getD 0 false=true:=by
          rw [cH _ _ (List.length_pos_iff.mpr E5)];exact PE
        refine ⟨true:: (U++L),r,by rw [Bx,hr];simp,Or.inr ⟨by simp,
          (PC.append hg).cons_same (by simp [E5]) true Tg,by simp,i+1,by simp;omega,
          by simpa using ax,by simp;omega⟩⟩
theorem yp (a:ℕ) : ∀Vs:List (List Bool),
    (∀V∈Vs,V≠ [] →aU a V∧V.getD 0 false=true) →
    ∃ L t,eZ Vs=L++List.replicate t false∧
      ((L= [] ∧t=Vs.length) ∨
        (L ≠ [] ∧aU a L∧L.getD 0 false=false∧
          ∃i,∃hi:i<Vs.length,Vs[i] ≠ [] ∧t=Vs.length-i))
  | [],_=> ⟨[],0,by simp [eZ],Or.inl ⟨rfl,rfl⟩⟩
  | V::Vs,hV=>by
    obtain ⟨L,t,ht,hc⟩ :=yp a Vs (fun W hW=>hV W (by simp [hW]))
    have By:eZ (V::Vs) =V.map not++ (false::eZ Vs) :=by simp [eZ]
    by_cases HT:V= []
    · subst HT
      rcases hc with ⟨rfl,kO⟩ | ⟨hL,hg,h0,i,hi,ax,Th⟩
      ·refine ⟨[],t+1,by rw [By,ht];simp [List.replicate_succ],Or.inl ⟨rfl,by simp [kO]⟩⟩
      · refine ⟨false::L,t,by rw [By,ht];simp,Or.inr ⟨by simp,hg.cons_same hL false h0,
          by simp,i+1,by simp;omega,by simpa using ax,by simp;omega⟩⟩
    · obtain ⟨PF,Ti⟩ :=hV V (by simp) HT
      have PG: (V.map not).getD 0 false=false:=by
        rw [dv _ (List.length_pos_iff.mpr HT),Ti];rfl
      have MC:V.map not≠ [] :=by simpa using HT
      rcases hc with ⟨rfl,kO⟩ | ⟨hL,hg,h0,i,hi,ax,Th⟩
      · refine ⟨V.map not,t+1,by rw [By,ht];simp [List.replicate_succ],Or.inr ⟨MC,
          PF.E4,PG,0,by simp,by simpa using HT,by simp [kO]⟩⟩
      · refine ⟨V.map not++ (false::L),t,by rw [By,ht];simp,Or.inr ⟨by simp,
          PF.E4.append (hg.cons_same hL false h0),
          by rw [cH _ _ (List.length_pos_iff.mpr MC)];exact PG,
          i+1,by simp;omega,by simpa using ax,by simp;omega⟩⟩
end aa.aY
namespace aa.aY
open ak aa.ay
theorem uH {a:ℕ} : ∀Ls:List (List Bool),(∀L∈Ls,aU a L) →aU a Ls.flatten
  | [],_=>fZ a
  | L::Ls,h=>by
    rw [List.flatten_cons]
    exact (h L (by simp)).append (uH Ls (fun M hM=>h M (by simp [hM])))
theorem vK {a:ℕ} {L:List Bool} (h:L= [] ∨aU a L) :aU a L:=by
  rcases h with rfl | h
  ·exact fZ a
  ·exact h
theorem Dl {h U:List Bool} (hH:0<aD h) (hU:U∈eA h) (ax:U≠ []) :
    ∃oE∈children h,oE.2=U:=by
  rw [rP h hH] at hU
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨ab,hab,rfl⟩ :=List.mem_map.mp hU
    exact ⟨(ab.1+1,aR h (ab.1+1) ab.2),by
      simp only [children,List.mem_append,List.mem_map]
      exact Or.inl (Or.inl ⟨ab,hab,rfl⟩),rfl⟩
  ·simp at hU;exact absurd hU ax
theorem zv {h V:List Bool} (hH:0<aD h) (hV:V∈dz h) :
    ∃oE∈children h,oE.2=V:=by
  rw [ov h hH] at hV
  rcases List.mem_cons.mp hV with rfl | hV
  · refine ⟨(aI h,(aR h (aI h) ((bz h).headD 0)).map not),?_,rfl⟩
    simp only [children,List.mem_append,List.mem_singleton]
    exact Or.inr trivial
  · obtain ⟨ab,hab,rfl⟩ :=List.mem_map.mp hV
    exact ⟨(ab.1+1,(aR h (ab.1+1) ab.2).map not),by
      simp only [children,List.mem_append,List.mem_map]
      exact Or.inl (Or.inr ⟨ab,hab,rfl⟩),rfl⟩
theorem Bi (a:ℕ) (ha:0<a) : ∀N (W:List Bool),W.length≤N→ah W→
    k6 a W→aU a W:=by
  intro N
  induction N with
  | zero=>
    intro W hl _ _
    have:W= [] :=List.eq_nil_of_length_eq_zero (by omega)
    subst this;exact fZ a
  | succ N ih=>
    intro W hl hW hs
    rw [←m5 W hW]
    apply uH
    intro L hL
    obtain ⟨⟨o,h⟩,ho,rfl⟩ :=List.mem_map.mp hL
    dsimp only
    have hh:=bZ hW ho
    have cB:=cn hW ho
    have hlen:=c6 ho
    have hH:a≤aD h:=hs.Aj ho
    have jM: ∀oE∈children h,oE.2≠ [] →
        aU a oE.2∧oE.2.getD 0 false=true∧a≤aD oE.2:=by
      intro oE hE ax
      have PH:=hs.child hW ho hE
      have hD:=c4 h hh.1 hh.2 oE hE
      have vJ:=dK h hh.1 hh.2 oE hE
      exact ⟨ih _ (by omega) hD PH,p9 hD ax,PH.Ku hD ax⟩
    have hU: ∀U∈eA h,U≠ [] →aU a U∧U.getD 0 false=true∧a≤aD U:=by
      intro U Tj ax
      obtain ⟨oE,hE,rfl⟩ :=Dl (by omega) Tj ax
      exact jM oE hE ax
    have hV: ∀V∈dz h,V≠ [] →aU a V∧V.getD 0 false=true∧a≤aD V:=by
      intro V Tk ax
      obtain ⟨oE,hE,rfl⟩ :=zv (by omega) Tk
      exact jM oE hE ax
    obtain ⟨L1,r,hr,kp⟩ :=yo a (eA h) (fun U xu ax=> ⟨(hU U xu ax).1,
      (hU U xu ax).2.1⟩)
    obtain ⟨L2,t,ht,tE⟩ :=yp a (dz h) (fun V zF ax=> ⟨(hV V zF ax).1,
      (hV V zF ax).2.1⟩)
    have CY:a≤r:=by
      rcases kp with ⟨-,rfl⟩ | ⟨-,-,-,i,hi,ax,rfl⟩
      ·rw [ig];exact hH
      · have h1:= (hU _ (List.getElem_mem hi) ax).2.2
        have h2:=sL h i hi
        omega
    have C4:a≤t:=by
      rcases tE with ⟨-,rfl⟩ | ⟨-,-,-,i,hi,ax,rfl⟩
      ·rw [iJ];exact hH
      · have h1:= (hV _ (List.getElem_mem hi) ax).2.2
        have h2:=pC h hh.1 hh.2 cB i hi
        omega
    have Tl:aU a L1:=vK (kp.imp (fun h=>h.1) (fun h=>h.2.1))
    have Tm:aU a L2:=vK (tE.imp (fun h=>h.1) (fun h=>h.2.1))
    rw [←lT h hh.1 hh.2 cB,hr,ht]
    exact (Tl.append (mo CY true)).append (Tm.append (mo C4 false))
end aa.aY
namespace aa.aY
open ak ag aa.ay Fin.CommRing
theorem Ak {D:List Bool} (hD:ah D) (ax:D≠ []) :
    D.getD (D.length-1) false=false:=by
  obtain ⟨L,b,rfl⟩ := (List.eq_nil_or_concat D).resolve_left ax
  have h1:=hD.2 L.length
  have h2:=hD.1
  simp only [List.concat_eq_append] at hD ax h1 h2 ⊢
  rw [List.take_left] at h1
  rw [bB] at h2
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel]
  rw [cj _ _ le_rfl,Nat.sub_self]
  cases b
  ·rfl
  ·simp at h2;omega
theorem Bj (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D)
    (ax: (xU Ds).length≠0) : (xU Ds).getD ((xU Ds).length-1) false=false:=by
  induction Ds with
  | nil=>simp [xU] at ax
  | cons D Ds ih=>
    rw [cb]
    by_cases hE: (xU Ds).length=0
    · have Al:xU Ds= [] :=List.eq_nil_of_length_eq_zero hE
      rw [Al]
      by_cases MD:D= []
      ·subst MD;simp
      · simp only [List.append_nil,List.length_cons]
        rw [Nat.add_sub_cancel,show D.length= (D.length-1) +1 by
          have:=List.length_pos_iff.mpr MD;omega,List.getD_cons_succ]
        exact Ak (hD D (by simp)) MD
    · simp only [List.length_cons,List.length_append,Nat.add_sub_cancel]
      rw [show D.length+ (xU Ds).length= (D.length+ (xU Ds).length-1) +1 by omega,
        List.getD_cons_succ,cj _ _ (by omega),
        show D.length+ (xU Ds).length-1-D.length= (xU Ds).length-1 by omega]
      exact ih (fun E hE=>hD E (by simp [hE])) hE
theorem E9 (a:ℕ) : ∀ (Ds:List (List Bool)),(∀D∈Ds,ah D∧aU a D) →
    ∀i,i+1< (xU Ds).length→ (xU Ds).getD i false=true→
    (xU Ds).getD (i+1) false=false→
    (∀j<a,j≤ i∧ (xU Ds).getD (i-j) false=true) ∧
    (∀j<a,i+1+j< (xU Ds).length∧ (fU Ds).getD (i+1+j) false=true)
  | [],_,i,hi,_,_=>by simp [xU] at hi
  | D::Ds,hD,i,hi,h1,h0=>by
    obtain ⟨pq,Tn⟩ :=hD D (by simp)
    rw [cb] at hi h1 h0 ⊢
    rw [i0]
    simp only [List.length_cons,List.length_append] at hi ⊢
    rcases i with _ | i
    ·simp at h1
    rw [List.getD_cons_succ] at h1
    rw [List.getD_cons_succ] at h0
    by_cases hA:i+1<D.length
    · rw [cH _ _ (by omega)] at h1
      rw [cH _ _ hA] at h0
      obtain ⟨hb,hf⟩ :=Tn.1 i hA (by rw [h1,h0];simp)
      constructor
      · intro j hj
        obtain ⟨h2,h3⟩ :=hb j hj
        refine ⟨by omega,?_⟩
        rw [show i+1-j= (i-j) +1 by omega,List.getD_cons_succ,
          cH _ _ (by omega),h3,h1]
      · intro j hj
        obtain ⟨h2,h3⟩ :=hf j hj
        refine ⟨by omega,?_⟩
        rw [show i+1+1+j= (i+1+j) +1 by omega,List.getD_cons_succ,
          cH _ _ (by simp;omega),dv _ h2,h3,h0];rfl
    by_cases hB:D.length≤ i
    · rw [cj _ _ hB] at h1
      rw [cj _ _ (by omega)] at h0
      rw [show i+1-D.length= (i-D.length) +1 by omega] at h0
      obtain ⟨hb,hf⟩ :=E9 a Ds (fun E hE=>hD E (by simp [hE])) (i-D.length)
        (by omega) h1 h0
      constructor
      · intro j hj
        obtain ⟨h2,h3⟩ :=hb j hj
        refine ⟨by omega,?_⟩
        rw [show i+1-j= (i-j) +1 by omega,List.getD_cons_succ,
          cj _ _ (by omega),show i-j-D.length=i-D.length-j by omega,h3]
      · intro j hj
        obtain ⟨h2,h3⟩ :=hf j hj
        refine ⟨by omega,?_⟩
        rw [show i+1+1+j= (i+1+j) +1 by omega,List.getD_cons_succ,
          cj _ _ (by simp;omega),List.length_map,
          show i+1+j-D.length=i-D.length+1+j by omega,h3]
    ·
      exfalso
      have iP:i=D.length-1:=by omega
      have ax:D≠ [] :=by intro h;simp [h] at hB
      rw [cH _ _ (by omega),iP,Ak pq ax] at h1
      exact absurd h1 (by simp)
end aa.aY
namespace aa.aY
open ak ag aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
private theorem kl (xs:List ℕ) (ax:xs≠ [])
    (aH: ∀a∈xs,0<a) :
    xs.foldr (fun a b=>if b=0 then a else min a b) 0∈xs:=by
  induction xs with
  | nil=>contradiction
  | cons a xs ih=>
    by_cases he:xs= []
    ·subst xs;simp
    · have ht:=ih he (fun b hb=>aH b (by simp [hb]))
      have hp:=aH _ (List.mem_cons_of_mem a ht)
      rw [List.foldr_cons,if_neg (by omega)]
      rcases le_total a (xs.foldr (fun a b=>if b=0 then a else min a b) 0) with h | h
      ·rw [Nat.min_eq_left h];exact List.mem_cons_self
      ·rw [Nat.min_eq_right h];exact List.mem_cons_of_mem a ht
theorem rt (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) : ∃g∈aL x,g.speed=qj x:=by
  have ax:aL x≠ [] :=by
    obtain ⟨p,hp⟩ :=Finset.card_pos.mp aH
    have hm:= (cM x hx).2 p |>.mpr (Or.inl hp)
    intro he
    simp [he] at hm
  have hn: (aL x).map dr.speed≠ [] :=by simpa using ax
  have hp: ∀a∈ (aL x).map dr.speed,0<a:=by
    intro a ha
    obtain ⟨g,hg,rfl⟩ :=List.mem_map.mp ha
    exact (gu x hx g hg).2
  exact List.mem_map.mp (kl _ hn hp)
private theorem gS (N m:ℕ) :
    ((List.range N).filter fun s=>decide (s< m)).length=min N m:=by
  induction N with
  | zero=>simp
  | succ N ih=>
    simp only [List.range_succ,List.filter_append,List.length_append,
      List.filter_cons,List.filter_nil]
    split_ifs<;>simp_all<;>omega
theorem vL (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) :v1 x=qj x:=by
  obtain ⟨g,hg,he⟩ :=rt x hx aH
  have hbound:qj x≤n:=by
    have hd:= (List.nodup_flatMap.mp (cM x hx).1).1 g hg
    have:=hd.of_append_left.length_le_card
    simp only [Fintype.card_fin] at this
    simp only [dr.speed] at he
    omega
  have hlen: (aL x).length=nu x:=by
    have hf: (aL x).filter (fun g=>decide (0<g.speed)) =aL x:=by
      apply List.filter_eq_self.mpr
      intro g hg
      exact decide_eq_true (gu x hx g hg).2
    simpa only [hf,nu] using dn x hx 0
  have hh: ∀s,Q s (word x) -Q (s+1) (word x) =nu x↔s<qj x:=by
    intro s
    rw [←dn x hx s,←hlen,List.length_filter_eq_length_iff]
    constructor
    · intro h
      have hs:=h g hg
      simpa only [decide_eq_true_eq,he] using hs
    · intro h q hq
      exact decide_eq_true (h.trans_le (uN x hx q hq))
  simp only [v1,hh]
  rw [gS,Nat.min_eq_right hbound]
theorem Kv (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<x.card) :0<v1 x:=by
  obtain ⟨g,hg,he⟩ :=rt x hx aH
  rw [vL x hx aH,←he]
  exact (gu x hx g hg).2
theorem Eb (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<x.card)
    (g:dr n) (hg:g∈aL x) :v1 x≤g.speed:=by
  rw [vL x hx aH];exact uN x hx g hg
theorem wT (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<x.card)
    (Ds:List (List Bool)) (hD: ∀D∈Ds,ah D)
    (bD: (word x).rotate (bR x).val=xU Ds) : ∀D∈Ds,ah D∧aU (v1 x) D:=by
  intro D ME
  refine ⟨hD D ME,?_⟩
  have mD:D∈ (blocks (xU Ds)).map Prod.snd:=by rw [pz Ds hD];exact ME
  obtain ⟨oD,eM,rfl⟩ :=List.mem_map.mp mD
  apply Bi (v1 x) (Kv x hx aH) _ _ le_rfl (hD _ ME)
  intro g hg
  have hm: (⟨g.A.map fun a=>bR x+ ((oD.1+a:ℕ) :Fin n),
      g.B.map fun b=>bR x+ ((oD.1+b:ℕ) :Fin n)⟩ :dr n) ∈aL x:=by
    simp only [aL]
    exact List.mem_flatMap.mpr ⟨oD,by rw [bD];exact eM,List.mem_map.mpr ⟨g,hg,rfl⟩⟩
  have:=Eb x hx aH _ hm
  simpa [dr.speed,Gl.speed] using this
theorem fO (x:Finset (Fin n)) (c:Fin n) (L:List Bool)
    (h: (word x).rotate c.val=L) (t:ℕ) (ht:t<n) :
    L.getD t false=decide (c+ (t:Fin n) ∈x) :=by
  rw [←h,cJ x c t ht]
theorem Dm (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<x.card)
    (p:Fin n) (hp:p∈x) (hq:p+1∉x) :
    ∀j<v1 x,p- (j:Fin n) ∈x∧p+ ((1+j:ℕ) :Fin n) ∈fac x:=by
  classical
  set c:=bR x
  obtain ⟨Ds,-,hD,bD,kb⟩ :=dm x hx c (dP x hx).1 (dP x hx).2
  have hlen: (xU Ds).length=n:=by rw [←bD];simp [word]
  have hg:=wT x hx aH Ds hD bD
  set i:=off c p
  have Ac:c+ (i:Fin n) =p:=fT c p
  have mS:i<n:=og c p
  have h1: (xU Ds).getD i false=true:=by
    rw [fO x c _ bD i mS,Ac];simp [hp]
  have je:i+1<n:=by
    by_contra hc
    have he:i= (xU Ds).length-1:=by omega
    rw [he,Bj Ds hD (by omega)] at h1
    exact absurd h1 (by simp)
  have h0: (xU Ds).getD (i+1) false=false:=by
    rw [fO x c _ bD (i+1) je,Nat.cast_succ,←add_assoc,Ac];simp [hq]
  obtain ⟨hb,hf⟩ :=E9 (v1 x) Ds hg i (by omega) h1 h0
  intro j hj
  constructor
  · obtain ⟨h2,h3⟩ :=hb j hj
    rw [fO x c _ bD (i-j) (by omega)] at h3
    have he:c+ ((i-j:ℕ) :Fin n) =p- (j:Fin n) :=by
      rw [Nat.cast_sub h2,←Ac];ring
    rw [he] at h3
    simpa using h3
  · obtain ⟨h2,h3⟩ :=hf j hj
    rw [fO (fac x) c _ kb (i+1+j) (by omega)] at h3
    have he:c+ ((i+1+j:ℕ) :Fin n) =p+ ((1+j:ℕ) :Fin n) :=by
      rw [←Ac];push_cast;ring
    rw [he] at h3
    simpa using h3
end aa.aY
namespace aa.aY
open ak aa.ay
theorem Gl.shift_shift (g:Gl) (a b:ℕ) : (g.shift a).shift b=g.shift (b+a) :=by
  simp only [Gl.shift,List.map_map,Function.comp_def,Gl.mk.injEq]
  constructor<;>apply List.map_congr_left<;>intro x _<;>ring
theorem Gl.shift_zero (g:Gl) :g.shift 0=g:=by
  simp [Gl.shift]
def Fa (h:List Bool) (oE:ℕ×List Bool) (nI:Bool) :Prop:=
  (∀ j<oE.2.length,oE.1+j<h.length∧
    oE.2.getD j false=xor nI (h.getD (oE.1+j) false)) ∧
  oE.1+oE.2.length<h.length∧h.getD (oE.1+oE.2.length) false=xor nI true
inductive IsNode (D:List Bool) :ℕ→List Bool→Bool→Prop
  | root:IsNode D 0 D false
  | child {o:ℕ} {W:List Bool} {fl:Bool} {o' :ℕ} {h:List Bool}
      (oE:ℕ×List Bool) (nI:Bool) :
      IsNode D o W fl→ (o',h) ∈bY W→ oE∈children h→Fa h oE nI→
      IsNode D (o+o' +oE.1) oE.2 (xor fl nI)
theorem d7 (l:List Bool) (a b:ℕ) (hab:a≤b) (hb:b≤l.length) :
    (aR l a b).length=b-a:=by
  simp only [aR,List.length_take,List.length_drop];omega
theorem zw (h:List Bool) (hh:ah h) (ax:h≠ []) (oE:ℕ×List Bool)
    (hE:oE∈children h) : ∃nI,Fa h oE nI:=by
  have hH:=cA hh ax
  simp only [children,List.mem_append,List.mem_map,List.mem_singleton] at hE
  rcases hE with (⟨ab,hab,rfl⟩ | ⟨ab,hab,rfl⟩) | rfl
  · obtain ⟨a,b⟩ :=ab
    obtain ⟨k,hk,d8,rfl,rfl⟩ :=l3 hab
    have hs:=bg h hk (by omega:k≤aD h)
    have aW:=bg h (by omega:1≤k+1) d8
    have ho:=lg h hk d8
    have hp:= (ba h).1
    refine ⟨false,fun j hj=>by simpa using jN h _ _ j hj,?_,?_⟩
    ·rw [d7 _ _ _ (by omega) (by omega)];dsimp only;omega
    · rw [d7 _ _ _ (by omega) (by omega)];dsimp only
      rw [show aG h k+1+ (aG h (k+1) - (aG h k+1)) =aG h (k+1) by omega]
      simpa using aW.2.1
  · obtain ⟨a,b⟩ :=ab
    obtain ⟨k,hk,d8,rfl,rfl⟩ :=jo hab
    have hs:=aQ h hh.1 hk (by omega:k≤aD h)
    have aW:=aQ h hh.1 (by omega:1≤k+1) d8
    have ho:=ic h hh.1 hk d8
    refine ⟨true,fun j hj=>fR h _ _ j hj,?_,?_⟩
    ·rw [List.length_map,d7 _ _ _ (by omega) (by omega)];dsimp only;omega
    · rw [List.length_map,d7 _ _ _ (by omega) (by omega)];dsimp only
      rw [show aq h (k+1) +1+ (aq h k- (aq h (k+1) +1)) =aq h k by
        omega]
      have:=hs.2.2.1
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hs.2.1,
        Option.getD_some] at this ⊢
      simp [this]
  · have hd: (bz h).headD 0=aq h (aD h) :=gr h hH
    have hs:=aQ h hh.1 hH le_rfl
    refine ⟨true,fun j hj=>fR h _ _ j hj,?_,?_⟩
    ·rw [List.length_map,hd,d7 _ _ _ hs.1 (by omega)];dsimp only;omega
    · rw [List.length_map,hd,d7 _ _ _ hs.1 (by omega)];dsimp only
      rw [show aI h+ (aq h (aD h) -aI h) =aq h (aD h) by omega]
      have:=hs.2.2.1
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hs.2.1,
        Option.getD_some] at this ⊢
      simp [this]
theorem iE {D:List Bool} (hD:ah D) {o:ℕ} {W:List Bool} {fl:Bool}
    (hn:IsNode D o W fl) :ah W∧o+W.length≤D.length∧
      ∀j<W.length,D.getD (o+j) false=xor fl (W.getD j false) :=by
  induction hn with
  | root=>exact ⟨hD,by simp,fun j _=>by simp⟩
  | @child o W fl o' h oE nI hn ho hE sH ih=>
    obtain ⟨hW,hlen,cd⟩ :=ih
    have hh:=bZ hW ho
    have hl:=c6 ho
    refine ⟨c4 h hh.1 hh.2 oE hE,?_,?_⟩
    · have h1:=sH.2.1
      have h2:=fw W ho _ h1
      omega
    · intro j hj
      obtain ⟨h1,h2⟩ :=sH.1 j hj
      obtain ⟨h3,h4⟩ :=fw W ho _ h1
      rw [show o+o' +oE.1+j=o+ (o' + (oE.1+j)) by omega,cd _ h3,←h4,h2]
      cases fl<;>cases nI<;>simp
theorem HU {D:List Bool} (hD:ah D) {o:ℕ} {W:List Bool} {fl:Bool}
    (hn:IsNode D o W fl) :
    (o =0∧W=D∧fl=false) ∨
      (o+W.length<D.length∧D.getD (o+W.length) false=xor fl true) :=by
  cases hn with
  | root=>exact Or.inl ⟨rfl,rfl,rfl⟩
  | @child o0 W0 Tp o' h oE nI hn ho hE sH=>
    right
    obtain ⟨hW,hlen,cd⟩ :=iE hD hn
    obtain ⟨h3,h4⟩ :=fw W0 ho _ sH.2.1
    refine ⟨by omega,?_⟩
    rw [show o0+o' +oE.1+oE.2.length=o0+ (o' + (oE.1+oE.2.length)) by omega,
      cd _ h3,←h4,sH.2.2]
    cases Tp<;>cases nI<;>simp
theorem yq {D:List Bool} (hD:ah D) (f:ℕ) : ∀ {o:ℕ} {W:List Bool}
    {fl:Bool},IsNode D o W fl→ ∀g∈bE f W,
    ∃ o2 W2 HV vA h2,IsNode D o2 W2 HV∧ (vA,h2) ∈bY W2∧
      g.shift o= (Gl.mk (b5 h2) (bz h2)).shift (o2+vA) :=by
  induction f with
  | zero=>intro o W fl _ g hg;simp [bE] at hg
  | succ f ih=>
    intro o W fl hn g hg
    obtain ⟨hW,-,-⟩ :=iE hD hn
    rw [cC] at hg
    obtain ⟨⟨o',h⟩,ho,wS⟩ :=List.mem_flatMap.mp hg
    obtain ⟨q,F8,rfl⟩ :=List.mem_map.mp wS
    rcases List.mem_cons.mp F8 with rfl | jM
    ·exact ⟨o,W,fl,o',h,hn,ho,by rw [Gl.shift_shift]⟩
    · obtain ⟨oE,hE,F9⟩ :=List.mem_flatMap.mp jM
      obtain ⟨r,hr,rfl⟩ :=List.mem_map.mp F9
      have hh:=bZ hW ho
      obtain ⟨nI,sH⟩ :=zw h hh.1 hh.2 oE hE
      have b6:=IsNode.child oE nI hn ho hE sH
      obtain ⟨o2,W2,HV,vA,h2,CF,MF,he⟩ :=ih b6 r hr
      refine ⟨o2,W2,HV,vA,h2,CF,MF,?_⟩
      rw [Gl.shift_shift,Gl.shift_shift,←he]
theorem Ec {D:List Bool} (hD:ah D) (g:Gl) (hg:g∈gamma D) :
    ∃ o W fl o' h,IsNode D o W fl∧ (o',h) ∈bY W∧
      g= (Gl.mk (b5 h) (bz h)).shift (o+o') :=by
  obtain ⟨o2,W2,HV,vA,h2,CF,MF,he⟩ :=yq hD _ IsNode.root g hg
  rw [Gl.shift_zero] at he
  exact ⟨o2,W2,HV,vA,h2,CF,MF,he⟩
theorem Ga {D:List Bool} (hD:ah D) {o:ℕ} {W:List Bool} {fl:Bool}
    (hn:IsNode D o W fl) : ∀g∈gamma W,g.shift o∈gamma D:=by
  induction hn with
  | root=>intro g hg;rwa [Gl.shift_zero]
  | @child o W fl o' h oE nI hn ho hE sH ih=>
    intro g hg
    obtain ⟨hW,-,-⟩ :=iE hD hn
    have hh:=bZ hW ho
    have vJ:=dK h hh.1 hh.2 oE hE
    have hl:=c6 ho
    unfold gamma at hg
    rw [i5 _ W.length _ (c4 h hh.1 hh.2 oE hE) (by omega) (by omega)] at hg
    have hm:=eY ho hE hg
    have:=ih _ hm
    rw [Gl.shift_shift,Gl.shift_shift] at this
    exact this
theorem Ed {D:List Bool} (hD:ah D) {o:ℕ} {W:List Bool} {fl:Bool}
    (hn:IsNode D o W fl) {o' :ℕ} {h:List Bool} (ho: (o',h) ∈bY W) :
    (Gl.mk (b5 h) (bz h)).shift (o+o') ∈gamma D:=by
  have:=Ga hD hn _ (rr ho)
  rwa [Gl.shift_shift] at this
end aa.aY
namespace aa.aY
open ak aa.ay
theorem Kx (l:List Bool) {t:ℕ} (ht:t<aI l) :aA l t<aD l:=by
  have hle:t≤l.length:=by have:= (ba l).1;omega
  have h1:=cP l hle
  rcases lt_or_eq_of_le h1 with h | h
  ·exact h
  · exfalso
    cases hf: (List.range (l.length+1)).find? (fun t=>decide (aA l t= (aD l:ℤ))) with
    | none=>
      have:=List.find?_eq_none.mp hf t (List.mem_range.mpr (by omega))
      simp [h] at this
    | some p=>
      have hp:aI l=p:=by simp [aI,hf]
      rw [hp] at ht
      obtain ⟨-,i,hi,Ez,fL⟩ :=List.find?_eq_some_iff_getElem.mp hf
      simp only [List.getElem_range] at Ez
      subst Ez
      have:=fL t ht
      simp only [List.getElem_range] at this
      simp [h] at this
theorem qb (l M:List Bool) (t:ℕ) (hl:t≤l.length) (hM:t≤M.length)
    (hb: ∀j<t,l.getD j false=M.getD j false) :l.take t=M.take t:=by
  apply List.ext_getElem
  ·simp;omega
  · intro i h1 h2
    have:=hb i (by simp at h1;omega)
    simp only [List.length_take] at h1 h2
    simp only [List.getElem_take]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega:i<l.length),
      List.getElem?_eq_getElem (by omega:i<M.length)] using this
theorem zx (l M:List Bool) (s t:ℕ) (ia:s+t≤l.length) (MG:t≤M.length)
    (hb: ∀j<t,l.getD (s+j) false=M.getD j false) :aA l (s+t) =aA l s+aA M t:=by
  unfold aA
  rw [List.take_add,bB]
  congr 1
  rw [qb (l.drop s) M t (by simp;omega) MG (fun j hj=>by
    rw [←hb j hj];simp [List.getD_eq_getElem?_getD,List.getElem?_drop])]
theorem vM (l M:List Bool) (s t:ℕ) (ia:s+t≤l.length) (MG:t≤M.length)
    (hb: ∀j<t,l.getD (s+j) false= !(M.getD j false)) :
    aA l (s+t) =aA l s-aA M t:=by
  have:=zx l (M.map not) s t ia (by simpa using MG) (fun j hj=>by
    rw [hb j hj,dv _ (by omega)])
  rw [this,ib];ring
theorem fF (a j:ℕ) : (ar a).getD j false=decide (j<a) :=by
  by_cases h:j<2*a
  ·exact fu a j h
  · rw [List.getD_eq_default _ _ (by simp;omega)]
    simp;omega
theorem o7 {W:List Bool} (hW:ah W) {e:ℕ} {h:List Bool}
    (ho: (e,h) ∈bY W) {a:ℕ} (ha:0<a)
    (hb: ∀j<2*a,j<h.length→h.getD j false=decide (j<a)) :h=ar a:=by
  have hh:=bZ hW ho
  have cB:=cn hW ho
  have MH: ∀t,t≤h.length→t≤2*a→aA h t=aA (ar a) t:=by
    intro t h1 h2
    unfold aA
    rw [qb h (ar a) t h1 (by simp;omega) (fun j hj=>by
      rw [hb j (by omega) (by omega),fF])]
  have hm:2*a≤h.length:=by
    by_contra b4
    have h1:=MH h.length le_rfl (by omega)
    rw [ca,hh.1.1] at h1
    have:=d5 a h.length (List.length_pos_iff.mpr hh.2) (by omega)
    omega
  have Tq:h.length=2*a:=by
    by_contra ax
    have h1:=MH (2*a) hm le_rfl
    have h2:aA (ar a) (2*a) =0:=by rw [bF];simp;omega
    have:=cB (2*a) (by omega) (by omega)
    omega
  apply List.ext_getElem (by simp [Tq])
  intro j h1 h2
  have:=hb j (by simp at h2;omega) h1
  have e1:h.getD j false=h[j] :=by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h1]
  have e2: (ar a).getD j false= (ar a)[j] :=by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h2]
  rw [←e1,←e2,this,fF]
theorem ru: ∀ (xs:List ℕ),xs.Pairwise (· < ·) → ∀ {b c:ℕ},b∈xs→c∈xs→
    b<c→ ∃d,(b,d) ∈xs.zip xs.tail
  | [],_,_,_,hb,_,_=>by simp at hb
  | x::xs,hs,b,c,hb,hc,kr=>by
    have hp:=List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hb with rfl | dZ
    · cases xs with
      | nil=>simp at hc;omega
      | cons y ys=>exact ⟨y,by simp⟩
    · have hc' :c∈xs:=by
        rcases List.mem_cons.mp hc with rfl | hc'
        ·have:=hp.1 b dZ;omega
        ·exact hc'
      obtain ⟨d,hd⟩ :=ru xs hp.2 dZ hc' kr
      cases xs with
      | nil=>simp at dZ
      | cons y ys=>exact ⟨d,List.mem_cons_of_mem _ hd⟩
theorem yr {W:List Bool} (hW:ah W) {o:ℕ} {h:List Bool}
    (ho: (o,h) ∈bY W) (b4:o+h.length<W.length) :
    ∃h',(o+h.length,h') ∈bY W:=by
  obtain ⟨⟨a,b⟩,hab,he⟩ :=List.mem_map.mp ho
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ :=he
  have hm:=List.of_mem_zip hab
  have vh:=List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have nv:b≤W.length:=by have:=List.mem_range.mp vh.1;omega
  have QU:a<b:=d6 (List.pairwise_lt_range.filter _) hab
  have hlen: (aR W a b).length=b-a:=d7 W a b QU.le nv
  rw [hlen,show a+ (b-a) =b by omega]
  have Tr:W.length∈ (List.range (W.length+1)).filter fun t=>decide (aA W t=0) :=by
    simp [hW.1]
  obtain ⟨d,hd⟩ :=ru _ (List.pairwise_lt_range.filter _)
    (List.mem_of_mem_tail hm.2) Tr (by rw [hlen] at b4;omega)
  exact ⟨aR W b d,List.mem_map.mpr ⟨(b,d),hd,rfl⟩⟩
theorem uI {W:List Bool} {o:ℕ} {h:List Bool} (ho: (o,h) ∈bY W)
    (ax:h≠ []) :o+h.length≤W.length:=by
  have:= (fw W ho (h.length-1) (by have:=List.length_pos_iff.mpr ax;omega)).1
  have:=List.length_pos_iff.mpr ax
  omega
end aa.aY
namespace aa.aY
open ak aa.ay
theorem Dn {hP:List Bool} (hD:ah hP) (ax:hP≠ [])
    (cB: ∀t,0<t→t<hP.length→0<aA hP t)
    {k:ℕ} (hk:1≤k) (d8:k+1≤aD hP) {a:ℕ} (ha:0<a)
    (hA:2*a≤aG hP (k+1))
    (ua: ∀j<2*a,hP.getD (aG hP (k+1) -2*a+j) false=decide (j<a))
    (sP: ∀j<2*a,aG hP (k+1) +j<hP.length→
      hP.getD (aG hP (k+1) +j) false=decide (j<a)) :False:=by
  have hs:=bg hP (by omega:1≤k+1) d8
  set A' :=aG hP (k+1) with TP
  have MI:=ba hP
  have cx:=dR hP A' (by omega) false
  rw [hs.2.1,if_pos rfl] at cx
  have uw:aA hP A' =k:=by have:=hs.2.2.1;push_cast at this;omega
  have hm: ∀t,t≤2*a→aA (ar a) t= ((min t a:ℕ) :ℤ) - ((min (t-a) a:ℕ) :ℤ) :=
    fun t _=>bF a t
  have Dq: ∀t,t≤2*a→aA hP (A' -2*a+t) =aA hP (A' -2*a) +aA (ar a) t:=
    fun t ht=>zx hP (ar a) _ t (by omega) (by simp;omega)
      (fun j hj=>by rw [ua j (by omega),fF])
  have Gb:aA hP (A' -2*a) =k:=by
    have:=Dq (2*a) le_rfl
    rw [show A' -2*a+2*a=A' by omega,uw,hm _ le_rfl] at this
    simp at this;omega
  have I8:aA hP (A' -a) =k+a:=by
    have:=Dq a (by omega)
    rw [show A' -2*a+a=A' -a by omega,Gb,hm _ (by omega)] at this
    simp at this;omega
  have qc: ∀t,t≤2*a→A' +t≤hP.length→aA hP (A' +t) =k+aA (ar a) t:=
    fun t ht BM=>by
      rw [zx hP (ar a) _ t BM (by simp;omega) (fun j hj=>by
        rw [sP j (by omega) (by omega),fF]),uw]
  have zn:A' +2*a≤hP.length:=by
    by_contra b4
    have:=qc (hP.length-A') (by omega) (by omega)
    rw [show A' + (hP.length-A') =hP.length by omega,ca,hD.1,hm _ (by omega)] at this
    omega
  have xK:A' +2*a<aI hP:=by
    by_contra hle
    have h1:=Kx hP (show A' -a<aI hP by omega)
    have h2:=qc (aI hP-A') (by omega) (by omega)
    rw [show A' + (aI hP-A') =aI hP by omega,MI.2,hm _ (by omega)] at h2
    rw [I8] at h1
    omega
  have s7:=jq hP (by omega:1≤k+1) d8 (t:=A' +2*a) (by omega) (by omega)
  rw [qc _ le_rfl zn,hm _ le_rfl] at s7
  simp at s7;omega
theorem vN {hP:List Bool} (hD:ah hP)
    (cB: ∀t,0<t→t<hP.length→0<aA hP t)
    {k:ℕ} (hk:1≤k) (d8:k≤aD hP) {a:ℕ} (ha:0<a)
    (hB:2*a≤aq hP k)
    (ua: ∀j<2*a,hP.getD (aq hP k-2*a+j) false= !decide (j<a))
    (sP: ∀j<2*a,aq hP k+j<hP.length→
      hP.getD (aq hP k+j) false= !decide (j<a)) :False:=by
  have hs:=aQ hP hD.1 hk d8
  set B' :=aq hP k with On
  have EW:aA hP B' =k:=hs.2.2.2.1
  have hm: ∀t,aA (ar a) t= ((min t a:ℕ) :ℤ) - ((min (t-a) a:ℕ) :ℤ) :=
    fun t=>bF a t
  have Dq: ∀t,t≤2*a→aA hP (B' -2*a+t) =aA hP (B' -2*a) -aA (ar a) t:=
    fun t ht=>vM hP (ar a) _ t (by omega) (by simp;omega)
      (fun j hj=>by rw [ua j (by omega),fF])
  have Gb:aA hP (B' -2*a) =k:=by
    have:=Dq (2*a) le_rfl
    rw [show B' -2*a+2*a=B' by omega,EW,hm] at this
    simp at this;omega
  have I8:aA hP (B' -a) =k-a:=by
    have:=Dq a (by omega)
    rw [show B' -2*a+a=B' -a by omega,Gb,hm] at this
    simp at this;omega
  have U8: (a:ℤ) <k:=by
    have:=cB (B' -a) (by omega) (by omega)
    rw [I8] at this;omega
  have qc: ∀t,t≤2*a→B' +t≤hP.length→aA hP (B' +t) =k-aA (ar a) t:=
    fun t ht BM=>by
      rw [vM hP (ar a) _ t BM (by simp;omega) (fun j hj=>by
        rw [sP j (by omega) (by omega),fF]),EW]
  have zn:B' +2*a≤hP.length:=by
    by_contra b4
    have:=qc (hP.length-B') (by omega) (by omega)
    rw [show B' + (hP.length-B') =hP.length by omega,ca,hD.1,hm] at this
    omega
  have hc:=eu hP hD.1 hk d8 (t:=B' +2*a) (by omega) zn
  rw [qc _ le_rfl zn,hm] at hc
  simp at hc;omega
end aa.aY
namespace aa.aY
open ak aa.ay
theorem tx (a e:ℕ) :
    (Gl.mk (b5 (ar a)) (bz (ar a))).shift e=
      (Gl.mk (List.range a) ((List.range a).map (a+·))).shift e:=by
  rw [(dt a).1,(dt a).2]
theorem Dr {D:List Bool} (hD:ah D) {a:ℕ} (ha:0<a) {o:ℕ}
    {W:List Bool} {fl:Bool} (hn:IsNode D o W fl) (s7:fl=false) {o' :ℕ}
    (ho: (o',ar a) ∈bY W)
    (cd: ∀j<2*a,o+o' +2*a+j<D.length∧
      D.getD (o+o' +2*a+j) false=decide (j<a)) :
    (Gl.mk (List.range a) ((List.range a).map (a+·))).shift (o+o' +2*a) ∈gamma D:=by
  obtain ⟨hW,hlen,PI⟩ :=iE hD hn
  have Dt:ar a≠ [] :=by
    intro h;have:=congrArg List.length h;simp at this;omega
  have fD:=uI ho Dt
  rw [bI] at fD
  have hγ: ∀j<2*a,o' +j<W.length∧W.getD (o' +j) false=decide (j<a) :=by
    intro j hj
    obtain ⟨h1,h2⟩ :=fw W ho j (by simp;omega)
    exact ⟨h1,by rw [←h2,fF]⟩
  by_cases b4:o' +2*a<W.length
  · obtain ⟨h',nD⟩ :=yr hW ho (by simpa using b4)
    rw [bI] at nD
    have hm:=o7 hW nD ha (fun j hj JI=>by
      obtain ⟨h3,h4⟩ :=fw W nD j JI
      rw [h4]
      have h5:=PI _ h3
      rw [s7,Bool.false_xor] at h5
      rw [←h5,show o+ (o' +2*a+j) =o+o' +2*a+j by omega]
      exact (cd j hj).2)
    subst hm
    have:=Ed hD hn nD
    rwa [tx,show o+ (o' +2*a) =o+o' +2*a by omega] at this
  · exfalso
    have hq:o' +2*a=W.length:=by omega
    cases hn with
    | root=>
      have:= (cd 0 (by omega)).1
      omega
    | @child oP WP vO s8 hP oE nI Ts MJ hE sH=>
      obtain ⟨PJ,TQ,QV⟩ :=iE hD Ts
      have hh:=bZ PJ MJ
      have Ja:=cn PJ MJ
      have hH:=cA hh.1 hh.2
      have Bz: ∀u<hP.length,D.getD (oP+s8+u) false=xor vO (hP.getD u false) :=by
        intro u hu
        obtain ⟨h1,h2⟩ :=fw WP MJ u hu
        rw [h2,show oP+s8+u=oP+ (s8+u) by omega,QV _ h1]
      have nw: ∀j<oE.2.length,D.getD (oP+s8+oE.1+j) false=
          xor (xor vO nI) (oE.2.getD j false) :=PI
      have TR:=sH.2.1
      have o8: ∀j<2*a,oE.1+oE.2.length+j<hP.length→
          hP.getD (oE.1+oE.2.length+j) false=xor vO (decide (j<a)) :=by
        intro j hj hl
        have h1:=Bz _ hl
        have h2:= (cd j hj).2
        rw [show oP+s8+oE.1+o' +2*a+j=oP+s8+ (oE.1+oE.2.length+j) by
          omega,h1] at h2
        rw [←h2];cases vO<;>simp
      simp only [children,List.mem_append,List.mem_map,List.mem_singleton] at hE
      rcases hE with (⟨⟨a1,b1⟩,hab,rfl⟩ | ⟨⟨a1,b1⟩,hab,rfl⟩) | rfl
      ·
        obtain ⟨k,hk,d8,rfl,rfl⟩ :=l3 hab
        have hs:=bg hP hk (by omega:k≤aD hP)
        have aW:=bg hP (by omega:1≤k+1) d8
        have MK:=lg hP hk d8
        have MI:= (ba hP).1
        have o9:=d7 hP (aG hP k+1) (aG hP (k+1)) (by omega) (by omega)
        dsimp only at*
        rw [o9] at hq nw o8 hγ
        have Du:vO=false:=by
          have h1:=nw o' (by omega)
          have h2:=Bz (aG hP k+1+o') (by omega)
          obtain ⟨-,h3⟩ :=jN hP (aG hP k+1) (aG hP (k+1)) o' (by rw [o9];omega)
          rw [show oP+s8+ (aG hP k+1) +o' =oP+s8+ (aG hP k+1+o') by
            omega,h2,h3] at h1
          rw [s7] at h1
          cases vO<;>simp_all
        subst Du
        apply Dn hh.1 hh.2 Ja hk d8 ha (by omega)
        · intro j hj
          obtain ⟨-,h3⟩ :=jN hP (aG hP k+1) (aG hP (k+1)) (o' +j)
            (by rw [o9];omega)
          rw [show aG hP (k+1) -2*a+j=aG hP k+1+ (o' +j) by omega,←h3]
          exact (hγ j hj).2
        · intro j hj hl
          have:=o8 j hj (by omega)
          rw [show aG hP k+1+ (aG hP (k+1) - (aG hP k+1)) +j=
            aG hP (k+1) +j by omega] at this
          simpa using this
      ·
        obtain ⟨k,hk,d8,rfl,rfl⟩ :=jo hab
        have hs:=aQ hP hh.1.1 hk (by omega:k≤aD hP)
        have aW:=aQ hP hh.1.1 (by omega:1≤k+1) d8
        have MK:=ic hP hh.1.1 hk d8
        have o9:=d7 hP (aq hP (k+1) +1) (aq hP k) (by omega) (by omega)
        dsimp only at*
        rw [List.length_map,o9] at hq nw o8 hγ
        have Du:vO=true:=by
          have h1:=nw o' (by omega)
          have h2:=Bz (aq hP (k+1) +1+o') (by omega)
          obtain ⟨-,h3⟩ :=fR hP (aq hP (k+1) +1) (aq hP k) o'
            (by rw [List.length_map,o9];omega)
          rw [show oP+s8+ (aq hP (k+1) +1) +o' =
            oP+s8+ (aq hP (k+1) +1+o') by omega,h2,h3] at h1
          rw [s7] at h1
          cases vO<;>cases hP.getD (aq hP (k+1) +1+o') false<;>simp_all
        subst Du
        apply vN hh.1 Ja hk (by omega) ha (by omega)
        · intro j hj
          obtain ⟨-,h3⟩ :=fR hP (aq hP (k+1) +1) (aq hP k) (o' +j)
            (by rw [List.length_map,o9];omega)
          rw [show aq hP k-2*a+j=aq hP (k+1) +1+ (o' +j) by omega]
          have h4:= (hγ j hj).2
          rw [h3] at h4
          rw [←h4];cases hP.getD (aq hP (k+1) +1+ (o' +j)) false<;>rfl
        · intro j hj hl
          have:=o8 j hj (by omega)
          rw [show aq hP (k+1) +1+ (aq hP k- (aq hP (k+1) +1)) +j=
            aq hP k+j by omega] at this
          simpa using this
      ·
        have PK:=gr hP hH
        have hs:=aQ hP hh.1.1 hH le_rfl
        have o9:=d7 hP (aI hP) (aq hP (aD hP)) hs.1 (by omega)
        change (bz hP).headD 0=aq hP (aD hP) at PK
        dsimp only at*
        rw [PK] at hq nw o8 hγ
        rw [List.length_map,o9] at hq nw o8 hγ
        have Du:vO=true:=by
          have h1:=nw o' (by omega)
          have h2:=Bz (aI hP+o') (by omega)
          obtain ⟨-,h3⟩ :=fR hP (aI hP) (aq hP (aD hP)) o'
            (by rw [List.length_map,o9];omega)
          rw [show oP+s8+aI hP+o' =oP+s8+ (aI hP+o') by omega,h2,h3] at h1
          rw [s7] at h1
          cases vO<;>cases hP.getD (aI hP+o') false<;>simp_all
        subst Du
        apply vN hh.1 Ja hH le_rfl ha (by omega)
        · intro j hj
          obtain ⟨-,h3⟩ :=fR hP (aI hP) (aq hP (aD hP)) (o' +j)
            (by rw [List.length_map,o9];omega)
          rw [show aq hP (aD hP) -2*a+j=aI hP+ (o' +j) by omega]
          have h4:= (hγ j hj).2
          rw [h3] at h4
          rw [←h4];cases hP.getD (aI hP+ (o' +j)) false<;>rfl
        · intro j hj hl
          have:=o8 j hj (by omega)
          rw [show aI hP+ (aq hP (aD hP) -aI hP) +j=
            aq hP (aD hP) +j by omega] at this
          simpa using this
end aa.aY
namespace aa.aY
open ak ag aa.ay Fin.CommRing
theorem yt: ∀ (Ds:List (List Bool)),(∀D∈Ds,ah D) →
    ∀ oD∈blocks (xU Ds),oD.1+oD.2.length≤ (xU Ds).length∧
      (oD.1+oD.2.length= (xU Ds).length∨
        ((xU Ds).getD (oD.1+oD.2.length) false=false∧
          (fU Ds).getD (oD.1+oD.2.length) false=false))
  | [],_,oD,h=>by simp [blocks,xU,fK] at h
  | D::Ds,hD,oD,h=>by
    rw [jQ D Ds (hD D (by simp))] at h
    rw [cb,i0]
    rcases List.mem_cons.mp h with rfl | h
    · dsimp only
      refine ⟨by simp;omega,?_⟩
      cases Ds with
      | nil=>left;simp [xU];omega
      | cons E Es=>
        right
        rw [show 1+D.length=D.length+1 by omega,List.getD_cons_succ,List.getD_cons_succ,
          cj _ _ le_rfl,cj _ _ (by simp),Nat.sub_self,List.length_map,
          Nat.sub_self,cb,i0]
        simp
    · obtain ⟨oE,OA,rfl⟩ :=List.mem_map.mp h
      obtain ⟨h1,h2⟩ :=yt Ds (fun E hE=>hD E (by simp [hE])) oE OA
      dsimp only
      refine ⟨by simp;omega,?_⟩
      rw [show D.length+1+oE.1+oE.2.length= (D.length+ (oE.1+oE.2.length)) +1 by omega,
        List.getD_cons_succ,List.getD_cons_succ,cj _ _ (by omega),
        cj _ _ (by simp),List.length_map,
        show D.length+ (oE.1+oE.2.length) -D.length=oE.1+oE.2.length by omega]
      rcases h2 with h2 | h2
      ·left;simp only [List.length_cons,List.length_append];omega
      ·right;exact h2
variable {n:ℕ} [NeZero n]
def uT (c:Fin n) (o:ℕ) (g:Gl) :dr n:=
  ⟨g.A.map (fun j=>c+ ((o+j:ℕ) :Fin n)),g.B.map (fun j=>c+ ((o+j:ℕ) :Fin n))⟩
theorem Ee {x:Finset (Fin n)} {Ds:List (List Bool)}
    (bD: (word x).rotate (bR x).val=xU Ds) {oD:ℕ×List Bool}
    (eM:oD∈blocks (xU Ds)) {g:Gl} (hg:g∈gamma oD.2) :
    uT (bR x) oD.1 g∈aL x:=by
  simp only [aL]
  exact List.mem_flatMap.mpr ⟨oD,by rw [bD];exact eM,List.mem_map.mpr ⟨g,hg,rfl⟩⟩
theorem vf {x:Finset (Fin n)} {Ds:List (List Bool)}
    (bD: (word x).rotate (bR x).val=xU Ds) {oD:ℕ×List Bool}
    (eM:oD∈blocks (xU Ds)) {a e:ℕ}
    (hg: (Gl.mk (List.range a) ((List.range a).map (a+·))).shift e∈gamma oD.2) :
    av x a (bR x+ ((oD.1+e:ℕ) :Fin n)) :=by
  refine ⟨_,Ee bD eM hg,?_,?_,?_⟩
  ·simp [uT,dr.speed,Gl.shift]
  · simp only [uT,Gl.shift,List.map_map,Function.comp_def]
    apply List.map_congr_left;intro j _;push_cast;ring
  · simp only [uT,Gl.shift,List.map_map,Function.comp_def]
    apply List.map_congr_left;intro j _;push_cast;ring
theorem av.node {x:Finset (Fin n)} (hx:2*x.card<n) {a:ℕ} {st:Fin n}
    (hs:av x a st) (hn:st∈x) {Ds:List (List Bool)} (hD: ∀D∈Ds,ah D)
    (bD: (word x).rotate (bR x).val=xU Ds) :
    ∃ oD∈blocks (xU Ds),∃o W o',IsNode oD.2 o W false∧ (o',ar a) ∈bY W∧
      bR x+ ((oD.1+ (o+o') :ℕ) :Fin n) =st:=by
  classical
  have ha:=hs.k5 hx
  have cd:=hs.bits hx ha
  have hb: ∀j<2*a,decide (st+ (j:Fin n) ∈x) =decide (j<a) :=by
    rcases cd with ⟨-,h1,h0⟩ | ⟨h,-⟩
    · intro j hj
      by_cases gX:j<a
      ·simp [h1 j gX,gX]
      · have:=h0 (j-a) (by omega)
        rw [Nat.add_sub_cancel' (by omega)] at this
        simp [this,gX]
    ·exact absurd hn h
  obtain ⟨g,hg,E1,hA,-⟩ :=hs
  have hlen: (xU Ds).length=n:=by rw [←bD];simp [word]
  simp only [aL] at hg
  obtain ⟨oD,eM,wS⟩ :=List.mem_flatMap.mp hg
  obtain ⟨g0,vn,rfl⟩ :=List.mem_map.mp wS
  rw [bD] at eM
  have pq:ah oD.2:=by
    have:=dx x hx oD (by rw [bD];exact eM);exact this
  obtain ⟨o,W,fl,o',h,gW,ho,rfl⟩ :=Ec pq g0 vn
  obtain ⟨hW,PL,ML⟩ :=iE pq gW
  have hh:=bZ hW ho
  have cB:=cn hW ho
  have hH:=cA hh.1 hh.2
  have B8:aG h 1=0:=by
    have tW:=bg h le_rfl hH
    have ia:=dR h (aG h 1) (by have:= (ba h).1;omega) false
    rw [tW.2.1,if_pos rfl,tW.2.2.1] at ia
    by_contra ax
    have:=cB (aG h 1) (by omega) (by have:= (ba h).1;omega)
    push_cast at ia;omega
  have ia:bR x+ ((oD.1+ (o+o') :ℕ) :Fin n) =st:=by
    have h1: ((Gl.mk (b5 h) (bz h)).shift (o+o')).A.head? =
        some (o+o' +aG h 1) :=by
      simp [Gl.shift,b5,List.head?_map,List.head?_range];omega
    have h2:=congrArg List.head? hA
    simp only [List.head?_map,h1] at h2
    rw [B8] at h2
    cases a with
    | zero=>omega
    | succ a=>
      simp [List.head?_range] at h2
      rw [←h2];push_cast;ring
  have aH: ∀u<h.length,decide (st+ (u:Fin n) ∈x) =xor fl (h.getD u false) :=by
    intro u hu
    obtain ⟨h1,h2⟩ :=fw W ho u hu
    obtain ⟨h3,h4⟩ :=ob _ eM (o+ (o' +u)) (by omega)
    rw [h2,←ML _ h1,h4,fO x (bR x) _ bD _ (by rw [hlen] at h3;exact h3)]
    congr 2
    rw [←ia];push_cast;ring
  have s7:fl=false:=by
    have h1:=aH 0 (List.length_pos_iff.mpr hh.2)
    rw [hb 0 (by omega),p9 hh.1 hh.2] at h1
    simp at h1;cases fl<;>simp_all
  subst s7
  have hm:=o7 hW ho ha (fun j hj JI=>by
    have:=aH j JI
    rw [hb j hj] at this
    simpa using this.symm)
  subst hm
  exact ⟨oD,eM,o,W,o',gW,ho,ia⟩
end aa.aY
namespace aa.aY
open ak ag aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem vP {x:Finset (Fin n)} (hx:2*x.card<n) {Ds:List (List Bool)}
    (hD: ∀D∈Ds,ah D) (bD: (word x).rotate (bR x).val=xU Ds)
    (kb: (word (fac x)).rotate (bR x).val=fU Ds) {oD:ℕ×List Bool}
    (eM:oD∈blocks (xU Ds)) :
    bR x+ ((oD.1+oD.2.length:ℕ) :Fin n) ∉x∧
      bR x+ ((oD.1+oD.2.length:ℕ) :Fin n) ∉fac x:=by
  have hlen: (xU Ds).length=n:=by rw [←bD];simp [word]
  obtain ⟨hle,h⟩ :=yt Ds hD oD eM
  rcases lt_or_eq_of_le hle with b4 | heq
  · rcases h with h | ⟨h1,h2⟩
    ·omega
    rw [hlen] at b4
    rw [fO x _ _ bD _ b4] at h1
    rw [fO (fac x) _ _ kb _ b4] at h2
    simp only [decide_eq_false_iff_not] at h1 h2
    exact ⟨h1,h2⟩
  ·rw [heq,hlen,Fin.natCast_self,add_zero];exact dP x hx
theorem Dv {x:Finset (Fin n)} (hx:2*x.card<n) {a:ℕ} {st:Fin n}
    (hs:av x a st) (hn:st∈x)
    (h1: ∀j<a,st+ ((2*a+j:ℕ) :Fin n) ∈x)
    (hz: ∀j<a,st+ ((3*a+j:ℕ) :Fin n) ∈fac x) :
    av x a (st+ ((2*a:ℕ) :Fin n)) :=by
  classical
  have ha:=hs.k5 hx
  obtain ⟨Ds,-,hD,bD,kb⟩ :=dm x hx (bR x) (dP x hx).1 (dP x hx).2
  have hlen: (xU Ds).length=n:=by rw [←bD];simp [word]
  obtain ⟨oD,eM,o,W,o',gW,ho,ia⟩ :=hs.node hx hn hD bD
  have pq:ah oD.2:=dx x hx oD (by rw [bD];exact eM)
  obtain ⟨hW,PL,-⟩ :=iE pq gW
  have Dt:ar a≠ [] :=by
    intro h;have:=congrArg List.length h;simp at this;omega
  have fD:=uI ho Dt
  rw [bI] at fD
  set E:=o+o' +2*a with hE
  have Gc: ∀j,bR x+ ((oD.1+ (E+j) :ℕ) :Fin n) =st+ ((2*a+j:ℕ) :Fin n) :=by
    intro j;rw [←ia,hE];push_cast;ring
  have zH: ∀j<2*a,st+ ((2*a+j:ℕ) :Fin n) ∈x∨
      st+ ((2*a+j:ℕ) :Fin n) ∈fac x:=by
    intro j hj
    by_cases gX:j<a
    ·exact Or.inl (h1 j gX)
    · right;have:=hz (j-a) (by omega)
      rwa [show 3*a+ (j-a) =2*a+j by omega] at this
  have mS: ∀j<2*a,E+j<oD.2.length:=by
    intro j hj
    by_contra lb
    have iD:oD.2.length-E<2*a:=by omega
    have:=vP hx hD bD kb eM
    rw [show oD.1+oD.2.length=oD.1+ (E+ (oD.2.length-E)) by omega,Gc] at this
    rcases zH _ iD with h | h
    ·exact this.1 h
    ·exact this.2 h
  have cd: ∀j<2*a,o+o' +2*a+j<oD.2.length∧
      oD.2.getD (o+o' +2*a+j) false=decide (j<a) :=by
    intro j hj
    refine ⟨mS j hj,?_⟩
    obtain ⟨h3,h4⟩ :=ob _ eM (E+j) (mS j hj)
    rw [h4,fO x (bR x) _ bD _ (by rw [hlen] at h3;exact h3),Gc]
    by_cases gX:j<a
    ·rw [decide_eq_true (h1 j gX)];simp [gX]
    · have:=hz (j-a) (by omega)
      rw [show 3*a+ (j-a) =2*a+j by omega] at this
      have vr:st+ ((2*a+j:ℕ) :Fin n) ∉x:=fun hm=>
        Finset.disjoint_left.mp (bJ x hx) hm this
      rw [decide_eq_false vr];simp [gX]
  have hg:=Dr pq ha gW rfl ho cd
  have:=vf bD eM hg
  rwa [show oD.1+ (o+o' +2*a) =oD.1+ (E+0) by omega,Gc,Nat.add_zero] at this
theorem Dw {x:Finset (Fin n)} (hx:2*x.card<n) {a:ℕ} {st:Fin n}
    (hs:av x a st) (hn:st∈x) :
    st + ((2*a:ℕ) :Fin n) ∈x∨
      (st+ ((2*a:ℕ) :Fin n) ∉x∧st+ ((2*a:ℕ) :Fin n) ∉fac x) :=by
  classical
  have ha:=hs.k5 hx
  obtain ⟨Ds,-,hD,bD,kb⟩ :=dm x hx (bR x) (dP x hx).1 (dP x hx).2
  have hlen: (xU Ds).length=n:=by rw [←bD];simp [word]
  obtain ⟨oD,eM,o,W,o',gW,ho,ia⟩ :=hs.node hx hn hD bD
  have pq:ah oD.2:=dx x hx oD (by rw [bD];exact eM)
  obtain ⟨hW,PL,ML⟩ :=iE pq gW
  have Dt:ar a≠ [] :=by
    intro h;have:=congrArg List.length h;simp at this;omega
  have fD:=uI ho Dt
  rw [bI] at fD
  have hv: ∀t,bR x+ ((oD.1+ (o+o' +2*a) +t:ℕ) :Fin n) =
      st+ ((2*a+t:ℕ) :Fin n) :=by
    intro t;rw [←ia];push_cast;ring
  have IJ:o+o' +2*a<oD.2.length→ oD.2.getD (o+o' +2*a) false=true:=by
    intro b4
    by_cases Tt:o' +2*a<W.length
    · obtain ⟨h',nD⟩ :=yr hW ho (by simpa using Tt)
      rw [bI] at nD
      have hh:=bZ hW nD
      obtain ⟨h3,h4⟩ :=fw W nD 0 (List.length_pos_iff.mpr hh.2)
      rw [show o+o' +2*a=o+ (o' +2*a+0) by omega,ML _ h3,←h4,p9 hh.1 hh.2]
      rfl
    · rcases HU pq gW with ⟨rfl,rfl,-⟩ | ⟨-,h2⟩
      ·omega
      ·rw [show o+o' +2*a=o+W.length by omega,h2];rfl
  rcases lt_or_eq_of_le (show o+o' +2*a≤oD.2.length by omega) with b4 | heq
  · left
    obtain ⟨h3,h4⟩ :=ob _ eM _ b4
    have:=IJ b4
    rw [h4,fO x (bR x) _ bD _ (by rw [hlen] at h3;exact h3)] at this
    have h5:=hv 0
    simp only [Nat.add_zero] at h5
    rw [h5] at this
    simpa using this
  · right
    have:=vP hx hD bD kb eM
    have h5:=hv 0
    simp only [Nat.add_zero] at h5
    rw [←heq,h5] at this
    exact this
theorem rv {x:Finset (Fin n)} (hx:2*x.card<n) {p:Fin n} (hp:p∉x)
    (Cz:p∉fac x) (hq:p+1∉x) :p+1∉fac x:=by
  have h0:hY x p=0:=by
    by_contra h
    exact Cz ((b9 x hx p hp).mpr (by omega))
  rw [b9 x hx _ hq,dN x hx,if_neg hp,h0]
  omega
end aa.aY
namespace aa.aY
open ak ag aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem Dx (st:Fin n) (k:ℕ) :
    st+ ((k:ℕ) :Fin n) +1=st+ ((k+1:ℕ) :Fin n) :=by
  push_cast;ring
theorem Fb (st:Fin n) (k i:ℕ) (h:i≤k) :
    st+ ((k:ℕ) :Fin n) - ((i:ℕ) :Fin n) =st+ ((k-i:ℕ) :Fin n) :=by
  rw [show k= (k-i) +i by omega,Nat.cast_add,Nat.add_sub_cancel];ring
theorem Bm {x:Finset (Fin n)} (hx:2*x.card<n) (aH:0<x.card)
    {st:Fin n} (hs:av x (v1 x) st) (hn:st∈x) :
    ∀j<v1 x,st+ ((2*v1 x+j:ℕ) :Fin n) ∉fac x:=by
  have ha:=hs.k5 hx
  set a:=v1 x with Oo
  have hb:=hs.bits hx ha
  have HB: ∀j<a,st+ ((a+j:ℕ) :Fin n) ∉x:=by
    rcases hb with ⟨-,-,h0⟩ | ⟨h,-⟩
    ·exact h0
    ·exact absurd hn h
  intro j hj
  induction j with
  | zero=>
    rcases Dw hx hs hn with h | ⟨-,h⟩
    ·exact fun hf=>Finset.disjoint_left.mp (bJ x hx) h hf
    ·simpa using h
  | succ j ih=>
    intro hf
    have hq:=ih (by omega)
    have vr:st+ ((2*a+ (j+1) :ℕ) :Fin n) ∉x:=fun h=>
      Finset.disjoint_left.mp (bJ x hx) h hf
    have e1:=Dx st (2*a+j)
    rw [show 2*a+j+1=2*a+ (j+1) by omega] at e1
    by_cases Dc:st+ ((2*a+j:ℕ) :Fin n) ∈x
    · have:= (Dm x hx aH _ Dc (by rw [e1];exact vr) (j+1) (by omega)).1
      rw [Fb st _ _ (by omega),show 2*a+j- (j+1) =a+ (a-1) by omega] at this
      exact HB (a-1) (by omega) this
    · have:=rv hx Dc hq (by rw [e1];exact vr)
      rw [e1] at this
      exact this hf
theorem qd (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<x.card)
    (st:Fin n) (hs:av x (v1 x) st) (hn:st∈x)
    (h0:hY (fac x) (st+ (v1 x:Fin n)) =0) :
    av (fac x) (v1 x) (st+ (v1 x:Fin n)) ∧
      (¬ av x (v1 x) (st+ ((2*v1 x:ℕ) :Fin n)) →
        bn (v1 x) (st+ (v1 x:Fin n)) (fac x)) :=by
  have ha:=hs.k5 hx
  have hw:=Bm hx aH hs hn
  set a:=v1 x with Oo
  have hy:2* (fac x).card<n:=by rw [c0 x hx];exact hx
  have HB: ∀j<a,st+ ((a+j:ℕ) :Fin n) ∉x:=by
    rcases hs.bits hx ha with ⟨-,-,h0⟩ | ⟨h,-⟩
    ·exact h0
    ·exact absurd hn h
  have CJ: ∀j<a,st+ (a:Fin n) + (j:Fin n) ∈fac x:=by
    intro j hj
    have:=hs.Di hx (a+j) (by omega)
    rw [show st+ (a:Fin n) + (j:Fin n) =st+ ((a+j:ℕ) :Fin n) by push_cast;ring]
    exact this.resolve_left (HB j hj)
  have MM: ∀j<a,st+ (a:Fin n) + ((a+j:ℕ) :Fin n) ∉fac x:=by
    intro j hj
    rw [show st+ (a:Fin n) + ((a+j:ℕ) :Fin n) =st+ ((2*a+j:ℕ) :Fin n) by
      push_cast;ring]
    exact hw j hj
  refine ⟨dO (fac x) hy a ha _ h0 CJ MM,fun xP=> ?_⟩
  have h3:st+ (a:Fin n) + ((2*a:ℕ) :Fin n) ∉fac x:=by
    rw [show st+ (a:Fin n) + ((2*a:ℕ) :Fin n) =st+ ((2*a+a:ℕ) :Fin n) by
      push_cast;ring]
    intro hf
    have hq:=hw (a-1) (by omega)
    have e1:=Dx st (2*a+ (a-1))
    rw [show 2*a+ (a-1) +1=2*a+a by omega] at e1
    have vr:st+ ((2*a+a:ℕ) :Fin n) ∉x:=fun h=>
      Finset.disjoint_left.mp (bJ x hx) h hf
    by_cases Dc:st+ ((2*a+ (a-1) :ℕ) :Fin n) ∈x
    · apply xP
      have hr:=Dm x hx aH _ Dc (by rw [e1];exact vr)
      apply Dv hx hs hn
      · intro j hj
        have:= (hr (a-1-j) (by omega)).1
        rwa [Fb st _ _ (by omega),show 2*a+ (a-1) - (a-1-j) =2*a+j by
          omega] at this
      · intro j hj
        have:= (hr j hj).2
        rwa [show st+ ((2*a+ (a-1) :ℕ) :Fin n) + ((1+j:ℕ) :Fin n) =
          st + ((3*a+j:ℕ) :Fin n) by
            rw [add_assoc,←Nat.cast_add,show 2*a+ (a-1) + (1+j) =3*a+j by
              omega]] at this
    · have:=rv hx Dc hq (by rw [e1];exact vr)
      rw [e1] at this
      exact this hf
  refine ⟨CJ,MM,h3,?_⟩
  ·
    intro hf
    have hH:= (vB (fac x) hy a _ h0 CJ MM).2 a le_rfl
    rw [Nat.sub_self,show a+a=2*a by omega] at hH
    have:= (b9 (fac x) hy _ h3).mp hf
    omega
end aa.aY
namespace aa.aY
open ak ag aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
end aa.aY
namespace aa.dB
open ak aa.ay aa.aY
theorem iX (E:List Bool) {o e:ℕ} (PM:o<e) (he:e≤E.length)
    (h0:aA E o=0) (h1:aA E e=0) (aH: ∀t,o<t→t<e→aA E t≠0) :
    (o,aR E o e) ∈bY E:=by
  let zs:= (List.range (E.length+1)).filter fun t=>decide (aA E t=0)
  have ha:o∈zs:=by
    simp only [zs,List.mem_filter,List.mem_range,decide_eq_true_eq];exact ⟨by omega,h0⟩
  have hb:e∈zs:=by
    simp only [zs,List.mem_filter,List.mem_range,decide_eq_true_eq];exact ⟨by omega,h1⟩
  have jA:=aa.aY.fk zs (List.pairwise_lt_range.filter _) ha hb PM
    (fun c hc GF nw=>aH c GF nw (by simpa [zs] using (List.mem_filter.mp hc).2))
  exact List.mem_map.mpr ⟨(o,e),jA,rfl⟩
theorem Gd {w:List Bool} (hw:ah w)
    (cB: ∀t,0<t→t<w.length→0<aA w t) {o:ℕ} {h:List Bool}
    (hh: (o,h) ∈bY w) :o=0∧h=w:=by
  obtain ⟨⟨a,b⟩,hab,he⟩ :=List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  have hm:=List.of_mem_zip hab
  have Gq:=List.mem_filter.mp hm.1
  have vh:=List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have En:aA w a=0:=by simpa using Gq.2
  have Ox:aA w b=0:=by simpa using vh.2
  have nv:b≤w.length:=by have:=List.mem_range.mp vh.1;omega
  have b4:a<b:=d6 (List.pairwise_lt_range.filter _) hab
  have K9:a=0:=by
    by_contra ax
    have:=cB a (by omega) (by omega);omega
  have MN:b=w.length:=by
    by_contra ax
    have:=cB b (by omega) (by omega);omega
  subst K9 MN
  refine ⟨he.1.symm,?_⟩
  rw [←he.2];simp [aR]
theorem shift_zero (q:Gl) :q.shift 0=q:=by
  cases q;simp [Gl.shift]
theorem shift_shift (q:Gl) (a b:ℕ) : (q.shift a).shift b=q.shift (b+a) :=by
  cases q;simp [Gl.shift,List.map_map,Function.comp_def,Nat.add_assoc]
theorem qe {E w:List Bool} {o:ℕ} (Tu: (o,w) ∈bY E) (hw:ah w)
    (cB: ∀t,0<t→t<w.length→0<aA w t) :
    ∀ (f:ℕ) (q:Gl),q∈bE f w→q.shift o∈bE f E
  | 0,q,hq=>by simp [bE] at hq
  | f+1,q,hq=>by
    rw [cC] at hq ⊢
    obtain ⟨⟨o',h'⟩,hh,uu⟩ :=List.mem_flatMap.mp hq
    obtain ⟨nD,EH⟩ :=Gd hw cB hh
    simp only at nD EH uu
    rw [EH] at uu
    obtain ⟨q',jc,rfl⟩ :=List.mem_map.mp uu
    exact List.mem_flatMap.mpr ⟨(o,w),Tu,List.mem_map.mpr ⟨q',jc,by rw [nD,shift_zero]⟩⟩
theorem Ef (l:List Bool) {k:ℕ} (hk:1≤k) (hH:k+1≤aD l) :
    (aG l k,aG l (k+1)) ∈ (b5 l).zip (b5 l).tail:=by
  apply List.mem_iff_getElem.mpr
  refine ⟨k-1,by simp [b5];omega,?_⟩
  simp only [List.getElem_zip,List.getElem_tail,b5,List.getElem_map,List.getElem_range]
  congr 2<;>omega
theorem Bn (l:List Bool) {k:ℕ} (hk:1≤k) (hH:k+1≤aD l) :
    (aq l (k+1),aq l k) ∈ (bz l).zip (bz l).tail:=by
  apply List.mem_iff_getElem.mpr
  refine ⟨aD l- (k+1),by simp [bz];omega,?_⟩
  simp only [List.getElem_zip,List.getElem_tail,bz,List.getElem_map,List.getElem_reverse,
    List.getElem_range,List.length_range]
  congr 2<;>omega
theorem Fc (l:List Bool) (a b o e:ℕ) (PM:o≤e) (he:a+e≤b) :
    aR (aR l a b) o e=aR l (a+o) (a+e) :=by
  simp only [aR,List.drop_take,List.take_take,List.drop_drop]
  congr 1;omega
theorem Eg (l:List Bool) (a b:ℕ) :aR (l.map not) a b= (aR l a b).map not:=by
  simp [aR,List.map_drop,List.map_take]
theorem fS (l:List Bool) {a b:ℕ} (hb:b≤l.length) : (aR l a b).length=b-a:=by
  simp only [aR,List.length_take,List.length_drop];omega
theorem j2 (l:List Bool) {a b t:ℕ} (ht:a+t≤b) :
    aA (aR l a b) t=aA l (a+t) -aA l a:=by
  rw [iZ];congr 3;omega
end aa.dB
namespace aa.dB
open ak aa.ay aa.aY
theorem qf {w:List Bool} (hw:ah w) (ax:w≠ []) :aA w 1=1:=by
  obtain ⟨m,hm⟩ :=hw.shape ax
  rw [hm];simp [aA]
theorem Ge (Y w:List Bool) {s:ℕ} (o9:s+w.length≤Y.length)
    (la:aR Y s (s+w.length) =w.map not) {t:ℕ} (ht:t≤w.length) :
    aA Y (s+t) =aA Y s-aA w t:=by
  have h1:=j2 Y (a:=s) (b:=s+w.length) (t:=t) (by omega)
  rw [la,ib] at h1
  linarith
theorem MO (Y w:List Bool) {s:ℕ} (o9:s+w.length≤Y.length)
    (la:aR Y s (s+w.length) =w) {t:ℕ} (ht:t≤w.length) :
    aA Y (s+t) =aA Y s+aA w t:=by
  have h1:=j2 Y (a:=s) (b:=s+w.length) (t:=t) (by omega)
  rw [la] at h1
  linarith
theorem Eh (w:List Bool) : (w.map not).map not=w:=by
  simp [List.map_map,Function.comp_def]
theorem Jb (Y w:List Bool) (hY:ah Y) (wU:Y≠ [])
    (hw:ah w) (Dy:w≠ []) (sC: ∀t,0<t→t<w.length→0<aA w t)
    {s:ℕ} (xo:aI Y≤ s) (o9:s+w.length≤Y.length)
    (la:aR Y s (s+w.length) =w.map not)
    (hle: ∀t,s≤t→t≤Y.length→aA Y t≤aA Y s) :
    ∃oE∈children Y,∃o',(o',w) ∈bY oE.2∧oE.1+o' =s:=by
  have hH:=cA hY wU
  have hp:=ba Y
  have HW:0<w.length:=List.length_pos_iff.mpr Dy
  have mS: ∀t,t≤w.length→aA Y (s+t) =aA Y s-aA w t:=
    fun t ht=>Ge Y w o9 la ht
  have Jk:aA w w.length=0:=by rw [ca];exact hw.1
  have h1:=mS 1 (by omega)
  rw [qf hw Dy] at h1
  have tW:=hY.2 (s+1)
  change 0≤aA Y (s+1) at tW
  have Tv:aA Y s≤aD Y:=cP Y (by omega)
  have yu:aA Y Y.length=0:=by rw [ca];exact hY.1
  have fD:=mS w.length le_rfl
  rw [Jk,sub_zero] at fD
  obtain ⟨k,hk⟩ : ∃k:ℕ,aA Y s=k:= ⟨(aA Y s).toNat,by omega⟩
  have MP: ∀ (b B:ℕ),b≤ s→s+w.length≤B→B≤Y.length→aA Y b=k→
      (s-b,w) ∈bY ((aR Y b B).map not) :=by
    intro b B Oz PN hB hb
    have hD: ∀t,b+t≤B→aA ((aR Y b B).map not) t=k-aA Y (b+t) :=by
      intro t ht;rw [ib,j2 Y ht,hb];ring
    have eD:=iX ((aR Y b B).map not) (o:=s-b) (e:=s-b+w.length)
      (by omega) (by simp [fS Y hB];omega)
      (by rw [hD _ (by omega),show b+ (s-b) =s by omega,hk];ring)
      (by rw [hD _ (by omega),show b+ (s-b+w.length) =s+w.length by omega,fD,hk];ring)
      (by
        intro t qE j5
        rw [hD _ (by omega),show b+t=s+ (t- (s-b)) by omega,mS _ (by omega),hk]
        have:=sC (t- (s-b)) (by omega) (by omega)
        omega)
    have Gf:aR ((aR Y b B).map not) (s-b) (s-b+w.length) =w:=by
      rw [Eg,Fc Y b B _ _ (by omega) (by omega),
        show b+ (s-b) =s by omega,show b+ (s-b+w.length) =s+w.length by omega,la,
        Eh]
    rwa [Gf] at eD
  rcases Nat.lt_or_ge k (aD Y) with d8 | d8
  ·
    have uD:1≤k:=by omega
    have Cn:=aQ Y hY.1 (by omega:1≤k+1) (by omega:k+1≤aD Y)
    have pM:=aQ Y hY.1 uD (by omega:k≤aD Y)
    have z4:aq Y (k+1) <s:=by
      by_contra hc
      have:=hle (aq Y (k+1)) (by omega) (by omega)
      rw [Cn.2.2.2.1,hk] at this;push_cast at this;omega
    have EW:s+w.length≤aq Y k:=by
      obtain ⟨t,qE,j5,HX,HY⟩ :=nN Y (s+w.length) Y.length k (by omega) le_rfl
        (by rw [fD,hk]) (by rw [yu];omega)
      have:=pM.2.2.2.2 t j5 (by omega) HX HY
      omega
    have cx:=dR Y (aq Y (k+1)) Cn.2.1 true
    rw [Cn.2.2.1,Cn.2.2.2.1] at cx
    simp only [Bool.false_eq_true,ite_false] at cx
    refine ⟨(aq Y (k+1) +1,(aR Y (aq Y (k+1) +1) (aq Y k)).map not),?_,
      s- (aq Y (k+1) +1),MP _ _ (by omega) EW (by omega) (by rw [cx];push_cast;ring),
      by simp only;omega⟩
    simp only [children,List.mem_append,List.mem_map]
    exact Or.inl (Or.inr ⟨_,Bn Y uD (by omega),rfl⟩)
  ·
    have MQ:k=aD Y:=by have:=Tv;rw [hk] at this;push_cast at this;omega
    have PN:=aQ Y hY.1 hH le_rfl
    have hB:s+w.length≤aq Y (aD Y) :=by
      obtain ⟨t,qE,j5,HX,HY⟩ :=nN Y (s+w.length) Y.length (aD Y) (by omega)
        le_rfl (by rw [fD,hk,MQ]) (by rw [yu];omega)
      have:=PN.2.2.2.2 t j5 (by omega) HX HY
      omega
    refine ⟨(aI Y,(aR Y (aI Y) (aq Y (aD Y))).map not),?_,s-aI Y,
      MP _ _ xo hB (by omega) (by rw [hp.2,MQ]),by simp only;omega⟩
    simp only [children,List.mem_append,List.mem_singleton]
    right
    unfold bz
    rw [gr Y hH]
theorem HZ (Y w:List Bool) (hY:ah Y) (wU:Y≠ [])
    (sD: ∀t,0<t→t<Y.length→0<aA Y t)
    (hw:ah w) (Dy:w≠ []) (sC: ∀t,0<t→t<w.length→0<aA w t)
    {s:ℕ} (E1:s+w.length≤aI Y)
    (la:aR Y s (s+w.length) =w)
    (lb: ∀t,s≤t→t≤aI Y→aA Y s≤aA Y t) :
    ∃oE∈children Y,∃o',(o',w) ∈bY oE.2∧oE.1+o' =s:=by
  have hH:=cA hY wU
  have hp:=ba Y
  have HW:0<w.length:=List.length_pos_iff.mpr Dy
  have mS: ∀t,t≤w.length→aA Y (s+t) =aA Y s+aA w t:=
    fun t ht=>MO Y w (by omega) la ht
  have Jk:aA w w.length=0:=by rw [ca];exact hw.1
  have fD:=mS w.length le_rfl
  rw [Jk,add_zero] at fD
  have yu:aA Y Y.length=0:=by rw [ca];exact hY.1
  have TS:0<aA Y s:=by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · exfalso
      subst h0
      rw [zero_add,kH] at fD
      rcases Nat.lt_or_ge w.length Y.length with hl | hl
      ·have:=sD w.length HW hl;omega
      · have Tw:aI Y=Y.length:=by omega
        have:=hp.2;rw [Tw,yu] at this;omega
    ·exact sD s h0 (by omega)
  obtain ⟨k,hk⟩ : ∃k:ℕ,aA Y s=k:= ⟨(aA Y s).toNat,by omega⟩
  have uD:1≤k:=by omega
  have h1:=mS 1 (by omega)
  rw [qf hw Dy] at h1
  have d8:k+1≤aD Y:=by
    have:=cP Y (t:=s+1) (by omega);rw [h1,hk] at this;push_cast at this;omega
  have uw:=bg Y uD (by omega:k≤aD Y)
  have Ht:=bg Y (by omega:1≤k+1) d8
  have Uy:aG Y k+1≤ s:=by
    by_contra hc
    have cx:=dR Y (aG Y k) (by omega) false
    rw [uw.2.1,uw.2.2.1] at cx
    simp only [ite_true] at cx
    have:=lb (aG Y k) (by omega) (by omega)
    rw [hk] at this;omega
  have Uz:s+w.length≤aG Y (k+1) :=by
    obtain ⟨t,qE,j5,HX,HY⟩ :=v3 Y (s+w.length) (aI Y) ((k+1:ℕ) :ℤ) E1 hp.1
      (by rw [fD,hk];push_cast;omega) (by rw [hp.2];exact_mod_cast d8)
    have:=Ht.2.2.2 t j5 HX HY
    omega
  have hD: ∀t,aG Y k+1+t≤aG Y (k+1) →
      aA (aR Y (aG Y k+1) (aG Y (k+1))) t=aA Y (aG Y k+1+t) -k:=by
    intro t ht;rw [j2 Y ht,uw.2.2.1]
  set a:=aG Y k+1 with ha
  have eD:=iX (aR Y a (aG Y (k+1))) (o:=s-a) (e:=s-a+w.length)
    (by omega) (by rw [fS Y (by omega)];omega)
    (by rw [hD _ (by omega),show a+ (s-a) =s by omega,hk];ring)
    (by rw [hD _ (by omega),show a+ (s-a+w.length) =s+w.length by omega,fD,hk];ring)
    (by
      intro t qE j5
      rw [hD _ (by omega),show a+t=s+ (t- (s-a)) by omega,mS _ (by omega),hk]
      have:=sC (t- (s-a)) (by omega) (by omega)
      omega)
  have Gf:aR (aR Y a (aG Y (k+1))) (s-a) (s-a+w.length) =w:=by
    rw [Fc Y a _ _ _ (by omega) (by omega),show a+ (s-a) =s by omega,
      show a+ (s-a+w.length) =s+w.length by omega,la]
  rw [Gf] at eD
  refine ⟨(a,aR Y a (aG Y (k+1))),?_,s-a,eD,by simp only;omega⟩
  simp only [children,List.mem_append,List.mem_map]
  exact Or.inl (Or.inl ⟨_,Ef Y uD d8,rfl⟩)
end aa.dB
namespace aa.dB
open ak ag aa.ay aa.aY Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem s9 (s:Fin n) (j:ℕ) :s+ ((j+1:ℕ) :Fin n) =s+ (j:Fin n) +1:=by
  push_cast;ring
theorem uU (y:Finset (Fin n)) (hy:2*y.card<n) (s:Fin n) (j:ℕ) :
    ((hY y (s+ ((j+1:ℕ) :Fin n)) :ℕ) :ℤ) =
      max 0 ((hY y (s+ (j:Fin n)) :ℤ) +dh y (s+ (j:Fin n))) :=by
  rw [s9,dN y hy]
  unfold dh
  split_ifs<;>omega
theorem yv (y:Finset (Fin n)) (hy:2*y.card<n) (s:Fin n) :
    ∀j:ℕ,(hY y s:ℤ) +a8 y s j≤hY y (s+ (j:Fin n))
  | 0=>by simp [ch]
  | j+1=>by
    have:=yv y hy s j
    rw [uU y hy,bC]
    omega
theorem wV (y:Finset (Fin n)) (hy:2*y.card<n) (s:Fin n) :
    ∀ j:ℕ,(∀i:ℕ,i≤j→0≤ (hY y s:ℤ) +a8 y s i) →
      (hY y (s+ (j:Fin n)) :ℤ) =hY y s+a8 y s j
  | 0,_=>by simp [ch]
  | j+1,h=>by
    have ih:=wV y hy s j (fun i hi=>h i (by omega))
    have hj:=h (j+1) le_rfl
    rw [uU y hy,ih]
    rw [bC] at hj ⊢
    omega
theorem lL (y:Finset (Fin n)) (hy:2*y.card<n) (s:Fin n) :
    ∀ j:ℕ,(∀i:ℕ,i<j→0<hY y (s+ (i:Fin n))) →
      (hY y (s+ (j:Fin n)) :ℤ) =hY y s+a8 y s j
  | 0,_=>by simp [ch]
  | j+1,h=>by
    have ih:=lL y hy s j (fun i hi=>h i (by omega))
    have hj:=h j (by omega)
    rw [uU y hy,bC]
    have:=tC y (s+ (j:Fin n))
    omega
theorem yw (y:Finset (Fin n)) (hy:2*y.card<n) (s:Fin n) :
    ∀ j:ℕ,(hY y (s+ (j:Fin n)) :ℤ) ≤hY y s+a8 y s j∨
      ∃i:ℕ,i≤j∧ (hY y (s+ (j:Fin n)) :ℤ) ≤a8 y s j-a8 y s i
  | 0=>by simp [ch]
  | j+1=>by
    rw [uU y hy,bC]
    rcases yw y hy s j with h | ⟨i,hi,h⟩
    · by_cases hc: (hY y (s+ (j:Fin n)) :ℤ) +dh y (s+ (j:Fin n)) ≤0
      ·right;exact ⟨j+1,le_rfl,by rw [bC];omega⟩
      ·left;omega
    · by_cases hc: (hY y (s+ (j:Fin n)) :ℤ) +dh y (s+ (j:Fin n)) ≤0
      ·right;exact ⟨j+1,le_rfl,by rw [bC];omega⟩
      ·right;exact ⟨i,by omega,by omega⟩
theorem zy (y:Finset (Fin n)) (hy:2*y.card<n) (s:Fin n) (h0:hY y s=0)
    (j:ℕ) (hO: ∀i:ℕ,i≤j→a8 y s j≤a8 y s i) :hY y (s+ (j:Fin n)) =0:=by
  have Tx:=hO 0 (Nat.zero_le _)
  rw [ch] at Tx
  rcases yw y hy s j with h | ⟨i,hi,h⟩
  ·rw [h0] at h;omega
  ·have:=hO i hi;omega
theorem rx (y:Finset (Fin n)) (hy:2*y.card<n) : ∃c,hY y c=0:=by
  obtain ⟨c,hc,ef⟩ :=aa.cI y hy
  refine ⟨c,?_⟩
  by_contra ax
  exact ef ((b9 y hy c hc).mpr (by omega))
theorem Ei (s:Fin n) (a b:ℕ) (hab:b≤a) :
    s- (a:Fin n) + (b:Fin n) =s- ((a-b:ℕ) :Fin n) :=by
  rw [Nat.cast_sub hab];ring
end aa.dB
namespace aa.dB
open ak ag aa.ay aa.aY Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem Ej (P w S:List Bool) (hP:ah P) (hw:ah w) (ax:w≠ [])
    (cB: ∀t,0<t→t<w.length→0<aA w t) (q:Gl) (hq:q∈gamma w) :
    q.shift P.length∈gamma (P++w++S) :=by
  have hh:=ye P w S hP hw ax cB
  have hl:=c6 hh
  unfold gamma at hq ⊢
  rw [i5 _ ((P++w++S).length+1) w hw (by omega) (by omega)] at hq
  exact qe hh hw cB _ q hq
theorem Am (w:List Bool) (hw:ah w) (ax:w≠ [])
    (cB: ∀t,0<t→t<w.length→0<aA w t) (q:Gl) (hq:q∈gamma w) :
    ∀ (Ds:List (List Bool)) (_: ∀D∈Ds,ah D) (c:Fin n) (L1 L2:List Bool),
    xU Ds=L1++w++L2→ (∀i,ht (L1.drop i) ≤0) →
    (q.A.map (fun a=>c+ ((L1.length+a:ℕ) :Fin n)),
     q.B.map (fun b=>c+ ((L1.length+b:ℕ) :Fin n))) ∈cu Ds c
  | [],_,c,L1,L2,h,_=>by
    exfalso
    have:=congrArg List.length h
    simp [xU] at this
    have:=List.length_pos_iff.mpr ax
    omega
  | D::Ds,hD,c,L1,L2,h,oT=>by
    have yf:=hD D (by simp)
    have sG: ∀E∈Ds,ah E:=fun E hE=>hD E (by simp [hE])
    obtain ⟨m,hm⟩ :=hw.shape ax
    rw [cb] at h
    rcases L1 with _ | ⟨b,L1⟩
    · exfalso
      rw [hm] at h;simp at h
    simp only [List.cons_append,List.cons.injEq] at h
    obtain ⟨-,h⟩ :=h
    rw [List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨a',h1,h2⟩ | ⟨c',h1,h2⟩
    ·
      have hrec:=Am w hw ax cB q hq Ds sG (c+ ((D.length+1:ℕ) :Fin n)) a' L2
        (by rw [←List.append_assoc] at h2;exact h2)
        (fun i=>by
          have:=oT (1+D.length+i)
          rwa [h1,List.drop_cons (by omega),show 1+D.length+i-1=D.length+i by omega,
            List.drop_append,List.drop_of_length_le (by omega),List.nil_append,
            show D.length+i-D.length=i by omega] at this)
      simp only [cu]
      apply List.mem_append_right
      have hl: (b::L1).length=1+D.length+a'.length:=by rw [h1];simp;omega
      convert hrec using 3<;>funext j<;>rw [hl] <;>push_cast<;>ring
    ·
      have ux:ht L1=0:=by
        have qV:=oT 1
        simp only [List.drop_succ_cons,List.drop_zero] at qV
        have pO:=yf.2 L1.length
        rw [h1,List.take_left' rfl] at pO
        omega
      have hP:ah L1:=kB L1 c' (h1▸yf) ux
      have hc' :ah c' :=gR L1 c' (h1▸yf) ux
      have IX:c' ≠ [] :=by
        rintro rfl
        rw [List.nil_append] at h2
        cases Ds with
        | nil=>
          rw [hm] at h2;simp [xU] at h2
        | cons E Es=>
          rw [cb,hm] at h2;simp at h2
      obtain ⟨S,rfl⟩ : ∃S,c' =w++S:=by
        rcases List.append_eq_append_iff.mp h2 with ⟨m',h3,-⟩ | ⟨Hz,h3,-⟩
        ·exact ⟨m',h3⟩
        · rcases Hz with _ | ⟨d,Hz⟩
          ·exact ⟨[],by simpa using h3.symm⟩
          · exfalso
            have Ty:=congrArg List.length h3
            simp at Ty
            have QW:=cB c'.length (List.length_pos_iff.mpr IX) (by omega)
            have hh:aA w c'.length=ht c' :=by
              rw [h3];simp [aA,List.take_left' rfl]
            rw [hh,hc'.1] at QW
            omega
      have hg:=Ej L1 w S hP hw ax cB q hq
      simp only [cu]
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨_,h1▸ (List.append_assoc L1 w S).symm▸hg,?_⟩
      simp only [Gl.shift,List.map_map,Function.comp_def,List.length_cons]
      congr 1<;>apply List.map_congr_left<;>intro j _<;>push_cast<;>ring
end aa.dB
namespace aa.dB
open ak ag aa.ay aa.aY Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem i6 (y:Finset (Fin n)) (t:Fin n) (w:List Bool)
    (cd: ∀i<w.length,(t+ (i:Fin n) ∈y↔w.getD i false=true)) :
    ∀j,j≤w.length→a8 y t j=aA w j
  | 0,_=>by simp [ch]
  | j+1,hj=>by
    rw [bC,i6 y t w cd j (by omega),dR w j (by omega) false]
    congr 1
    unfold dh
    by_cases hb:w.getD j false=true
    ·rw [if_pos ((cd j (by omega)).mpr hb),if_pos hb]
    · have:t+ (j:Fin n) ∉y:=fun h=>hb ((cd j (by omega)).mp h)
      rw [if_neg this,if_neg hb]
theorem H4 (y:Finset (Fin n)) (hy:2*y.card<n) (t:Fin n) (h0:hY y t=0)
    (w:List Bool) (hw:ah w)
    (cd: ∀i<w.length,(t+ (i:Fin n) ∈y↔w.getD i false=true))
    (j:ℕ) (hj:j≤w.length) : (hY y (t+ (j:Fin n)) :ℤ) =aA w j:=by
  rw [wV y hy t j (fun i hi=>by
      rw [h0,i6 y t w cd i (by omega)];have:=hw.2 i;simp only [aA];push_cast
      linarith),
    h0,i6 y t w cd j hj]
  simp
theorem Dz (y:Finset (Fin n)) (hy:2*y.card<n) (t:Fin n) (h0:hY y t=0)
    (w:List Bool) (hw:ah w) (ax:w≠ [])
    (cB: ∀i,0< i→i<w.length→0<aA w i)
    (cd: ∀i<w.length,(t+ (i:Fin n) ∈y↔w.getD i false=true))
    (q:Gl) (hq:q∈gamma w) :
    ∃ g∈aL y,g.A=q.A.map (fun a:ℕ=>t+ (a:Fin n)) ∧
      g.B=q.B.map (fun b:ℕ=>t+ (b:Fin n)) :=by
  classical
  have HW:0<w.length:=List.length_pos_iff.mpr ax
  have mS: ∀i<w.length,t+ (i:Fin n) ∈y∨t+ (i:Fin n) ∈fac y:=by
    intro i hi
    by_cases hb:w.getD i false=true
    ·exact Or.inl ((cd i hi).mpr hb)
    · right
      have CL:t+ (i:Fin n) ∉y:=fun h=>hb ((cd i hi).mp h)
      rw [b9 y hy _ CL]
      have h1:=H4 y hy t h0 w hw cd i (by omega)
      have h2:=dR w i hi false
      have h3:=hw.2 (i+1)
      change 0≤aA w (i+1) at h3
      rw [h2] at h3
      simp only [hb,Bool.false_eq_true,ite_false] at h3
      omega
  obtain ⟨c,hc,ef⟩ :=aa.cI y hy
  obtain ⟨Ds,-,hD,bD,-⟩ :=dm y hy c hc ef
  set o:=off c t with ho
  have kT:c+ (o:Fin n) =t:=fT c t
  have KZ:o<n:=og c t
  have zn:o+w.length≤n:=by
    by_contra b4
    have he:t+ ((n-o:ℕ) :Fin n) =c:=by
      rw [←kT,add_assoc,←Nat.cast_add,show o+ (n-o) =n by omega,Fin.natCast_self,
        add_zero]
    rcases mS (n-o) (by omega) with h | h<;>rw [he] at h
    ·exact hc h
    ·exact ef h
  set L:= (word y).rotate c.val with hL
  have hlen:L.length=n:=by simp [L,word]
  have hM: (L.drop o).take w.length=w:=by
    apply List.ext_getElem
    ·simp only [List.length_take,List.length_drop,hlen];omega
    · intro j hj cR
      have hh:=cJ y c (o+j) (by omega)
      rw [Nat.cast_add,←add_assoc,kT] at hh
      have HA: ((L.drop o).take w.length).getD j false=w.getD j false:=by
        have hb:=cd j cR
        rw [show ((L.drop o).take w.length).getD j false=L.getD (o+j) false by
          simp [List.getD_eq_getElem?_getD,List.getElem?_take,List.getElem?_drop,cR,L],hh]
        by_cases hm:t+ (j:Fin n) ∈y
        ·rw [decide_eq_true hm,hb.mp hm]
        · have:w.getD j false=false:=by
            by_contra hc';exact hm (hb.mpr (by simpa using hc'))
          rw [decide_eq_false hm,this]
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem cR,Option.getD_some] using HA
  have fG:xU Ds=L.take o++w++L.drop (o+w.length) :=by
    have h1:L=L.take o++ ((L.drop o).take w.length++ (L.drop o).drop w.length) :=by
      rw [List.take_append_drop,List.take_append_drop]
    have h2: (L.drop o).drop w.length=L.drop (o+w.length) :=by
      simp [List.drop_drop,Nat.add_comm]
    rw [hM,h2] at h1
    rw [←bD,List.append_assoc];exact h1
  have oT: ∀i,ht ((L.take o).drop i) ≤0:=by
    intro i
    by_cases hi:o≤ i
    ·rw [List.drop_of_length_le (by simp;omega)];simp
    · rw [List.drop_take]
      have dG:=aa.nM y c i (o-i) (by omega)
      rw [←hL] at dG
      rw [←dG]
      have Ac:c+ (i:Fin n) =t- ((o-i:ℕ) :Fin n) :=by
        rw [←kT,Nat.cast_sub (by omega)];ring
      rw [Ac]
      have:=jZ y t (o-i) (by omega)
      have HB:hZ y t≤0:=by unfold hY at h0;omega
      omega
  have hm:=Am w hw ax cB q hq Ds hD c _ _ fG oT
  have kt: (L.take o).length=o:=by simp;omega
  rw [kt,←l5 Ds hD,←bD] at hm
  have ms:=kc y hy c hc ef
  obtain ⟨g,hg,Da⟩ :=List.mem_map.mp (ms.mem_iff.mp hm)
  have hp:=Prod.mk.inj Da
  refine ⟨g,hg,?_,?_⟩
  · rw [hp.1];apply List.map_congr_left;intro j _
    rw [Nat.cast_add,←add_assoc,kT]
  · rw [hp.2];apply List.map_congr_left;intro j _
    rw [Nat.cast_add,←add_assoc,kT]
end aa.dB
namespace aa.dB
open ak ag aa.ay aa.aY Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem rz (l:List Bool) {d:ℕ} (hd:d≤l.length)
    (zz: ∀t,d≤t→t≤l.length→aA l t≤aA l d) :aI l≤d:=by
  by_contra hc
  have hp:=ba l
  have h1:=zz (aI l) (by omega) hp.1
  have h2:=cP l hd
  exact rK l (by omega:d<aI l) (by omega)
def cE (y:Finset (Fin n)) (t:Fin n) (m:ℕ) :List Bool:=
  (List.range m).map fun i:ℕ=>decide (t+ (i:Fin n) ∈y)
theorem cL (y:Finset (Fin n)) (t:Fin n) (m:ℕ) : (cE y t m).length=m:=by
  simp [cE]
theorem vQ (y:Finset (Fin n)) (t:Fin n) (m:ℕ) {i:ℕ} (hi:i< m) :
    (cE y t m).getD i false=decide (t+ (i:Fin n) ∈y) :=by
  simp [cE,List.getD_eq_getElem?_getD,hi]
theorem vR (y:Finset (Fin n)) (t:Fin n) (m:ℕ) :
    ∀i< (cE y t m).length,(t+ (i:Fin n) ∈y↔ (cE y t m).getD i false=true) :=by
  intro i hi
  rw [cL] at hi
  rw [vQ y t m hi];simp
theorem H5 (y:Finset (Fin n)) (hy:2*y.card<n) (s:Fin n) (hs:0<hY y s) :
    ∃ d0 m:ℕ,1≤d0∧d0< m∧hY y (s- (d0:Fin n)) =0∧
      hY y (s- (d0:Fin n) + (m:Fin n)) =0∧
      (∀i,0< i→i< m→0<hY y (s- (d0:Fin n) + (i:Fin n))) :=by
  obtain ⟨c,hc⟩ :=rx y hy
  have Jc: ∃d:ℕ,hY y (s- (d:Fin n)) =0:=
    ⟨(s-c).val,by rw [Fin.cast_val_eq_self];simpa using hc⟩
  have wt: ∃d:ℕ,hY y (s+ (d:Fin n)) =0:=
    ⟨(c-s).val,by rw [Fin.cast_val_eq_self];simpa using hc⟩
  set d0:=Nat.find Jc
  set d1:=Nat.find wt
  have h0:hY y (s- (d0:Fin n)) =0:=Nat.find_spec Jc
  have h1:hY y (s+ (d1:Fin n)) =0:=Nat.find_spec wt
  have PO:1≤d0:=by
    by_contra hz
    have:d0=0:=by omega
    rw [this] at h0;simp at h0;omega
  have Gk:1≤d1:=by
    by_contra hz
    have:d1=0:=by omega
    rw [this] at h1;simp at h1;omega
  refine ⟨d0,d0+d1,PO,by omega,h0,?_,?_⟩
  · rw [show s- (d0:Fin n) + ((d0+d1:ℕ) :Fin n) =s+ (d1:Fin n) by push_cast;ring]
    exact h1
  · intro i je pY
    rcases Nat.lt_or_ge i d0 with b4 | lb
    · rw [Ei s d0 i b4.le]
      have:=Nat.find_min Jc (show d0-i<d0 by omega)
      omega
    · rw [show s- (d0:Fin n) + (i:Fin n) =s+ ((i-d0:ℕ) :Fin n) by
        rw [Nat.cast_sub lb];ring]
      rcases Nat.eq_zero_or_pos (i-d0) with he | hp
      ·rw [he];simpa using hs
      · have:=Nat.find_min wt (show i-d0<d1 by omega)
        omega
theorem rA (y:Finset (Fin n)) (hy:2*y.card<n) (t:Fin n) (m:ℕ)
    (h0:hY y t=0) (hm:hY y (t+ (m:Fin n)) =0) (h2:2≤ m)
    (aH: ∀i,0< i→i< m→0<hY y (t+ (i:Fin n))) :
    ah (cE y t m) ∧ (∀i,0< i→i< m→0<aA (cE y t m) i) ∧
      ∀j,j≤ m→aA (cE y t m) j=hY y (t+ (j:Fin n)) :=by
  have cd:=vR y t m
  have hlen:=cL y t m
  have kO:t∈y:=by
    by_contra hn
    have:=dN y hy t
    rw [if_neg hn,h0] at this
    have h1:=aH 1 (by omega) (by omega)
    simp only [Nat.cast_one] at h1
    omega
  have hex: ∀j,j≤ m→aA (cE y t m) j=hY y (t+ (j:Fin n)) :=by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | p3
    ·simp [h0]
    have hw:=i6 y t (cE y t m) cd j (by omega)
    have fG:=lW y t 1 (j-1)
    rw [show 1+ (j-1) =j by omega] at fG
    have tW:a8 y t 1=1:=by simp [a8,dh,kO]
    have kp:hY y (t+1) =1:=by rw [dN y hy,if_pos kO,h0]
    have uJ:=lL y hy (t+1) (j-1) (fun i hi=>by
      have:=aH (1+i) (by omega) (by omega)
      rwa [Nat.cast_add,Nat.cast_one,←add_assoc] at this)
    rw [show t+1+ ((j-1:ℕ) :Fin n) =t+ (j:Fin n) by
      rw [Nat.cast_sub (by omega)];push_cast;ring,kp] at uJ
    rw [←hw,fG,tW,uJ]
    simp only [Nat.cast_one]
  refine ⟨⟨?_,fun i=> ?_⟩,fun i je pY=> ?_,hex⟩
  · have h:=ca (cE y t m)
    rw [hlen,hex m le_rfl,hm] at h
    simpa using h.symm
  · change 0≤aA (cE y t m) i
    rcases Nat.lt_or_ge m i with b4 | lb
    · have:aA (cE y t m) i=aA (cE y t m) m:=by
        simp only [aA,List.take_of_length_le (by omega: (cE y t m).length≤ i),
          List.take_of_length_le (by omega: (cE y t m).length≤ m)]
      rw [this,hex m le_rfl];omega
    ·rw [hex i lb];omega
  ·rw [hex i pY.le];exact_mod_cast aH i je pY
end aa.dB
namespace aa.dB
open ak ag aa.ay aa.aY Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem yx (y:Finset (Fin n)) (t:Fin n) (m d k:ℕ) (hk:d+k≤ m) :
    aR (cE y t m) d (d+k) =cE y (t+ (d:Fin n)) k:=by
  apply List.ext_getElem
  ·rw [fS (cE y t m) (by rw [cL];exact hk),cL];omega
  · intro i h1 h2
    rw [cL] at h2
    simp only [aR,List.getElem_take,List.getElem_drop,cE,List.getElem_map,
      List.getElem_range]
    push_cast;ring_nf
theorem An (y:Finset (Fin n)) (t:Fin n) (v:List Bool)
    (hb: ∀i<v.length,(t+ (i:Fin n) ∈y↔v.getD i false=true)) :
    cE y t v.length=v:=by
  apply List.ext_getElem (by simp [cL])
  intro i h1 h2
  have MR:=hb i h2
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h2,Option.getD_some] at MR
  have:=vQ y t v.length h2
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h1,Option.getD_some] at this
  rw [this]
  by_cases hm:t+ (i:Fin n) ∈y
  ·rw [decide_eq_true hm,MR.mp hm]
  · rw [decide_eq_false hm]
    exact (Bool.eq_false_iff.mpr (fun h=>hm (MR.mpr h))).symm
theorem rB (y:Finset (Fin n)) (hy:2*y.card<n) (t0:Fin n) (m:ℕ)
    (h0:hY y t0=0) (vS:ah (cE y t0 m)) (hm:0< m)
    (sD: ∀i,0< i→i< m→0<aA (cE y t0 m) i)
    {oE:ℕ×List Bool} (hE:oE∈children (cE y t0 m)) {o' :ℕ} {w:List Bool}
    (hw: (o',w) ∈bY oE.2) (q:Gl) (hq:q∈gamma w) :
    ∃ g∈aL y,g.A=q.A.map (fun a:ℕ=>t0+ ((oE.1+o' :ℕ) :Fin n) + (a:Fin n)) ∧
      g.B=q.B.map (fun b:ℕ=>t0+ ((oE.1+o' :ℕ) :Fin n) + (b:Fin n)) :=by
  set Y:=cE y t0 m with TT
  have yu:Y.length=m:=cL y t0 m
  have wU:Y≠ [] :=by intro h;rw [h] at yu;simp at yu;omega
  have PQ:=c4 Y vS wU oE hE
  have U9:=dK Y vS wU oE hE
  have CB:=bZ PQ hw
  have sC:=cn PQ hw
  have HW:=c6 hw
  have Tz: (0,Y) ∈bY Y:=by
    have:=iX Y (o:=0) (e:=Y.length) (by omega) le_rfl (by simp)
      (by rw [ca];exact vS.1)
      (fun t h1 h2=>by have:=sD t h1 (by omega);omega)
    simpa [aR] using this
  have uu:q∈bE m w:=by
    unfold gamma at hq
    rwa [i5 _ m w CB.1 (by omega) (by omega)] at hq
  have LX:=qe hw CB.1 sC m q uu
  have Fd:=eY Tz hE LX
  have TA: ((q.shift o').shift oE.1).shift 0∈gamma Y:=by
    unfold gamma;rwa [yu]
  obtain ⟨g,hg,hA,hB⟩ :=Dz y hy t0 h0 Y vS wU (by rwa [yu]) (vR y t0 m) _ TA
  refine ⟨g,hg,?_,?_⟩
  · rw [hA];simp only [Gl.shift,List.map_map,Function.comp_def]
    apply List.map_congr_left;intro a _;push_cast;ring
  · rw [hB];simp only [Gl.shift,List.map_map,Function.comp_def]
    apply List.map_congr_left;intro a _;push_cast;ring
end aa.dB
namespace aa.dB
open ak ag aa.ay aa.aY Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem gG (y:Finset (Fin n)) (s:Fin n) (i k:ℕ) :
    a8 y (s+ (i:Fin n)) k=a8 y s (i+k) -a8 y s i:=by
  have:=lW y s i k;omega
theorem Je (y:Finset (Fin n)) (hy:2*y.card<n) (s:Fin n) (w:List Bool)
    (hw:ah w) (ax:w≠ []) (cB: ∀i,0< i→i<w.length→0<aA w i)
    (cd: ∀i<w.length,(s+ (i:Fin n) ∈y↔w.getD i false=false))
    (MI:0<hY y (s+ (aI w:Fin n)))
    (E:ℕ) (hE:w.length≤E) (ud:hY y (s+ (E:Fin n)) =0)
    (hU: ∀j,j≤E→a8 y s j≤0) (q:Gl) (hq:q∈gamma w) :
    ∃ g∈aL y,g.A=q.A.map (fun a:ℕ=>s+ (a:Fin n)) ∧
      g.B=q.B.map (fun b:ℕ=>s+ (b:Fin n)) :=by
  have HW:0<w.length:=List.length_pos_iff.mpr ax
  have J7: ∀i< (w.map not).length,(s+ (i:Fin n) ∈y↔ (w.map not).getD i false=true) :=by
    intro i hi
    rw [List.length_map] at hi
    rw [cd i hi]
    simp [List.getD_eq_getElem?_getD,hi]
  have hW: ∀j,j≤w.length→a8 y s j= -aA w j:=by
    intro j hj
    rw [i6 y s (w.map not) J7 j (by simpa using hj),ib]
  have hP:=ba w
  have J8: ∀i,i≤w.length→0<hY y (s+ (i:Fin n)) :=by
    intro i hi
    rcases Nat.lt_or_ge (aI w) i with b4 | lb
    · have hg:=yv y hy (s+ (aI w:Fin n)) (i-aI w)
      rw [gG,show aI w+ (i-aI w) =i by omega,hW i hi,hW _ hP.1,hP.2,
        add_assoc,←Nat.cast_add,show aI w+ (i-aI w) =i by omega] at hg
      have:=cP w hi
      omega
    · by_contra hz
      have h0:hY y (s+ (i:Fin n)) =0:=by omega
      have:=zy y hy (s+ (i:Fin n)) h0 (aI w-i) (fun i' iP=>by
        rw [gG,gG,hW _ (by omega),hW _ (by omega),hW _ (by omega),
          show i+ (aI w-i) =aI w by omega,hP.2]
        have:=cP w (t:=i+i') (by omega)
        omega)
      rw [add_assoc,←Nat.cast_add,show i+ (aI w-i) =aI w by omega] at this
      omega
  have pM:0<hY y s:=by have:=J8 0 (by omega);simpa using this
  obtain ⟨d0,m,PO,Va,h0,Ly,aH⟩ :=H5 y hy s pM
  have zA:s- (d0:Fin n) + (d0:Fin n) =s:=by ring
  generalize s- (d0:Fin n) =t0 at h0 Ly aH zA
  have yy: ∀k:ℕ,t0+ ((d0+k:ℕ) :Fin n) =s+ (k:Fin n) :=by
    intro k;rw [Nat.cast_add,←add_assoc,zA]
  have Vb:d0+w.length< m:=by
    by_contra hc
    have:=J8 (m-d0) (by omega)
    rw [←yy,show d0+ (m-d0) =m by omega] at this
    omega
  have PR:m-d0≤E:=by
    by_contra hc
    have:=aH (d0+E) (by omega) (by omega)
    rw [yy] at this
    omega
  obtain ⟨vS,sD,H6⟩ :=rA y hy t0 m h0 Ly (by omega) aH
  have zz: ∀t,d0≤t→t≤ (cE y t0 m).length→
      aA (cE y t0 m) t≤aA (cE y t0 m) d0:=by
    intro t qE j5
    rw [cL] at j5
    rw [H6 t j5,H6 d0 (by omega),zA,
      show t=d0+ (t-d0) by omega,yy]
    have hex:=lL y hy s (t-d0) (fun i hi=>by
      have:=aH (d0+i) (by omega) (by omega);rwa [yy] at this)
    have:=hU (t-d0) (by omega)
    omega
  have la:aR (cE y t0 m) d0 (d0+w.length) =w.map not:=by
    rw [yx y t0 m d0 _ (by omega),zA]
    have:=An y s (w.map not) J7
    rwa [List.length_map] at this
  obtain ⟨oE,Al,o',dG,nD⟩ :=Jb (cE y t0 m) w vS
    (by intro h;have:=cL y t0 m;rw [h] at this;simp at this;omega)
    hw ax cB (rz _ (by rw [cL];omega) zz)
    (by rw [cL];omega) la (fun t h1 h2=>zz t h1 h2)
  obtain ⟨g,hg,hA,hB⟩ :=rB y hy t0 m h0 vS (by omega) sD Al dG q hq
  refine ⟨g,hg,?_,?_⟩
  ·rw [hA,nD,zA]
  ·rw [hB,nD,zA]
end aa.dB
namespace aa.dB
open ak ag aa.ay aa.aY Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem iz {E w:List Bool} {o:ℕ} (hw: (o,w) ∈bY E) :
    aA E o=0∧o+w.length≤E.length∧aR E o (o+w.length) =w:=by
  obtain ⟨⟨a,b⟩,hab,he⟩ :=List.mem_map.mp hw
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ :=he
  have hm:=List.of_mem_zip hab
  have Gq:=List.mem_filter.mp hm.1
  have vh:=List.mem_filter.mp (List.mem_of_mem_tail hm.2)
  have b4:a<b:=d6 (List.pairwise_lt_range.filter _) hab
  have nv:b≤E.length:=by have:=List.mem_range.mp vh.1;omega
  have hl: (aR E a b).length=b-a:=fS E nv
  refine ⟨by simpa using Gq.2,by omega,by rw [hl,show a+ (b-a) =b by omega]⟩
theorem Ky (l:List Bool) {d:ℕ} (hd:d≤l.length)
    (zz: ∀t,t≤l.length→aA l t≤aA l d) (b4: ∀t,t<d→aA l t<aA l d) :
    aI l=d:=by
  have h1:=rz l hd (fun t _ h2=>zz t h2)
  have hp:=ba l
  have h2:=cP l hd
  by_contra ax
  have:=b4 (aI l) (by omega)
  omega
section DA
variable (y:Finset (Fin n)) (hy:2*y.card<n) (s:Fin n) (h:List Bool)
  (hh:ah h) (ax:h≠ []) (cB: ∀i,0< i→i<h.length→0<aA h i)
  (cd: ∀i<h.length,(s+ (i:Fin n) ∈y↔h.getD i false=false))
  (ja:hY y (s+ (aI h:Fin n)) =0)
include cd in
theorem sE: ∀j,j≤h.length→a8 y s j= -aA h j:=by
  have J7: ∀i< (h.map not).length,(s+ (i:Fin n) ∈y↔ (h.map not).getD i false=true) :=by
    intro i hi
    rw [List.length_map] at hi
    rw [cd i hi]
    simp [List.getD_eq_getElem?_getD,hi]
  intro j hj
  rw [i6 y s (h.map not) J7 j (by simpa using hj),ib]
include hy cd ja in
theorem yA (i:ℕ) (Vc:aI h≤ i) (CA:i≤h.length) :
    (hY y (s+ (i:Fin n)) :ℤ) =aD h-aA h i:=by
  have hW:=sE y s h cd
  have hP:=ba h
  have hex:=wV y hy (s+ (aI h:Fin n)) (i-aI h) (fun i' iP=>by
    rw [ja,gG,hW _ (by omega),hW _ hP.1,hP.2]
    have:=cP h (t:=aI h+i') (by omega)
    push_cast;omega)
  rw [add_assoc,←Nat.cast_add,show aI h+ (i-aI h) =i by omega,ja,gG,
    show aI h+ (i-aI h) =i by omega,hW _ CA,hW _ hP.1,hP.2] at hex
  rw [hex];push_cast;ring
include hy hh ax cd ja in
theorem Jf {o' :ℕ} {w:List Bool}
    (hw: (o',w) ∈bY ((aR h (aI h) (aq h (aD h))).map not))
    (q:Gl) (hq:q∈gamma w) :
    ∃ g∈aL y,g.A=q.A.map (fun a:ℕ=>s+ ((aI h+o' :ℕ) :Fin n) + (a:Fin n)) ∧
      g.B=q.B.map (fun b:ℕ=>s+ ((aI h+o' :ℕ) :Fin n) + (b:Fin n)) :=by
  have hH:=cA hh ax
  have hP:=ba h
  have hB:=aQ h hh.1 hH le_rfl
  set T:= (aR h (aI h) (aq h (aD h))).map not with hT
  have PS:ah T:=rI h hh.1 hH
  have Vd:T.length=aq h (aD h) -aI h:=by
    rw [hT,List.length_map,fS h (by omega)]
  have TB: ∀t,t≤T.length→aA T t=aD h-aA h (aI h+t) :=by
    intro t ht
    rw [hT,ib,j2 h (by omega),hP.2];ring
  obtain ⟨hz,H7,w9⟩ :=iz hw
  have CB:=bZ PS hw
  have sC:=cn PS hw
  have hc:=yA y hy s h cd ja (aI h+o') (by omega) (by omega)
  rw [←TB o' (by omega),hz] at hc
  have MN: ∀i<w.length,
      (s+ ((aI h+o' :ℕ) :Fin n) + (i:Fin n) ∈y↔w.getD i false=true) :=by
    intro i hi
    rw [add_assoc,←Nat.cast_add,cd _ (by omega),←w9]
    simp only [aR,hT,List.getD_eq_getElem?_getD,List.getElem?_take,List.getElem?_drop,
      List.getElem?_map]
    rw [if_pos (by omega),if_pos (by omega),show aI h+o' +i=aI h+ (o' +i) by omega]
    rcases hx:h[aI h+ (o' +i)]? with _ | b
    ·simp at hx;omega
    ·cases b<;>simp
  exact Dz y hy _ (by exact_mod_cast hc) w CB.1 CB.2 sC MN q hq
end DA
end aa.dB
namespace aa.dB
open ak ag aa.ay aa.aY Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem Ek (y:Finset (Fin n)) (s:Fin n) (h:List Bool)
    (cd: ∀i<h.length,(s+ (i:Fin n) ∈y↔h.getD i false=false))
    {a b:ℕ} (hb:b≤h.length) {o' :ℕ} {w:List Bool}
    (hw: (o',w) ∈bY ((aR h a b).map not)) :
    ∀i<w.length,(s+ ((a+o' :ℕ) :Fin n) + (i:Fin n) ∈y↔w.getD i false=true) :=by
  obtain ⟨-,H7,w9⟩ :=iz hw
  rw [List.length_map,fS h hb] at H7
  intro i hi
  rw [add_assoc,←Nat.cast_add,cd _ (by omega),←w9]
  simp only [aR,List.getD_eq_getElem?_getD,List.getElem?_take,List.getElem?_drop,
    List.getElem?_map]
  rw [if_pos (by omega),if_pos (by omega),show a+o' +i=a+ (o' +i) by omega]
  rcases hx:h[a+ (o' +i)]? with _ | c
  ·simp at hx;omega
  ·cases c<;>simp
section DA
variable (y:Finset (Fin n)) (hy:2*y.card<n) (s:Fin n) (h:List Bool)
  (hh:ah h) (ax:h≠ []) (cB: ∀i,0< i→i<h.length→0<aA h i)
  (cd: ∀i<h.length,(s+ (i:Fin n) ∈y↔h.getD i false=false))
  (ja:hY y (s+ (aI h:Fin n)) =0)
  (E:ℕ) (hE:h.length≤E) (ud:hY y (s+ (E:Fin n)) =0)
  (hU: ∀j,j≤E→a8 y s j≤0)
include hy hh ax cB cd ja hE ud hU in
theorem H8 {k:ℕ} (hk:1≤k) (d8:k+1≤aD h) {o' :ℕ} {w:List Bool}
    (hw: (o',w) ∈bY ((aR h (aq h (k+1) +1) (aq h k)).map not))
    (q:Gl) (hq:q∈gamma w) :
    ∃ g∈aL y,
      g.A=q.A.map (fun a:ℕ=>s+ ((aq h (k+1) +1+o' :ℕ) :Fin n) + (a:Fin n)) ∧
      g.B=q.B.map (fun b:ℕ=>s+ ((aq h (k+1) +1+o' :ℕ) :Fin n) + (b:Fin n)) :=by
  have hH:=cA hh ax
  have hP:=ba h
  have MS:=aQ h hh.1 hH le_rfl
  have z4:=aQ h hh.1 (by omega:1≤k+1) d8
  have Ve:=aQ h hh.1 hk (by omega:k≤aD h)
  have MK:=ic h hh.1 hk d8
  set B:=aq h (aD h) with On
  set B1:=aq h (k+1) with TC
  have UA:B≤B1:=by
    by_contra hc
    have:=eu h hh.1 (by omega:1≤k+1) d8 (t:=B) (by omega) (by omega)
    rw [MS.2.2.2.1] at this;push_cast at this;omega
  have hW:=sE y s h cd
  have EY:=yA y hy s h cd ja
  have Vf:0<h.length:=List.length_pos_iff.mpr ax
  have UB:1≤aI h:=by
    rcases Nat.eq_zero_or_pos (aI h) with h0 | h0
    ·have:=hP.2;rw [h0,kH] at this;omega
    ·exact h0
  have MT:=pw h hh.1 hk d8
  obtain ⟨hz,H7,w9⟩ :=iz hw
  rw [List.length_map,fS h (by omega)] at H7
  have cx:=dR h B1 z4.2.1 true
  rw [z4.2.2.1,z4.2.2.2.1] at cx
  simp only [Bool.false_eq_true,ite_false] at cx
  have QX:aA h (B1+1+o') =k:=by
    have:=hz
    rw [ib,j2 h (by omega),cx] at this
    push_cast at this;linarith
  set t0:=s+ (B:Fin n) with kO
  have vJ: ∀j:ℕ,t0+ (j:Fin n) =s+ ((B+j:ℕ) :Fin n) :=by
    intro j;rw [kO,Nat.cast_add,add_assoc]
  have h0:hY y t0=0:=by
    have:=EY B MS.1 (by omega);rw [MS.2.2.2.1] at this
    have h' : (hY y (s+ (B:Fin n)) :ℤ) =0:=by rw [this];ring
    exact_mod_cast h'
  have qc: ∀j:ℕ,1≤j→B+j≤h.length→0<hY y (t0+ (j:Fin n)) :=by
    intro j nC oI
    rw [vJ]
    have:=EY (B+j) (by omega) oI
    have:=eu h hh.1 hH le_rfl (t:=B+j) (by omega) oI
    omega
  have hex: ∃j:ℕ,1≤j∧hY y (t0+ (j:Fin n)) =0:=
    ⟨E-B,by omega,by rw [vJ,show B+ (E-B) =E by omega];exact ud⟩
  have hm:=Nat.find_spec hex
  have PR:Nat.find hex≤E-B:=
    Nat.find_min' hex ⟨by omega,by rw [vJ,show B+ (E-B) =E by omega];exact ud⟩
  have hO: ∀i,i<Nat.find hex→ ¬(1≤ i∧hY y (t0+ (i:Fin n)) =0) :=
    fun i hi=>Nat.find_min hex hi
  generalize Nat.find hex=m at hm PR hO
  have Vg:h.length-B< m:=by
    by_contra hc
    have:=qc m hm.1 (by omega)
    omega
  have aH: ∀i,0< i→i< m→0<hY y (t0+ (i:Fin n)) :=by
    intro i je pY
    have:=hO i pY
    push_neg at this
    exact Nat.pos_of_ne_zero (this je)
  obtain ⟨vS,sD,H6⟩ :=rA y hy t0 m h0 hm.2 (by omega) aH
  have mg: ∀j,j≤h.length-B→aA (cE y t0 m) j=aD h-aA h (B+j) :=by
    intro j hj
    rw [H6 j (by omega),vJ,EY (B+j) (by omega) (by omega)]
  have xK:aI (cE y t0 m) =h.length-B:=by
    apply Ky _ (by rw [cL];omega)
    · intro t ht
      rw [cL] at ht
      rw [mg _ le_rfl,show B+ (h.length-B) =h.length by omega,ca,hh.1]
      rcases le_or_gt t (h.length-B) with hle | b4
      · rw [mg t hle]
        have:=hh.2 (B+t);change 0≤aA h (B+t) at this;omega
      · rw [H6 t ht,vJ]
        have uJ:=lL y hy (s+ (h.length:Fin n)) (B+t-h.length) (fun i hi=>by
          have:=aH (h.length-B+i) (by omega) (by omega)
          rwa [vJ,show B+ (h.length-B+i) =h.length+i by omega,Nat.cast_add,
            ←add_assoc] at this)
        rw [add_assoc,←Nat.cast_add,show h.length+ (B+t-h.length) =B+t by omega,
          gG,show h.length+ (B+t-h.length) =B+t by omega,
          hW _ le_rfl,ca,hh.1,EY _ hP.1 le_rfl,ca,hh.1] at uJ
        have:=hU (B+t) (by omega)
        push_cast at uJ ⊢
        omega
    · intro t ht
      rw [mg t (by omega),mg _ le_rfl,show B+ (h.length-B) =h.length by omega,
        ca,hh.1]
      have:=cB (B+t) (by omega) (by omega)
      omega
  set r:=B1+1+o' -B with hr
  have iR:t0+ (r:Fin n) =s+ ((B1+1+o' :ℕ) :Fin n) :=by
    rw [vJ,show B+r=B1+1+o' by omega]
  have la:aR (cE y t0 m) r (r+w.length) =w:=by
    rw [yx y t0 m r _ (by omega),iR]
    exact An y _ w (Ek y s h cd (by omega) hw)
  obtain ⟨oE,Al,Vh,dG,MU⟩ :=HZ (cE y t0 m) w vS
    (by intro he;have:=cL y t0 m;rw [he] at this;simp at this;omega)
    (fun i h1 h2=>sD i h1 (by rwa [cL] at h2))
    (bZ MT hw).1 (bZ MT hw).2 (cn MT hw)
    (by rw [xK];omega) la
    (by
      intro t qE j5
      rw [xK] at j5
      rw [mg r (by omega),mg t j5,show B+r=B1+1+o' by omega,QX]
      have:=eu h hh.1 (by omega:1≤k+1) d8 (t:=B+t) (by omega) (by omega)
      push_cast at this ⊢
      omega)
  obtain ⟨g,hg,hA,hB⟩ :=rB y hy t0 m h0 vS (by omega) sD Al dG q hq
  refine ⟨g,hg,?_,?_⟩
  ·rw [hA,MU,iR]
  ·rw [hB,MU,iR]
end DA
end aa.dB
namespace aa.dB
open ak ag aa.ay aa.aY Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem vT: ∀ (f:ℕ) (D:List Bool) (q:Gl),q∈bE f D→q∈bE (f+1) D
  | 0,_,_,hq=>by simp [bE] at hq
  | f+1,D,q,hq=>by
    rw [cC] at hq ⊢
    obtain ⟨oh,ho,hq⟩ :=List.mem_flatMap.mp hq
    refine List.mem_flatMap.mpr ⟨oh,ho,?_⟩
    obtain ⟨q',jc,rfl⟩ :=List.mem_map.mp hq
    refine List.mem_map.mpr ⟨q',?_,rfl⟩
    rcases List.mem_cons.mp jc with rfl | jc
    ·exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      obtain ⟨oE,hE,Jh⟩ :=List.mem_flatMap.mp jc
      obtain ⟨r,hr,rfl⟩ :=List.mem_map.mp Jh
      exact List.mem_flatMap.mpr ⟨oE,hE,List.mem_map.mpr ⟨r,vT f oE.2 r hr,rfl⟩⟩
theorem uK (D:List Bool) (q:Gl) (f:ℕ) (hq:q∈bE f D) :
    ∀k,q∈bE (f+k) D
  | 0=>hq
  | k+1=>vT _ D q (uK D q f hq k)
theorem lV {D:List Bool} (hD:ah D) {f:ℕ} {q:Gl}
    (hq:q∈bE f D) :q∈gamma D:=by
  have h1:=uK D q f hq (D.length+1)
  unfold gamma
  rwa [i5 (f+ (D.length+1)) (D.length+1) D hD (by omega) (by omega)] at h1
theorem qg {D:List Bool} (hD:ah D) :
    ∀ (f:ℕ) (q:Gl),q∈bE f D→
      ∃o w,(o,w) ∈bY D∧ ∃q3∈gamma w,q=q3.shift o
  | 0,q,hq=>by simp [bE] at hq
  | f+1,q,hq=>by
    rw [cC] at hq
    obtain ⟨⟨o,w⟩,ho,hq⟩ :=List.mem_flatMap.mp hq
    obtain ⟨q',jc,rfl⟩ :=List.mem_map.mp hq
    refine ⟨o,w,ho,q',?_,rfl⟩
    have hw:=bZ hD ho
    have sC:=cn hD ho
    have h0: (0,w) ∈bY w:=by
      have:=iX w (o:=0) (e:=w.length) (List.length_pos_iff.mpr hw.2) le_rfl
        (by simp) (by rw [ca];exact hw.1.1)
        (fun t h1 h2=>by have:=sC t h1 h2;omega)
      simpa [aR] using this
    have:q'.shift 0∈bE (f+1) w:=by
      rw [cC]
      exact List.mem_flatMap.mpr ⟨(0,w),h0,List.mem_map.mpr ⟨q',jc,rfl⟩⟩
    rw [shift_zero] at this
    exact lV hw.1 this
theorem nO (l:List Bool) (hH:1≤aD l) :aG l (aD l) +1=aI l:=by
  have hs:=bg l hH le_rfl
  have hp:=ba l
  have hle:aI l≤aG l (aD l) +1:=by
    by_contra hc
    exact rK l (by omega:aG l (aD l) +1<aI l) hs.2.2.1
  omega
def Mv (x y:Finset (Fin n)) (A:List (Fin n)) :Prop:=
  A≠ [] ∧A.getD 0 0∈x∧hY y (A.getD (A.length-1) 0+1) =0
theorem j4 {α:Type*} (f:ℕ→α) {N i:ℕ} (hi:i<N) (d:α) :
    ((List.range N).map f).getD i d=f i:=by
  simp [List.getD_eq_getElem?_getD,hi]
theorem Kz (x y:Finset (Fin n)) (p:Fin n) (o:ℕ) (h:List Bool) (hh:ah h)
    (ax:h≠ []) (cB: ∀t,0<t→t<h.length→0<aA h t)
    (H9:p+ (o:Fin n) ∈x) (ja:hY y (p+ (o:Fin n) + (aI h:Fin n)) =0) :
    Mv x y ((b5 h).map (fun a:ℕ=>p+ ((o+a:ℕ) :Fin n))) :=by
  have hH:=cA hh ax
  have h1:=nP h hh ax cB
  have v7:=nO h hH
  refine ⟨by simp [b5];omega,?_,?_⟩
  · simp only [b5,List.map_map,Function.comp_def]
    rw [j4 _ (by omega),zero_add,h1,add_zero];exact H9
  · simp only [b5,List.map_map,Function.comp_def,List.length_map,List.length_range]
    rw [j4 _ (by omega),show aD h-1+1=aD h by omega,
      show p+ ((o+aG h (aD h) :ℕ) :Fin n) +1=p+ (o:Fin n) + (aI h:Fin n) by
        rw [←v7];push_cast;ring]
    exact ja
end aa.dB
namespace aa.dB
open ak ag aa.ay aa.aY Fin.CommRing
variable {n:ℕ} [NeZero n]
def pa (p:Fin n) (q:Gl) :List (Fin n) :=q.A.map (fun a:ℕ=>p+ (a:Fin n))
def sF (p:Fin n) (q:Gl) :List (Fin n) :=q.B.map (fun b:ℕ=>p+ (b:Fin n))
theorem lM (p:Fin n) (o:ℕ) (q:Gl) :
    pa p (q.shift o) =pa (p+ (o:Fin n)) q:=by
  simp only [pa,Gl.shift,List.map_map,Function.comp_def]
  apply List.map_congr_left;intro a _;push_cast;ring
theorem lN (p:Fin n) (o:ℕ) (q:Gl) :
    sF p (q.shift o) =sF (p+ (o:Fin n)) q:=by
  simp only [sF,Gl.shift,List.map_map,Function.comp_def]
  apply List.map_congr_left;intro a _;push_cast;ring
theorem wW (P:Fin n→Prop) (p:Fin n) (N:List Bool) (b:Bool)
    (hb: ∀i<N.length,(P (p+ (i:Fin n)) ↔N.getD i false=b)) (a e:ℕ) :
    ∀i< (aR N a e).length,(P (p+ (a:Fin n) + (i:Fin n)) ↔ (aR N a e).getD i false=b) :=by
  intro i hi
  obtain ⟨h1,h2⟩ :=jN N a e i hi
  rw [h2,add_assoc,←Nat.cast_add]
  exact hb _ h1
theorem Ao (P:Fin n→Prop) (p:Fin n) (N:List Bool) (b:Bool)
    (hb: ∀i<N.length,(P (p+ (i:Fin n)) ↔N.getD i false=b))
    {o:ℕ} {h:List Bool} (ho: (o,h) ∈bY N) :
    ∀i<h.length,(P (p+ (o:Fin n) + (i:Fin n)) ↔h.getD i false=b) :=by
  obtain ⟨-,-,w9⟩ :=iz ho
  have:=wW P p N b hb o (o+h.length)
  rwa [w9] at this
theorem ind (x:Finset (Fin n)) (hx:2*x.card<n) :
    ∀ (f:ℕ) (N:List Bool) (p:Fin n),ah N→
    (∀i<N.length,(p+ (i:Fin n) ∈fac x↔N.getD i false=false)) →
    (∀i<N.length,(p+ (i:Fin n) ∈x↔N.getD i false=true)) →
    ∀E:ℕ,N.length≤E→hY (fac x) (p+ (E:Fin n)) =0→
    (∀j,j≤E→a8 (fac x) p j≤0) →
    ∀ q∈bE f N,¬Mv x (fac x) (pa p q) →
      ∃g∈aL (fac x),g.A=pa p q∧g.B=sF p q
  | 0,_,_,_,_,_,_,_,_,_,q,hq,_=>by simp [bE] at hq
  | f+1,N,p,hN,Fe,Ia,E,hE,ud,hU,q,hq,pG=>by
    have hy:2* (fac x).card<n:=by rw [c0 x hx];exact hx
    rw [cC] at hq
    obtain ⟨⟨o,h⟩,ho,hq⟩ :=List.mem_flatMap.mp hq
    obtain ⟨q',jc,rfl⟩ :=List.mem_map.mp hq
    have lK:=bZ hN ho
    have cB:=cn hN ho
    obtain ⟨hz,H7,-⟩ :=iz ho
    have DB:=Ao (· ∈fac x) p N false Fe ho
    have MX:=Ao (· ∈x) p N true Ia ho
    have TD:=sE (fac x) p N Fe
    have xu: ∀j,j≤E-o→a8 (fac x) (p+ (o:Fin n)) j≤0:=by
      intro j hj
      rw [gG,TD o (by omega),hz]
      have:=hU (o+j) (by omega)
      simpa using this
    have MY:hY (fac x) (p+ (o:Fin n) + ((E-o:ℕ) :Fin n)) =0:=by
      rw [add_assoc,←Nat.cast_add,show o+ (E-o) =E by omega];exact ud
    have PU:h.length≤E-o:=by omega
    by_cases ja:hY (fac x) (p+ (o:Fin n) + (aI h:Fin n)) =0
    · rcases List.mem_cons.mp jc with rfl | jc
      ·
        exfalso
        apply pG
        have H9:p+ (o:Fin n) ∈x:=by
          have:= (MX 0 (List.length_pos_iff.mpr lK.2)).mpr (p9 lK.1 lK.2)
          simpa using this
        have:=Kz x (fac x) p o h lK.1 lK.2 cB H9 ja
        convert this using 2
        simp only [pa,Gl.shift,List.map_map,Function.comp_def]
      · obtain ⟨oE,Al,Jh⟩ :=List.mem_flatMap.mp jc
        obtain ⟨r,hr,rfl⟩ :=List.mem_map.mp Jh
        rw [lM,lM] at pG ⊢
        rw [lN,lN]
        simp only [children,List.mem_append,List.mem_map,List.mem_singleton] at Al
        rcases Al with (⟨ab,hab,rfl⟩ | ⟨ab,hab,rfl⟩) | rfl
        ·
          obtain ⟨k,hk,d8,ha,hb⟩ :=l3 (l:=h) hab
          have uw:=bg h hk (by omega:k≤aD h)
          have Ht:=bg h (by omega:1≤k+1) d8
          have hW:=sE (fac x) (p+ (o:Fin n)) h DB
          have hP:=ba h
          simp only [ha,hb] at hr pG ⊢
          have hlen: (aR h (aG h k+1) (aG h (k+1))).length=
              aG h (k+1) - (aG h k+1) :=fS h (by omega)
          exact ind x hx f _ _ (rH h hk d8)
            (wW (· ∈fac x) _ h false DB _ _) (wW (· ∈x) _ h true MX _ _)
            (aI h- (aG h k+1)) (by rw [hlen];omega)
            (by rw [add_assoc,←Nat.cast_add,show aG h k+1+ (aI h- (aG h k+1)) =
                aI h by omega];exact ja)
            (by
              intro j hj
              rw [gG,hW _ (by omega),hW _ (by omega),uw.2.2.1]
              have:=jq h hk (by omega:k≤aD h) (t:=aG h k+1+j)
                (by omega) (by omega)
              omega)
            r hr pG
        ·
          obtain ⟨k,hk,d8,ha,hb⟩ :=jo (l:=h) hab
          simp only [ha,hb] at hr pG ⊢
          obtain ⟨o',w,hw,q3,Fd,rfl⟩ :=
            qg (pw h lK.1.1 hk d8) f r hr
          obtain ⟨g,hg,p5,Dg⟩ :=H8 (y:=fac x) (hy:=hy) (s:=p+ (o:Fin n))
            (h:=h) (hh:=lK.1) (ax:=lK.2) (cB:=cB) (cd:=DB) (ja:=ja)
            (E:=E-o) (hE:=PU) (ud:=MY) (hU:=xu) hk d8 hw q3 Fd
          refine ⟨g,hg,?_,?_⟩
          ·rw [p5,lM,pa];congr 1;funext a;push_cast;ring
          ·rw [Dg,lN,sF];congr 1;funext a;push_cast;ring
        ·
          simp only at hr ⊢
          have hH:=cA lK.1 lK.2
          have hd: (bz h).headD 0=aq h (aD h) :=by unfold bz;exact gr h hH
          rw [hd] at hr
          obtain ⟨o',w,hw,q3,Fd,rfl⟩ :=
            qg (rI h lK.1.1 hH) f r hr
          obtain ⟨g,hg,p5,Dg⟩ :=Jf (y:=fac x) (hy:=hy) (s:=p+ (o:Fin n))
            (h:=h) (hh:=lK.1) (ax:=lK.2) (cd:=DB) (ja:=ja) hw q3 Fd
          refine ⟨g,hg,?_,?_⟩
          ·rw [p5,lM,pa];congr 1;funext a;push_cast;ring
          ·rw [Dg,lN,sF];congr 1;funext a;push_cast;ring
    ·
      have h0: (0,h) ∈bY h:=by
        have:=iX h (o:=0) (e:=h.length) (List.length_pos_iff.mpr lK.2) le_rfl
          (by simp) (by rw [ca];exact lK.1.1)
          (fun t h1 h2=>by have:=cB t h1 h2;omega)
        simpa [aR] using this
      have Fd:q' ∈gamma h:=by
        have:q'.shift 0∈bE (f+1) h:=by
          rw [cC]
          exact List.mem_flatMap.mpr ⟨(0,h),h0,List.mem_map.mpr ⟨q',jc,rfl⟩⟩
        rw [shift_zero] at this
        exact lV lK.1 this
      obtain ⟨g,hg,p5,Dg⟩ :=Je (fac x) hy (p+ (o:Fin n)) h lK.1 lK.2 cB DB
        (Nat.pos_of_ne_zero ja) (E-o) PU MY xu q' Fd
      exact ⟨g,hg,by rw [p5,lM,pa],by rw [Dg,lN,sF]⟩
end aa.dB
namespace aa.dB
open ak ag aa.ay aa.aY Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem vU (x:Finset (Fin n)) (hx:2*x.card<n) (p:Fin n) :
    ∀j:ℕ,a8 (fac x) p j≤ (hY x p:ℤ) -hY x (p+ (j:Fin n))
  | 0=>by simp [ch]
  | j+1=>by
    have ih:=vU x hx p j
    rw [bC,s9,dN x hx]
    by_cases h1:p+ (j:Fin n) ∈x
    · have h2:p+ (j:Fin n) ∉fac x:=Finset.disjoint_left.mp (bJ x hx) h1
      simp only [if_pos h1,dh,if_neg h2];push_cast;omega
    · rw [if_neg h1]
      by_cases h2:p+ (j:Fin n) ∈fac x
      · have:= (b9 x hx _ h1).mp h2
        simp only [dh,if_pos h2];omega
      ·simp only [dh,if_neg h2];omega
theorem i0 (D:List Bool) (Ds:List (List Bool)) :
    fU (D::Ds) =false:: (D.map not++fU Ds) :=by simp [fU]
theorem ta (D L:List Bool) {i:ℕ} (hi:i<D.length) :
    (false:: (D++L)).getD (1+i) false=D.getD i false:=by
  rw [show 1+i=i+1 by omega,List.getD_cons_succ,cH D L hi]
theorem rC (D L:List Bool) (i:ℕ) :
    (false:: (D++L)).getD (D.length+1+i) false=L.getD i false:=by
  rw [show D.length+1+i= (D.length+i) +1 by omega,List.getD_cons_succ,
    cj D L (by omega),show D.length+i-D.length=i by omega]
theorem DC (x:Finset (Fin n)) (hx:2*x.card<n) :
    ∀ (Ds:List (List Bool)),(∀D∈Ds,ah D) → ∀c:Fin n,
    (∀i< (xU Ds).length,(c+ (i:Fin n) ∈x↔ (xU Ds).getD i false=true)) →
    (∀i< (fU Ds).length,(c+ (i:Fin n) ∈fac x↔ (fU Ds).getD i false=true)) →
    ∀ pr∈cu Ds c,¬Mv x (fac x) pr.1→
      ∃g∈aL (fac x),g.A=pr.1∧g.B=pr.2
  | [],_,c,_,_,pr,cB,_=>by simp [cu] at cB
  | D::Ds,hD,c,Ia,Fe,pr,cB,pG=>by
    have yf:=hD D (by simp)
    have TE: (xU (D::Ds)).length=D.length+1+ (xU Ds).length:=by
      rw [cb];simp;omega
    have TF: (fU (D::Ds)).length=D.length+1+ (fU Ds).length:=by
      rw [i0];simp;omega
    simp only [cu,List.mem_append,List.mem_map] at cB
    rcases cB with ⟨q,hq,rfl⟩ | cB
    ·
      have hc:c∉x∧c∉fac x:=by
        have h1:=Ia 0 (by omega);have h2:=Fe 0 (by omega)
        rw [cb] at h1;rw [i0] at h2
        simp only [Nat.cast_zero,add_zero,List.getD_cons_zero] at h1 h2
        exact ⟨fun h=>by simpa using h1.mp h,fun h=>by simpa using h2.mp h⟩
      have H9:hY x c=0:=by
        by_contra ax
        exact hc.2 ((b9 x hx c hc.1).mpr (by omega))
      have TG:hY x (c+1) =0:=by rw [dN x hx,if_neg hc.1,H9]
      have hy:2* (fac x).card<n:=by rw [c0 x hx];exact hx
      obtain ⟨z,hz⟩ :=rx (fac x) hy
      set E:=D.length+ (z- (c+1+ (D.length:Fin n))).val with Oq
      have ud:hY (fac x) (c+1+ (E:Fin n)) =0:=by
        rw [Oq,Nat.cast_add,Fin.cast_val_eq_self,←add_assoc];simpa using hz
      have MZ:=ind x hx (D.length+1) D (c+1) yf
        (fun i hi=>by
          have:=Fe (1+i) (by omega)
          rw [i0,ta _ _ (by simpa using hi)] at this
          rw [show c+1+ (i:Fin n) =c+ ((1+i:ℕ) :Fin n) by push_cast;ring,this]
          simp [List.getD_eq_getElem?_getD,hi])
        (fun i hi=>by
          have:=Ia (1+i) (by omega)
          rw [cb,ta _ _ hi] at this
          rw [show c+1+ (i:Fin n) =c+ ((1+i:ℕ) :Fin n) by push_cast;ring,this])
        E (by omega) ud
        (fun j _=>by have:=vU x hx (c+1) j;rw [TG] at this;omega)
        q hq
      have TH:pa (c+1) q=q.A.map (fun a:ℕ=>c+ ((1+a:ℕ) :Fin n)) :=by
        simp only [pa];apply List.map_congr_left;intro a _;push_cast;ring
      have MA:sF (c+1) q=q.B.map (fun b:ℕ=>c+ ((1+b:ℕ) :Fin n)) :=by
        simp only [sF];apply List.map_congr_left;intro a _;push_cast;ring
      rw [TH,MA] at MZ
      exact MZ pG
    ·
      refine DC x hx Ds (fun E hE=>hD E (by simp [hE])) _ (fun i hi=> ?_) (fun i hi=> ?_)
        pr cB pG
      · have:=Ia (D.length+1+i) (by omega)
        rw [cb,rC] at this
        rw [←this];push_cast;ring_nf
      · have:=Fe ((D.map not).length+1+i) (by simp;omega)
        rw [i0,rC] at this
        rw [←this,List.length_map];push_cast;ring_nf
theorem vg (x:Finset (Fin n)) (hx:2*x.card<n) (g:dr n)
    (hg:g∈aL x) (pG: ¬Mv x (fac x) g.A) :
    ∃g' ∈aL (fac x),g'.A=g.A∧g'.B=g.B:=by
  set c:=bR x
  obtain ⟨Ds,-,hD,bD,kb⟩ :=dm x hx c (dP x hx).1 (dP x hx).2
  have KS: (aL x).map (fun g=> (g.A,g.B)) =mr ((word x).rotate c.val) c:=by
    simp [aL,mr,List.map_flatMap,List.map_map,Function.comp_def,c]
  have eD: (g.A,g.B) ∈cu Ds c:=by
    rw [←l5 Ds hD,←bD,←KS]
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  have TE: (xU Ds).length=n:=by rw [←bD];simp [word]
  have TF: (fU Ds).length=n:=by rw [←kb];simp [word]
  exact DC x hx Ds hD c
    (fun i hi=>by rw [←bD,cJ x c i (by omega)];simp)
    (fun i hi=>by rw [←kb,cJ (fac x) c i (by omega)];simp)
    _ eD pG
theorem eU (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<x.card)
    (st:Fin n) (hs:av x (v1 x) st)
    (hm: ¬ (st∈x∧hY (fac x) (st+ (v1 x:Fin n)) =0))
    (hb: ¬ (st∉x∧hY (fac x) st=0)) :av (fac x) (v1 x) st:=by
  obtain ⟨g,hg,E1,hA,hB⟩ :=hs
  have pG: ¬Mv x (fac x) g.A:=by
    rintro ⟨ax,h0,h1⟩
    apply hm
    have ha:0<v1 x:=by
      rcases Nat.eq_zero_or_pos (v1 x) with h | h
      ·rw [hA,h] at ax;simp at ax
      ·exact h
    rw [hA,j4 _ ha,Nat.cast_zero,add_zero] at h0
    rw [hA,List.length_map,List.length_range,j4 _ (by omega),
      show st+ ((v1 x-1:ℕ) :Fin n) +1=st+ (v1 x:Fin n) by
        rw [Nat.cast_sub (by omega)];push_cast;ring] at h1
    exact ⟨h0,h1⟩
  obtain ⟨g',hg',oQ,C7⟩ :=vg x hx g hg pG
  exact ⟨g',hg',by rw [dr.speed,oQ,←dr.speed,E1],by rw [oQ,hA],by rw [C7,hB]⟩
end aa.dB
namespace aa.aY
open ag ak aa.ay Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem zB (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<x.card)
    (st:Fin n) (hs:av x (v1 x) st) (hn:st∈x)
    (h0:hY (fac x) (st+ (v1 x:Fin n)) =0) :
    av (fac x) (v1 x) (st+ (v1 x:Fin n)) ∧
      (¬ av x (v1 x) (st+ ((2*v1 x:ℕ) :Fin n)) →
        bn (v1 x) (st+ (v1 x:Fin n)) (fac x)) :=by
  exact qd x hx aH st hs hn h0
theorem j9 (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<x.card)
    (st:Fin n) (hs:av x (v1 x) st) (hi:st∉x)
    (h0:hY (fac x) st=0) :av (fac x) (v1 x) st:=by
  exact ym x hx (v1 x) st hs hi h0
theorem eU (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<x.card)
    (st:Fin n) (hs:av x (v1 x) st)
    (hm: ¬ (st∈x∧hY (fac x) (st+ (v1 x:Fin n)) =0))
    (hb: ¬ (st∉x∧hY (fac x) st=0)) :av (fac x) (v1 x) st:=by
  exact aa.dB.eU x hx aH st hs hm hb
theorem qh (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<x.card) :
    fc x:=by
  intro st hs
  by_cases hm:st∈x∧hY (fac x) (st+ (v1 x:Fin n)) =0
  ·exact Or.inr (zB x hx aH st hs hm.1 hm.2)
  · left
    by_cases hb:st∉x∧hY (fac x) st=0
    ·exact j9 x hx aH st hs hb.1 hb.2
    ·exact eU x hx aH st hs hm hb
end aa.aY
namespace aa.cT
open ag ak Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem m2 (x:Finset (Fin n))
    (hn:2*x.card+3≤n) (h2:2≤nu x) (hq:0<Q 1 (word x))
    (_hu: ¬bU (v1 x) x) :fc x:=by
  have aH:0<x.card:=by have:=yl x;omega
  exact aa.aY.qh x (by omega) aH
theorem km (x:Finset (Fin n))
    (hn:2*x.card+3≤n) (h2:2≤nu x) (hq:0<Q 1 (word x))
    (hu: ¬bU (v1 x) x) (st:Fin n)
    (ia:bK x (v1 x) st)
    (hm: ¬bn (v1 x) (st+(v1 x:Fin n)) (fac x))
    (_hc: ¬iy x (v1 x) st) :
    bK (fac x) (v1 x) st:=by
  have aH:0<x.card:=by have:=yl x;omega
  have hs:=nq x (by omega) aH
    (m2 x hn h2 hq hu)
  exact (iw x (by omega)).mp hs st ia hm
theorem k9 (x:Finset (Fin n))
    (hn:2*x.card+3≤n) (h2:2≤nu x) (hq:0<Q 1 (word x))
    (hu: ¬bU (v1 x) x) (st:Fin n)
    (ia:bK x (v1 x) st)
    (hm: ¬bn (v1 x) (st+(v1 x:Fin n)) (fac x)) :
    bK (fac x) (v1 x) st:=by
  by_cases hc:iy x (v1 x) st
  ·exact oa (by omega) (iV x) hc
  ·exact km x hn h2 hq hu st ia hm hc
theorem kn (x:Finset (Fin n))
    (hn:2*x.card+3≤n) (h2:2≤nu x) (hq:0<Q 1 (word x))
    (hu: ¬bU (v1 x) x) :mm x:=by
  apply (iw x (by omega)).mpr
  exact fun st ia hm=>k9 x hn h2 hq hu st ia hm
theorem El {k:ℕ} (hk:1≤k) (hn:2*k+3≤n) (x:Finset (Fin n))
    (hx:x.card=k) (p:Fin n) (h2:2≤nu x) :
    ∃t,fJ p (v1 x) (fac^[t] x) :=by
  have m3:2*x.card<n:=by omega
  by_cases hu:bU (v1 x) x
  ·exact nn x (by omega) m3 hu p
  by_cases hq:Q 1 (word x) =0
  ·exact n7 x (by omega) m3 hq p
  have Os:0<Q 1 (word x) :=Nat.pos_of_ne_zero hq
  apply oZ x m3 (by omega) ?_ p
  intro t
  apply kn (fac^[t] x)
    (by rw [ff x m3,hx];exact hn)
    (by simpa only [rj x m3] using h2)
    (by simpa only [nj x m3] using Os)
  rw [rk x m3,pk x m3]
  exact hu
end aa.cT
namespace aa.Final
theorem Gg:si:=by
  intro n _ k hk hn x hx p h2
  exact aa.cT.El hk hn x hx p h2
end aa.Final
namespace aa.aY
open ak ag Fin.CommRing
variable {n:ℕ} [NeZero n]
theorem DD (x:Finset (Fin n)) (hx:2*x.card<n) (aH:0<x.card)
    (st:Fin n) (hs:av x (v1 x) st)
    (hm: ¬ (st∈x∧hY (fac x) (st+ (v1 x:Fin n)) =0)) :
    av (fac x) (v1 x) st:=by
  by_cases hb:st∉x∧hY (fac x) st=0
  ·exact j9 x hx aH st hs hb.1 hb.2
  ·exact eU x hx aH st hs hm hb
theorem tz (x:Finset (Fin n)) (hx:2*x.card<n)
    (aH:0<x.card) (t:Fin n) (ht:av (fac x) (v1 x) t) :
    ∃s,av x (v1 x) s∧ (t=s∨t=s+ (v1 x:Fin n)) :=
  aa.cT.iW x hx aH (qh x hx aH) t ht
end aa.aY
namespace aa.eP
open ag ak aa.aY
theorem QY:mh:=
  ⟨fun _ _ y hy a ha t h0 h1 hz=>dO y hy a ha t h0 h1 hz,
   fun _ _ x hx aH st hs hn h0=>qd x hx aH st hs hn h0,
   fun _ _ x hx aH st hs hm=>DD x hx aH st hs hm,
   fun _ _ x hx aH t ht=>tz x hx aH t ht⟩
theorem eP:aa.Final.O2∧aa.Final.O3:=Mu QY
end aa.eP
namespace aa.Final
end aa.Final
namespace aa.Final
theorem uL:
    ∀n k:ℕ,1≤k→2*k+3≤n→ (ag.kneser n k).IsHamiltonian:=
  FU Gg aa.eP.eP.1 aa.eP.eP.2
end aa.Final
theorem OMA.solution:OMA.R_oeis_a354568_R2.H1:=
  aa.Final.uL
