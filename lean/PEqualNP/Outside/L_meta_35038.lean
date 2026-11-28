import PEqualNP.Defs
-- Adapted from lean/PEqualNP/Outside/L_meta_52274.lean (Apache-2.0).
namespace PEqualNP.Outside.L_meta_35038
abbrev lGD:=@List.getD_eq_getElem?_getD
abbrev lGE:=@List.getElem?_eq_getElem
abbrev lMC:=@List.mem_cons
abbrev lAE:=@List.all_eq_true
abbrev bAT:=@Bool.and_eq_true
abbrev bOT:=@Bool.or_eq_true
abbrev nBE:=@Nat.beq_eq
abbrev mF:=@List.mem_of_mem_filter
abbrev lMR:=@List.mem_range
abbrev lMM:=@List.mem_map
abbrev lLM:=@List.length_map
abbrev nLT:=@Nat.blt_eq
abbrev lAN:=@List.any_eq_true
abbrev tBA:=@Nat.testBit_and
abbrev tBO:=@Nat.testBit_or
abbrev tBX:=@Nat.testBit_xor
abbrev fMI:=@Finset.mem_image
abbrev lMF:=@List.mem_filter
abbrev lMT:=@List.mem_toFinset
abbrev lNM:=@List.not_mem_nil
variable {R:ℕ->ℕ}
def op (d:Bool) (a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma op_comm (d:Bool) (a b:ℕ):op d a b=op d b a:=by
 cases d<;>simp[op,Nat.and_comm,Nat.or_comm]
lemma op_bit (d:Bool) (a b i:ℕ):(op d a b).testBit i =
   bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by
 cases d<;>simp[op]
lemma op_self (d:Bool) (a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ) (d:Bool) (a b:ℕ):Prop:=(R a&&&R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d:Bool} {a b:ℕ} (h:Al R d a b):Al R d b a:=by unfold Al at *;rwa[Nat.and_comm]
def Z0:ℕ->ℕ:=fun _=>0
lemma al0 (d:Bool) (a b:ℕ):Al Z0 d a b:=by simp[Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T ∈ S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a ∈ S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a ∈ S->b ∈ S->Al R d a b ->
     Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) :
   ∀ {q':ℕ} {S':Set ℕ},q ≤ q'->S ⊆ S'->Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>
   intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
 | bi h1 h2 ha _ ih =>
   intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R':ℕ->ℕ} {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) (hR:∀ d a b,Al R d a b->Al R' d a b):Sol R' m T q S:=by
 induction h with
 | done h=>exact .done h
 | un h _ ih=>exact .un h ih
 | bi h1 h2 ha _ ih=>exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S):Sol Z0 m T q S:=h.rel fun d a b _=>al0 d a b
inductive Live (R:ℕ->ℕ) (m T:ℕ):ℕ->ℕ->Finset ℕ->Prop
 | stop:Live R m T 0 0 {T}
 | un {k t:ℕ} {a:ℕ} {U:Finset ℕ}:Live R m T k t (insert (a^^^m) U) ->
     Live R m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b->Al R d a b->Live R m T k t (insert (op d a b) U) ->
     Live R m T (k+1) t (insert a (insert b U))
lemma Live.sol {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):Sol Z0 m T k (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>
   refine .un (a:=a) (by simp) (ih.mono le_rfl ?_)
   intro x hx;simp at hx ⊢;tauto
 | @bi k t d a b U _ _ _ ih =>
   refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
   intro x hx;simp at hx ⊢;tauto
lemma Sol.live {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) :
   ∃ k ≤ q,∃ t,∃ S0:Finset ℕ,(S0:Set ℕ) ⊆ S/\Live R m T k t S0:=by
 induction h with
 | @done q S h=>exact⟨0,by omega,0,{T},by simpa using h,.stop⟩
 | @un q S a ha _ ih =>
   obtain⟨k,hk,t,S1,hs,hl⟩:=ih
   by_cases hg:a^^^m ∈ S1
   · refine⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa[Finset.insert_erase hg])⟩
     intro x hx;simp at hx
     rcases hx with rfl|⟨h1,h2⟩
     · exact ha
     · exact (hs h1).resolve_left h2
   · exact⟨k,by omega,t,S1,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
   obtain⟨k,hk,t,S1,hs,hl⟩:=ih
   by_cases hg:op d a b ∈ S1
   · by_cases hab:a=b
     · subst hab;rw[op_self]at hs
       exact⟨k,by omega,t,S1,fun x hx=>(hs hx).elim (fun e=>e ▸ ha) id,hl⟩
     refine⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi hab hal (by rwa[Finset.insert_erase hg])⟩
     intro x hx;simp at hx
     rcases hx with rfl|rfl|⟨h1,h2⟩
     · exact ha
     · exact hb
     · exact (hs h1).resolve_left h2
   · exact⟨k,by omega,t,S1,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
def C (m:ℕ) (S:Set ℕ):Set ℕ:=S ∪ {0,m}
lemma C_mono {m:ℕ} {S S':Set ℕ} (h:S ⊆ S'):C m S ⊆ C m S':=Set.union_subset_union_left _ h
lemma sub_C (m:ℕ) (S:Set ℕ):S ⊆ C m S:=Set.subset_union_left
def Un (m a:ℕ) (S S':Finset ℕ):Prop:=∃ U,S=insert a U/\S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ) (d:Bool) (a b:ℕ) (S S':Finset ℕ):Prop :=
 a≠b/\∃ U,S=insert a (insert b U)/\S'=insert (op d a b) U/\Al R d a b
lemma Un.live {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S') :
   Live R m T (k+1) (t+1) S:=by obtain⟨U,rfl,rfl⟩:=h;exact .un hl
lemma Bi.live {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S') :
   Live R m T (k+1) t S:=by obtain⟨hab,U,rfl,rfl,hal⟩:=h;exact .bi hab hal hl
lemma Bi.symm {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S'):Bi R d b a S S':=by
 obtain⟨hab,U,rfl,rfl,hal⟩:=h;exact⟨hab.symm,U,Finset.insert_comm _ _ _,by rw[op_comm],hal.symm⟩
lemma Un.sub {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S'):a ∈ S/\S' ⊆ insert (a^^^m) S:=by
 obtain⟨U,rfl,rfl⟩:=h;exact⟨by simp,Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') :
   a ∈ S/\b ∈ S/\S' ⊆ insert (op d a b) S:=by
 obtain⟨_,U,rfl,rfl,_⟩:=h
 refine⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩
 intro x hx;simp[hx]
def Min (R:ℕ->ℕ) (m T k t:ℕ) (S:Finset ℕ):Prop:=Live R m T k t S/\∀ q < k,¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Sol Z0 m T q (C m S')) :
   Sol Z0 m T (q+1) (C m S):=by
 obtain⟨ha,hsub⟩:=h.sub
 refine .un (a:=a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
 intro x hx
 rcases hx with hx|hx
 · have:=hsub hx;simp at this
   rcases this with rfl|h'
   · exact Or.inl rfl
   · exact Or.inr (Or.inl h')
 · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Sol Z0 m T q (C m S')) :
   Sol Z0 m T (q+1) (C m S):=by
 obtain⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (a:=a) (b:=b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
 intro x hx
 rcases hx with hx|hx
 · have:=hsub hx;simp at this
   rcases this with rfl|h'
   · exact Or.inl rfl
   · exact Or.inr (Or.inl h')
 · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S')
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m S)):Min R m T k t S' :=
 ⟨hl,fun q hq hs=>hm (q+1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S')
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m S)):Min R m T k t S' :=
 ⟨hl,fun q hq hs=>hm (q+1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S')
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m S)):a^^^m ∉ C m S:=by
 intro hg;apply hm k (by omega)
 refine hl.sol.mono le_rfl fun x hx=>?_
 have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact Or.inl h'
lemma Bi.fresh {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S')
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m S)):op d a b ∉ C m S:=by
 intro hg;apply hm k (by omega)
 refine hl.sol.mono le_rfl fun x hx=>?_
 have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact Or.inl h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:Finset ℕ},Min R m T k t S->S.card+t ≤ k+1/\t ≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>
   have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have ih:=ih (hu.min hl hm).2;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have h1:=Finset.card_insert_le a U;rw[Finset.card_insert_of_notMem hf]at ih;omega
 | @bi k t d a b U hab hal hl ih =>
   have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have ih:=ih (hu.min hl hm).2;have hf:op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have h1:=Finset.card_insert_le a (insert b U);have h2:=Finset.card_insert_le b U;rw[Finset.card_insert_of_notMem hf]at ih;omega
def phi (a n:ℕ) (X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma phi_un {m a n c:ℕ} {X X':Finset ℕ} (h:Un m c X X') (h1:c≠n) (h2:c^^^m≠n) :
   Un m c (phi a n X) (phi a n X'):=by
 obtain⟨U,rfl,rfl⟩:=h
 refine⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp[phi]<;>grind
lemma phi_bi {a n b c:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (h1:b≠n) (h2:c≠n)
   (h3:op d b c≠n):Bi R d b c (phi a n X) (phi a n X'):=by
 obtain⟨hab,U,rfl,rfl,hal⟩:=h
 refine⟨hab,insert a (U.erase n),?_,?_,hal⟩<;>ext x<;>simp[phi]<;>grind
lemma phi_back {m a:ℕ} {X:Finset ℕ} (h:a^^^m ∈ X):Un m a (phi a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw[Finset.insert_erase h]⟩
lemma phi_start {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hn:a^^^m ∉ S):phi a (a^^^m) S'=S:=by
 obtain⟨U,rfl,rfl⟩:=h;simp at hn;simp[phi,hn.2]
lemma un_keep {m c n:ℕ} {X X':Finset ℕ} (h:Un m c X X') (hn:n ∈ X) (h1:c≠n):n ∈ X':=by
 obtain⟨U,rfl,rfl⟩:=h;simp at hn ⊢;exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (hn:n ∈ X) (h1:b≠n)
   (h2:c≠n):n ∈ X':=by
 obtain⟨_,U,rfl,rfl,_⟩:=h;simp at hn ⊢;rcases hn with h|h|h
 · exact absurd h.symm h1
 · exact absurd h.symm h2
 · exact Or.inr h
lemma first_move {m T:ℕ}:∀ (k t:ℕ) (S:Finset ℕ),Min R m T k t S->2 ≤ S.card ->
   (∃ k0 d a b S1,k=k0+1/\Bi R d a b S S1/\Live R m T k0 t S1) \/
   (∃ k0 t0 a d c S1 S2,k=k0+2/\t=t0+1/\Un m a S S1/\Bi R d (a^^^m) c S1 S2/\Live R m T k0 t0 S2) \/
   (∃ k0 t0 a a' d S1 S2 S3,k=k0+3/\t=t0+2/\Un m a S S1/\a'≠a^^^m/\Un m a' S1 S2 /\
     Bi R d (a^^^m) (a'^^^m) S2 S3/\Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc;obtain⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact Or.inl ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
   have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:=hu.fresh hl hm;have hn:a^^^m ∉ insert a U:=fun h=>hf (sub_C _ _ (by simpa using h));have hmin:=hu.min hl hm;have hxx:∀ c:ℕ,c^^^m^^^m=c:=fun c=>by simp
   have hc':2 ≤ (insert (a^^^m) U).card:=by
     have h1:=Finset.card_insert_le a U;rw[Finset.card_insert_of_notMem (fun h=>hn (by simp[h]))];omega
   generalize hS1:insert (a^^^m) U=S1 at *
   have hnS1:a^^^m ∈ S1:=by rw[← hS1];simp
   have hst:=phi_start hu hn;have dbl:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->c≠a^^^m/\c^^^m≠a^^^m:=by
     intro c k2 t2 S2 h2 hl2 hk
     constructor
     · rintro rfl
       have hsub:=h2.sub.2;rw[hxx]at hsub;apply hm (k2+1) (by omega)
       refine .un (a:=a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx=>?_)
       have h3:=hsub hx;have h4:x ∈ insert a (insert (a^^^m) U):=by rw[hS1];exact h3
       simp at h4
       rcases h4 with rfl|rfl|h4
       · exact Or.inr (sub_C _ _ (by simp))
       · exact Or.inl rfl
       · exact Or.inr (sub_C _ _ (by simp[h4]))
     · intro e
       exact h2.fresh hl2 (by rw[← hk];exact hmin.2) (sub_C _ _ (by rw[e];simpa using hnS1))
   rcases ih k (by omega) t S1 hmin hc' with
     ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
     ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
   · by_cases hx:x=a^^^m
     · subst hx;exact Or.inr (Or.inl ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
     by_cases hy:y=a^^^m
     · subst hy;exact Or.inr (Or.inl ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
     have hg:op d x y≠a^^^m:=fun e=>hb.fresh hl2 hmin.2 (sub_C _ _ (by rw[e];simpa using hnS1))
     refine Or.inl ⟨k0+1,d,x,y,phi a (a^^^m) S2,rfl,?_,?_⟩
     · rw[← hst];exact phi_bi hb hx hy hg
     · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
   · have hb1:=hb.live hl2
     obtain⟨n1,n2⟩:=dbl h1 hb1 rfl;have hm2:=h1.min hb1 hmin.2
     by_cases hy:y=a^^^m
     · subst hy
       exact Or.inr (Or.inr ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
     have hk2:=un_keep h1 hnS1 n1;have hg:op d (c^^^m) y≠a^^^m:=fun e=>hb.fresh hl2 hm2.2 (sub_C _ _ (by rw[e];simpa using hk2))
     refine Or.inr (Or.inl ⟨k0+1,t0+1,c,d,y,phi a (a^^^m) S2,phi a (a^^^m) S3,rfl,rfl,?_,phi_bi hb n2 hy hg,?_⟩)
     · rw[← hst];exact phi_un h1 n1 n2
     · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
   · have hb1:=hb.live hl2
     have hb2:=h2.live hb1;obtain⟨n1,n2⟩:=dbl h1 hb2 rfl;have hm2:=h1.min hb2 hmin.2;have hk2:=un_keep h1 hnS1 n1;have hm3:=h2.min hb1 hm2.2;have n3:c'≠a^^^m:=by
       rintro rfl
       have hsub:=h2.sub.2;rw[hxx]at hsub;obtain⟨hcS,hsub1⟩:=h1.sub;have hcS':c ∈ insert a U:=by
         have:c ∈ insert (a^^^m) U:=by rw[hS1];exact hcS
         simp at this ⊢;exact Or.inr (this.resolve_left n1)
       apply hm (k0+1+1+1) (by omega)
       refine .un (a:=a) (sub_C _ _ (by simp)) (.un (a:=c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx=>?_))
       have h3:x=a\/x=c^^^m\/x ∈ S1:=by
         have:=hsub hx;simp at this
         rcases this with h|h
         · exact Or.inl h
         · have:=hsub1 h;simp at this;exact Or.inr this
       rcases h3 with rfl|rfl|h3
       · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
       · exact Or.inl rfl
       · rw[← hS1]at h3;simp at h3
         rcases h3 with rfl|h3
         · exact Or.inr (Or.inl rfl)
         · exact Or.inr (Or.inr (sub_C _ _ (by simp[h3])))
     have n4:c'^^^m≠a^^^m:=fun e=>h2.fresh hb1 hm2.2 (sub_C _ _ (by rw[e];simpa using hk2));have hk3:=un_keep h2 hk2 n3;have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=fun e=>hb.fresh hl2 hm3.2 (sub_C _ _ (by rw[e];simpa using hk3))
     refine Or.inr (Or.inr ⟨k0+1,t0+1,c,c',d,phi a (a^^^m) S2,phi a (a^^^m) S3,phi a (a^^^m) S4,rfl,rfl,?_,hne,
       phi_un h2 n3 n4,phi_bi hb n2 n4 hg,?_⟩)
     · rw[← hst];exact phi_un h1 n1 n2
     · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d:Bool) (a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply Nat.eq_of_testBit_eq;intro i
 cases d<;>simp[op_bit]<;>grind
lemma and_neg {m n:ℕ} (hn:n&&&m=n) (a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply Nat.eq_of_testBit_eq;intro i
 have:=congrArg (fun x=>x.testBit i) hn
 simp at this ⊢
 grind
abbrev Cst (n x:ℕ):Prop:=x&&&n=0\/x&&&n=n
def Im (n:ℕ) (S:Finset ℕ):Set ℕ:=(fun x=>x&&&n) '' (S:Set ℕ)
lemma Im_mem {n x:ℕ} {S:Finset ℕ} (h:x ∈ S):x&&&n ∈ C n (Im n S):=Or.inl ⟨x,by simpa using h,rfl⟩
lemma Cst_mem {n x:ℕ} {S:Set ℕ} (h:Cst n x):x&&&n ∈ C n S:=by
 rcases h with h|h<;>simp[C,h]
lemma Cst_neg {m n a:ℕ} (hn:n&&&m=n):Cst n (a^^^m)<->Cst n a:=by
 unfold Cst;rw[and_neg hn]
 constructor
 · rintro (h|h)
   · right;have:=congrArg (·^^^n) h;simpa using this
   · left;have:=congrArg (·^^^n) h;simpa using this
 · rintro (h|h)<;>simp[h]
lemma op_cst {n a b:ℕ} (d:Bool) (ha:Cst n a) :
   op d a b&&&n=0\/op d a b&&&n=n\/op d a b&&&n=b&&&n:=by
 rw[and_op]
 rcases ha with h|h<;>rw[h]<;>cases d
 · left;simp[op]
 · right;right;simp[op]
 · right;right;apply Nat.eq_of_testBit_eq;intro i;simp[op]
 · right;left;apply Nat.eq_of_testBit_eq;intro i;simp[op]
lemma op_cst2 {n a b:ℕ} (d:Bool) (ha:Cst n a) (hb:Cst n b):Cst n (op d a b):=by
 rcases op_cst (b:=b) d ha with h|h|h
 · exact Or.inl h
 · exact Or.inr h
 · unfold Cst at hb ⊢;rw[h];exact hb
lemma op_cst_mem {n a b:ℕ} {S:Finset ℕ} (d:Bool) (h:Cst n a\/Cst n b) (ha:a ∈ S) (hb:b ∈ S) :
   op d a b&&&n ∈ C n (Im n S):=by
 rcases h with h|h
 · rcases op_cst (b:=b) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact Im_mem hb
 · rw[op_comm]
   rcases op_cst (b:=a) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact Im_mem ha
lemma C_Im_sub {n g:ℕ} {S S':Finset ℕ} {Q:Set ℕ} (h:S' ⊆ insert g S) (hg:g&&&n ∈ Q)
   (hQ:C n (Im n S) ⊆ Q):C n (Im n S') ⊆ Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 · have:=h hy;simp at this
   rcases this with rfl|h'
   · exact hg
   · exact hQ (Im_mem h')
 · exact hQ (Or.inr hx)
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
   Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by
 obtain⟨ha,hsub⟩:=h.sub
 refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw[and_neg hn];exact Or.inl rfl
omit hn in
lemma Bi.im {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
   Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by
 obtain⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw[and_op];exact Or.inl rfl
lemma Un.kill {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a) (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
   Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a\/Cst n b)
   (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S) :
   ∃ q,q+(S.filter (Cst n)).card ≤ k/\Sol Z0 n (T&&&n) q (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
   refine⟨0,?_,.done (Im_mem (by simp))⟩
   rw[Finset.filter_eq_empty_iff.2];· simp
   intro x hx;simp at hx;subst hx
   rintro (h|h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
   have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have h1:(U.filter (Cst n)).card ≤ ((insert (a^^^m) U).filter (Cst n)).card :=
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
   by_cases hc:Cst n a
   · refine⟨q,?_,hu.kill hn hc hs⟩
     rw[Finset.filter_insert,ite_eq_left hc]
     have:=Finset.card_insert_le a (U.filter (Cst n));omega
   · refine⟨q+1,?_,hu.im hn hs⟩
     rw[Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
   have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have h1:(U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
   have ca:=Finset.card_insert_le a (U.filter (Cst n));have cb:=Finset.card_insert_le b (U.filter (Cst n))
   by_cases hca:Cst n a
   · refine⟨q,?_,hu.kill (Or.inl hca) hs⟩
     rw[Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
     by_cases hcb:Cst n b
     · rw[ite_eq_left hcb]
       rw[Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp[hf])]at hq
       have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
     · rw[ite_eq_right hcb];omega
   · rw[Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
     by_cases hcb:Cst n b
     · refine⟨q,?_,hu.kill (Or.inr hcb) hs⟩
       rw[ite_eq_left hcb];omega
     · refine⟨q+1,?_,hu.im hs⟩
       rw[ite_eq_right hcb];omega
end proj
lemma Min.proper {m T k t:ℕ} (hT:T&&&m=T) (hT0:T≠0) (hT1:T≠m) {S:Finset ℕ} (hS:∀ x ∈ S,x&&&m=x)
   (h:Min R m T k t S):0 ∉ S/\m ∉ S:=by
 obtain⟨q,hq,hs⟩:=h.const (n:=m) (by simp) (by rwa[hT]) (by rwa[hT]);have hi:Im m S=(S:Set ℕ):=by
   ext x;constructor
   · rintro⟨y,hy,rfl⟩;have:=hS y hy;simp only;rw[this];exact hy
   · intro hx;exact⟨x,hx,hS x hx⟩
 rw[hi,hT]at hs;have key:∀ x ∈ S,¬ Cst m x:=by
   intro x hx hc
   have:0 < (S.filter (Cst m)).card:=Finset.card_pos.2 ⟨x,by simp[hx,hc]⟩
   exact h.2 q (by omega) hs
 exact⟨fun h0=>key 0 h0 (Or.inl (by simp)),fun h1=>key m h1 (Or.inr (by simp))⟩
def sepb (N:ℕ) (d:Bool) (w i:ℕ):Bool :=
 bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0 < t)
section cov
variable {N m T i:ℕ} (m1:m.testBit i=true) (m2:m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):∃ w ∈ S,sepb N (pos' t) w i=true:=by
 induction h with
 | stop=>exact⟨T,by simp,by simp[sepb,pos',t1,t2]⟩
 | @un k t a U _ ih =>
   obtain⟨w,hw,hs⟩:=ih;have weak:sepb N true w i=true:=by
     revert hs;cases pos' t<;>simp[sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
   simp at hw
   rcases hw with rfl|hw
   · refine⟨a,by simp,?_⟩
     revert weak;simp[sepb,pos',m1,m2]
   · exact⟨w,by simp[hw],by simpa[pos'] using weak⟩
 | @bi k t d a b U _ _ _ ih =>
   obtain⟨w,hw,hs⟩:=ih;simp at hw
   rcases hw with rfl|hw
   · by_cases ha:sepb N (pos' t) a i=true
     · exact⟨a,by simp,ha⟩
     · refine⟨b,by simp,?_⟩
       revert hs ha
       unfold sepb;simp only[op_bit]
       cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
         cases b.testBit (N+i)<;>simp
   · exact⟨w,by simp[hw],hs⟩
end cov
def Uq (N:ℕ) (e:Bool) (S:Finset ℕ) (a i:ℕ):Prop :=
 sepb N e a i=true/\∀ c ∈ S,c≠a->sepb N e c i=false
lemma sepb_weak {N w i:ℕ} (e:Bool) (h:sepb N e w i=true):sepb N true w i=true:=by
 revert h;cases e<;>simp[sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true/\m.testBit (N+i)=true/\T.testBit i=true/\T.testBit (N+i)=false
lemma bi_uq {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true\/e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
   (ha:a ∉ U) (hb:b ∉ U) (hi:Lg N m T i)
   (hc:c ∈ insert a (insert b U)) (h:Uq N e (insert a (insert b U)) c i) :
   Uq N e (insert (op d a b) U) (if c=a\/c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2;have hs:sepb N e w i=true:=by
   rcases he with rfl|rfl
   · exact sepb_weak _ hs
   · exact hs
 by_cases hcc:c=a\/c=b
 · rw[ite_eq_left hcc]
   have hU:∀ x ∈ U,sepb N e x i=false:=by
     intro x hx
     refine h.2 x (by simp[hx]) ?_
     rintro rfl
     rcases hcc with rfl|rfl;exacts [ha hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,fun x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw]at hs;simp at hs
 · rw[ite_eq_right hcc]
   push Not at hcc
   refine⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only[op_bit]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
         cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma un_uq {a c i:ℕ} {U:Finset ℕ} (hi:Lg N m T i) (ha:a ∉ U)
   (hc:c ∈ insert a U) (h:Uq N true (insert a U) c i) :
   Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp[sepb,hi.1,hi.2.1]
 by_cases hcc:c=a
 · rw[ite_eq_left hcc];subst hcc
   refine⟨by rw[hn];exact h.1,fun x hx hne=>?_⟩
   simp at hx;exact h.2 x (by simp[hx.resolve_left hne]) (fun e=>ha (e ▸ hx.resolve_left hne))
 · rw[ite_eq_right hcc]
   refine⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (Ne.symm hcc)
   · exact h.2 x (by simp[hx]) hne
lemma phi_mem {x y g c:ℕ} {U:Finset ℕ} (hc:c ∈ insert x (insert y U)) :
   (if c=x\/c=y then g else c) ∈ insert g U:=by
 split_ifs with h
 · simp
 · simp only[Finset.mem_insert]at hc ⊢;tauto
lemma phi_ne {x y g a b:ℕ} {U:Finset ℕ} (hg:g ∉ U) (ha:a ∈ insert x (insert y U)) (hb:b ∈ insert x (insert y U))
   (hab:a≠b) (h:¬ ((a=x\/a=y)/\(b=x\/b=y))) :
   (if a=x\/a=y then g else a)≠(if b=x\/b=y then g else b):=by
 simp only[Finset.mem_insert]at ha hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;tauto
 · rintro rfl;tauto
 · exact hab
lemma bi_tight {a b k t:ℕ} {d:Bool} {U:Finset ℕ} (hab:a≠b) (hal:Al R d a b) (hl:Live R m T k t (insert (op d a b) U))
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m ((insert a (insert b U):Finset ℕ):Set ℕ)))
   (hc:(insert a (insert b U)).card+t=k+2) :
   a ∉ U/\b ∉ U/\op d a b ∉ U/\(insert (op d a b) U).card+t=k+1/\Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have hf:op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have hmin:=hu.min hl hm;have hs:=hmin.size.1;rw[Finset.card_insert_of_notMem hf]at hs ⊢;have h1:=Finset.card_insert_le a (insert b U);have h2:=Finset.card_insert_le b U;have ha:a ∉ insert b U:=fun h=>by rw[Finset.insert_eq_of_mem h]at hc;omega
 have hb:b ∉ U:=fun h=>by rw[Finset.insert_eq_of_mem h]at hc h1;omega
 exact⟨fun h=>ha (by simp[h]),hb,hf,by omega,hmin⟩
lemma un_tight {a k t:ℕ} {U:Finset ℕ} (hl:Live R m T k t (insert (a^^^m) U))
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m ((insert a U:Finset ℕ):Set ℕ)))
   (hc:(insert a U).card+(t+1)=k+2) :
   a ∉ U/\a^^^m ∉ U/\(insert (a^^^m) U).card+t=k+1/\Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have hmin:=hu.min hl hm;have hs:=hmin.size.1;rw[Finset.card_insert_of_notMem hf]at hs ⊢;have h1:=Finset.card_insert_le a U;have ha:a ∉ U:=fun h=>by rw[Finset.insert_eq_of_mem h]at hc;omega
 exact⟨ha,hf,by omega,hmin⟩
lemma rect0 {k:ℕ} {S:Finset ℕ} (hl:Live R m T k 0 S) (hm:∀ q < k,¬ Sol Z0 m T q (C m (S:Set ℕ)))
   (hc:S.card=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2) :
   ∀ {a b:ℕ},a ∈ S->b ∈ S->a≠b ->
   (∀ w ∈ S,w.testBit i1=w.testBit i2)->(∀ w ∈ S,w.testBit (N+j1)=w.testBit (N+j2)) ->
   Uq N false S a i1->Uq N false S b i2->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at hl
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal hl ih =>
   subst ht;intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by simpa using hc);have tr:∀ {c i},Lg N m T i->c ∈ insert x (insert y U)->Uq N false (insert x (insert y U)) c i ->
       Uq N false (insert (op d x y) U) (if c=x\/c=y then op d x y else c) i :=
     fun hi hc h=>bi_uq (Or.inr (by simp[pos'])) hl hx hy hi hc h
   by_cases hab':(a=x\/a=y)/\(b=x\/b=y)
   · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
     rw[ite_eq_left hab'.1]at v1 v3;rw[ite_eq_left hab'.2]at v2 v4;have hop:op d x y=op d a b:=by
       rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
       · exact absurd rfl hab
       · rfl
       · exact op_comm _ _ _
       · exact absurd rfl hab
     rw[hop]at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab);have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1
     revert e1 e2 n1 n3 s1 s3 s2 s4
     unfold sepb;simp only[op_bit]
     cases d<;>simp<;>grind
   · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
     · exact phi_mem ha
     · exact phi_mem hb
     · exact phi_ne hg ha hb hab hab'
     · intro w hw;simp at hw
       rcases hw with rfl|hw
       · simp only[op_bit,r1 x (by simp),r1 y (by simp)]
       · exact r1 w (by simp[hw])
     · intro w hw;simp at hw
       rcases hw with rfl|hw
       · simp only[op_bit,r2 x (by simp),r2 y (by simp)]
       · exact r2 w (by simp[hw])
lemma polar {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:∀ q < k,¬ Sol Z0 m T q (C m (S:Set ℕ)))
   (hc:S.card+t=k+1) {i j:ℕ} (h1:Lg N m T i) (h2:Lg N m T j) :
   ∀ {a:ℕ},a ∈ S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction hl with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw[h1.2.2.1,h2.2.2.1]
 | @un k t x U hl ih =>
   intro a ha u1 u2;obtain⟨hx,hg,hc',hmin⟩:=un_tight hl hm (by omega)
   have:=ih hmin.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha ⊢;tauto)
     (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
   split_ifs at this with h
   · subst h;simpa[h1.1,h2.1] using this
   · exact this
 | @bi k t d x y U hxy hal hl ih =>
   intro a ha u1 u2;obtain⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by omega);have v1:=bi_uq (Or.inl rfl) hl hx hy h1 ha u1;have v2:=bi_uq (Or.inl rfl) hl hx hy h2 ha u2
   have:=ih hmin.2 hc' (phi_mem ha) v1 v2
   split_ifs at this v1 v2 with h
   · obtain⟨b,hb,hab,hop⟩:∃ b ∈ insert x (insert y U),b≠a/\op d x y=op d a b:=by
       rcases h with rfl|rfl
       · exact⟨y,by simp,Ne.symm hxy,rfl⟩
       · exact⟨x,by simp,hxy,op_comm _ _ _⟩
     rw[hop]at this v1 v2;have n1:=u1.2 b hb hab;have n2:=u2.2 b hb hab;have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1
     revert this n1 n2 s1 s2 p1 p2
     unfold sepb;simp only[op_bit]
     cases d<;>simp<;>grind
   · exact this
lemma rect1 {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:∀ q < k,¬ Sol Z0 m T q (C m (S:Set ℕ)))
   (hc:S.card+t=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2) :
   ∀ {a b:ℕ},a ∈ S->b ∈ S->a≠b ->
   (∀ w ∈ S,w.testBit i1=w.testBit i2)->(∀ w ∈ S,w.testBit (N+j1)=w.testBit (N+j2)) ->
   Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U hl ih =>
   intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hg,hc',hmin⟩:=un_tight hl hm (by omega)
   refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
   · split_ifs with h<;>simp at ha ⊢;tauto
   · split_ifs with h<;>simp at hb ⊢;tauto
   · split_ifs with p q q
     · exact absurd (p.trans q.symm) hab
     · intro e;simp at hb;rw[← e]at hb;rcases hb with h|h
       · exact q (by rw[← e,h])
       · exact hg h
     · intro e;simp at ha;rw[e]at ha;rcases ha with h|h
       · exact p (by rw[e,h])
       · exact hg h
     · exact hab
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r1 x (by simp),h1.1,h2.1]
     · exact r1 w (by simp[hw])
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r2 x (by simp),h3.2.1,h4.2.1]
     · exact r2 w (by simp[hw])
 | @bi k t d x y U hxy hal hl ih =>
   intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by omega);have tr:∀ {c i},Lg N m T i->c ∈ insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
       Uq N true (insert (op d x y) U) (if c=x\/c=y then op d x y else c) i :=
     fun hi hc h=>bi_uq (Or.inl rfl) hl hx hy hi hc h
   by_cases hab':(a=x\/a=y)/\(b=x\/b=y)
   · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
     rw[ite_eq_left hab'.1]at v1 v3;rw[ite_eq_left hab'.2]at v2 v4;have hpol:=polar hl hmin.2 hc' h1 h3 (by simp) v1 v3;have hop:op d x y=op d a b:=by
       rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
       · exact absurd rfl hab
       · rfl
       · exact op_comm _ _ _
       · exact absurd rfl hab
     rw[hop]at v1 v2 v3 v4 hpol;have e1:=r1 a ha;have e2:=r2 a ha;have e1b:=r1 b hb;have e2b:=r2 b hb;have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab);have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab;have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1;have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1
     revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
     unfold sepb;simp only[op_bit]
     cases d<;>simp<;>grind
   · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
     · exact phi_mem ha
     · exact phi_mem hb
     · exact phi_ne hg ha hb hab hab'
     · intro w hw;simp at hw
       rcases hw with rfl|hw
       · simp only[op_bit,r1 x (by simp),r1 y (by simp)]
       · exact r1 w (by simp[hw])
     · intro w hw;simp at hw
       rcases hw with rfl|hw
       · simp only[op_bit,r2 x (by simp),r2 y (by simp)]
       · exact r2 w (by simp[hw])
end rect
section chrom
variable {N m T:ℕ}
def Ht (N m T:ℕ) (e:Bool) (S:Finset ℕ) (a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1/\Lg N m T i2/\Lg N m T j1/\Lg N m T j2 /\
 (∀ w ∈ S,w.testBit i1=w.testBit i2)/\(∀ w ∈ S,w.testBit (N+j1)=w.testBit (N+j2)) /\
 Uq N e S a i1/\Uq N e S b i2/\Uq N e S a j1/\Uq N e S b j2/\a.testBit i1=a.testBit j1/\b.testBit i2=b.testBit j2
lemma Ht.symm {e:Bool} {S:Finset ℕ} {a b:ℕ} (h:Ht N m T e S a b):Ht N m T e S b a:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,fun w hw=>(r1 w hw).symm,fun w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma bi_uq2 {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true\/e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
   (hi:Lg N m T i) (hc:c ∈ insert a (insert b U)) (h1:c=a->a ∉ U) (h2:c=b->b ∉ U)
   (h:Uq N e (insert a (insert b U)) c i) :
   Uq N e (insert (op d a b) U) (if c=a\/c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2;have hs:sepb N e w i=true:=by
   rcases he with rfl|rfl
   · exact sepb_weak _ hs
   · exact hs
 by_cases hcc:c=a\/c=b
 · rw[ite_eq_left hcc]
   have hcU:c ∉ U:=by
     rcases hcc with rfl|rfl;exacts [h1 rfl,h2 rfl]
   have hU:∀ x ∈ U,sepb N e x i=false:=by
     intro x hx
     refine h.2 x (by simp[hx]) ?_
     rintro rfl;exact hcU hx
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,fun x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw]at hs;simp at hs
 · rw[ite_eq_right hcc]
   push Not at hcc
   refine⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only[op_bit]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
         cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma pol_op {a b i:ℕ} {d e:Bool} (ha:sepb N e a i=true) (hb:sepb N e b i=false) (ho:sepb N e (op d a b) i=true) :
   (op d a b).testBit i=a.testBit i:=by
 revert ha hb ho;unfold sepb;simp only[op_bit]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
   cases b.testBit (N+i)<;>simp
lemma pol_phi {a b c i:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (h:Uq N e (insert a (insert b U)) c i)
   (hu:Uq N e (insert (op d a b) U) (if c=a\/c=b then op d a b else c) i) :
   (if c=a\/c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases hcc:c=a\/c=b
 · rw[ite_eq_left hcc]at hu ⊢
   rcases hcc with rfl|rfl
   · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
   · rw[op_comm]at hu ⊢
     exact pol_op h.1 (h.2 a (by simp) hab) hu.1
 · rw[ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (he:e=true\/e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
   (hc1:c1 ∈ insert a (insert b U)) (hc2:c2 ∈ insert a (insert b U))
   (h1:c1=a->a ∉ U) (h1':c1=b->b ∉ U) (h2:c2=a->a ∉ U) (h2':c2=b->b ∉ U)
   (h:Ht N m T e (insert a (insert b U)) c1 c2) :
   Ht N m T e (insert (op d a b) U) (if c1=a\/c1=b then op d a b else c1) (if c2=a\/c2=b then op d a b else c2):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=bi_uq2 he hl l1 hc1 h1 h1' u1;have v2:=bi_uq2 he hl l2 hc2 h2 h2' u2;have v3:=bi_uq2 he hl l3 hc1 h1 h1' u3;have v4:=bi_uq2 he hl l4 hc2 h2 h2' u4
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[op_bit,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[op_bit,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp[hw])
 · rw[pol_phi hab u1 v1,pol_phi hab u3 v3,p1]
 · rw[pol_phi hab u2 v2,pol_phi hab u4 v4,p2]
lemma ht_merge {a b k t:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (he:e=true\/e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
   (ha:a ∉ U) (hb:b ∉ U) (h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=(bi_uq2 he hl l1 (by simp) (fun _=>ha) (fun _=>hb) u1).1;have v2:=(bi_uq2 he hl l2 (by simp) (fun _=>ha) (fun _=>hb) u2).1;have v3:=(bi_uq2 he hl l3 (by simp) (fun _=>ha) (fun _=>hb) u3).1;have v4:=(bi_uq2 he hl l4 (by simp) (fun _=>ha) (fun _=>hb) u4).1;simp only[true_or,or_true,if_true]at v1 v2 v3 v4;have e1:=r1 a (by simp);have e2:=r2 a (by simp);have e1b:=r1 b (by simp);have e2b:=r2 b (by simp);have n1:=u1.2 b (by simp) (Ne.symm hab);have n3:=u3.2 b (by simp) (Ne.symm hab);have n2:=u2.2 a (by simp) hab;have n4:=u4.2 a (by simp) hab;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1
 revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
 unfold sepb;simp only[op_bit]
 cases e<;>cases d<;>simp<;>grind
lemma un_uq2 {a c i:ℕ} {U:Finset ℕ} (hi:Lg N m T i) (h1:c=a->a ∉ U) (hc:c ∈ insert a U) (h:Uq N true (insert a U) c i) :
   Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases hca:c=a
 · exact un_uq hi (h1 hca) hc h
 · rw[ite_eq_right hca]
   have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp[sepb,hi.1,hi.2.1]
   refine⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (Ne.symm hca)
   · exact h.2 x (by simp[hx]) hne
lemma ht_un {a c1 c2:ℕ} {U:Finset ℕ} (hc1:c1 ∈ insert a U) (hc2:c2 ∈ insert a U) (h1:c1=a->a ∉ U) (h2:c2=a->a ∉ U)
   (h:Ht N m T true (insert a U) c1 c2) :
   Ht N m T true (insert (a^^^m) U) (if c1=a then a^^^m else c1) (if c2=a then a^^^m else c2):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
     (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
   intro c i j m1 m2 p
   split_ifs with h
   · subst h;simp[m1,m2,p]
   · exact p
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,un_uq2 l1 h1 hc1 u1,un_uq2 l2 h2 hc2 u2,un_uq2 l3 h1 hc1 u3,un_uq2 l4 h2 hc2 u4,
   pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r1 a (by simp),l1.1,l2.1]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r2 a (by simp),l3.2.1,l4.2.1]
   · exact r2 w (by simp[hw])
lemma chrom {e:Bool} {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:∀ q < k,¬ Sol Z0 m T q (C m (S:Set ℕ)))
   (he:e=true\/t=0) :
   ∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1/\(∀ a ∈ S,f a ≤ x)/\∀ a ∈ S,∀ b ∈ S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction hl with
 | stop =>
   refine⟨0,fun _=>0,by simp,by simp,?_⟩
   intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
   have he1:e=true:=he.resolve_right (by omega);subst he1;have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have hmin:=hu.min hl hm;obtain⟨x,f,hx,hfx,hc⟩:=ih hmin.2 (Or.inl rfl);rw[Finset.card_insert_of_notMem hf]at hx;have sm:∀ {i1 i2:ℕ},m.testBit i1=true->m.testBit i2=true->(∀ w ∈ insert a U,w.testBit i1=w.testBit i2) ->
       ∀ w ∈ insert (a^^^m) U,w.testBit i1=w.testBit i2:=by
     intro i1 i2 m1 m2 r w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r a (by simp),m1,m2]
     · exact r w (by simp[hw])
   by_cases ha:a ∈ U
   · have eS:insert a U=U:=Finset.insert_eq_of_mem ha
     refine⟨x+1,fun c=>if c=a then x+1 else f c,by rw[eS];omega,?_,?_⟩
     · intro c hcS
       rw[eS]at hcS
       by_cases hca:c=a
       · simp[hca]
       · simp only[hca,if_false]
         have:=hfx c (by simp[hcS]);omega
     · intro c1 h1 c2 h2 h12 hh
       rw[eS]at h1 h2
       by_cases q1:c1=a
       · have q2:c2≠a:=fun e=>h12 (q1.trans e.symm)
         have:=hfx c2 (by simp[h2])
         simp only[q1,q2,if_true,if_false];omega
       · by_cases q2:c2=a
         · have:=hfx c1 (by simp[h1])
           simp only[q1,q2,if_true,if_false];omega
         · simp only[q1,q2,if_false]
           refine hc c1 (by simp[h1]) c2 (by simp[h2]) h12 ?_
           obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh;have tr:∀ {c i:ℕ},c≠a->Lg N m T i->Uq N true (insert a U) c i->Uq N true (insert (a^^^m) U) c i:=by
             intro c i hca hi h
             refine⟨h.1,fun y hy hne=>?_⟩
             simp at hy
             rcases hy with rfl|hy
             · have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp[sepb,hi.1,hi.2.1]
               rw[hn];exact h.2 a (by simp) (Ne.symm hca)
             · exact h.2 y (by simp[hy]) hne
           exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
   · rw[Finset.card_insert_of_notMem ha]
     have mem:∀ {c:ℕ},c ∈ insert a U->(if c=a then a^^^m else c) ∈ insert (a^^^m) U:=by
       intro c hcS;split_ifs with h<;>simp at hcS ⊢;tauto
     refine⟨x,fun c=>f (if c=a then a^^^m else c),by omega,fun c hcS=>hfx _ (mem hcS),?_⟩
     intro c1 h1 c2 h2 h12 hh
     refine hc _ (mem h1) _ (mem h2) ?_ ?_
     · split_ifs with p q q
       · exact absurd (p.trans q.symm) h12
       · intro e;simp at h2;rw[← e]at h2;rcases h2 with h|h
         · exact q (by rw[← e,h])
         · exact hf h
       · intro e;simp at h1;rw[e]at h1;rcases h1 with h|h
         · exact p (by rw[e,h])
         · exact hf h
       · exact h12
     · obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
       have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
           (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
         intro c i j m1 m2 p
         split_ifs with h
         · subst h;simp[m1,m2,p]
         · exact p
       exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,un_uq l1 ha h1 u1,un_uq l2 ha h2 u2,un_uq l3 ha h1 u3,un_uq l4 ha h2 u4,
         pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal hl ih =>
   have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have hfS:op d a b ∉ insert a (insert b U):=fun h=>hu.fresh hl hm (sub_C _ _ (by simpa using h));have hf:op d a b ∉ U:=fun h=>hfS (by simp[h]);have hmin:=hu.min hl hm;have he2:e=true\/e=pos' t:=by
     rcases he with h|h
     · exact Or.inl h
     · subst h;cases e<;>simp[pos']
   obtain⟨x,f,hx,hfx,hc⟩:=ih hmin.2 he;rw[Finset.card_insert_of_notMem hf]at hx;have mem:∀ {c:ℕ},c ∈ insert a (insert b U)->(if c=a\/c=b then op d a b else c) ∈ insert (op d a b) U:=fun h=>phi_mem h
   by_cases ha:a ∈ U
   · by_cases hb:b ∈ U
     · have eS:insert a (insert b U)=U:=by rw[Finset.insert_eq_of_mem hb,Finset.insert_eq_of_mem ha]
       refine⟨x+2,fun c=>if c=a then x+2 else if c=b then x+1 else f c,by rw[eS];omega,?_,?_⟩
       · intro c hcS
         rw[eS]at hcS
         have:=hfx c (by simp[hcS])
         dsimp only;split_ifs<;>omega
       · intro c1 h1 c2 h2 h12 hh
         have k1:=h1;have k2:=h2;rw[eS]at h1 h2;have f1:=hfx c1 (by simp[h1]);have f2:=hfx c2 (by simp[h2])
         by_cases q1:c1=a
         · have q2:c2≠a:=fun e=>h12 (q1.trans e.symm)
           simp only[q1,q2,if_true,if_false];split_ifs<;>omega
         · by_cases q2:c2=a
           · simp only[q1,q2,if_true,if_false];split_ifs<;>omega
           · by_cases q3:c1=b
             · have q4:c2≠b:=fun e=>h12 (q3.trans e.symm)
               simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (Ne.symm hab)];omega
             · by_cases q4:c2=b
               · simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (Ne.symm hab)];omega
               · simp only[q1,q2,q3,q4,if_false]
                 have:=ht_bi hab he2 hl k1 k2 (fun e=>absurd e q1) (fun e=>absurd e q3) (fun e=>absurd e q2) (fun e=>absurd e q4) hh
                 simp only[q1,q2,q3,q4,or_self,if_false]at this;exact hc c1 (by simp[h1]) c2 (by simp[h2]) h12 this
     · have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp[ha])
       refine⟨x+1,fun c=>if c=a then x+1 else f (if c=a\/c=b then op d a b else c),?_,?_,?_⟩
       · rw[eS,Finset.card_insert_of_notMem hb];omega
       · intro c hcS
         have:=hfx _ (mem hcS)
         dsimp only;by_cases hca:c=a
         · simp[hca]
         · simp only[hca,if_false,false_or]at this ⊢;omega
       · intro c1 h1 c2 h2 h12 hh
         have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
         by_cases q1:c1=a
         · have q2:c2≠a:=fun e=>h12 (q1.trans e.symm)
           simp only[q1,q2,if_true,if_false,false_or]at f2 ⊢;omega
         · by_cases q2:c2=a
           · simp only[q1,q2,if_true,if_false,false_or]at f1 ⊢;omega
           · have:=ht_bi hab he2 hl h1 h2 (fun e=>absurd e q1) (fun _=>hb) (fun e=>absurd e q2) (fun _=>hb) hh
             simp only[q1,q2,if_false,false_or]at this f1 f2 ⊢
             refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this
             have h1':c1=b\/c1 ∈ U:=by simp at h1;tauto
             have h2':c2=b\/c2 ∈ U:=by simp at h2;tauto
             split_ifs with p q q
             · exact absurd (p.trans q.symm) h12
             · intro e;exact hf (e ▸ h2'.resolve_left q)
             · intro e;exact hf (e ▸ h1'.resolve_left p)
             · exact h12
   · by_cases hb:b ∈ U
     · have eS:insert a (insert b U)=insert a U:=by rw[Finset.insert_eq_of_mem hb]
       refine⟨x+1,fun c=>if c=b then x+1 else f (if c=a\/c=b then op d a b else c),?_,?_,?_⟩
       · rw[eS,Finset.card_insert_of_notMem ha];omega
       · intro c hcS
         have:=hfx _ (mem hcS)
         dsimp only;by_cases hca:c=b
         · simp[hca]
         · simp only[hca,if_false,or_false]at this ⊢;omega
       · intro c1 h1 c2 h2 h12 hh
         have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
         by_cases q1:c1=b
         · have q2:c2≠b:=fun e=>h12 (q1.trans e.symm)
           simp only[q1,q2,if_true,if_false,or_false]at f2 ⊢;omega
         · by_cases q2:c2=b
           · simp only[q1,q2,if_true,if_false,or_false]at f1 ⊢;omega
           · have:=ht_bi hab he2 hl h1 h2 (fun _=>ha) (fun e=>absurd e q1) (fun _=>ha) (fun e=>absurd e q2) hh
             simp only[q1,q2,if_false,or_false]at this f1 f2 ⊢
             refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this
             have h1':c1=a\/c1 ∈ U:=by simp at h1;tauto
             have h2':c2=a\/c2 ∈ U:=by simp at h2;tauto
             split_ifs with p q q
             · exact absurd (p.trans q.symm) h12
             · intro e;exact hf (e ▸ h2'.resolve_left q)
             · intro e;exact hf (e ▸ h1'.resolve_left p)
             · exact h12
     · refine⟨x,fun c=>f (if c=a\/c=b then op d a b else c),?_,fun c hcS=>hfx _ (mem hcS),?_⟩
       · rw[Finset.card_insert_of_notMem (by simp[hab,ha]),Finset.card_insert_of_notMem hb];omega
       · intro c1 h1 c2 h2 h12 hh
         by_cases hab':(c1=a\/c1=b)/\(c2=a\/c2=b)
         · exfalso
           have:Ht N m T e (insert a (insert b U)) a b:=by
             rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
             · exact absurd rfl h12
             · exact hh
             · exact hh.symm
             · exact absurd rfl h12
           exact ht_merge hab he2 hl ha hb this
         · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
             (ht_bi hab he2 hl h1 h2 (fun _=>ha) (fun _=>hb) (fun _=>ha) (fun _=>hb) hh)
end chrom
structure W where
 s:Nat
 a:Nat
 b:Nat
 c:Nat
 r:Nat
structure X where
 w:W
 s:Nat
 q:Nat
 u:Nat
structure Cm where
 a:List Nat
 b:List Nat
def NN:Nat:=885
def AA:Nat:=0xfffffdfffffbefffffdfffffbdfffffbfffff7bfffff7dfffff7df77ffffdefbbeefbfffdad6aafff6fff5b557ffafff7ffb5b55ffeadffeb5ffedffedaad7ffadafff7ffadaabffd7ffbffdb6fff0000000000000000000000000000000000000000000000000000000000000000
def HX:Nat:=0x2529550009000a4aa80050008004a4aa001520014a00120012552800525000800525540028004002490000000000000000000000000000000000000000000000000000000000000000000
def HY:Nat:=0x100000200000410000020000042000004000008400000820000082088000021044110400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def st (n:Nat) (f:Nat->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f m) (Nat.succ n)
def sp (d:Bool) (l s:Nat):Nat :=
 Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive:=fun _=>Nat) (Nat.land s l) l d)
def cov (d:Bool) (l:Nat) (v:List W):Nat :=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ ih=>Nat.lor (sp d l w.s) ih) v
def twice (d:Bool) (l:Nat) (v:List W):Nat :=
 List.rec (motive:=fun _=>Nat) 0 (fun w t ih=>Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e:Nat):Bool:=(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f:Nat) (m:List Nat):Bool:=(List.rec (motive:=fun _=>Bool) (false) (fun e _ ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) (hit f e))) (m))
def flag (d:Bool) (l o:Nat) (w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d:Bool) (l o:Nat) (v:List W):List Nat->Bool :=
 List.rec (motive:=fun _=>List Nat->Bool) (fun _=>false)
   (fun w _ ih m=>(Bool.rec (motive:=fun _=>Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y:List Nat):List Nat:=List.rec (motive:=fun _=>List Nat) y (fun e _ ih=>e :: ih) x
def join (k:List Cm->Bool) (f:Nat) (cs:List Cm):List Nat->List Nat->List Cm->Bool :=
 List.rec (motive:=fun _=>List Nat->List Nat->List Cm->Bool) (fun S O R=>k (⟨S,O⟩ :: R))
   (fun c _ ih S O R=>Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
     (Bool.rec (motive:=fun _=>Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o:Nat) (v:List W):List Cm->Bool :=
 List.rec (motive:=fun _=>List Cm->Bool) (fun _=>false)
   (fun w _ ih cs=>(fun f=>join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m:List Nat):Bool:=List.rec (motive:=fun _=>Bool) false (fun f t ih=>Bool.rec (motive:=fun _=>Bool) ih true (hits f t)) m
def rmF (f:Nat) (m:List Nat):List Nat :=
 List.rec (motive:=fun _=>List Nat) [] (fun e t ih=>Bool.rec (motive:=fun _=>List Nat) (e :: ih) t (hit f e)) m
def star (m:List Nat):Bool:=List.rec (motive:=fun _=>Bool) true (fun f t ih=>Bool.rec (motive:=fun _=>Bool) ih
 (Bool.rec (motive:=fun _=>Bool) true (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o:Nat) (v:List W):(List Nat->Bool)->Bool :=
 List.rec (motive:=fun _=>(List Nat->Bool)->Bool) (fun k=>k []) (fun w _ ih k=>(fun f=>ih (fun r=>k (f :: r))) (flag false l o w)) v
def mkX (d:Bool) (l o:Nat) (v:List W):List X :=
 List.rec (motive:=fun _=>List X) [] (fun w _ ih=>⟨w,w.s,Nat.shiftRight w.s NN,Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y:Nat) (v:List W):(List W->Bool)->Bool :=
 List.rec (motive:=fun _=>(List W->Bool)->Bool) (fun h=>h []) (fun w _ ih h=>Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (fun r=>h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o:W) (v:List W):(List W->Bool)->Bool :=
 List.rec (motive:=fun _=>(List W->Bool)->Bool) (fun h=>h [o]) (fun w t ih h=>Bool.rec (motive:=fun _=>Bool) (ih (fun r=>h (w :: r))) (Bool.rec (motive:=fun _=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f:Nat->List W->Bool) (g:Nat) (mk:(List W->Bool)->Bool) (z:Nat):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (st z (fun z=>mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y:Nat) (v:List W) (h:List W->Bool):Bool :=
 (st (s) (fun s=>(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) ((st (x) (fun x1=>(st (y) (fun y1=>(st (Nat.lor x y) (fun w=>ins ⟨s,x1,y1,w,0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c:((List W->Bool)->Bool)->Nat->Bool) (e n z x y a c':Nat) (oa oc:Bool) (mk:(List W->Bool)->Bool):Bool :=
 (Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) ((Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (c (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) (c (fun h=>mk (fun r=>rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) ((Bool.rec (motive:=fun _=>Bool) (false) (c (fun h=>mk (fun r=>rm a c' r h)) z) (oc))) (oa))))
def mid (f:Nat->List W->Bool) (m g e n z:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 (Bool.rec (motive:=fun _=>Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z=>kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (da dc s x y:Nat):Bool :=
 (Bool.rec (motive:=fun _=>Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (da dc s x y:Nat):Bool :=
 (Bool.rec (motive:=fun _=>Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (da dc s x y:Nat):Bool:=h a c da dc s x y
def pair (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a s q u=>X.rec (motive:=fun _=>Bool) (fun c s' q' u'=>(Bool.rec (motive:=fun _=>Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p:X->Bool) (xs:List X):Bool:=(List.rec (motive:=fun _=>Bool) (false) (fun c _ jh=>(Bool.rec (motive:=fun _=>Bool) (jh) (true) (p c))) (xs))
def pairs (h:X->X->Bool) (xs:List X):Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a r ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q:Nat) (h:X->X->Bool) (xs:List X):Bool :=
 scan (fun a=>(Bool.rec (motive:=fun _=>Bool) (false) (scan (fun c=>(Bool.rec (motive:=fun _=>Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q':Nat) (h:X->X->Bool) (xs:List X):Bool :=
 scan (fun a=>(Bool.rec (motive:=fun _=>Bool) (false) (scan (fun c=>(Bool.rec (motive:=fun _=>Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs:List X):List X:=List.rec (motive:=fun _=>List X) [] (fun a _ ih=>Bool.rec (motive:=fun _=>List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs:List X):List X:=List.rec (motive:=fun _=>List X) [] (fun a _ ih=>Bool.rec (motive:=fun _=>List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h:X->X->Bool) (xs:List X):Bool :=
 Bool.rec (motive:=fun _=>Bool) (scan (fun a=>scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h:X->X->Bool) (xs:List X):Bool:=pairs h (fs xs)
def nots (f:Nat->Nat->List W->Bool) (m g e n z q:Nat) (v r:List W):Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a _ ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) ((Bool.rec (motive:=fun _=>Bool) ((st (Nat.xor a.s m) (fun s=>(st (Nat.sub z a.c) (fun z=>ins ⟨s,a.b,a.a,a.c,0⟩ v (fun v=>(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t:Nat):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun _ _=>true) t
def wst (d:Bool) (l:Nat) (v:List W):Nat:=Nat.xor l (twice d l v)
def node (f:Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (fun h=>(fun xs=>Bool.rec (motive:=fun _=>Bool) (go (pair (f0 h)) xs)
   (Bool.rec (motive:=fun _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
   (mkX d l (wst d l v) v))
 (mid f m g e (Nat.pred n) z v)
def prd (t:Nat) (h:Nat->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun s _=>h s) t
def cv (d:Bool) (l:Nat) (v:List W) (b:Bool):Bool :=
 Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d:Bool) (l e:Nat) (v:List W) (F:Nat->Bool):Bool :=
 (fun n=>Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (F 0) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
     (Nat.beq (Nat.succ n) e))
   (Bool.rec (motive:=fun _=>Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F:Nat->Nat->Nat->List W->Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool :=
 (fun n=>Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>nots (fun q z v=>cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
         node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
         m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
       (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
     m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
   (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
       (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t:Bool):(Bool.rec (motive:=fun _=>Bool) e t c:Bool)=bif c then t else e:=by cases c<;>rfl
lemma st_eq (n:ℕ) (f:ℕ->Bool):st n f=f n:=by cases n<;>rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma nsr (a b:ℕ):Nat.shiftRight a b=a>>>b:=rfl
lemma sp_bit (d:Bool) (l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&sepb NN d s i):=by
 cases d<;>simp[sp,sepb,nl,nx,nsr,Nat.testBit_shiftRight] <;>
   cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma cov_bit (d:Bool) (l i:ℕ) (v:List W):(cov d l v).testBit i=true<->∃ w ∈ v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp[cov]
 | cons w v ih =>
   change (Nat.lor (sp d l w.s) (cov d l v)).testBit i=true<->_;simp[no,ih]
lemma twice_bit (d:Bool) (l i:ℕ) (v:List W) (h:(twice d l v).testBit i=false) :
   v.Pairwise (fun w w'=>¬ ((sp d l w.s).testBit i=true/\(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>simp
 | cons w v ih =>
   change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i=false at h;simp only[no,nl,tBO,tBA,Bool.or_eq_false_iff]at h
   refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1,h2⟩=>?_,ih h.2⟩
   have:=(cov_bit d l i v).2 ⟨w',hw',h2⟩
   simp[h1,this]at h
def Rep (v:List W) (S:Finset ℕ):Prop:=(v.map W.s).Nodup/\(v.map W.s).toFinset=S
lemma Rep.mem {v:List W} {S:Finset ℕ} (h:Rep v S) {x:ℕ}:x ∈ S<->∃ w ∈ v,w.s=x:=by
 rw[← h.2];simp
lemma Rep.inj {v:List W} {S:Finset ℕ} (h:Rep v S) {w w':W} (hw:w ∈ v) (hw':w' ∈ v) (e:w.s=w'.s):w=w' :=
 List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v:List W} {S:Finset ℕ} (h:Rep v S):S.card=v.length:=by
 rw[← h.2,List.toFinset_card_of_nodup h.1,lLM]
lemma uq_of {d:Bool} {l i:ℕ} {v:List W} {S:Finset ℕ} (h:Rep v S) {w:W} (hw:w ∈ v)
   (hu:(Nat.land (sp d l w.s) (wst d l v)).testBit i=true):l.testBit i=true/\Uq NN d S w.s i:=by
 simp only[nl,wst,nx,tBA,tBX,bAT,sp_bit]at hu;obtain⟨⟨hl,hs⟩,ht⟩:=hu;have ht:(twice d l v).testBit i=false:=by simpa[hl] using ht
 refine⟨hl,hs,fun c hc hne=>?_⟩
 obtain⟨w',hw',rfl⟩:=h.mem.1 hc;have hp:=twice_bit d l i v ht
 haveI:Std.Symm (fun w w':W=>¬ ((sp d l w.s).testBit i=true/\(sp d l w'.s).testBit i=true)) :=
   ⟨fun a b h h'=>h h'.symm⟩
 have:=hp.forall hw hw' (fun e=>hne (by rw[e]))
 simp only[sp_bit,hl,hs,Bool.true_and,true_and]at this;simpa using this
def segsX:List (ℕ × ℕ):=[(255,268),(268,271),(271,274),(274,277),(277,290),(290,303),(303,305),(305,318),(318,320),(320,322),(322,324),(324,326),(326,329),(329,332),(332,334),(334,347),(347,360),(360,362),(362,365),(365,368),(368,370),(370,383),(383,385),(385,388),(388,390),(390,392),(392,394),(394,397),(397,400),(400,413),(413,416),(416,429),(429,431),(431,434),(434,436),(436,449),(449,452),(452,454),(454,456),(456,469),(469,471),(471,473),(473,475),(475,478),(478,481),(481,483),(483,486),(486,499),(499,512),(512,514),(514,527),(527,529),(529,531),(531,533),(533,535),(535,538),(538,541),(541,543),(543,556),(556,559),(559,572),(572,574),(574,576),(576,578),(578,580),(580,583),(583,585),(585,588),(588,590),(590,593)]
def segsY:List (ℕ × ℕ):=[(593,610),(610,616),(616,620),(620,626),(626,630),(630,636),(636,641),(641,663),(663,667),(667,673),(673,679),(679,701),(701,707),(707,730),(730,735),(735,758),(758,781),(781,786),(786,809),(809,832),(832,838),(838,861),(861,884)]
def segOk (s:ℕ × ℕ):Bool:=decide (s.1 < s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) &&
 !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok:segsX.all segOk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok:segsY.all segOk=true:=by decide +kernel
def bitsOf (L:List (ℕ × ℕ)):ℕ:=L.foldr (fun s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq:HX=bitsOf segsX:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq:HY=bitsOf segsY:=by decide +kernel
lemma bitsOf_bit {L:List (ℕ × ℕ)} {h:ℕ} (hh:(bitsOf L).testBit h=true):∃ s ∈ L,s.2=h:=by
 induction L with
 | nil=>simp[bitsOf]at hh
 | cons s L ih =>
   change (2 ^ s.2|||bitsOf L).testBit h=true at hh;rw[tBO,Nat.testBit_two_pow,bOT]at hh
   rcases hh with hh|hh
   · exact⟨s,by simp,by simpa using hh⟩
   · obtain⟨s',hs',e⟩:=ih hh;exact⟨s',by simp[hs'],e⟩
lemma carry {u A p h:ℕ} (hp:p < h) (hA:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p) (hAh:A.testBit h=false)
   (huh:u.testBit h=false) (hup:u.testBit p=false) (hs:(u+A).testBit h=true) :
   ∃ i,p < i/\i < h/\u.testBit i=true:=by
 by_contra hno
 push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
   apply Nat.eq_of_testBit_eq;intro i;simp only[Nat.testBit_mod_two_pow]
   by_cases h1:i < p
   · simp[h1,show i < h by omega]
   · by_cases h2:i < h
     · rcases Nat.lt_or_ge p i with h3|h3
       · simp[h1,hno i h3 h2]
       · obtain rfl:i=p:=by omega
         simp[hup]
     · simp[h1,h2]
 have l1:=Nat.mod_lt u (Nat.two_pow_pos p);have l2:=Nat.mod_lt A (Nat.two_pow_pos p);have hlt:u % 2 ^ h+A % 2 ^ h < 2 ^ h:=by rw[e1];have:=Nat.pow_succ 2 p;omega
 have e2:(u+A).testBit h=(u / 2 ^ h+A / 2 ^ h).testBit 0:=by
   have:u+A=2 ^ h*(u / 2 ^ h+A / 2 ^ h)+(u % 2 ^ h+A % 2 ^ h):=by
     have a1:=Nat.div_add_mod u (2 ^ h);have a2:=Nat.div_add_mod A (2 ^ h);rw[Nat.mul_add];omega
   rw[this,Nat.testBit_two_pow_mul_add _ hlt];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw[← huh,Nat.testBit_div_two_pow];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw[← hAh,Nat.testBit_div_two_pow];simp
 rw[e2]at hs;simp[Nat.testBit_zero]at hs b1 b2;omega
def Same (L:List (ℕ × ℕ)) (i j:ℕ):Prop:=∃ s ∈ L,s.1 < i/\i < s.2/\s.1 < j/\j < s.2
def Good (l s:ℕ):Prop:=(∀ i j,Same segsX i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) /\
 (∀ i j,Same segsY i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma flag_seg {L:List (ℕ × ℕ)} (hL:L.all segOk=true) {u:ℕ} (hu:∀ i,u.testBit i=true->AA.testBit i=true)
   {s:ℕ × ℕ} (hs:s ∈ L) (hb:(u+AA).testBit s.2=true):∃ i,s.1 < i/\i < s.2/\u.testBit i=true:=by
 have h:=lAE.1 hL s hs;simp only[segOk,bAT,decide_eq_true_eq,Bool.not_eq_true']at h
 refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=hu _ (by simpa using hc);rw[h.2]at this;simp at this
 · by_contra hc;have:=hu _ (by simpa using hc);rw[h.1.2]at this;simp at this
lemma hit_spec {f e:ℕ} (h:hit f e=true) :
   (∃ s ∈ segsX,f.testBit s.2=true/\e.testBit s.2=true)/\(∃ s ∈ segsY,f.testBit s.2=true/\e.testBit s.2=true):=by
 have aux:∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃ i,f.testBit i=true/\e.testBit i=true/\H.testBit i=true:=by
   intro H hH;have hne:(f&&&e&&&H)≠0:=fun h0=>by rw[nl,nl,h0]at hH;simp at hH
   obtain⟨i,hi⟩:=Nat.exists_testBit_of_ne_zero hne;simp at hi;exact⟨i,hi.1.1,hi.1.2,hi.2⟩
 simp only[hit,bR]at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw[h1]at h;simp only[cond_true,Bool.false_eq_true]at h
 | false =>
   cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
   | true=>rw[h1,h2]at h;simp only[cond_true,cond_false,Bool.false_eq_true]at h
   | false =>
     obtain⟨i,a1,a2,a3⟩:=aux _ h1;obtain⟨j,b1,b2,b3⟩:=aux _ h2;rw[HX_eq]at a3;rw[HY_eq]at b3;obtain⟨s,hs,rfl⟩:=bitsOf_bit a3;obtain⟨s',hs',rfl⟩:=bitsOf_bit b3;exact⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma hits_false {f:ℕ} {m:List ℕ} (h:∀ e ∈ m,hit f e=false):hits f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>
   change (Bool.rec (motive:=fun _=>Bool) (hits f m) true (hit f e):Bool)=false;rw[bR,h e (by simp),ih (fun x hx=>h x (by simp[hx]))];rfl
lemma rect_false {d:Bool} {l o:ℕ} {v:List W}:∀ {m:List ℕ},v.Pairwise (fun a b=>hit (flag d l o b) (flag d l o a)=false) ->
   (∀ w ∈ v,∀ e ∈ m,hit (flag d l o w) e=false)->rect d l o v m=false:=by
 induction v with
 | nil=>intros;rfl
 | cons w v ih =>
   intro m hp hm;change (Bool.rec (motive:=fun _=>Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m):Bool)=false;rw[List.pairwise_cons]at hp;rw[bR,hits_false (hm w (by simp)),ih hp.2];· rfl
   intro w' hw' e he;simp at he
   rcases he with rfl|he
   · exact hp.1 w' hw'
   · exact hm w' (by simp[hw']) e he
lemma Live.pos {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):0 < S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ) (f:ℕ->ℕ):ℕ:=∑ j ∈ Finset.range n,f j*2 ^ (5*j)
lemma pk_succ (n:ℕ) (f:ℕ->ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by
 rw[pk,Finset.sum_range_succ,← pk];ring
lemma pk_lt {n:ℕ} {f:ℕ->ℕ} (h:∀ j < n,f j < 32):pk n f < 2 ^ (5*n):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
   have:=ih (fun j hj=>h j (by omega))
   have h2:=h n (by omega);rw[pk_succ,show 5*(n+1)=5*n+5 by ring,pow_add]
   have:2 ^ (5*n)*f n ≤ 2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega)
   omega
lemma pk_add (n:ℕ) (f g:ℕ->ℕ):pk n f+pk n g=pk n (fun j=>f j+g j):=by
 simp[pk,← Finset.sum_add_distrib,add_mul]
lemma pk_congr {n:ℕ} {f g:ℕ->ℕ} (h:∀ j < n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl fun j hj=>by rw[h j (by simpa using hj)]
lemma pk_sub {n:ℕ} {f g:ℕ->ℕ} (h:∀ j < n,g j ≤ f j):pk n f - pk n g=pk n (fun j=>f j - g j):=by
 have:pk n (fun j=>f j - g j)+pk n g=pk n f:=by
   rw[pk_add];exact pk_congr fun j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma pk_guard {n:ℕ} {f:ℕ->ℕ} (h:∀ j < n,16 ≤ f j/\f j < 32) :
   pk n f&&&pk n (fun _=>16)=pk n (fun _=>16):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
   have ih:=ih (fun j hj=>h j (by omega));have h1:pk n f < 2 ^ (5*n):=pk_lt fun j hj=>(h j (by omega)).2;have h2:pk n (fun _=>16) < 2 ^ (5*n):=pk_lt fun _ _=>by omega
   have h3:f n&&&16=16:=by
     obtain⟨a,b⟩:=h n (by omega)
     generalize f n=x at *
     interval_cases x<;>rfl
   rw[pk_succ,pk_succ];apply Nat.eq_of_testBit_eq;intro i;rw[tBA,Nat.testBit_two_pow_mul_add _ h1,Nat.testBit_two_pow_mul_add _ h2]
   split_ifs with hi
   · rw[← tBA,ih]
   · rw[← tBA,h3]
def isPk (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0/\i / 5 < n
lemma pk_of {n:ℕ}:∀ {x:ℕ},isPk n x->x=pk n (fun j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero =>
   intro x h;simp only[pk,Finset.range_zero,Finset.sum_empty];apply Nat.eq_of_testBit_eq;intro i
   by_contra hc
   have:=h i (by simpa using hc);omega
 | succ n ih =>
   intro x h;have hm:isPk n (x % 2 ^ (5*n)):=by
     intro i hi;simp only[Nat.testBit_mod_two_pow,bAT,decide_eq_true_eq]at hi;exact⟨(h i hi.2).1,by omega⟩
   have e:=ih hm;have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
     apply Nat.eq_of_testBit_eq;intro i;rw[Nat.testBit_div_two_pow]
     cases i with
     | zero=>cases hb:x.testBit (5*n)<;>simp[hb]
     | succ i =>
       have e1:x.testBit (i+1+5*n)=false:=by
         by_contra hc
         have:=h _ (by simpa using hc);omega
       rw[e1]
       cases x.testBit (5*n)<;>simp[Nat.testBit_succ]
   rw[pk_succ,← hd];have e2:pk n (fun j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
     conv_rhs=>rw[e]
     refine pk_congr fun j hj=>?_
     rw[Nat.testBit_mod_two_pow];simp[show 5*j < 5*n by omega]
   rw[e2];exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y:ℕ} (hx:isPk n x):isPk n (x&&&y):=fun i hi=>hx i (by simp at hi;exact hi.1)
lemma isPk_or {n x y:ℕ} (hx:isPk n x) (hy:isPk n y):isPk n (x|||y):=fun i hi=>by
 simp at hi;exact hi.elim (hx i) (hy i)
def fl (w:W) (j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma fl_le (w:W) (j:ℕ):fl w j ≤ 1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W) (j:ℕ):ℕ:=(v.map (fun w=>fl w j)).sum
lemma cnt_cons (w:W) (v:List W) (j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma cnt_perm {v v':List W} (h:v.Perm v') (j:ℕ):cnt v j=cnt v' j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:isPk P.length w.a
 pb:isPk P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j < P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀ j < P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:List ℕ} {w:W} (h:WOk P w):isPk P.length w.c:=by rw[h.ec];exact isPk_or h.pa h.pb
lemma WOk.cst {P:List ℕ} {w:W} (h:WOk P w) {j:ℕ} (hj:j < P.length) (hf:w.c.testBit (5*j)=true) :
   Cst (P.getD j 0) w.s:=by
 rw[h.ec,tBO,bOT]at hf;exact hf.elim (fun h1=>Or.inl (h.ca j hj h1)) (fun h1=>Or.inr (h.cb j hj h1))
def Cl (P:List ℕ) (T k:ℕ) (b:ℕ->ℕ) (S:Finset ℕ):Prop:=∀ j < P.length,∀ q,q+b j < k ->
 ¬ Sol Z0 (P.getD j 0) (T&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P:List ℕ) (T l k z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 wok:∀ w ∈ v,WOk P w
 good:∀ w ∈ v,Good l w.s
 bud:∃ b:ℕ->ℕ,(∀ j < P.length,b j ≤ 15)/\Cl P T k b S/\z=pk P.length (fun j=>16+b j - cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀ i,l.testBit i=true->Lg NN m T i/\AA.testBit i=true
 hP:∀ j < P.length,P.getD j 0&&&m=P.getD j 0/\T&&&P.getD j 0≠0/\T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (fun _=>16)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma cnt_le {k k' t:ℕ} {v:List W} {S:Finset ℕ} {b:ℕ->ℕ} (hr:Rep v S) (hw:∀ w ∈ v,WOk P w)
   (hc:Cl P T k b S) (hm:Min R m T k' t S) (hk:k' ≤ k):∀ j < P.length,cnt v j ≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,hq,hs⟩:=hm.const p1 p2 p3;have hqb:¬ q+b j < k:=fun h=>hc j hj q h hs
 have:cnt v j ≤ (S.filter (Cst (P.getD j 0))).card:=by
   have e:cnt v j=(v.filter (fun w=>w.c.testBit (5*j))).length:=by
     clear hr hw
     induction v with
     | nil=>rfl
     | cons w v ih =>
       rw[cnt_cons,ih,List.filter_cons,fl]
       cases w.c.testBit (5*j)<;>simp;omega
   rw[e,← lLM W.s,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))];apply Finset.card_le_card;intro x hx;simp only[lMT,lMM,lMF]at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma guard_ok {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hr:StOk P T l k z v S) (hm:Min R m T k' t S) (hk:k' ≤ k) :
   Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=hr.bud;have hle:=cnt_le X hr.rep hr.wok hc hm hk;rw[nl,hz,X.hg,pk_guard];· simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma child_sound {f:ℕ->List W->Bool} {z t k k':ℕ} {r:List W} {S:Finset ℕ}
   {mk:(List W->Bool)->Bool} (hmk:∀ h,mk h=h r)
   (hr:StOk P T l k z r S) (hm:Min R m T k' t S) (hk:k' ≤ k) (h:child f g mk z=false):f z r=false:=by
 simp only[child,bR,st_eq,guard_ok X hr hm hk,cond_true,hmk]at h;exact h
end sound
lemma rm_eq (x y:ℕ) (v:List W):∀ h,rm x y v h=h (v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
   intro h;change (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (rm x y v (fun r=>h (w :: r)))
     (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x):Bool)=_
   rw[bR,bR,ih,ih,List.filter_cons]
   cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>simp
lemma ins_spec (o:W) (v:List W) (hv:∀ w ∈ v,w.s≠o.s):∃ r:List W,r.Perm (o :: v)/\∀ h,ins o v h=h r:=by
 induction v with
 | nil=>exact⟨[o],List.Perm.refl _,fun h=>rfl⟩
 | cons w v ih =>
   obtain⟨r,hp,hr⟩:=ih fun w' hw'=>hv w' (by simp[hw']);have e:∀ h,ins o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r=>h (w :: r)):=by
     intro h;change (Bool.rec (motive:=fun _=>Bool) (ins o v (fun r=>h (w :: r)))
       (Bool.rec (motive:=fun _=>Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):Bool)=_
     rw[bR,bR]
   cases hb:Nat.ble w.s o.s with
   | true =>
     refine⟨o :: w :: v,List.Perm.refl _,fun h=>?_⟩
     have:Nat.beq o.s w.s=false:=Bool.eq_false_iff.2 fun h=>hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
     rw[e,hb,this];rfl
   | false =>
     refine⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),fun h=>?_⟩
     rw[e,hb,hr];rfl
lemma filter_perm {v:List W} (hv:(v.map W.s).Nodup) {a:W} (ha:a ∈ v) :
   (a :: v.filter (fun w=>!Nat.beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at ha
 | cons w v ih =>
   simp only[List.map_cons,List.nodup_cons,lMM,not_exists,not_and]at hv;have hne:∀ x y:ℕ,x≠y->Nat.beq x y=false:=fun x y h=>Bool.eq_false_iff.2 fun h'=>h (Nat.eq_of_beq_eq_true h');simp only[lMC]at ha
   rcases ha with rfl|ha
   · have:v.filter (fun w=>!Nat.beq w.s a.s)=v:=by
       rw[List.filter_eq_self];intro w' hw';rw[hne _ _ (hv.1 w' hw')];rfl
     rw[List.filter_cons,this];simp
   · rw[List.filter_cons,hne w.s a.s (fun e=>hv.1 a ha e.symm)]
     simp only[Bool.not_false,if_true];exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v:List W} {x y:ℕ}:v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s y)) =
   (v.filter (fun w=>!Nat.beq w.s x)).filter (fun w=>!Nat.beq w.s y):=by
 rw[List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma filter1 {v:List W} {x:ℕ}:v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (fun w=>!Nat.beq w.s x):=by
 congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) (j:ℕ) :
   cnt r j+(bif ka then 0 else fl a j)+(bif kc then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=cnt_perm h j;simp only[cnt_cons]at this;simp;omega
 | tf h=>have:=cnt_perm h j;simp only[cnt_cons]at this;simp;omega
 | ft h=>have:=cnt_perm h j;simp only[cnt_cons]at this;simp;omega
 | tt h=>have:=cnt_perm h j;simp only[cnt_cons]at this;simp;omega
lemma Shape.mem {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) {w:W} (hw:w ∈ r):w=o\/w ∈ v:=by
 have:w ∈ o :: v:=by
   cases h with
   | ff h=>exact h.subset (by simp[hw])
   | tf h=>exact h.subset (by simp[hw])
   | ft h=>exact h.subset (by simp[hw])
   | tt h=>exact h.subset (by simp[hw])
 simpa using this
lemma Shape.len {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) :
   r.length+(bif ka then 0 else 1)+(bif kc then 0 else 1)=v.length+1:=by
 cases h with
 | ff h=>have:=h.length_eq;simp at this ⊢;omega
 | tf h=>have:=h.length_eq;simp at this ⊢;omega
 | ft h=>have:=h.length_eq;simp at this ⊢;omega
 | tt h=>have:=h.length_eq;simp at this ⊢;omega
lemma Shape.rep {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) {S S':Finset ℕ} (hr:Rep v S)
   (ha:a ∈ v) (hc:c ∈ v) (hac:a.s≠c.s) (ho:o.s ∉ S)
   (hS:∀ x,x ∈ S'<->x=o.s\/(x ∈ S/\(x=a.s->ka=true)/\(x=c.s->kc=true))):Rep r S':=by
 have hov:((o :: v).map W.s).Nodup:=by
   simp only[List.map_cons,List.nodup_cons]
   refine⟨fun hm=>ho ?_,hr.1⟩
   rw[← hr.2];simpa using hm
 have hvS:∀ x,x ∈ v.map W.s<->x ∈ S:=fun x=>by rw[← hr.2];simp
 have hm:∀ x,x ∈ (o :: v).map W.s<->x=o.s\/x ∈ S:=fun x=>by simp only[List.map_cons,lMC,hvS]
 have haS:=(hvS a.s).1 (List.mem_map_of_mem ha);have hcS:=(hvS c.s).1 (List.mem_map_of_mem hc);have hao:a.s≠o.s:=fun e=>ho (e ▸ haS);have hco:c.s≠o.s:=fun e=>ho (e ▸ hcS)
 cases h with
 | ff h =>
   have hn:=(h.map W.s).nodup_iff.2 hov;simp only[List.map_cons,List.nodup_cons,lMC,not_or]at hn
   refine⟨hn.2.2,Finset.ext fun x=>?_⟩
   have hx:=(h.map W.s).mem_iff (a:=x);rw[hm]at hx;simp only[List.map_cons,lMC]at hx;rw[lMT,hS]
   constructor
   · intro h1
     have n1:x≠a.s:=fun e=>hn.1.2 (e ▸ h1);have n2:x≠c.s:=fun e=>hn.2.1 (e ▸ h1)
     rcases hx.1 (Or.inr (Or.inr h1)) with e|e
     · exact Or.inl e
     · exact Or.inr ⟨e,fun e=>absurd e n1,fun e=>absurd e n2⟩
   · rintro (e|⟨e,f1,f2⟩)
     · rcases hx.2 (Or.inl e) with e'|e'|e'
       · exact absurd (e'.symm.trans e) hao
       · exact absurd (e'.symm.trans e) hco
       · exact e'
     · rcases hx.2 (Or.inr e) with e'|e'|e'
       · exact absurd (f1 e') (by simp)
       · exact absurd (f2 e') (by simp)
       · exact e'
 | tf h =>
   have hn:=(h.map W.s).nodup_iff.2 hov;simp only[List.map_cons,List.nodup_cons]at hn
   refine⟨hn.2,Finset.ext fun x=>?_⟩
   have hx:=(h.map W.s).mem_iff (a:=x);rw[hm]at hx;simp only[List.map_cons,lMC]at hx;rw[lMT,hS]
   constructor
   · intro h1
     have n2:x≠c.s:=fun e=>hn.1 (e ▸ h1)
     rcases hx.1 (Or.inr h1) with e|e
     · exact Or.inl e
     · exact Or.inr ⟨e,fun _=>rfl,fun e=>absurd e n2⟩
   · rintro (e|⟨e,f1,f2⟩)
     · exact (hx.2 (Or.inl e)).resolve_left fun e'=>hco (e'.symm.trans e)
     · exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f2 e'
 | ft h =>
   have hn:=(h.map W.s).nodup_iff.2 hov;simp only[List.map_cons,List.nodup_cons]at hn
   refine⟨hn.2,Finset.ext fun x=>?_⟩
   have hx:=(h.map W.s).mem_iff (a:=x);rw[hm]at hx;simp only[List.map_cons,lMC]at hx;rw[lMT,hS]
   constructor
   · intro h1
     have n2:x≠a.s:=fun e=>hn.1 (e ▸ h1)
     rcases hx.1 (Or.inr h1) with e|e
     · exact Or.inl e
     · exact Or.inr ⟨e,fun e=>absurd e n2,fun _=>rfl⟩
   · rintro (e|⟨e,f1,f2⟩)
     · exact (hx.2 (Or.inl e)).resolve_left fun e'=>hao (e'.symm.trans e)
     · exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 | tt h =>
   have hn:=(h.map W.s).nodup_iff.2 hov
   refine⟨hn,Finset.ext fun x=>?_⟩
   have hx:=(h.map W.s).mem_iff (a:=x);rw[hm]at hx;rw[lMT,hS,hx];simp
lemma shape_all {o a c:W} {v r:List W} (ho:∀ w ∈ v,w.s≠o.s) (hp:r.Perm (o :: v)) (hv:(v.map W.s).Nodup)
   (ha:a ∈ v) (hc:c ∈ v) (hac:a.s≠c.s) :
   Shape o a c v false false (r.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) /\
   Shape o a c v true false (r.filter (fun w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) /\
   Shape o a c v false true (r.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))/\Shape o a c v true true r:=by
 have hnd:(r.map W.s).Nodup:=by
   refine (hp.map W.s).nodup_iff.2 ?_
   simp only[List.map_cons,List.nodup_cons,lMM,not_exists,not_and];exact⟨fun w hw=>ho w hw,hv⟩
 have har:a ∈ r:=hp.symm.subset (by simp[ha]);have hcr:c ∈ r:=hp.symm.subset (by simp[hc])
 refine⟨.ff ?_,.tf ?_,.ft ?_,.tt hp⟩
 · rw[filter2]
   have h1:=filter_perm hnd har;have h2:c ∈ r.filter (fun w=>!Nat.beq w.s a.s):=by
     rw[lMF];refine⟨hcr,?_⟩;rw[Bool.eq_false_iff.2 fun h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
   exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
 · rw[filter1];exact (filter_perm hnd hcr).trans hp
 · rw[filter1];exact (filter_perm hnd har).trans hp
lemma cnt_two {v:List W} {a c:W} (ha:a ∈ v) (hc:c ∈ v) (hv:(v.map W.s).Nodup) (hac:a.s≠c.s) (j:ℕ) :
   fl a j+fl c j ≤ cnt v j:=by
 have h1:=cnt_perm (filter_perm hv ha) j;have h2:c ∈ v.filter (fun w=>!Nat.beq w.s a.s):=by
   rw[lMF];refine⟨hc,?_⟩;rw[Bool.eq_false_iff.2 fun h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
 have h3:=cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j;simp only[cnt_cons]at h1 h3;omega
lemma cnt_one {v:List W} {a:W} (ha:a ∈ v) (hv:(v.map W.s).Nodup) (j:ℕ):fl a j ≤ cnt v j:=by
 have h1:=cnt_perm (filter_perm hv ha) j;simp only[cnt_cons]at h1;omega
def opW (d:Bool) (a c:W):W:=bif d then ⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),0⟩
 else ⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),0⟩
lemma opW_s (d:Bool) (a c:W):(opW d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma opW_ok {P:List ℕ} {a c:W} (d:Bool) (ha:WOk P a) (hc:WOk P c):WOk P (opW d a c):=by
 cases d
 · refine⟨isPk_or ha.pa hc.pa,isPk_and ha.pb,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
   · have h:(a.a|||c.a).testBit (5*j)=true:=h
     rw[tBO,bOT]at h;rw[opW_s,and_op]
     rcases h with h|h
     · rw[ha.ca j hj h];simp[op]
     · rw[hc.ca j hj h];simp[op]
   · have h:(a.b&&&c.b).testBit (5*j)=true:=h
     rw[tBA,bAT]at h;rw[opW_s,and_op,ha.cb j hj h.1,hc.cb j hj h.2,op_self]
 · refine⟨isPk_and ha.pa,isPk_or ha.pb hc.pb,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
   · have h:(a.a&&&c.a).testBit (5*j)=true:=h
     rw[tBA,bAT]at h;rw[opW_s,and_op,ha.ca j hj h.1,hc.ca j hj h.2,op_self]
   · have h:(a.b|||c.b).testBit (5*j)=true:=h
     rw[tBO,bOT]at h;rw[opW_s,and_op]
     rcases h with h|h
     · rw[ha.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp[op]
     · rw[hc.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp[op]
lemma op_good {l x y:ℕ} (d:Bool) (hx:Good l x) (hy:Good l y):Good l (op d x y):=by
 refine⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
 · rw[op_bit,op_bit,hx.1 i j h h1 h2,hy.1 i j h h1 h2]
 · rw[op_bit,op_bit,hx.2 i j h h1 h2,hy.2 i j h h1 h2]
lemma fl_and {P:List ℕ} {a c:W} (ha:WOk P a):a.c&&&c.c=pk P.length (fun j=>fl a j*fl c j):=by
 rw[pk_of (isPk_and (y:=c.c) ha.pc)]
 refine pk_congr fun j _=>?_
 rw[tBA];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma fl_pk {P:List ℕ} {a:W} (ha:WOk P a):a.c=pk P.length (fl a):=pk_of ha.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma bi_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool}
   (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hb:Bi R d' a.s c.s S S')
   (hl:Live R m T k' t S') (ha:a ∈ v) (hc:c ∈ v) (hka:ka=decide (a.s ∈ S')) (hkc:kc=decide (c.s ∈ S'))
   (hsh:Shape (opW d' a c) a c v ka kc r) :
   StOk P T l k (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' /\
   Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:=by
 obtain⟨b,hb15,hcl,hz⟩:=hs.bud;have hle:=cnt_le X hs.rep hs.wok hcl hm (by omega);have hab:a.s≠c.s:=hb.1;have hfr:=hb.fresh hl hm.2;have hfS:(opW d' a c).s ∉ S:=by rw[opW_s];exact fun h=>hfr (sub_C _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc;have wo:=opW_ok d' wa wc;have hrep:Rep r S':=by
   refine hsh.rep hs.rep ha hc hab hfS fun x=>?_
   obtain⟨_,U,e1,e2,_⟩:=hb;rw[opW_s]at hfS ⊢;rw[e2,Finset.mem_insert]
   constructor
   · rintro (h|h)
     · exact Or.inl h
     · refine Or.inr ⟨by rw[e1];simp[h],?_,?_⟩
       · rintro rfl;rw[hka,e2];simp[h]
       · rintro rfl;rw[hkc,e2];simp[h]
   · rintro (h|⟨h,f1,f2⟩)
     · exact Or.inl h
     · rw[e1]at h;simp only[Finset.mem_insert]at h
       rcases h with h|h|h
       · have:=f1 h;rw[hka,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · have:=f2 h;rw[hkc,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · exact Or.inr h
 have hwok:∀ w ∈ r,WOk P w:=fun w hw=>(hsh.mem hw).elim (fun e=>e ▸ wo) (hs.wok w);have hgood:∀ w ∈ r,Good l w.s:=fun w hw=>by
   rcases hsh.mem hw with rfl|h
   · rw[opW_s];exact op_good _ (hs.good a ha) (hs.good c hc)
   · exact hs.good w h
 let b':ℕ->ℕ:=fun j=>b j - max (fl a j) (fl c j)
 have hcl':Cl P T k b' S':=by
   intro j hj q hq hsol;have hl1:=hle j hj;have h2:=cnt_two ha hc hs.rep.1 hab j;simp only[b']at hq
   by_cases hkill:a.c.testBit (5*j)=true\/c.c.testBit (5*j)=true
   · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
     have:1 ≤ max (fl a j) (fl c j):=by
       rcases hkill with h|h<;>simp[fl,h]
     have:=fl_le a j;have:=fl_le c j;omega
   · push Not at hkill
     refine hcl j hj (q+1) ?_ (hb.im hsol)
     have e1:fl a j=0:=by simp[fl,hkill.1]
     have e2:fl c j=0:=by simp[fl,hkill.2]
     rw[e1,e2]at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2;have hle':=cnt_le X hrep hwok hcl' hmin hk;have num:∀ j < P.length,1 ≤ 16+b j - cnt v j+fl a j*fl c j/\fl (opW d' a c) j ≤ 1 /\
     16 ≤ 16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j/\16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j < 32 /\
     16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
   intro j hj;have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_two ha hc hs.rep.1 hab j;have q4:=hb15 j hj;have q5:=hsh.cnt j;have q6:=fl_le a j;have q7:=fl_le c j;have q8:=fl_le (opW d' a c) j;simp only[b']at q2 ⊢
   generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
   interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1:z+(a.c&&&c.c) - (opW d' a c).c=pk P.length (fun j=>16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j):=by
   rw[hz,fl_and wa,fl_pk wo,pk_add,pk_sub];intro j hj;have:=num j hj;omega
 refine⟨⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩,?_⟩
 · have:=hb15 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     · simp[pk]
     · exact fl_pk wa
   have ec:(bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):=by
     cases kc
     · simp[pk]
     · exact fl_pk wc
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp[fl_le]
   have le2:∀ j,(bif kc then fl c j else 0) ≤ 1:=fun j=>by cases kc<;>simp[fl_le]
   rw[ea,ec,pk_sub,pk_sub]
   · exact pk_congr fun j hj=>(num j hj).2.2.2.2
   · intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   · intro j hj;have:=num j hj;have:=le1 j;omega
 · rw[e1,nl,X.hg,pk_guard];· simp
   intro j hj;have:=num j hj;omega
lemma drop_ok {k' t:ℕ} {v:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {i:ℕ} (hr:Rep v S)
   (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S')
   (ha:a ∈ v) (hk:a.s ∉ S')
   (hu:(Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i=true) :
   bif d' then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain⟨hli,u1,u2⟩:=uq_of hr ha hu;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;have hac:c.s≠a.s:=hb.1.symm;have hsub:=hb.sub.2.2 hw;rw[Finset.mem_insert]at hsub;have hg:sepb NN (pos' t) (op d' a.s c.s) i=true:=by
   rcases hsub with rfl|h
   · exact hs
   · have:=u2 w h (fun e=>hk (e ▸ hw))
     rw[this]at hs;simp at hs
 have hcn:=u2 c.s hb.sub.2.1 hac
 revert hg hcn u1
 unfold sepb;simp only[op_bit]
 cases pos' t<;>cases d'<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
   cases c.s.testBit (NN+i)<;>simp
end sound
def mkx (d:Bool) (l o:ℕ) (w:W):X:=⟨w,w.s,Nat.shiftRight w.s NN,Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d:Bool) (l o:ℕ) (v:List W):mkX d l o v=v.map (mkx d l o):=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change _ :: mkX d l o v=_;rw[ih];rfl
def modeF (n e:ℕ):(W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool)->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool :=
 bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f:ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X->X->Bool)->List X->Bool) :
   node f d l m g e n z v go=go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw[← mkX_eq];unfold node modeF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma modeF_false {n e:ℕ} {h:W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {a c:W} {da dc:ℕ} {s x y:ℕ}
   (hf:modeF n e h a c da dc s x y=false) (h0:¬ n ≤ e->da=0/\dc=0) (h1:¬ n+1 ≤ e->da=0\/dc=0) :
   h a c da dc s x y=false:=by
 unfold modeF at hf
 cases b1:Nat.ble n e with
 | false =>
   have:=h0 (fun h=>by rw[Nat.ble_eq_true_of_le h]at b1;simp at b1)
   rw[b1,this.1,this.2]at hf;rw[this.1,this.2];exact hf
 | true =>
   cases b2:Nat.ble (Nat.succ n) e with
   | false =>
     have:=h1 (fun h=>by rw[Nat.ble_eq_true_of_le h]at b2;simp at b2)
     have h3:Nat.beq (Nat.mul da dc) 0=true:=by
       change Nat.beq (da*dc) 0=true
       rcases this with h|h<;>simp[h]
     rw[b1,b2]at hf;simp only[Bool.cond_true,Bool.cond_false,f1,h3]at hf;exact hf
   | true=>rw[b1,b2]at hf;exact hf
def dfc (d d':Bool) (l o:ℕ) (a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
 else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h:W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {d:Bool} {l o:ℕ} {a c:W}
   (hp:pair h (mkx d l o a) (mkx d l o c)=false) (d':Bool) :
   h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false:=by
 simp only[pair,mkx,bR]at hp;rw[Bool.cond_eq_ite]at hp
 split_ifs at hp with h1
 · cases d'
   · rw[Bool.not_eq_true]at h1;exact h1
   · exact hp
lemma put_eq {m:ℕ} {o:W} {v:List W} (ho:Nat.lor o.a o.b=o.c) (hr:o.r=0) (h0:o.s≠0) (h1:o.s≠m) (h:List W->Bool) :
   put m o.s o.a o.b v h=ins o v h:=by
 have hb0:Nat.beq o.s 0=false:=Bool.eq_false_iff.2 fun h=>h0 (Nat.eq_of_beq_eq_true h);have hb1:Nat.beq o.s m=false:=Bool.eq_false_iff.2 fun h=>h1 (Nat.eq_of_beq_eq_true h);simp only[put,st_eq,hb0,hb1,ho];rw[← hr]
lemma mid_false {f:ℕ->List W->Bool} {m g e n z:ℕ} {v:List W} {a c:W} {da dc:ℕ} {d':Bool}
   (h:mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b=false)
   (hg:Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true) :
   kids (child f g) e n (z+(a.c&&&c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
     (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v)=false:=by
 have ec:Nat.lor (opW d' a c).a (opW d' a c).b=(opW d' a c).c:=by cases d'<;>rfl
 simp only[mid,st_eq,ec]at h;have hg':Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g=true:=hg;rw[hg']at h;exact h
lemma kids_false {ch:((List W->Bool)->Bool)->ℕ->Bool} {e n z x y a c:ℕ} {oa oc:Bool} {mk:(List W->Bool)->Bool}
   (h:kids ch e n z x y a c oa oc mk=false) :
   (oa=true->oc=true->ch (fun h=>mk (fun r=>rm a c r h)) z=false) /\
   (oc=true->n+1 ≤ e->ch (fun h=>mk (fun r=>rm c c r h)) (z - x)=false) /\
   (oa=true->n+1 ≤ e->ch (fun h=>mk (fun r=>rm a a r h)) (z - y)=false) /\
   (n+2 ≤ e->ch mk (z - x - y)=false):=by
 simp only[kids,bR]at h;have b1:n+1 ≤ e->Nat.ble (Nat.succ n) e=true:=fun h=>Nat.ble_eq_true_of_le h;have b2:n+2 ≤ e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=fun h=>Nat.ble_eq_true_of_le h
 refine⟨?_,?_,?_,?_⟩
 · intro h1 h2;subst h1 h2
   revert h;simp only[Bool.cond_true];cases ch (fun h=>mk (fun r=>rm a c r h)) z<;>simp
 · intro h1 h2;subst h1;rw[b1 h2]at h
   revert h;simp only[Bool.cond_true]
   change _->ch (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x)=false
   cases ch (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x)<;>simp
 · intro h1 h2;subst h1;rw[b1 h2]at h
   revert h;simp only[Bool.cond_true]
   change _->ch (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)=false
   cases ch (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)<;>simp
 · intro h2;rw[b2 h2]at h
   revert h;simp only[Bool.cond_true]
   change _->ch mk (Nat.sub (Nat.sub z x) y)=false
   cases ch mk (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ} {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S) (hR:∀ d a b,Al R d a b->Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ} {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hR:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by
 obtain⟨hab,U,e1,e2,hal⟩:=h;exact⟨hab,U,e1,e2,hR _ _ _ hal⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma rect_ok {t k k' z:ℕ} {r:List W} {S:Finset ℕ} (hr:StOk P T l k z r S) (hm:Min R m T k' t S) (hk:k' ≤ k)
   (hn:r.length+t=k+1):rect (pos' t) l (wst (pos' t) l r) r []=false:=by
 cases hrect:rect (pos' t) l (wst (pos' t) l r) r [] with
 | false=>rfl
 | true =>
     exfalso
     have hs:=hm.size;have hcard:=hr.rep.card;have hpos:0 < S.card:=hm.1.pos;have htight:S.card+t=k'+1:=by omega
     rw[rect_false (o:=wst (pos' t) l r)]at hrect;· simp at hrect
     · have hnd:r.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hr.rep.1
       refine hnd.imp_of_mem fun {a b} ha hb' hab=>?_
       by_contra hhit
       rw[Bool.not_eq_false]at hhit;obtain⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec hhit;have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i=true->AA.testBit i=true:=by
         intro w i hi;simp only[nl,tBA,sp_bit,bAT]at hi;exact (X.lg i hi.1.1).2
       obtain⟨i2,b1,b2,b3⟩:=flag_seg segX_ok (hu b.s) hs1 x1;obtain⟨i1,a1,a2,a3⟩:=flag_seg segX_ok (hu a.s) hs1 x2;obtain⟨j2,d1,d2,d3⟩:=flag_seg segY_ok (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=flag_seg segY_ok (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=uq_of hr.rep ha a3;obtain⟨l2,u2⟩:=uq_of hr.rep hb' b3;obtain⟨l3,u3⟩:=uq_of hr.rep ha c3;obtain⟨l4,u4⟩:=uq_of hr.rep hb' d3;have g1:∀ w ∈ S,w.testBit i1=w.testBit i2:=by
         intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw;exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
       have g2:∀ w ∈ S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
         intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw;exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
       have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
       rcases Nat.eq_zero_or_pos t with rfl|htp
       · have hd':pos' 0=false:=by simp[pos']
         rw[hd']at u1 u2 u3 u4;exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
           ma mb hab g1 g2 u1 u2 u3 u4
       · have hd':pos' t=true:=by simp[pos',htp]
         rw[hd']at u1 u2 u3 u4;exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
           ma mb hab g1 g2 u1 u2 u3 u4
     · simp
lemma hit_ht {k z:ℕ} {r:List W} {S:Finset ℕ} {d:Bool} (hr:StOk P T l k z r S) {a b:W} (ha:a ∈ r) (hb:b ∈ r)
   (h:hit (flag false l (wst d l r) a) (flag false l (wst d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec h;have hu:∀ w,∀ i,(Nat.land (sp false l w) (wst d l r)).testBit i=true->AA.testBit i=true:=by
   intro w i hi;simp only[nl,tBA,sp_bit,bAT]at hi;exact (X.lg i hi.1.1).2
 have uq:∀ {w:W} {i:ℕ},w ∈ r->(Nat.land (sp false l w.s) (wst d l r)).testBit i=true ->
     l.testBit i=true/\Uq NN d S w.s i/\w.s.testBit i=true:=by
   intro w i hw hi;have hi2:=hi;simp only[nl,tBA,sp_bit,bAT]at hi2;obtain⟨⟨hl,hs⟩,ho⟩:=hi2;have hsd:sepb NN d w.s i=true:=by
     cases d
     · exact hs
     · exact sepb_weak _ hs
   obtain⟨q1,q2⟩:=uq_of hr.rep hw (d:=d) (l:=l) (i:=i) (by
     simp only[nl,tBA,sp_bit,bAT];exact⟨⟨hl,hsd⟩,ho⟩)
   refine⟨q1,q2,?_⟩
   revert hs;simp only[sepb,cond_false];cases w.s.testBit i<;>simp
 obtain⟨i1,a1,a2,a3⟩:=flag_seg segX_ok (hu a.s) hs1 x1;obtain⟨i2,b1,b2,b3⟩:=flag_seg segX_ok (hu b.s) hs1 x2;obtain⟨j1,c1,c2,c3⟩:=flag_seg segY_ok (hu a.s) hs2 y1;obtain⟨j2,d1,d2,d3⟩:=flag_seg segY_ok (hu b.s) hs2 y2;obtain⟨l1,u1,p1⟩:=uq ha a3;obtain⟨l2,u2,p2⟩:=uq hb b3;obtain⟨l3,u3,p3⟩:=uq ha c3;obtain⟨l4,u4,p4⟩:=uq hb d3
 refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma hits_true {f:ℕ} {m:List ℕ} (h:hits f m=true):∃ e ∈ m,hit f e=true:=by
 by_contra hc
 push Not at hc
 rw[hits_false fun e he=>by simpa using hc e he]at h;simp at h
lemma app_mem {x y:List ℕ} {e:ℕ}:e ∈ app x y<->e ∈ x\/e ∈ y:=by
 induction x with
 | nil=>simp[app]
 | cons a x ih =>
   change e ∈ a :: app x y<->_;simp only[lMC,ih,or_assoc]
def CmOk (F:W->ℕ) (r:List W) (col:ℕ->ℕ) (c:Cm):Prop:=∃ κ ≤ 1,(∀ e ∈ c.a,∃ w ∈ r,F w=e/\col w.s=κ) /\
 ∀ e ∈ c.b,∃ w ∈ r,F w=e/\col w.s=1 - κ
lemma join_false {F:W->ℕ} {r:List W} {col:ℕ->ℕ} {k:List Cm->Bool} {w:W} (hw1:col w.s ≤ 1)
   (hh:∀ w' ∈ r,hit (F w) (F w')=true->col w.s≠col w'.s)
   (hk:∀ cs,(∀ c ∈ cs,CmOk F (w :: r) col c)->k cs=false):∀ (cs:List Cm) (S O:List ℕ) (Q:List Cm),
   (∀ c ∈ cs,CmOk F r col c)->(∀ c ∈ Q,CmOk F (w :: r) col c)->(∀ e ∈ S,∃ w' ∈ w :: r,F w'=e/\col w'.s=col w.s) ->
   (∀ e ∈ O,∃ w' ∈ w :: r,F w'=e/\col w'.s=1 - col w.s)->join k (F w) cs S O Q=false:=by
 intro cs
 induction cs with
 | nil =>
   intro S O Q _ hQ hS hO
   refine hk _ fun c hc=>?_
   simp only[lMC]at hc
   rcases hc with rfl|hc
   · exact⟨col w.s,hw1,hS,hO⟩
   · exact hQ c hc
 | cons c cs ih =>
   intro S O Q hcs hQ hS hO;have hc:=hcs c (by simp);have hcs':∀ c ∈ cs,CmOk F r col c:=fun c' h=>hcs c' (by simp[h]);obtain⟨κ,hκ,ha,hb⟩:=hc;have e:join k (F w) (c :: cs) S O Q=bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
       else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)):=by
     change (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
       (Bool.rec (motive:=fun _=>Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a):Bool)=_
     rw[bR,bR,bR]
   rw[e];have hA:hits (F w) c.a=true->κ=1 - col w.s:=by
     intro h;obtain⟨x,hx,hhx⟩:=hits_true h;obtain⟨w',hw',e1,e2⟩:=ha x hx
     have:=hh w' hw' (by rw[e1];exact hhx)
     omega
   have hB:hits (F w) c.b=true->κ=col w.s:=by
     intro h;obtain⟨x,hx,hhx⟩:=hits_true h;obtain⟨w',hw',e1,e2⟩:=hb x hx
     have:=hh w' hw' (by rw[e1];exact hhx)
     omega
   have up:∀ {κ':ℕ} {L:List ℕ},(∀ e ∈ L,∃ w' ∈ r,F w'=e/\col w'.s=κ')->∀ e ∈ L,∃ w' ∈ w :: r,F w'=e/\col w'.s=κ':=by
     intro κ' L h e he;obtain⟨w',h1,h2⟩:=h e he;exact⟨w',by simp[h1],h2⟩
   cases h1:hits (F w) c.a with
   | true =>
     have k1:=hA h1
     cases h2:hits (F w) c.b with
     | true=>have k2:=hB h2;omega
     | false =>
       simp only[cond_true,cond_false]
       refine ih _ _ _ hcs' hQ ?_ ?_
       · intro e he
         rcases app_mem.1 he with h|h
         · obtain⟨w',q1,q2,q3⟩:=up hb e h;exact⟨w',q1,q2,by omega⟩
         · exact hS e h
       · intro e he
         rcases app_mem.1 he with h|h
         · obtain⟨w',q1,q2,q3⟩:=up ha e h;exact⟨w',q1,q2,by omega⟩
         · exact hO e h
   | false =>
     cases h2:hits (F w) c.b with
     | true =>
       have k2:=hB h2;simp only[cond_true,cond_false]
       refine ih _ _ _ hcs' hQ ?_ ?_
       · intro e he
         rcases app_mem.1 he with h|h
         · obtain⟨w',q1,q2,q3⟩:=up ha e h;exact⟨w',q1,q2,by omega⟩
         · exact hS e h
       · intro e he
         rcases app_mem.1 he with h|h
         · obtain⟨w',q1,q2,q3⟩:=up hb e h;exact⟨w',q1,q2,by omega⟩
         · exact hO e h
     | false =>
       simp only[cond_false]
       refine ih _ _ _ hcs' ?_ hS hO
       intro c' hc';simp only[lMC]at hc'
       rcases hc' with rfl|hc'
       · exact⟨κ,hκ,up ha,up hb⟩
       · exact hQ c' hc'
lemma bip_aux {l o:ℕ} {col:ℕ->ℕ}:∀ (v r:List W) (cs:List Cm),(∀ w ∈ v,col w.s ≤ 1)->(∀ c ∈ cs,CmOk (flag false l o) r col c) ->
   (∀ w ∈ v,∀ w' ∈ r,hit (flag false l o w) (flag false l o w')=true->col w.s≠col w'.s) ->
   v.Pairwise (fun a b=>hit (flag false l o b) (flag false l o a)=true->col b.s≠col a.s)->bip l o v cs=false:=by
 intro v
 induction v with
 | nil=>intros;rfl
 | cons w v ih =>
   intro r cs h1 h2 h3 h4;rw[List.pairwise_cons]at h4;change join (bip l o v) (flag false l o w) cs [flag false l o w] [] []=false
   refine join_false (F:=flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
   · intro cs' hcs'
     refine ih (w :: r) cs' (fun x hx=>h1 x (by simp[hx])) hcs' ?_ h4.2
     intro x hx w' hw';simp only[lMC]at hw'
     rcases hw' with rfl|hw'
     · exact h4.1 x hx
     · exact h3 x (by simp[hx]) w' hw'
   · intro e he
     simp only[List.mem_singleton]at he;exact⟨w,by simp,he.symm,rfl⟩
lemma anyE_false:∀ {m:List ℕ},m.Pairwise (fun p q=>hit p q=false)->anyE m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>
   intro h;rw[List.pairwise_cons]at h;change (Bool.rec (motive:=fun _=>Bool) (anyE t) true (hits f t):Bool)=false;rw[bR,hits_false h.1,ih h.2];rfl
lemma rmF_eq (F:W->ℕ) (f:ℕ) (t:List W):rmF f (t.map F)=(t.eraseP (fun q=>hit f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
   change (Bool.rec (motive:=fun _=>List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)):List ℕ)=_;rw[List.eraseP_cons]
   cases h:hit f (F x)
   · simp[ih]
   · simp
lemma eraseP_not {α:Type} {p:α->Bool} {a:α}:∀ {t:List α},t.Nodup->a ∈ t->p a=true->(∀ x ∈ t,p x=true->x=a)->a ∉ t.eraseP p:=by
 intro t
 induction t with
 | nil=>intro _ h;simp at h
 | cons x t ih =>
   intro hn ha hp hx;rw[List.nodup_cons]at hn;rw[List.eraseP_cons]
   cases h:p x
   · have hax:a≠x:=fun e=>by rw[← e,hp]at h;simp at h
     simp only[Bool.false_eq_true,if_false,lMC,not_or];simp only[lMC]at ha;exact⟨hax,ih hn.2 (ha.resolve_left hax) hp fun y hy=>hx y (by simp[hy])⟩
   · have:=hx x (by simp) h
     subst this;simpa using hn.1
lemma star_false {F:W->ℕ} {a:W}:∀ {v:List W},v.Nodup->star (v.map F)=false ->
   ∃ p q:W,[p,q].Sublist v/\hit (F p) (F q)=true/\p≠a/\q≠a:=by
 intro v hn hst
 by_contra hno
 push Not at hno
 have bad:∀ p q:W,[p,q].Sublist v->hit (F p) (F q)=true->p=a\/q=a:=by
   intro p q h1 h2
   by_cases h:p=a
   · exact Or.inl h
   · exact Or.inr (hno p q h1 h2 h)
 clear hno
 have key:star (v.map F)=true:=by
   clear hst
   induction v with
   | nil=>rfl
   | cons w t ih =>
     rw[List.nodup_cons]at hn;have bt:∀ p q:W,[p,q].Sublist t->hit (F p) (F q)=true->p=a\/q=a:=fun p q h=>bad p q (h.cons w);have e:star ((w :: t).map F)=bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
         (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F):=by
       change (Bool.rec (motive:=fun _=>Bool) (star (t.map F)) (Bool.rec (motive:=fun _=>Bool) true (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)):Bool)=_
       rw[bR,bR,bR,bR]
     rw[e];have edge:∀ u:List W,u.Sublist t->a ∉ u->anyE (u.map F)=false:=by
       intro u hu ha
       refine anyE_false ?_
       rw[List.pairwise_map,List.pairwise_iff_forall_sublist];intro p q hpq
       by_contra hc
       rw[Bool.not_eq_false]at hc;have hm:∀ x ∈ [p,q],x ∈ u:=fun x hx=>hpq.subset hx
       rcases bt p q (hpq.trans hu) hc with rfl|rfl
       · exact ha (hm p (by simp))
       · exact ha (hm q (by simp))
     cases h1:hits (F w) (t.map F) with
     | false=>rw[cond_false];exact ih hn.2 bt
     | true =>
       rw[cond_true];have part:∀ q ∈ t,hit (F w) (F q)=true->w=a\/q=a:=fun q hq h=>bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
       by_cases hwa:w=a
       · subst hwa
         rw[edge t (List.Sublist.refl t) hn.1];rfl
       · have pa:∀ q ∈ t,hit (F w) (F q)=true->q=a:=fun q hq h=>(part q hq h).resolve_left hwa
         obtain⟨x,hx,hhx⟩:=hits_true h1;obtain⟨q,hq,rfl⟩:=lMM.1 hx;have hqa:=pa q hq hhx;subst hqa;have hna:q ∉ t.eraseP (fun q=>hit (F w) (F q)):=eraseP_not hn.2 hq hhx pa;rw[rmF_eq,edge _ List.eraseP_sublist hna]
         have:hits (F w) ((t.eraseP (fun q=>hit (F w) (F q))).map F)=false:=by
           refine hits_false fun e he=>?_
           obtain⟨y,hy,rfl⟩:=lMM.1 he
           by_contra hc
           rw[Bool.not_eq_false]at hc;have hyt:y ∈ t:=List.eraseP_sublist.subset hy;exact hna (pa y hyt hc ▸ hy)
         rw[this]
         cases anyE (t.map F)<;>rfl
 rw[key]at hst;simp at hst
lemma flk_eq (l o:ℕ) (v:List W):∀ k,flk l o v k=k (v.map (flag false l o)):=by
 induction v with
 | nil=>intro k;rfl
 | cons w v ih =>
   intro k;change flk l o v (fun r=>k (flag false l o w :: r))=_;rw[ih];rfl
def NK (R:ℕ->ℕ) (m T k' t:ℕ) (S:Finset ℕ):Prop :=
 (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card < S.card) /\
 ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card ≤ S.card
lemma Rep.nodup {v:List W} {S:Finset ℕ} (h:Rep v S):v.Nodup:=List.Nodup.of_map _ h.1
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma nk_ok {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hm:Min R m T k' t S)
   (hx:k' ≤ S.card+t) (hst:flk l (wst (pos' t) l v) v star=false):NK R m T k' t S:=by
 rw[flk_eq]at hst;have hsz:=hm.size;have av:∀ a:ℕ,a ∈ S->∃ p q:ℕ,p ∈ S/\q ∈ S/\p≠q/\p≠a/\q≠a/\Ht NN m T (pos' t) S p q:=by
   intro a ha;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha;obtain⟨p,q,hpq,hh,h1,h2⟩:=star_false (F:=flag false l (wst (pos' t) l v)) (a:=wa) hs.rep.nodup hst;have hp:p ∈ v:=hpq.subset (by simp);have hq:q ∈ v:=hpq.subset (by simp);have hne:p≠q:=by
     have:=hs.rep.nodup.sublist hpq
     simpa using this
   refine⟨p.s,q.s,hs.rep.mem.2 ⟨p,hp,rfl⟩,hs.rep.mem.2 ⟨q,hq,rfl⟩,fun e=>hne (hs.rep.inj hp hq e),fun e=>h1 (hs.rep.inj hp hwa e),
     fun e=>h2 (hs.rep.inj hq hwa e),hit_ht X hs hp hq hh⟩
 have he:∀ t',pos' t=true\/t=t'->pos' t=true\/t'=0:=by
   intro t' h
   rcases h with h|h
   · exact Or.inl h
   · subst h
     rcases Nat.eq_zero_or_pos t with h|h
     · exact Or.inr h
     · exact Or.inl (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a ∈ U->b ∉ U->False:=by
   rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
   have hab:=hb.1;have hfS:op d a b ∉ insert a (insert b U):=fun h=>hb.fresh hl hm.2 (sub_C _ _ (by simpa using h));have hf:op d a b ∉ U:=fun h=>hfS (by simp[h]);have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl));rw[Finset.card_insert_of_notMem hf]at h1;rw[eS,Finset.card_insert_of_notMem hbU]at hx;obtain⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
   have:=ht_bi hab (Or.inr rfl) hl hp hq (fun e=>absurd e hpa) (fun _=>hbU) (fun e=>absurd e hqa) (fun _=>hbU) hh
   have m1:=phi_mem (g:=op d a b) hp;have m2:=phi_mem (g:=op d a b) hq;have hne:(if p=a\/p=b then op d a b else p)≠(if q=a\/q=b then op d a b else q):=by
     simp only[hpa,hqa,false_or];have h1':p=b\/p ∈ U:=by simp at hp;tauto
     have h2':q=b\/q ∈ U:=by simp at hq;tauto
     split_ifs with r s s
     · exact absurd (r.trans s.symm) hpq
     · intro e;exact hf (e ▸ h2'.resolve_left s)
     · intro e;exact hf (e ▸ h1'.resolve_left r)
     · exact hpq
   have k1:=h3 _ m1 _ m2 hne this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 · intro d a b S1 k0 hk' hb hl
   by_contra hc
   obtain⟨hab,U,e1,e2,hal⟩:=id hb;have hfS:op d a b ∉ S:=fun h=>hb.fresh hl (by rw[← hk'];exact hm.2) (sub_C _ _ (by simpa using h));have hf:op d a b ∉ U:=fun h=>hfS (by rw[e1];simp[h]);have hs1:=(hb.min hl (by rw[← hk'];exact hm.2)).size.1;have hcS1:S1.card=U.card+1:=by rw[e2,Finset.card_insert_of_notMem hf]
   by_cases ha:a ∈ U
   · by_cases hbU:b ∈ U
     · have:S=U:=by rw[e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem ha]
       rw[this]at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
   · by_cases hbU:b ∈ U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,Finset.insert_comm]) (by rw[e2,op_comm]) hbU ha
     · have:S.card=U.card+2:=by
         rw[e1,Finset.card_insert_of_notMem (by simp[hab,ha]),Finset.card_insert_of_notMem hbU]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl
   by_contra hc
   obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm.2 (sub_C _ _ (by simp[h]));have ha:a ∈ U:=by
     by_contra ha
     rw[Finset.card_insert_of_notMem hf,Finset.card_insert_of_notMem ha]at hc;omega
   have eS:insert a U=U:=Finset.insert_eq_of_mem ha;obtain⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (Or.inl rfl);rw[Finset.card_insert_of_notMem hf]at h1;rw[eS]at hx;obtain⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp);have hpos:pos' (t0+1)=true:=by simp[pos']
   rw[hpos]at hh
   have:=ht_un hp hq (fun e=>absurd e hpa) (fun e=>absurd e hqa) hh
   simp only[hpa,hqa,if_false]at this;have m1:p ∈ insert (a^^^m) U:=by rw[eS]at hp;simp[hp]
   have m2:q ∈ insert (a^^^m) U:=by rw[eS]at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 hpq this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
lemma tst_sound {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hm:Min R m T k' t S) (hk:k' ≤ k) :
   ∃ y,(∀ F:ℕ->Bool,tst (pos' t) l (k+1 - t) v F=F y)/\(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card;have e:∀ F:ℕ->Bool,tst (pos' t) l (k+1 - t) v F=bif Nat.beq v.length (k+1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
     (bif Nat.beq (v.length+1) (k+1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
       (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0):=by
   intro F;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (F 0) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
       (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length+1) (k+1 - t)))
     (Bool.rec (motive:=fun _=>Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k+1 - t)):Bool)=_
   rw[bR,bR,bR,bR,bR]
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
   have h1':=Nat.eq_of_beq_eq_true h1;have hr:=rect_ok X hs hm hk (by omega);exact⟨0,fun F=>by rw[e,h1,hr];rfl,Or.inl rfl⟩
 | false =>
   cases h2:Nat.beq (v.length+1) (k+1 - t) with
   | false=>exact⟨0,fun F=>by rw[e,h1,h2];rfl,Or.inl rfl⟩
   | true =>
     have h2':=Nat.eq_of_beq_eq_true h2;have hbip:bip l (wst (pos' t) l v) v []=false:=by
       obtain⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=pos' t) hm.1 hm.2 (by
         rcases Nat.eq_zero_or_pos t with h|h
         · exact Or.inr h
         · exact Or.inl (by simp[pos',h]))
       refine bip_aux (col:=f) v [] [] ?_ (by simp) (by simp) ?_
       · intro w hw
         have:=q2 w.s (hs.rep.mem.2 ⟨w,hw,rfl⟩);omega
       · have hnd:v.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
         refine hnd.imp_of_mem fun {a b} ha hb hab hh=>?_
         exact q3 b.s (hs.rep.mem.2 ⟨b,hb,rfl⟩) a.s (hs.rep.mem.2 ⟨a,ha,rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
     cases h3:flk l (wst (pos' t) l v) v star with
     | true=>exact⟨0,fun F=>by rw[e,h1,h2,hbip,h3];rfl,Or.inl rfl⟩
     | false=>exact⟨1,fun F=>by rw[e,h1,h2,hbip,h3];rfl,Or.inr ⟨rfl,by omega,nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z:ℕ} {v:List W} {S:Finset ℕ} {b:Bool} (hs:StOk P T l k z v S) (hl:Live R m T k' t S)
   (h:cv (pos' t) l v b=false):b=false:=by
 have hcov:Nat.beq (cov (pos' t) l v) l=true:=by
   rw[nBE];apply Nat.eq_of_testBit_eq;intro i
   cases hli:l.testBit i with
   | false =>
     by_contra hc
     obtain⟨w,_,hw⟩:=(cov_bit _ _ _ _).1 (by simpa using hc);rw[sp_bit,hli]at hw;simp at hw
   | true =>
     rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli;obtain⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,hs1];rfl⟩
 simp only[cv,bR,hcov,cond_true]at h
 cases hp:pos' t<;>rw[hp]at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma gate_sound {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
   (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=pos' t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a ∈ v) (hc:c ∈ v)
   (hp:pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
   ∃ z' r,f z' r=false/\StOk P T l k z' r S'/\∀ w ∈ r,w=opW d' a c\/w ∈ v:=by
 subst hd hn;have hmin:=hb.min hl hm.2;have hpos:=hl.pos;have hfr:=hb.fresh hl hm.2;have hosS:∀ w ∈ v,w.s≠(opW d' a c).s:=fun w hw e=>hfr (by
   rw[← opW_s,← e];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0:(opW d' a c).s≠0:=fun e=>hfr (by rw[← opW_s,e];simp[C]);have ho1:(opW d' a c).s≠m:=fun e=>hfr (by rw[← opW_s,e];simp[C]);obtain⟨r0,hr0,hins⟩:=ins_spec (opW d' a c) v hosS;obtain⟨s1,s2,s3,s4⟩:=shape_all hosS hr0 hs.rep.1 ha hc hb.1;have hp:=pair_false hp d'
 generalize hoa:dfc (pos' t) d' l (wst (pos' t) l v) a c=da at hp
 generalize hoc:dfc (pos' t) d' l (wst (pos' t) l v) c a=dc at hp
 have filt:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
     dfc (pos' t) d' l (wst (pos' t) l v) x y=0:=by
   intro x y hu;unfold dfc
   generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)=u at *
   cases d'
   · simp only[Bool.cond_false,nl,nx]at hu ⊢
     apply Nat.eq_of_testBit_eq;intro i
     have:=hu i
     rw[tBX,tBA];cases h1:u.testBit i<;>simp_all
   · simp only[Bool.cond_true,nl,nsr]at hu ⊢
     apply Nat.eq_of_testBit_eq;intro i
     have:=hu i
     rw[tBA,Nat.testBit_shiftRight];cases h1:u.testBit i<;>simp_all
 have fa:a.s ∉ S'->da=0:=fun h=>by
   rw[← hoa];exact filt fun i hi=>drop_ok X hs.rep hb hl ha h hi
 have fc:c.s ∉ S'->dc=0:=fun h=>by
   rw[← hoc];exact filt fun i hi=>drop_ok X hs.rep hb.symm hl hc h hi
 have b0:∀ {q:ℕ},q=0->Nat.beq q 0=true:=fun h=>by rw[h];rfl
 have hput:∀ h,put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h=h r0:=fun h=>by
   rw[put_eq (by cases d'<;>rfl) (by cases d'<;>rfl) ho0 ho1,hins]
 have hv2:2 ≤ v.length:=by
   rw[← hs.rep.card]
   have:({a.s,c.s}:Finset ℕ) ⊆ S:=by
     intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
   have h2:=Finset.card_le_card this;rwa[Finset.card_pair hb.1]at h2
 have hpr:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have main:∀ {ka kc:Bool} {r:List W},ka=decide (a.s ∈ S')->kc=decide (c.s ∈ S')->Shape (opW d' a c) a c v ka kc r ->
     r.length=S'.card/\StOk P T l k (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' /\
     ∀ w ∈ r,w=opW d' a c\/w ∈ v:=by
   intro ka kc r h1 h2 h3
   have:=(bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
   exact⟨this.rep.card.symm,this,fun w hw=>h3.mem hw⟩
 have hguard:Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:=by
   by_cases q1:a.s ∈ S'<;>by_cases q2:c.s ∈ S'
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2
 have fin:∀ {z':ℕ} {r:List W} {mk:(List W->Bool)->Bool},(∀ h,mk h=h r)->StOk P T l k z' r S'->(∀ w ∈ r,w=opW d' a c\/w ∈ v) ->
     child f g mk z'=false->∃ z' r,f z' r=false/\StOk P T l k z' r S'/\∀ w ∈ r,w=opW d' a c\/w ∈ v :=
   fun {z' r mk} h1 h2 h3 h4=>⟨z',r,child_sound X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1:a.s ∈ S'<;>by_cases q2:c.s ∈ S'
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s4
   have hlen:=s4.len;simp at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>by omega)) hguard
   exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s2
   have hlen:=s2.len;simp only[Bool.cond_true,Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>Or.inr (fc q2))) hguard
   exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s3
   have hlen:=s3.len;simp only[Bool.cond_true,Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>Or.inl (fa q1))) hguard
   exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s1
   have hlen:=s1.len;simp only[Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>⟨fa q1,fc q2⟩) (fun h=>Or.inl (fa q1))) hguard;exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m:ℕ) (a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma un_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {a:W} {ka:Bool}
   (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hb:Un m a.s S S')
   (hl:Live R m T k' t S') (ha:a ∈ v) (hka:ka=decide (a.s ∈ S'))
   (hsh:bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
   StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,hb15,hcl,hz⟩:=hs.bud;have hle:=cnt_le X hs.rep hs.wok hcl hm (by omega);have hfr:=hb.fresh hl hm.2;have hfS:a.s^^^m ∉ S:=fun h=>hfr (sub_C _ _ (by simpa using h));have wa:=hs.wok a ha;have haS:a.s ∈ S:=hb.sub.1;have wo:WOk P (notW m a):=by
   refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,fun j hj h=>?_,fun j hj h=>?_⟩
   · change (a.s^^^m)&&&_=_
     rw[and_neg (X.hP j hj).1,wa.cb j hj h];simp
   · change (a.s^^^m)&&&_=_
     rw[and_neg (X.hP j hj).1,wa.ca j hj h];simp
 have hov:((notW m a :: v).map W.s).Nodup:=by
   simp only[List.map_cons,List.nodup_cons]
   refine⟨fun hm=>hfS ?_,hs.rep.1⟩
   rw[← hs.rep.2];simpa[notW] using hm
 have hov2:∀ x,x ∈ (notW m a :: v).map W.s<->x=a.s^^^m\/x ∈ S:=fun x=>by
   rw[← hs.rep.2];simp[notW]
 have hS':∀ x,x ∈ S'<->x=a.s^^^m\/(x ∈ S/\(x=a.s->ka=true)):=by
   intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,Finset.mem_insert]
   constructor
   · rintro (h|h)
     · exact Or.inl h
     · refine Or.inr ⟨by rw[e1];simp[h],?_⟩
       rintro rfl;rw[hka,e2];simp[h]
   · rintro (h|⟨h,f1⟩)
     · exact Or.inl h
     · rw[e1]at h;simp only[Finset.mem_insert]at h
       rcases h with h|h
       · have:=f1 h;rw[hka,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · exact Or.inr h
 have hne:a.s≠a.s^^^m:=fun e=>hfS (e ▸ haS);have hrep:Rep r S':=by
   cases hkk:ka with
   | true =>
     rw[hkk]at hsh hS';have hn:=(hsh.map W.s).nodup_iff.2 hov
     refine⟨hn,Finset.ext fun x=>?_⟩
     rw[lMT,(hsh.map W.s).mem_iff,hov2,hS'];simp
   | false =>
     rw[hkk]at hsh hS';have hn:=(hsh.map W.s).nodup_iff.2 hov;simp only[List.map_cons,List.nodup_cons]at hn
     refine⟨hn.2,Finset.ext fun x=>?_⟩
     have hx:=(hsh.map W.s).mem_iff (a:=x);rw[hov2]at hx;simp only[List.map_cons,lMC]at hx;rw[lMT,hS']
     constructor
     · intro h1
       rcases hx.1 (Or.inr h1) with e|e
       · exact Or.inl e
       · exact Or.inr ⟨e,fun e=>absurd (e ▸ h1) hn.1⟩
     · rintro (e|⟨e,f1⟩)
       · exact (hx.2 (Or.inl e)).resolve_left fun e'=>hne (e'.symm.trans e)
       · exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 have hmem:∀ w ∈ r,w=notW m a\/w ∈ v:=by
   intro w hw
   have:w ∈ notW m a :: v:=by
     cases hkk:ka<;>rw[hkk]at hsh
     · exact List.Perm.subset hsh (by simp[hw])
     · exact List.Perm.subset hsh hw
   simpa using this
 have hcnt:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
   intro j;have ef:fl (notW m a) j=fl a j:=rfl
   cases hkk:ka<;>rw[hkk]at hsh
   · have:=cnt_perm hsh j;simp only[cnt_cons,ef]at this;simp;omega
   · have:=cnt_perm hsh j;simp only[cnt_cons,ef]at this;simp;omega
 have hwok:∀ w ∈ r,WOk P w:=fun w hw=>(hmem w hw).elim (fun e=>e ▸ wo) (hs.wok w);have hgood:∀ w ∈ r,Good l w.s:=fun w hw=>by
   rcases hmem w hw with rfl|h
   · have hg:=hs.good a ha
     refine⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
     · change (a.s^^^m).testBit i=(a.s^^^m).testBit j
       rw[tBX,tBX,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
     · change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
       rw[tBX,tBX,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
   · exact hs.good w h
 let b':ℕ->ℕ:=fun j=>b j - fl a j
 have hcl':Cl P T k b' S':=by
   intro j hj q hq hsol;have hl1:=hle j hj;have h2:=cnt_one ha hs.rep.1 j;simp only[b']at hq
   by_cases hkill:a.c.testBit (5*j)=true
   · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
     have:fl a j=1:=by simp[fl,hkill]
     omega
   · refine hcl j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol)
     have e1:fl a j=0:=by simp[fl,hkill]
     omega
 have hle':=cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
 refine⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩
 · have:=hb15 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     · simp[pk]
     · exact fl_pk wa
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp[fl_le]
   rw[ea,hz]
   conv_lhs=>rw[fl_pk wa]
   rw[pk_sub,pk_sub]
   · refine pk_congr fun j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_one ha hs.rep.1 j;have q4:=hb15 j hj;have q5:=hcnt j;have q6:=fl_le a j;simp only[b']at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   · intro j hj;have:=hle j hj;have:=le1 j;have:=fl_le a j;omega
   · intro j hj;have:=hle j hj;have:=fl_le a j;omega
end sound
lemma nots_false {f:ℕ->ℕ->List W->Bool} {m g e n z q:ℕ} {v r:List W} (h:nots f m g e n z q v r=false)
   {a:W} (ha:a ∈ r) (hq:a.s+1≠q):ins (notW m a) v (fun v =>
     (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) (z - a.c) else false) then true else
     (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (nots f m g e n z q v r) true (Bool.rec (motive:=fun _=>Bool)
     (st (Nat.xor w.s m) (fun s=>st (Nat.sub z w.c) (fun z=>ins ⟨s,w.b,w.a,w.c,0⟩ v (fun v =>
       Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
         (child (f s) g (fun h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
         (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
   rw[bR,bR]at h;simp only[st_eq,bR]at h;simp only[lMC]at ha
   rcases ha with rfl|ha
   · rw[Bool.eq_false_iff.2 fun h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false]at h
     cases hh:ins (notW m a) v (fun v =>
       (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) (z - a.c) else false) then true else
       (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false))) with
     | false=>rfl
     | true =>
       have h:(bif ins (notW m a) v (fun v =>
         (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) (z - a.c) else false) then true else
         (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false))) then true
         else nots f m g e n z q v r)=false:=h
       rw[hh]at h;simp at h
   · refine ih ?_ ha
     revert h
     cases nots f m g e n z q v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma nots_sound {f:ℕ->ℕ->List W->Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
   (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a ∈ v) (hq:a.s+1≠q) {rr:List W} (har':a ∈ rr)
   (hp:nots f m g e n z q v rr=false):∃ z' r,f (a.s^^^m) z' r=false/\StOk P T l k z' r S'/\∀ w ∈ r,w=notW m a\/w ∈ v:=by
 subst hn;have hmin:=hb.min hl hm.2;have hfr:=hb.fresh hl hm.2;have hosS:∀ w ∈ v,w.s≠(notW m a).s:=fun w hw e=>hfr (by
   change a.s^^^m ∈ _
   have:w.s=a.s^^^m:=e
   rw[← this];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,hr0,hins⟩:=ins_spec (notW m a) v hosS;have h:=nots_false hp har' hq;rw[hins]at h;have hl0:r0.length=v.length+1:=by rw[hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:=by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only[List.map_cons,List.nodup_cons,lMM,not_exists,not_and];exact⟨fun w hw=>hosS w hw,hs.rep.1⟩
 have har:a ∈ r0:=hr0.symm.subset (by simp[ha]);have hmem:∀ w ∈ r0,w=notW m a\/w ∈ v:=fun w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s ∈ S'
 · have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp[q1]) hr0
   have hc:=hst.rep.card;have hb1:Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega);rw[hb1]at h;have h:child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c - a.c)=false:=by
     revert h;simp only[Bool.cond_true]
     cases child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c - a.c)<;>simp
   exact⟨_,_,child_sound X (fun h=>rfl) hst hmin hk h,hst,hmem⟩
 · have hperm:(a :: r0.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW m a :: v):=by
     rw[filter1];exact (filter_perm hnd har).trans hr0
   have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp[q1]) hperm;simp only[Bool.cond_false,Nat.sub_zero]at hst;have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only[List.length_cons]at hlen;have hb1:Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega);rw[hb1]at h;have h:child (f (a.s^^^m)) g (rm a.s a.s r0) (z - a.c)=false:=by
     revert h;simp only[Bool.cond_true]
     cases child (f (a.s^^^m)) g (rm a.s a.s r0) (z - a.c)<;>simp
   exact⟨_,_,child_sound X (rm_eq _ _ _) hst hmin hk h,hst,fun w hw=>hmem w (mF hw)⟩
end sound
lemma scan_false {p:X->Bool} {xs:List X} (h:scan p xs=false):∀ c ∈ xs,p c=false:=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (scan p r) true (p a):Bool)=false at h;rw[bR]at h;intro c hc;simp only[lMC]at hc
   rcases hc with rfl|hc
   · revert h;cases p c<;>simp
   · refine ih ?_ c hc
     revert h;cases scan p r<;>simp
lemma pairs_false {h:X->X->Bool} {xs:List X} (hp:pairs h xs=false):xs.Pairwise (fun a c=>h a c=false):=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (pairs h r) true (scan (h a) r):Bool)=false at hp;rw[bR]at hp;rw[List.pairwise_cons]
   constructor
   · apply scan_false;revert hp;cases scan (h a) r<;>simp
   · apply ih;revert hp;cases pairs h r<;>simp
lemma beq_f {x y:ℕ} (h:x≠y):Nat.beq x y=false:=Bool.eq_false_iff.2 fun h'=>h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h:X->X->Bool} {xs:List X} {q:ℕ} {a c:X} (hp:pairsP q h xs=false) (ha:a ∈ xs) (hq:a.s=q)
   (hc:c ∈ xs) (hcq:c.s≠q):h a c=false:=by
 have h1:=scan_false hp a ha;simp only[bR]at h1;rw[hq,Nat.beq_refl,Bool.cond_true]at h1;have h2:=scan_false h1 c hc
 beta_reduce at h2
 rwa[beq_f hcq,Bool.cond_false]at h2
lemma pairsQ_false {h:X->X->Bool} {xs:List X} {q q':ℕ} {a c:X} (hp:pairsQ q q' h xs=false) (ha:a ∈ xs) (hq:a.s=q)
   (hc:c ∈ xs) (hcq:c.s=q'):h a c=false:=by
 have h1:=scan_false hp a ha;simp only[bR]at h1;rw[hq,Nat.beq_refl,Bool.cond_true]at h1;have h2:=scan_false h1 c hc
 beta_reduce at h2
 rwa[hcq,Nat.beq_refl,Bool.cond_true]at h2
lemma pos_eq (t:ℕ):pos t=pos' t:=by cases t<;>simp[pos,pos']
lemma fr_mem {xs:List X} {a:X} (ha:a ∈ xs) (h:a.w.r=0):a ∈ fr xs:=by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
   change a ∈ Bool.rec (motive:=fun _=>List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0);simp only[lMC]at ha
   rcases ha with rfl|ha
   · rw[h];simp
   · cases Nat.beq x.w.r 0
     · exact ih ha
     · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs:List X} {a:X} (ha:a ∈ xs) (h:a.w.r≠0):a ∈ fs xs:=by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
   change a ∈ Bool.rec (motive:=fun _=>List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0);simp only[lMC]at ha
   rcases ha with rfl|ha
   · rw[beq_f h];simp
   · cases Nat.beq x.w.r 0
     · exact List.mem_cons_of_mem _ (ih ha)
     · exact ih ha
lemma pairs_any {h:X->X->Bool} {xs:List X} (hp:pairs h xs=false) {a c:X} (ha:a ∈ xs) (hc:c ∈ xs) (hne:a≠c) :
   h a c=false\/h c a=false:=by
 have hpw:=pairs_false hp
 have:Std.Symm (fun a c:L_meta_35038.X=>h a c=false\/h c a=false):=⟨fun a b h=>h.symm⟩
 exact (hpw.imp (S:=fun a c=>h a c=false\/h c a=false) fun h=>Or.inl h).forall ha hc hne
lemma pairsN_false {h:X->X->Bool} {xs:List X} (hp:pairsN h xs=false) {a c:X} (ha:a ∈ xs) (hc:c ∈ xs) (hne:a≠c)
   (hr:a.w.r=0\/c.w.r=0):h a c=false\/h c a=false:=by
 simp only[pairsN,bR]at hp
 cases h1:pairs h (fr xs) with
 | true=>rw[h1]at hp;simp at hp
 | false =>
   rw[h1,cond_false]at hp
   by_cases hra:a.w.r=0
   · by_cases hrc:c.w.r=0
     · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
     · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
   · have hrc:=hr.resolve_left hra
     exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R:ℕ->ℕ) (v:List W):Prop:=∀ w ∈ v,w.r=0\/w.r=R w.s
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma opW_r (d:Bool) (a c:W):(opW d a c).r=0:=by cases d<;>rfl
lemma mv_false (F:ℕ->ℕ->ℕ->List W->Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) (h:mv F l m g k t z v y=false) :
   node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN=false /\
   ∀ s,t=s+1->nots (fun q z v=>cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
     bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
     else prd s (fun s=>nots (fun q' z v=>cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
       node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
       m g (k - 1 - s - y) v.length z (q+1) v v)))) m g (k - s - y) v.length z 0 v v=false:=by
 change (Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>nots (fun q z v=>cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
     (Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
       node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
       m g (k - 1 - s - y) v.length z (q+1) v v)) true
       (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)):Bool)))) m g (k - s - y) v.length z 0 v v)) true
     (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN):Bool)=false at h
 simp only[bR,pos_eq]at h
 cases h1:node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
 | true=>rw[h1]at h;simp at h
 | false =>
   rw[h1,Bool.cond_false]at h
   refine⟨rfl,?_⟩
   rintro s rfl
   exact h
lemma NK.sizeB {m T k k' t:ℕ} {S S1:Finset ℕ} {d:Bool} {a b n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) t S) (hk:k'+1 ≤ k)
   (hb:Bi R d a b S S1) (hl:Live R m T k' t S1) (hy:y=0\/(y=1/\n+t=k/\NK R m T (k'+1) t S)):S1.card ≤ k - t - y:=by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.1 d a b S1 k' rfl hb hl;omega
lemma NK.sizeU {m T k k' t:ℕ} {S S1:Finset ℕ} {a n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) (t+1) S) (hk:k'+1 ≤ k)
   (hb:Un m a S S1) (hl:Live R m T k' t S1) (hy:y=0\/(y=1/\n+(t+1)=k/\NK R m T (k'+1) (t+1) S)):S1.card ≤ k - t - y:=by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.2 a S1 k' t rfl rfl hb hl;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma node_bi {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
   {go:(L_meta_35038.X->L_meta_35038.X->Bool)->List L_meta_35038.X->Bool}
   (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=pos' t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
   (hgo:∀ h xs,go h xs=false->∀ a c:W,a ∈ v->c ∈ v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) ->
     h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
   (hp:node f d l m g e n z v go=false):∃ z' r,f z' r=false/\StOk P T l k z' r S'/\∀ w ∈ r,(w.s=op d' x y/\w.r=0)\/w ∈ v:=by
 rw[node_eq]at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb hl ha hc h
   exact⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw[e,opW_s],by rw[e,opW_r]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
   exact⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw[e,opW_s,op_comm],by rw[e,opW_r]⟩) id⟩
lemma mv_sound (hR:RR R) {F:ℕ->ℕ->ℕ->List W->Bool}
   (hF:∀ (k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false->StOk P T l k z v S->Cod R v->∀ k' ≤ k,¬ Min R m T k' t S)
   {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hcod:Cod R v) (hlen:2 ≤ v.length)
   (h:mv F l m g k t z v y=false):∀ k' ≤ k,Min R m T k' t S->(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S))->False:=by
 intro k' hk hm hy;obtain⟨hA,hN⟩:=mv_false F l m g k t z v y h;have hcard:=hs.rep.card;have codB:∀ {v r:List W} {o:ℕ},Cod R v->(∀ w ∈ r,(w.s=o/\w.r=0)\/w ∈ v)->Cod R r:=by
   intro v r o hv hr w hw
   rcases hr w hw with ⟨_,h⟩|h
   · exact Or.inl h
   · exact hv w h
 have codU:∀ {v r:List W} {a:W},Cod R v->(∀ w ∈ r,w=notW m a\/w ∈ v)->Cod R r:=by
   intro v r o hv hr w hw
   rcases hr w hw with h|h
   · exact Or.inl (by rw[h];rfl)
   · exact hv w h
 rcases first_move k' t S hm (by omega) with
   ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
   ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs
     refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
     · intro e
       have:a.s=c.s:=congrArg L_meta_35038.X.s e
       exact hb.1 (by rw[← hax,← hcy,this])
     · by_contra hc'
       push Not at hc'
       obtain⟨_,U,_,_,hal⟩:=hb;have h1:a.r=R a.s:=(hcod a ha).resolve_left hc'.1;have h2:c.r=R c.s:=(hcod c hc).resolve_left hc'.2;have g1:a.r≠0:=hc'.1;have g2:c.r≠0:=hc'.2;rw[← hax,← hcy]at hal;exact hR _ _ _ (by rw[← h1];exact g1) (by rw[← h2];exact g2) hal) hA
   exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
 · obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩
   have hl1:=hb.live hl;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=k+1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2;have hm1:=hu.min hl1 hm.2;have hf1:=cv_ok X hst1 hl1 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1
   beta_reduce at hf1
   rw[Bool.cond_eq_ite]at hf1
   split_ifs at hf1 with hf2
   rw[Bool.not_eq_true]at hf2;obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb.1 (by rw[← hcy,← e];rfl)))) hf2
   exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
 · obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩
   have hl1:=hb.live hl;have hl2:=hu'.live hl1;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=k+2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2;have hm1:=hu.min hl2 hm.2;have hf1:=cv_ok X hst1 hl2 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1
   beta_reduce at hf1
   rw[Bool.cond_eq_ite]at hf1
   split_ifs at hf1 with hf2
   obtain⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,hf3,hst2,hmem2⟩:=nots_sound X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1;have hm2:=hu'.min hl1 hm1.2;have hf3:=cv_ok X hst2 hl1 hf3;obtain⟨y2,hF3,hy2⟩:=tst_sound X hst2 hm2 (by omega);have hf3:=(hF3 _).symm.trans hf3
   beta_reduce at hf3
   obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
   exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR:RR R):∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),look l m g fuel k t z v=false->StOk P T l k z v S->Cod R v ->
   ∀ k' ≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp[look]at h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hm;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1):Bool)=false at h;rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by
       by_contra hc
       rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
     obtain⟨y,hFy,hyk⟩:=tst_sound X hs hm hk;have hy:=(hFy _).symm.trans h
     beta_reduce at hy
     exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t:ℕ} {S:Finset ℕ} {Q:Set ℕ} (hl:Live R m T k t S) (hQ:(S:Set ℕ) ⊆ Q):Sol Z0 m T k Q:=hl.sol.mono le_rfl hQ
lemma front {m T:ℕ} (hR:∀ d a b,(R a=0\/R b=0)->Al R d a b) {k t:ℕ} {S:Finset ℕ} (hl:Live Z0 m T k t S)
   (hm:∀ q < k,¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ)))) :
   Live R m T k t S\/∃ k0 d a b S1,k=k0+1/\R a≠0/\R b≠0/\Bi Z0 d a b S S1/\Live Z0 m T k0 t S1:=by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih =>
   set Q:Set ℕ:={x|R x≠0} with hQ;have hfr:a^^^m ∉ C m (Q ∪ ((insert a U:Finset ℕ):Set ℕ)):=by
     intro hg;apply hm k (by omega)
     refine hl.sol.mono le_rfl fun x hx=>?_
     simp only[Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe]at hx
     rcases hx with rfl|hx
     · exact hg
     · exact Or.inl (Or.inr (by simp[hx]))
   have hfU:a^^^m ∉ U:=fun h=>hfr (Or.inl (Or.inr (by simp[h])));have hfR:R (a^^^m)=0:=by
     by_contra h;exact hfr (Or.inl (Or.inl h))
   have hm':∀ q < k,¬ Sol Z0 m T q (C m (Q ∪ ((insert (a^^^m) U:Finset ℕ):Set ℕ))):=by
     intro q hq hs
     refine hm (q+1) (by omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · simp only[Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe]at hx
       rcases hx with rfl|hx
       · exact Or.inl rfl
       · exact Or.inr (Or.inl (Or.inr (by simp[hx])))
     · exact Or.inr (Or.inr hx)
   rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
   · exact Or.inl (.un h)
   · have nx:x≠a^^^m:=fun e=>hx (e ▸ hfR)
     have ny:y≠a^^^m:=fun e=>hy (e ▸ hfR);have hmV:a^^^m ∈ V:=by
       have:a^^^m ∈ insert x (insert y V):=by rw[← e1];simp
       simp at this
       rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
     have eU:U=insert x (insert y (V.erase (a^^^m))):=by
       ext z
       by_cases hz:z=a^^^m
       · subst hz
         simp[hfU,Ne.symm nx,Ne.symm ny]
       · have:z ∈ insert (a^^^m) U<->z ∈ insert x (insert y V):=by rw[e1]
         simp only[Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and]at this ⊢;exact this
     refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
       ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
     · rw[eU];ext z;simp only[Finset.mem_insert];tauto
     · ext z;simp only[Finset.mem_insert];tauto
     · refine .un ?_
       have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by
         rw[Finset.insert_comm,Finset.insert_erase hmV]
       rw[this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
   set Q:Set ℕ:={x|R x≠0} with hQ;have hb0:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
   by_cases hW:R a≠0/\R b≠0
   · exact Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hb0,hl⟩
   have hal:Al R d0 a b:=hR _ _ _ (by
     by_contra hc;push Not at hc;exact hW hc)
   have hfr:op d0 a b ∉ C m (Q ∪ ((insert a (insert b U):Finset ℕ):Set ℕ)):=by
     intro hg;apply hm k (by omega)
     refine hl.sol.mono le_rfl fun x hx=>?_
     simp only[Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe]at hx
     rcases hx with rfl|hx
     · exact hg
     · exact Or.inl (Or.inr (by simp[hx]))
   have hfU:op d0 a b ∉ U:=fun h=>hfr (Or.inl (Or.inr (by simp[h])));have hfa:op d0 a b≠a:=fun h=>hfr (Or.inl (Or.inr (by simp[h])));have hfb:op d0 a b≠b:=fun h=>hfr (Or.inl (Or.inr (by simp[h])));have hfR:R (op d0 a b)=0:=by
     by_contra h;exact hfr (Or.inl (Or.inl h))
   have hm':∀ q < k,¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
     intro q hq hs
     refine hm (q+1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · simp only[Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe]at hx
       rcases hx with rfl|hx
       · exact Or.inl rfl
       · exact Or.inr (Or.inl (Or.inr (by simp[hx])))
     · exact Or.inr (Or.inr hx)
   rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
   · exact Or.inl (.bi hab hal h)
   · set o:=op d0 a b with ho
     have nx:x≠o:=fun e=>hx (e ▸ hfR);have ny:y≠o:=fun e=>hy (e ▸ hfR);have hmV:o ∈ V:=by
       have:o ∈ insert x (insert y V):=by rw[← e1];simp
       simp at this
       rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
     have eU:U=insert x (insert y (V.erase o)):=by
       ext z
       by_cases hz:z=o
       · subst hz
         simp[hfU,Ne.symm nx,Ne.symm ny]
       · have:z ∈ insert o U<->z ∈ insert x (insert y V):=by rw[e1]
         simp only[Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and]at this ⊢;exact this
     refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
     · rw[eU];ext z;simp only[Finset.mem_insert]
       constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
     · ext z;simp only[Finset.mem_insert]
       constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
     · refine .bi hab hal0 ?_
       have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
         rw[Finset.insert_comm,← ho,Finset.insert_erase hmV]
       rw[this];exact hl1
lemma Min.Z {m T k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S):Min Z0 m T k t S:=⟨h.1.rel fun d a b _=>al0 d a b,h.2⟩
lemma NK.toR {m T k t:ℕ} {S:Finset ℕ} (h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨fun d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel fun d a b _=>al0 d a b) (hl.rel fun d a b _=>al0 d a b),
   fun a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _=>al0 d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma one_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ} {f:ℕ->ℕ->ℕ->List W->Bool}
   (hF:∀ (k t z:ℕ) (v:List W) (S:Finset ℕ),f k t z v=false->StOk P T l k z v S->(∀ w ∈ v,w.r=R w.s) ->
     ∀ k' ≤ k,Live Z0 m T k' t S->(∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))->False)
   {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hcod:∀ w ∈ v,w.r=R w.s) (hlen:2 ≤ v.length)
   {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))
   (hy:y=0\/(y=1/\v.length+t=k/\NK Z0 m T k' t S))
   (h2:mv (look l m g K) l m g k t z v y=false)
   (h1:∀ a ∈ v,∀ c ∈ v,a.s≠c.s->a.r≠0->c.r≠0->∃ go:(L_meta_35038.X->L_meta_35038.X->Bool)->List L_meta_35038.X->Bool,
     node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go=false /\
     ∀ h,go h (v.map (mkx (pos' t) l (wst (pos' t) l v)))=false ->
       h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c)=false \/
       h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a)=false):False:=by
 have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;have hcard:=hs.rep.card
 rcases front hR2 hl hmW with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hb,hl1⟩
 · exact mv_sound X hR (look_sound X hR K) hs (fun w hw=>Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR,hmin.2⟩ (hy.imp id fun⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨wb,hwb,rfl⟩:=hs.rep.mem.1 hb.sub.2.1;obtain⟨go,hg1,hg2⟩:=h1 wa hwa wb hwb hb.1 (by rw[hcod wa hwa];exact ha) (by rw[hcod wb hwb];exact hb');obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;rw[hs.rep.inj ha hwa hax,hs.rep.inj hc hwb hcy];exact hg2 h hp) hg1
   have hfr:R (op d wa.s wb.s)=0:=by
     by_contra hne
     refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
     have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
     rcases hx' with rfl|hx'
     · exact Or.inl (Or.inl hne)
     · exact Or.inl (Or.inr hx')
   refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
   · intro w hw
     rcases hmem w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,hfr]
     · exact hcod w h
   · intro q hq hs'
     refine hmW (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · have hx':=hb.sub.2.2 hx
       simp only[Finset.mem_insert]at hx'
       rcases hx' with rfl|hx'
       · exact Or.inl rfl
       · exact Or.inr (Or.inl (Or.inr hx'))
     · exact Or.inr (Or.inr hx)
lemma or_false' {a b:Bool} (h:(Bool.rec (motive:=fun _=>Bool) b true a:Bool)=false):a=false/\b=false:=by
 clear X
 cases a<;>simp_all
theorem look1_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ}:∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
   look1 l m g K fuel k t z v=false->StOk P T l k z v S->(∀ w ∈ v,w.r=R w.s) ->
     ∀ k' ≤ k,Live Z0 m T k' t S->(∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp[look1]at h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hl hmW;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
       (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1):Bool)=false at h
   rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by
       by_contra hc
       rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
     have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have hy:=(hFy _).symm.trans h
     beta_reduce at hy
     obtain⟨hy1,hy2⟩:=or_false' X hy
     refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr=>⟨pairsS,hy1,fun h hp=>?_⟩
     exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_35038.X.s e))
end sound
def rawP:List ℕ:=[0xfffff81f07c1f0000000000004000400220044008006000000080000908010801800000024140080060011002200400312400c000000000000000000000000000000000000000000000000000000000000000004224c024498204224c080c9840844981085308108930408447041112559c0f83e0f8224c000800000000005100020007ff800400000000084000dffe008000021a0007ff802880010003ffdb6fffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x3fffff0000000000000000000003ffffe03e0fffffbc007dc0000000040010c010c822808c411c08c0020841918429604318430004210a48421c10c4114086210e08630c2280000000000000000000000000000000000000000000000000000000000000000084090048120408409116a9200100920200a4102012408522aa01f01446a9e003ee00409000600000000043140002fff000003040008c000b0000c00002210002c2fff000218a00017ff800186000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x7ffffe000000003ffffef800fffffbdf70000000000000404c004c902a02e005802c01000099400a9280b800b0105804a5b009804c4815027004c0263600a8000000000000000000000000000000000000000000000000000000000000000010842009084081084202030408209042496c800410481062a327c001864c9efb80000842001002000000058157ff800000001800000a0000b5ffe0000182c0002d80000002c0abffc0000001b0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3fffff0000000000000000000000000007ffffe03ffffefbee00000000000000000008010818c828b68041808304180002105149070010601060804a41c0008304185b4021404282142488700000000000000000000000000000000000000000000000000000000000000000200905ae1208001090400c209001220802301210a67100433237df700880c0080200809040c00800060005b40000000000004010000adffe000000000c02d7ff8000000002da000000000001b6fffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x3fffff00000007ffffef80000000000000000000000000000004009040b0000005000a00502002016000140001400141a500090000120090124005800b0058000140000000000000000000000000000000000000000000000000000000000000000041103830207102210384300721463c708440e018c47e7c8403c08202100f0210842111038200200006fff0000000000000030015ffe00000000000000da800000000000002daabffd7ffbffc00000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x1fffff80000003fffff7ffffef00000000000000000000000000000000001000442e002c0000016002c01606b4809800098000980098135102e01205c02e0000016002c016000058000000000000000000000000000000000000000000000000000000000000000008201c0c003820c3e1c08403801843f83087f07a0078001003c01042400f004200842201c18002afff00000000000000000035b4000000000000000000daad7ffadafff7ff80000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1fffff80000001fffffbfffff780000000000000000000000000000000000000000000000352d013001300000098013009804a68ae0012e0042e012e000000b00001600b0000005800b005800016000000000000000000000000000000000000000000000000000000000000000000fc1e01003c00083fe0107fc03c07c0000f800000f8002007c00208401f000841100401e01ad68000000000000000000000035b55ffeadffeb5ffedffe000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1fffffbfffff7c0000000000000000000000000000000000000000000000000000000000025a911c009c002480e001c00e0000003000030000300030000000c00001800c0000006000c006000018000000000000000000000000000000000000000000000000000000000000000000ffe001ffc003efc0001f800001f80003f000043f000041f800041007e000108220883e001ad6aafff6fff5b557ffafff7ff8000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def rawL (E:List (ℕ × ℕ)):List ℕ:=rawP ++ E.map xw
def six:List (ℕ × ℕ):=[]
def rawG:List ℕ:=rawL six
def FPM:ℕ:=2 ^ 256 - 1
def FULL:ℕ:=2 ^ NN - 1
def TG:ℕ:=0xfffffdfffffbefffffdfffffbdfffffbfffff7bfffff7dfffff7df77ffffdefbbeefbfffdad6aafff6fff5b557ffafff7ffb5b55ffeadffeb5ffedffedaad7ffadafff7ffadaabffd7ffbffdb6ffffffffffffffffffefffffffffffffefefffffffefffffffafffeffeefefeaa00
def kz (Z:ℕ):ℕ:=(List.range 8).foldr (fun i x=>bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG:AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt:TG < 2 ^ NN:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt:AA < 2 ^ NN:=by decide +kernel
lemma lz_lg (Z i:ℕ) (h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i/\AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by
   simp only[lz,nl,tBA,bAT]at h;exact h.1
 have hT:TG.testBit i=true:=by
   have:=congrArg (fun x=>x.testBit i) AA_TG
   simp[hA]at this;exact this
 have m1:(mz Z).testBit i=true:=by simp[mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by
   simp only[mz,no,tBO,Nat.shiftLeft_eq,bOT]
   right
   change (lz Z<<<NN).testBit (NN+i)=true;rw[Nat.testBit_shiftLeft];simp[h]
 refine⟨⟨m1,m2,?_,?_⟩,hA⟩
 · simp only[tz,nl,tBA,hT,m1];rfl
 · simp only[tz,nl,tBA]
   rw[Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def segGood (w o:ℕ) (s:ℕ × ℕ):Bool :=
 Nat.beq ((w>>>(o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w>>>(o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good:rawG.all (fun w=>segsX.all (segGood w 0)&&segsY.all (segGood w NN))=true:=by decide +kernel
lemma segGood_eq {w o:ℕ} {s:ℕ × ℕ} (h:segGood w o s=true) {i j:ℕ} (h1:s.1 < i) (h2:i < s.2) (h3:s.1 < j) (h4:j < s.2) :
   w.testBit (o+i)=w.testBit (o+j):=by
 have key:∀ i,s.1 < i->i < s.2->w.testBit (o+i)=((w>>>(o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by
   intro i h1 h2;rw[Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show o+s.1+1+(i - s.1 - 1)=o+i by omega]
   simp[show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
 rw[key i h1 h2,key j h3 h4];simp only[segGood,bOT,nBE]at h
 rcases h with h|h<;>rw[h]
 · simp
 · rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
   simp[show i - s.1 - 1 < s.2 - s.1 - 1 by omega,show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w:ℕ} (hw:w ∈ rawG) (Z:ℕ):Good (lz Z) (w&&&mz Z):=by
 have h:=lAE.1 raw_good w hw;simp only[bAT,lAE]at h
 refine⟨fun i j hij h1 h2=>?_,fun i j hij h1 h2=>?_⟩<;>obtain⟨s,hs,a1,a2,a3,a4⟩:=hij
 · have:=segGood_eq (h.1 s hs) a1 a2 a3 a4
   simp only[Nat.zero_add]at this;rw[tBA,tBA,this,(lz_lg Z i h1).1.1,(lz_lg Z j h2).1.1]
 · have:=segGood_eq (h.2 s hs) a1 a2 a3 a4
   rw[tBA,tBA,this,(lz_lg Z i h1).1.2.1,(lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d:ℕ) (L:List ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by
 change (pL L<<<5)+d=_;rw[Nat.shiftLeft_eq];ring
lemma pL_pk (L:List ℕ):pL L=pk L.length (fun j=>L.getD j 0):=by
 induction L with
 | nil=>simp[pL,pk]
 | cons d L ih =>
   rw[pL_cons,ih,pk,pk,List.length_cons,Finset.sum_range_succ',Finset.mul_sum];simp only[Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ]
   congr 1
   refine Finset.sum_congr rfl fun j _=>?_
   rw[show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma pL_bit {L:List ℕ} (h:∀ d ∈ L,d ≤ 1):∀ i,(pL L).testBit i=true<->(i % 5=0/\i / 5 < L.length/\L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp[pL]
 | cons d L ih =>
   intro i;have hd:=h d (by simp);have ih:=ih fun x hx=>h x (by simp[hx]);rw[pL_cons,Nat.testBit_two_pow_mul_add _ (by omega)]
   split_ifs with hi
   · have:i / 5=0:=by omega
     rw[this]
     rcases Nat.eq_zero_or_pos i with rfl|hp
     · interval_cases d<;>simp
     · constructor
       · intro hb
         have:d.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
         rw[this]at hb;simp at hb
       · intro hb;omega
   · rw[ih,show i / 5=(i - 5) / 5+1 by omega]
     simp only[List.length_cons,List.getD_cons_succ]
     constructor
     · rintro⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
     · rintro⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
lemma pL_isPk {L:List ℕ} (h:∀ d ∈ L,d ≤ 1):isPk L.length (pL L):=fun i hi=>by
 have:=(pL_bit h i).1 hi;exact⟨this.1,this.2.1⟩
def bit01 (b:Bool):ℕ:=bif b then 1 else 0
def mkW (P:List ℕ) (s:ℕ):W:=⟨s,pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) 0)),pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) n)),
 Nat.lor (pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) n))),3⟩
lemma mkW_ok (P:List ℕ) (s:ℕ):WOk P (mkW P s):=by
 have h01:∀ f:ℕ->Bool,∀ d ∈ P.map (fun n=>bit01 (f n)),d ≤ 1:=by
   intro f d hd;simp only[lMM]at hd;obtain⟨n,_,rfl⟩:=hd;cases f n<;>simp[bit01]
 have bt:∀ f:ℕ->Bool,∀ j < P.length,(pL (P.map fun n=>bit01 (f n))).testBit (5*j)=true->f (P.getD j 0)=true:=by
   intro f j hj h;have h:=((pL_bit (h01 f) _).1 h).2.2;rw[show 5*j / 5=j by omega,lGD,List.getElem?_map,lGE hj]at h
   rw[lGD,lGE hj];simp at h ⊢
   cases hf:f P[j]<;>simp[bit01,hf]at h ⊢
 refine⟨?_,?_,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
 · have:=pL_isPk (h01 fun n=>Nat.beq (Nat.land s n) 0);rwa[lLM]at this
 · have:=pL_isPk (h01 fun n=>Nat.beq (Nat.land s n) n);rwa[lLM]at this
 · exact Nat.eq_of_beq_eq_true (bt (fun n=>Nat.beq (Nat.land s n) 0) j hj h)
 · exact Nat.eq_of_beq_eq_true (bt (fun n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o:W) (v:List W):List W:=List.rec (motive:=fun _=>List W) [o]
 (fun w t ih=>Bool.rec (motive:=fun _=>List W) (w :: ih) (Bool.rec (motive:=fun _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P:List ℕ) (m:ℕ) (L:List ℕ):List W:=List.rec (motive:=fun _=>List W) []
 (fun w _ ih=>Bool.rec (motive:=fun _=>List W) (Bool.rec (motive:=fun _=>List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v:List W):(List W->Bool)->Bool:=List.rec (motive:=fun _=>(List W->Bool)->Bool) (fun h=>h [])
 (fun w _ ih h=>st w.s fun s=>st w.a fun a=>st w.b fun b=>st w.c fun c=>ih fun r=>h (⟨s,a,b,c,w.r⟩ :: r)) v
def anySub (d:Bool) (l:ℕ) (v:List W):ℕ->(List W->Bool)->Bool:=List.rec (motive:=fun _=>ℕ->(List W->Bool)->Bool) (fun _ h=>h [])
 (fun w t ih c h=>Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
   (st (Nat.lor c (sp d l w.s)) fun c=>ih c fun r=>h (w :: r))) v
def sumc (v:List W):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.add w.c ih) v
def MM:ℕ:=214
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H:ℕ) (h:X->X->Bool) (xs:List X):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun a r ih=>Bool.rec (motive:=fun _=>Bool) ih true
   (scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
     (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p:ℕ) (v:List W):Bool:=Bool.rec (motive:=fun _=>Bool)
 (List.rec (motive:=fun _=>Bool) false (fun w _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
   (child (fun z r=>topC l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
   (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v:List W):∀ h,frc v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
   intro h;change st w.s (fun s=>st w.a fun a=>st w.b fun b=>st w.c fun c=>frc v fun r=>h (⟨s,a,b,c,w.r⟩ :: r))=_;simp only[st_eq];rw[ih]
lemma anySub_false {d:Bool} {l:ℕ} {v:List W}:∀ {c:ℕ} {h:List W->Bool},(∀ i,c.testBit i=true->l.testBit i=true)->anySub d l v c h=false ->
   ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true\/(cov d l r).testBit i=true)->h r=false:=by
 induction v with
 | nil=>intro c h _ hh r hr _;rw[List.sublist_nil.1 hr];exact hh
 | cons w v ih =>
   intro c h hcl hh r hr hcov;change (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
     (st (Nat.lor c (sp d l w.s)) fun c=>anySub d l v c fun r=>h (w :: r)):Bool)=false at hh
   rw[bR,bR,st_eq]at hh
   cases h1:anySub d l v (Nat.lor c (sp d l w.s)) (fun r=>h (w :: r)) with
   | true=>rw[h1]at hh;simp at hh
   | false =>
     rw[h1,Bool.cond_false]at hh;have hc2:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by
       intro i hi;obtain⟨w',_,hw'⟩:=(cov_bit _ _ _ _).1 hi;rw[sp_bit,bAT]at hw';exact hw'.1
     cases hr with
     | cons _ hr =>
       have:Nat.beq (Nat.lor c (cov d l v)) l=true:=by
         rw[nBE];apply Nat.eq_of_testBit_eq;intro i;rw[no,tBO]
         cases hli:l.testBit i with
         | false =>
           by_contra hc
           rw[Bool.not_eq_false,bOT]at hc
           rcases hc with h|h
           · rw[hcl i h]at hli;simp at hli
           · rw[hc2 i h]at hli;simp at hli
         | true =>
           rcases hcov i hli with h|h
           · rw[h];rfl
           · obtain⟨w',hw',h2⟩:=(cov_bit _ _ _ _).1 h
             rw[(cov_bit d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
       rw[this,Bool.cond_true]at hh;exact ih hcl hh r hr hcov
     | cons_cons _ hr =>
       rename_i r'
       refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
       · intro i hi
         rw[no,tBO,bOT]at hi
         rcases hi with h|h
         · exact hcl i h
         · rw[sp_bit,bAT]at h;exact h.1
       · intro i hi
         rw[no,tBO,bOT]
         rcases hcov i hi with h|h
         · exact Or.inl (Or.inl h)
         · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h
           rw[no,tBO,bOT]at h
           rcases h with h|h
           · exact Or.inl (Or.inr h)
           · exact Or.inr h
lemma addS_cons (o w:W) (t:List W):addS o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t:=by
 change Bool.rec (motive:=fun _=>List W) (w :: addS o t) (Bool.rec (motive:=fun _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (fun a b=>b.s < a.s)
lemma addS_spec {o:W} {v:List W} (hv:Srt v):Srt (addS o v)/\(∀ w ∈ addS o v,w=o\/w ∈ v) /\
   (∃ w ∈ addS o v,w.s=o.s)/\∀ w ∈ v,w ∈ addS o v:=by
 induction v with
 | nil=>exact⟨List.pairwise_singleton _ _,by simp[addS],⟨o,by simp[addS],rfl⟩,by simp⟩
 | cons x t ih =>
   have hp:=List.pairwise_cons.1 hv;obtain⟨i1,i2,i3,i4⟩:=ih hp.2;rw[addS_cons]
   cases h1:Nat.ble x.s o.s with
   | true =>
     have hle:=Nat.le_of_ble_eq_true h1
     cases h2:Nat.beq o.s x.s with
     | true=>exact⟨hv,fun w hw=>Or.inr hw,⟨x,by simp,(Nat.eq_of_beq_eq_true h2).symm⟩,fun w hw=>hw⟩
     | false =>
       have hne:o.s≠x.s:=fun e=>by rw[e,Nat.beq_refl]at h2;simp at h2
       refine⟨List.pairwise_cons.2 ⟨fun w hw=>?_,hv⟩,fun w hw=>by simpa using hw,⟨o,by simp,rfl⟩,fun w hw=>by simp at hw ⊢;tauto⟩
       simp only[lMC]at hw
       rcases hw with rfl|hw
       · omega
       · have:=hp.1 w hw;omega
   | false =>
     have hlt:o.s < x.s:=by
       by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at h1;simp at h1
     refine⟨List.pairwise_cons.2 ⟨fun w hw=>?_,i1⟩,fun w hw=>?_,?_,fun w hw=>?_⟩
     · rcases i2 w hw with rfl|h
       · exact hlt
       · exact hp.1 w h
     · simp only[Bool.cond_false,lMC]at hw ⊢
       rcases hw with rfl|hw
       · simp
       · rcases i2 w hw with h|h<;>simp[h]
     · obtain⟨w,hw,e⟩:=i3;exact⟨w,by simp[hw],e⟩
     · simp only[Bool.cond_false,lMC]at hw ⊢
       rcases hw with rfl|hw
       · simp
       · exact Or.inr (i4 w hw)
lemma avl_spec (P:List ℕ) (m:ℕ) (L:List ℕ):Srt (avl P m L)/\(∀ w ∈ avl P m L,∃ x ∈ L,w=mkW P (x&&&m)) /\
   ∀ x ∈ L,x&&&m≠0->x&&&m≠m->∃ w ∈ avl P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact⟨List.Pairwise.nil,by simp[avl],by simp⟩
 | cons y L ih =>
   obtain⟨i1,i2,i3⟩:=ih;have e:avl P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L):=by
     change Bool.rec (motive:=fun _=>List W) (Bool.rec (motive:=fun _=>List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0)=_
     cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
   have old:∀ w ∈ avl P m L,∃ x ∈ y :: L,w=mkW P (x&&&m):=fun w hw=>by
     obtain⟨x,hx,e⟩:=i2 w hw;exact⟨x,by simp[hx],e⟩
   rw[e]
   cases h1:Nat.beq (Nat.land y m) 0 with
   | true =>
     refine⟨i1,old,fun x hx h2 h3=>?_⟩
     simp only[lMC]at hx
     rcases hx with rfl|hx
     · exact absurd (Nat.eq_of_beq_eq_true h1) h2
     · exact i3 x hx h2 h3
   | false =>
     cases h1':Nat.beq (Nat.land y m) m with
     | true =>
       refine⟨i1,old,fun x hx h2 h3=>?_⟩
       simp only[lMC]at hx
       rcases hx with rfl|hx
       · exact absurd (Nat.eq_of_beq_eq_true h1') h3
       · exact i3 x hx h2 h3
     | false =>
       obtain⟨j1,j2,j3,j4⟩:=addS_spec (o:=mkW P (Nat.land y m)) i1
       refine⟨j1,fun w hw=>?_,fun x hx h2 h3=>?_⟩
       · rcases j2 w hw with rfl|h
         · exact⟨y,by simp,rfl⟩
         · exact old w h
       · simp only[lMC]at hx
         rcases hx with rfl|hx
         · exact j3
         · obtain⟨w,hw,e⟩:=i3 x hx h2 h3;exact⟨w,j4 w hw,e⟩
lemma pairsC_false {H:ℕ} {h:X->X->Bool} {xs:List X} (hp:pairsC H h xs=false) :
   xs.Pairwise (fun a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (pairsC H h r) true
     (scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r):Bool)=false at hp
   rw[bR]at hp;rw[List.pairwise_cons]
   constructor
   · intro b hbm hi
     have h1:scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
       revert hp
       cases scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
     have h2:=scan_false h1 b hbm
     beta_reduce at h2
     rw[bR]at h2;have h3:hb H (Nat.add a.s b.s)=true:=hi;rwa[h3,Bool.cond_true]at h2
   · apply ih;revert hp;cases pairsC H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (fun r=>M.any (fun p=>hb p.1 r))&&M.any (fun p=>Nat.beq p.2 1)
lemma hb_mod (H x:ℕ):hb H x=hb H (x % MM):=by
 unfold hb;change Nat.beq ((H>>>(x % MM))&&&1) 1=Nat.beq ((H>>>(x % MM % MM))&&&1) 1;rw[Nat.mod_mod]
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma topC_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ × ℕ)}
   (hM:mFull M=true) (h:∀ p ∈ M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk P T l k z v S) (hcod:∀ w ∈ v,w.r=R w.s)
   {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ)))):False:=by
 simp only[mFull,bAT,lAE,lMR,lAN]at hM;obtain⟨hM1,p0,hp0,hp1⟩:=hM;have un:∀ p ∈ M,2 ≤ v.length/\tst (pos' t) l (k+1 - t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
     (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))=false:=by
   intro p hp;have h:=h p hp;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
     (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1):Bool)=false at h
   rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h
     refine⟨?_,h⟩
     by_contra hc
     rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have un2:=fun p hp=>(hFy _).symm.trans (un p hp).2
 refine one_sound X hR hR2 (K:=K) (f:=look1 l m g K K) (look1_sound X hR hR2 (K:=K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
 · have:=(or_false' X (un2 p0 hp0)).2
   rw[bR,hp1,cond_true]at this;exact this
 · intro a ha c hc hne har hcr
   obtain⟨p,hpM,hpb⟩:=hM1 ((a.s+c.s) % MM) (Nat.mod_lt _ (by decide));rw[← hb_mod]at hpb
   refine⟨_,(or_false' X (un2 p hpM)).1,fun h hp=>?_⟩
   have hpw:=pairsC_false hp
   have:Std.Symm (fun a b:L_meta_35038.X=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) :=
     ⟨fun a b h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
   exact (hpw.imp (S:=fun a b=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) fun h e=>Or.inl (h e)).forall
     (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_35038.X.s e)) hpb
end sound
def WZ (E:List (ℕ × ℕ)) (Z:ℕ):Set ℕ:={x|∃ w ∈ rawL E,x=w&&&mz Z}
def Imp (E:List (ℕ × ℕ)) (Z L:ℕ):Prop:=∀ q < L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (fun e=>mz e.1)
def pOk (Z:ℕ) (Q:List (ℕ × ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (fun e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
 !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def pwr (E:List (ℕ × ℕ)) (Z:ℕ):ℕ:=(E.map fun e=>Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):Bool :=
 (fun l=>(fun m=>(fun P=>(fun g=>(fun B=>(fun p =>
   frc (avl P m (rawL E)) (fun v=>st l fun l=>st m fun m=>st g fun g=>st B fun B=>st p fun p =>
     anySub (pos t) l v 0 (fun r=>startv l m g B K t p H ph r)))
   (pwr E Z)) (pL (Q.map fun e=>16+(K - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by
 simp only[tz,nl,Nat.and_assoc];rw[Nat.and_comm (mz Z),h]
lemma Im_WZ {E:List (ℕ × ℕ)} {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z') {S:Finset ℕ} (hS:(S:Set ℕ) ⊆ WZ E Z):Im (mz Z') S ⊆ WZ E Z':=by
 rintro x ⟨y,hy,rfl⟩
 obtain⟨w,hw,rfl⟩:=hS hy;exact⟨w,hw,by simp only[Nat.and_assoc];rw[Nat.and_comm (mz Z),h]⟩
lemma sumc_eq {P:List ℕ} {v:List W} (hw:∀ w ∈ v,WOk P w):sumc v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp[sumc,pk,cnt]
 | cons w v ih =>
   change w.c+sumc v=_;rw[ih fun x hx=>hw x (by simp[hx]),fl_pk (hw w (by simp)),pk_add];exact pk_congr fun j _=>by rw[cnt_cons]
lemma pk16 (Q:List (ℕ × ℕ)) (K:ℕ):pL (Q.map fun e=>16+(K - e.2))=pk (PZ Q).length (fun j=>16+(K - (Q.getD j (0,K)).2)):=by
 rw[pL_pk,PZ,lLM,lLM]
 refine pk_congr fun j hj=>?_
 simp only[lGD,List.getElem?_map,lGE hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ × ℕ)) (Z:ℕ):ℕ->ℕ:=fun s=>if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E:List (ℕ × ℕ)) (Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:=by
 ext x;simp only[RZ,Set.mem_setOf_eq];split_ifs with h<;>simp[h]
lemma RZ_R (E:List (ℕ × ℕ)) (Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h;have h3:∀ x,RZ E Z x≠0->RZ E Z x=3:=by
   intro x hx;unfold RZ at hx ⊢;split_ifs at hx ⊢ with h
   · rfl
   · simp at hx
 unfold Al at h;rw[h3 a ha,h3 b hb]at h
 cases d<;>simp at h
lemma RZ_R2 (E:List (ℕ × ℕ)) (Z:ℕ):∀ d a b,(RZ E Z a=0\/RZ E Z b=0)->Al (RZ E Z) d a b:=by
 intro d a b h;unfold Al
 rcases h with h|h<;>rw[h]<;>simp
lemma hasP_ok {p:ℕ} {v:List W} (h:p=0\/∃ w ∈ v,w.s=p):hasP p v=true:=by
 unfold hasP;rw[bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 · rfl
 · have:(List.rec (motive:=fun _=>Bool) false (fun w' _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq w'.s w.s)) v:Bool)=true:=by
     induction v with
     | nil=>simp at hw
     | cons x v ih =>
       change (Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>Bool) false (fun w' _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq w'.s w.s)) v:Bool) true (Nat.beq x.s w.s):Bool)=true;rw[bR];simp only[lMC]at hw
       rcases hw with rfl|hw
       · rw[Nat.beq_refl];rfl
       · rw[ih hw];cases Nat.beq x.s w.s<;>rfl
   rw[this];cases Nat.beq w.s 0<;>rfl
lemma rawL_sub {E:List (ℕ × ℕ)} (hE:∀ e ∈ E,e ∈ six) {w:ℕ} (hw:w ∈ rawL E):w ∈ rawG:=by
 simp only[rawG,rawL,List.mem_append,lMM]at hw ⊢
 rcases hw with h|⟨e,he,rfl⟩
 · exact Or.inl h
 · exact Or.inr ⟨e,hE e he,rfl⟩
theorem imp_of {E Q:List (ℕ × ℕ)} {Z L:ℕ} (hE:E=[]\/∃ e ∈ six,E=[e]/\Imp [] Z L) (hp:pOk Z Q=true) (hL:L ≤ 15) (hI:∀ e ∈ Q,Imp E e.1 e.2)
   (hb:(∃ e ∈ Q,L ≤ e.2)\/∀ t < L,∃ M:List (ℕ × ℕ),mFull M=true/\∀ p ∈ M,chk E Q Z (L - 1) t p.1 p.2=false):Imp E Z L:=by
 intro q hq hsol;simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;obtain⟨⟨hp0,hp1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀ e ∈ E,e ∈ six:=by
   rcases hE with rfl|⟨e,he,rfl,_⟩
   · simp
   · intro e' he';simp only[List.mem_singleton]at he';rw[he'];exact he
 classical
 have hex:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩;have hqL:Nat.find hex < L:=lt_of_le_of_lt (Nat.find_min' hex hsol) hq;obtain⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live;have hCS:C (mz Z) (S:Set ℕ) ⊆ C (mz Z) (WZ E Z):=by
   rintro x (hx|hx)
   · exact hS hx
   · exact Or.inr hx
 have hkeq:k=Nat.find hex:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS));have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,fun q' hq' hs=>Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩;have hbd:∀ x ∈ S,x&&&mz Z=x:=by
   intro x hx
   rcases hS hx with ⟨w,_,rfl⟩|h
   · rw[Nat.and_assoc,Nat.and_self]
   · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd;have hSW:(S:Set ℕ) ⊆ WZ E Z:=by
   intro x hx
   rcases hS hx with h|h
   · exact h
   · simp at h;rcases h with rfl|rfl
     · exact absurd hx h0
     · exact absurd hx h1
 have hproj:∀ e ∈ Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=by
   intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀ e ∈ Q,∀ q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):=by
   intro e he q hq hs;have h3:=(hproj e he).1;rw[tz_sub h3]at hs;exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 rcases hb with ⟨e,he,hle⟩|hb
 · have h3:=hproj e he
   obtain⟨q',hq',hs'⟩:=hm.const h3.1 (by rw[tz_sub h3.1];exact h3.2.1) (by rw[tz_sub h3.1];exact h3.2.2);exact hno e he q' (by omega) hs'
 have hpw:pwr E Z=0\/pwr E Z ∈ S:=by
   rcases hE with rfl|⟨e,he,rfl,hraw⟩
   · exact Or.inl rfl
   · by_contra hc
     push Not at hc
     refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
     intro x hx;obtain⟨w,hw,rfl⟩:=hSW hx;simp only[rawL,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton]at hw
     rcases hw with hw|rfl
     · exact Or.inl ⟨w,by simp[rawL,hw],rfl⟩
     · have hx:xw e&&&mz Z ∈ S:=by simpa using hx
       exact absurd (show pwr [e] Z ∈ S from hx) hc.2
 obtain⟨M,hMf,hchk⟩:=hb t (by omega);obtain⟨a1,a2,a3⟩:=avl_spec (PZ Q) (mz Z) (rawL E);set v:=(avl (PZ Q) (mz Z) (rawL E)).filter (fun w=>decide (w.s ∈ S)) with hv;have hsub:v.Sublist (avl (PZ Q) (mz Z) (rawL E)):=List.filter_sublist;have hnd:(v.map W.s).Nodup:=by
   rw[List.Nodup,List.pairwise_map];exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
 have hrep:Rep v S:=by
   refine⟨hnd,Finset.ext fun x=>?_⟩
   rw[lMT,lMM]
   constructor
   · rintro⟨w,hw,rfl⟩
     rw[hv,lMF]at hw;simpa using hw.2
   · intro hx
     obtain⟨w,hw,rfl⟩:=hSW hx;obtain⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx));exact⟨w',by rw[hv,lMF];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have hwok:∀ w ∈ v,WOk (PZ Q) w:=by
   intro w hw;obtain⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _
 have hcod:∀ w ∈ v,w.r=RZ E Z w.s:=by
   intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
   have:x&&&mz Z ∈ WZ E Z:=⟨x,hx,rfl⟩
   change 3=RZ E Z (x&&&mz Z);rw[RZ,if_pos this]
 have hgood:∀ w ∈ v,Good (lz Z) w.s:=by
   intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wire_good (rawL_sub hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1) ∈ Q:=by
   intro j hj;rw[hPlen]at hj;simp[PZ,lGD,List.getElem?_map,lGE hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
   refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
   · obtain⟨e1,e2⟩:=hPget j hj
     have h3:=hproj _ e2;rw[e1,tz_sub h3.1];exact h3
   · rw[pL_pk,lLM,hPlen]
     refine pk_congr fun j hj=>?_
     rw[lGD,List.getElem?_map,lGE hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L - 1) (fun j=>L - 1 - (Q.getD j (0,L - 1)).2) S:=by
   intro j hj q hq;obtain⟨e1,e2⟩:=hPget j hj;have hq':q+(L - 1 - (Q.getD j (0,L - 1)).2) < L - 1:=hq;rw[e1];exact hno _ e2 q (by omega)
 have hle:=cnt_le X hrep hwok hcl hm (by omega);have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v S:=by
   refine⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,?_⟩
   rw[sumc_eq hwok,pk16,pk_sub];intro j hj;have:=hle j hj;omega
 have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v).testBit i=true:=by
   intro i hli
   right
   rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hrep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,pos_eq,hs];rfl⟩
 have hsz:=hm.size.1;have hcard:=hrep.card;have hble:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by
   change v.length ≤ L - 1+1 - t;omega)
 have hhas:hasP (pwr E Z) v=true:=hasP_ok (hpw.imp id fun h=>hrep.mem.1 h);have all:∀ p ∈ M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v=false:=by
   intro p hpM;have h2:=hchk p hpM;simp only[chk,frc_eq,st_eq]at h2;have h3:=anySub_false (by simp) h2 v hsub hcov;simp only[startv,bR,hhas,hble,Bool.cond_true]at h3;exact child_sound X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
 refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
 intro q hq hs;rw[RZ_set]at hs
 refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
 rintro x ((hx|hx)|hx)
 · exact Or.inl hx
 · exact Or.inl (hSW hx)
 · exact Or.inr hx
def FF:ℕ:=2 ^ MM - 1
lemma ffull:mFull [(FF,1)]=true:=by decide +kernel
noncomputable def okT (E Q:List (ℕ × ℕ)) (Z L:ℕ) (ts:List ℕ):Bool:=ts.all (fun t=>!chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q:List (ℕ × ℕ)) (e:ℕ × ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15&&(Q.any (fun x=>Nat.ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q:List (ℕ × ℕ)} {e:ℕ × ℕ} (hE:E=[]\/∃ e' ∈ six,E=[e']/\Imp [] e.1 e.2) (h:okE E Q e=true) (hI:∀ e' ∈ Q,Imp E e'.1 e'.2):Imp E e.1 e.2:=by
 simp only[okE,okT,bAT,bOT,lAN,lAE,lMR,Bool.not_eq_true']at h
 refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun⟨x,hx,hx2⟩=>⟨x,hx,Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
   ⟨[(FF,1)],ffull,fun p hp=>?_⟩)
 simp only[List.mem_singleton]at hp;subst hp;exact h t ht
def pr (T:List (ℕ × ℕ)) (Z:ℕ):List (ℕ × ℕ):=T.filter (fun e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
noncomputable def okS (T:List (ℕ × ℕ)) (Z K:ℕ) (p:ℕ × ℕ × ℕ):Bool:=!chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M:List (ℕ × ℕ × ℕ)) (t:ℕ):List (ℕ × ℕ):=(M.filter (fun p=>Nat.beq p.1 t)).map Prod.snd
def okP (T:List (ℕ × ℕ)) (Z L:ℕ) (M:List (ℕ × ℕ × ℕ)):Bool:=pOk Z (pr T Z)&&Nat.ble L 15&&(List.range L).all (fun t=>mFull (selT M t))
lemma one1 {Z L:ℕ} (h:Imp [] Z L):∀ e ∈ [(Z,L)],Imp [] e.1 e.2:=fun e he=>by
 simp only[List.mem_singleton]at he;subst he;exact h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m:ℕ)
def gv (w:List ℕ) (g:Gate):ℕ:=match g.op,g.inputs with
 | .and,[]=>m
 | .and,[i]=>w.getD i 0
 | .and,i :: j :: _=>w.getD i 0&&&w.getD j 0
 | .or,[]=>0
 | .or,[i]=>w.getD i 0
 | .or,i :: j :: _=>w.getD i 0|||w.getD j 0
 | .not,[]=>m
 | .not,i :: _=>w.getD i 0^^^m
 | _,_=>0
def ex (gs:List Gate) (w:List ℕ):List ℕ:=gs.foldl (fun w g=>w ++ [gv m w g]) w
lemma getD_mem {S:Set ℕ} {w:List ℕ} (hw:∀ x ∈ w,x ∈ S) (h0:0 ∈ S) (i:ℕ):w.getD i 0 ∈ S:=by
 rw[lGD]
 by_cases h:i < w.length
 · rw[lGE h];exact hw _ (List.getElem_mem h)
 · rw[List.getElem?_eq_none (by omega)];exact h0
lemma gv_sub {w:List ℕ} (hw:∀ x ∈ w,x&&&m=x) (g:Gate):gv m w g&&&m=gv m w g:=by
 have rd:∀ i,w.getD i 0&&&m=w.getD i 0:=fun i=>getD_mem (S:={x|x&&&m=x}) hw (by simp) i;unfold gv
 split
 · simp
 · exact rd _
 · rw[Nat.and_assoc,rd]
 · simp
 · exact rd _
 · rw[Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw[and_neg (Nat.and_self m),rd]
 · simp
lemma ex_sub {gs:List Gate}:∀ {w:List ℕ},(∀ x ∈ w,x&&&m=x)->∀ x ∈ ex m gs w,x&&&m=x:=by
 induction gs with
 | nil=>intro w hw;exact hw
 | cons g gs ih =>
   intro w hw
   refine ih (w:=w ++ [gv m w g]) fun x hx=>?_
   simp only[List.mem_append,List.mem_singleton]at hx
   rcases hx with hx|rfl
   · exact hw x hx
   · exact gv_sub m hw g
lemma getD_map (w:List ℕ) (b i:ℕ):(w.map (fun x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw[lGD,lGD,List.getElem?_map]
 cases w[i]?<;>simp
lemma gv_bit {b:ℕ} (hb:m.testBit b=true) (w:List ℕ) (g:Gate)
   (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2) :
   (gv m w g).testBit b=g.op.eval (g.inputs.map fun i=>(w.map (fun x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=fun _=>rfl;have e2:∀ l,GateOp.or.eval l=l.any id:=fun _=>rfl;have e3:∀ l,GateOp.not.eval l=!(l.headD false):=fun _=>rfl;obtain⟨o,l⟩:=g;obtain⟨hop,hlen⟩:=hg;simp only[getD_map];simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hop;simp only at hlen
 rcases hop with rfl|rfl|rfl
 · match l,hlen with
   | [],_=>simp[gv,e1,hb]
   | [i],_=>simp[gv,e1]
   | [i,j],_=>simp[gv,e1]
 · match l,hlen with
   | [],_=>simp[gv,e2]
   | [i],_=>simp[gv,e2]
   | [i,j],_=>simp[gv,e2]
 · match l,hlen with
   | [],_=>simp[gv,e3,hb]
   | [i],_=>simp[gv,e3,hb]
   | [i,j],_=>simp[gv,e3,hb]
lemma ex_bit {b:ℕ} (hb:m.testBit b=true) (gs:List Gate):∀ (w:List ℕ),
   (∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2) ->
   (ex m gs w).map (fun x=>x.testBit b) =
     gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) (w.map (fun x=>x.testBit b)):=by
 induction gs with
 | nil=>intro w _;rfl
 | cons g gs ih =>
   intro w hg;rw[List.foldl_cons,← gv_bit m hb w g (hg g List.mem_cons_self)]
   have:=ih (w ++ [gv m w g]) (fun x hx=>hg x (List.mem_cons_of_mem _ hx))
   rw[List.map_append]at this;exact this
end circuit
def f (x:Fin 8->Bool):Bool:=(x 0&&x 3)||(x 0&&x 4)||(x 1&&x 4)||(x 2&&x 4)||(x 0&&x 5)||(x 1&&x 5)||(x 3&&x 5)||(x 0&&x 6)||(x 2&&x 6)||(x 3&&x 6)||(x 4&&x 6)||(x 0&&x 7)||(x 1&&x 7)||(x 2&&x 7)||(x 4&&x 7)||(x 5&&x 7)
def EF:ℕ:=(rawP.getD 0 0&&&rawP.getD 3 0)|||(rawP.getD 0 0&&&rawP.getD 4 0)|||(rawP.getD 1 0&&&rawP.getD 4 0)|||(rawP.getD 2 0&&&rawP.getD 4 0)|||(rawP.getD 0 0&&&rawP.getD 5 0)|||(rawP.getD 1 0&&&rawP.getD 5 0)|||(rawP.getD 3 0&&&rawP.getD 5 0)|||(rawP.getD 0 0&&&rawP.getD 6 0)|||(rawP.getD 2 0&&&rawP.getD 6 0)|||(rawP.getD 3 0&&&rawP.getD 6 0)|||(rawP.getD 4 0&&&rawP.getD 6 0)|||(rawP.getD 0 0&&&rawP.getD 7 0)|||(rawP.getD 1 0&&&rawP.getD 7 0)|||(rawP.getD 2 0&&&rawP.getD 7 0)|||(rawP.getD 4 0&&&rawP.getD 7 0)|||(rawP.getD 5 0&&&rawP.getD 7 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok:EF&&&mz 0=tz 0:=by decide +kernel
lemma rawP_len:rawP.length=8:=rfl
lemma row_list (b:ℕ):List.ofFn (fun v:Fin 8=>(rawP.getD v.val 0).testBit b)=rawP.map (fun x=>x.testBit b):=by
 apply List.ext_getElem
 · simp[rawP_len]
 · intro i h1 h2
   have:i < rawP.length:=by simpa using h2
   rw[List.getElem_ofFn,List.getElem_map,lGD,lGE this];rfl
lemma f_bit (k:ℕ):EF.testBit k=f (fun v:Fin 8=>(rawP.getD v.val 0).testBit k):=by
 simp only[f,EF,tBO,tBA];rfl
def CC:List PEqualNP.CircuitLowerBounds.Gate:=[⟨.or,[6,7]⟩,⟨.or,[4,7]⟩,⟨.or,[0,2]⟩,⟨.or,[0,6]⟩,⟨.or,[4,10]⟩,⟨.or,[3,7]⟩,⟨.or,[1,10]⟩,⟨.and,[8,12]⟩,⟨.and,[9,14]⟩,⟨.or,[1,13]⟩,⟨.and,[3,11]⟩,⟨.or,[16,18]⟩,⟨.or,[0,17]⟩,⟨.or,[15,19]⟩,⟨.and,[5,20]⟩,⟨.or,[21,22]⟩]
set_option maxRecDepth 100000 in
lemma dec_f:∀ x:Fin 8->Bool,decide (∃ i < ([0,3,0,4,1,4,2,4,0,5,1,5,3,5,0,6,2,6,3,6,4,6,0,7,1,7,2,7,4,7,5,7]:List ℕ).length / 2,(List.ofFn x).getD (([0,3,0,4,1,4,2,4,0,5,1,5,3,5,0,6,2,6,3,6,4,6,0,7,1,7,2,7,4,7,5,7]:List ℕ).getD (2*i) 0) false=true/\(List.ofFn x).getD (([0,3,0,4,1,4,2,4,0,5,1,5,3,5,0,6,2,6,3,6,4,6,0,7,1,7,2,7,4,7,5,7]:List ℕ).getD (2*i+1) 0) false=true)=f x:=by decide +kernel
set_option maxRecDepth 100000 in
lemma CC_f:∀ x:Fin 8->Bool,PEqualNP.CircuitLowerBounds.Circuit.eval ⟨CC,23⟩ (List.ofFn x)=f x:=by decide +kernel
open PEqualNP.CircuitLowerBounds
def rowIndex (x:Fin 8->Bool):ℕ:=1*(x 0).toNat+2*(x 1).toNat+4*(x 2).toNat+8*(x 3).toNat+16*(x 4).toNat+32*(x 5).toNat+64*(x 6).toNat+128*(x 7).toNat
abbrev ordered (positive a b:Bool):Prop:=(bif positive then a&&!b else b&&!a)=false
lemma inputOrder:∀ (x:Fin 8->Bool) (i:Fin 8),ordered (f x)
   (((rawP.getD i.val 0)&&&mz 0).testBit (rowIndex x)) (x i):=by
 set_option maxRecDepth 100000 in
 set_option maxHeartbeats 0 in
 decide +kernel
lemma targetRow:∀ x:Fin 8->Bool,(tz 0).testBit (rowIndex x)=f x:=by
 set_option maxRecDepth 100000 in
 set_option maxHeartbeats 0 in
 decide +kernel
lemma orderOp:∀ p d a b c e:Bool,ordered p a c->ordered p b e ->
   ordered p (bif d then a||b else a&&b) (bif d then c||e else c&&e):=by decide
lemma orderTarget (a b:Bool) (h:ordered a a b):b=a:=by
 cases a<;>cases b<;>simp_all [ordered]
def monoGates (gs:List Gate):Prop :=
 ∀ g ∈ gs,(g.op=GateOp.and\/g.op=GateOp.or)/\g.inputs.length ≤ 2
def wires (gs:List Gate) (x:Fin 8->Bool):List Bool :=
 gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) (List.ofFn x)
lemma wires_add (gs:List Gate) (g:Gate) (x:Fin 8->Bool) :
   wires (gs ++ [g]) x=wires gs x ++ [g.op.eval (g.inputs.map fun i=>(wires gs x).getD i false)]:=by
 simp[wires,List.foldl_append]
lemma wires_len (gs:List Gate) (x:Fin 8->Bool):(wires gs x).length=8+gs.length:=by
 induction gs using List.reverseRecOn with
 | nil=>simp[wires]
 | append_singleton gs g ih=>simp[wires_add,ih,Nat.add_assoc]
def realizes (gs:List Gate) (w:ℕ):Prop :=
 ∃ i < 8+gs.length,∀ x:Fin 8->Bool,
   ordered (f x) (w.testBit (rowIndex x)) ((wires gs x).getD i false)
lemma realizes_keep {gs:List Gate} {w:ℕ} (h:realizes gs w) (g:Gate) :
   realizes (gs ++ [g]) w:=by
 obtain⟨i,hi,hr⟩:=h
 refine⟨i,by simp;omega,fun x=>?_⟩
 rw[wires_add,List.getD_append _ _ _ _ (by rw[wires_len];exact hi)];exact hr x
def binaryGate (d:Bool) (i j:ℕ):Gate:=⟨bif d then GateOp.or else GateOp.and,[i,j]⟩
lemma realizes_op {gs:List Gate} {a b:ℕ} (ha:realizes gs a) (hb:realizes gs b) (d:Bool) :
   ∃ g:Gate,((g.op=GateOp.and\/g.op=GateOp.or)/\g.inputs.length ≤ 2) /\
     realizes (gs ++ [g]) (op d a b):=by
 obtain⟨i,_,hi⟩:=ha;obtain⟨j,_,hj⟩:=hb
 refine⟨binaryGate d i j,by cases d<;>simp[binaryGate],8+gs.length,by simp,fun x=>?_⟩
 rw[wires_add,List.getD_append_right _ _ _ _ (by rw[wires_len]),wires_len,Nat.sub_self,op_bit];have h:=orderOp (f x) d _ _ _ _ (hi x) (hj x)
 cases d<;>simpa[binaryGate,GateOp.eval] using h
def monoResult (q:ℕ):Prop :=
 ∃ (gs:List Gate) (o:ℕ),monoGates gs/\gs.length ≤ q /\
   ∀ x:Fin 8->Bool,(wires gs x).getD o false=f x
lemma liveMono {k t:ℕ} {S:Finset ℕ} (h:Live Z0 (mz 0) (tz 0) k t S) :
   t=0->∀ gs:List Gate,monoGates gs->(∀ a ∈ S,realizes gs a)->monoResult (gs.length+k):=by
 induction h with
 | stop =>
   intro _ gs hg hr;obtain⟨i,_,hi⟩:=hr (tz 0) (by simp)
   refine⟨gs,i,hg,by omega,fun x=>?_⟩
   exact orderTarget _ _ (targetRow x ▸ hi x)
 | un _ ih=>intro h;omega
 | @bi k t d a b U _ _ _ ih =>
   intro ht gs hg hr;obtain⟨g,hg',hw⟩:=realizes_op (hr a (by simp)) (hr b (by simp)) d;have hnext:monoGates (gs ++ [g]):=by
     intro y hy
     rcases List.mem_append.1 hy with h|h
     · exact hg y h
     · obtain rfl:=List.mem_singleton.1 h
       exact hg'
   have finish:=ih ht (gs ++ [g]) hnext (by
     intro w hw'
     rcases Finset.mem_insert.1 hw' with e|e
     · exact e ▸ hw
     · exact realizes_keep (hr w (by simp[e])) g)
   convert finish using 1
   simp;omega
lemma initialMono {k:ℕ} {S:Finset ℕ} (hs:(S:Set ℕ) ⊆ WZ [] 0)
   (hl:Live Z0 (mz 0) (tz 0) k 0 S):monoResult k:=by
 have h:=liveMono hl rfl [] (by simp[monoGates]) (by
   intro a ha;obtain⟨w,hw,rfl⟩:=hs ha;simp only[rawL,List.map_nil,List.append_nil]at hw;obtain⟨i,hi,he⟩:=List.mem_iff_getElem.1 hw
   let j:Fin 8:=⟨i,by simpa only[rawP_len] using hi⟩
   refine⟨i,by simpa only[List.length_nil,Nat.add_zero] using j.isLt,fun x=>?_⟩
   have hget:rawP.getD i 0=w:=by rw[lGD,lGE hi];exact he
   have ht:=inputOrder x j;change ordered (f x) (((rawP.getD i 0)&&&mz 0).testBit (rowIndex x)) (x j) at ht;rw[hget]at ht;change ordered _ _ ((List.ofFn x).getD i false);rw[lGD,lGE (show i < (List.ofFn x).length by simpa only[List.length_ofFn] using j.isLt)]
   simpa only[Option.getD_some,List.getElem_ofFn] using ht)
 simpa using h
inductive Steps (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {S}:T ∈ S->Steps m T 0 0 S
 | un {q u S a}:a ∈ S->Steps m T q u (insert (a^^^m) S)->Steps m T (q+1) (u+1) S
 | bi {q u S d a b}:a ∈ S->b ∈ S->Steps m T q u (insert (op d a b) S)->Steps m T (q+1) u S
lemma Steps.widen {m T q u S} (h:Steps m T q u S) :
   ∀ {S'},S ⊆ S'->Steps m T q u S':=by
 induction h with
 | done h=>intro _ hs;exact .done (hs h)
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (Set.insert_subset_insert hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))
lemma Steps.liveCount {m T q u S} (h:Steps m T q u S) :
   ∃ k t,∃ S0:Finset ℕ,k ≤ q/\t ≤ u/\u+k ≤ q+t /\
     (S0:Set ℕ) ⊆ S/\Live Z0 m T k t S0:=by
 induction h with
 | @done S h=>exact⟨0,0,{T},le_rfl,le_rfl,le_rfl,by simpa using h,.stop⟩
 | @un q u S a ha _ ih =>
   obtain⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
   by_cases hg:a^^^m ∈ S1
   · refine⟨k+1,t+1,insert a (S1.erase (a^^^m)),by omega,by omega,by omega,?_,.un (by rwa[Finset.insert_erase hg])⟩
     intro x hx;simp at hx
     rcases hx with rfl|⟨h1,h2⟩
     · exact ha
     · exact (hs h1).resolve_left h2
   · exact⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
   obtain⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
   by_cases hg:op d a b ∈ S1
   · by_cases hab:a=b
     · subst hab;rw[op_self]at hs
       exact⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).elim (fun e=>e ▸ ha) id,hl⟩
     refine⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa[Finset.insert_erase hg])⟩
     intro x hx;simp at hx
     rcases hx with rfl|rfl|⟨h1,h2⟩
     · exact ha
     · exact hb
     · exact (hs h1).resolve_left h2
   · exact⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S')
   (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by
 obtain⟨ha,hsub⟩:=h.sub
 refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw[and_neg hn];exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S')
   (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by
 obtain⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (Im_mem ha) (Im_mem hb) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw[and_op];exact Or.inl rfl
lemma Un.stepKill {a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a)
   (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a\/Cst n b)
   (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.projectCount (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S) :
   ∃ q u,u ≤ t/\q+(S.filter (Cst n)).card+t ≤ k+u/\Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
   refine⟨0,0,le_rfl,?_,.done (Im_mem (by simp))⟩
   rw[Finset.filter_eq_empty_iff.2];· simp
   intro x hx;simp at hx;subst hx
   rintro (h|h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
   have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have h1:(U.filter (Cst n)).card ≤ ((insert (a^^^m) U).filter (Cst n)).card :=
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
   by_cases hc:Cst n a
   · refine⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
     rw[Finset.filter_insert,ite_eq_left ((Cst_neg hn).2 hc),Finset.card_insert_of_notMem (by simp[hf])]at hq;rw[Finset.filter_insert,ite_eq_left hc]
     have:=Finset.card_insert_le a (U.filter (Cst n));omega
   · refine⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
     rw[Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
   have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have h1:(U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
   have ca:=Finset.card_insert_le a (U.filter (Cst n));have cb:=Finset.card_insert_le b (U.filter (Cst n))
   by_cases hca:Cst n a
   · refine⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
     rw[Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
     by_cases hcb:Cst n b
     · rw[ite_eq_left hcb]
       rw[Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp[hf])]at hq
       have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
     · rw[ite_eq_right hcb];omega
   · rw[Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
     by_cases hcb:Cst n b
     · refine⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
       rw[ite_eq_left hcb];omega
     · refine⟨q+1,u,hu',?_,hu.stepIm hs⟩
       rw[ite_eq_right hcb];omega
end countProjection
lemma minimumInputLive {Z q:ℕ}
   (h0:tz Z≠0) (h1:tz Z≠mz Z)
   (hs:Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z))) :
   ∃ k ≤ q,∃ t,∃ S:Finset ℕ,(S:Set ℕ) ⊆ WZ [] Z /\
     Live Z0 (mz Z) (tz Z) k t S /\
     ∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)):=by
 classical
 have hex:∃ j,Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)):=⟨q,hs⟩;obtain⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live;have heq:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS));have lower:∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
   fun j hj=>Nat.find_min hex (by omega)
 have hCS:C (mz Z) (S:Set ℕ) ⊆ C (mz Z) (WZ [] Z):=by
   rintro x (hx|hx)
   · exact hS hx
   · exact Or.inr hx
 have hm:Min Z0 (mz Z) (tz Z) k t S :=
   ⟨hl,fun j hj h=>lower j hj (h.mono le_rfl hCS)⟩
 have hbd:∀ x ∈ S,x&&&mz Z=x:=by
   intro x hx
   rcases hS hx with ⟨w,_,rfl⟩|h
   · rw[Nat.and_assoc,Nat.and_self]
   · simp at h;rcases h with rfl|rfl<;>simp
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 obtain⟨hz,ho⟩:=hm.proper hT h0 h1 hbd
 refine⟨k,hk.trans (Nat.find_min' hex hs),t,S,?_,hl,lower⟩
 intro x hx
 rcases hS hx with h|h
 · exact h
 · simp at h;rcases h with rfl|rfl
   · exact absurd hx hz
   · exact absurd hx ho
namespace BinarySearch
noncomputable section core
def nots (f:Nat->Nat->List W->Bool) (m g e n z q:Nat) (v r:List W):Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a _ ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) ((Bool.rec (motive:=fun _=>Bool) ((st (Nat.xor a.s m) (fun s=>(st z (fun z=>ins ⟨s,a.b,a.a,a.c,0⟩ v (fun v=>(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def mv (F:Nat->Nat->Nat->List W->Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool :=
 (fun n=>Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>nots (fun q z v=>cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
         node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
         m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
       (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
     m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
   (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
       (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P:List ℕ) (T k t:ℕ) (b:ℕ->ℕ) (S:Finset ℕ):Prop :=
 ∀ j < P.length,∀ q u,u ≤ t->q+b j+t < k+u ->
   ¬ Steps (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 wok:∀ w ∈ v,WOk P w
 good:∀ w ∈ v,Good l w.s
 bud:∃ b:ℕ->ℕ,(∀ j < P.length,b j ≤ 15)/\Cl P T k t b S/\z=pk P.length (fun j=>16+b j - cnt v j)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma cnt_le {k k' t:ℕ} {v:List W} {S:Finset ℕ} {b:ℕ->ℕ} (hr:Rep v S) (hw:∀ w ∈ v,WOk P w)
   (hc:Cl P T k t b S) (hm:Min R m T k' t S) (hk:k' ≤ k):∀ j < P.length,cnt v j ≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,u,hu,hq,hs⟩:=hm.projectCount p1 p2 p3;have hqb:¬ q+b j+t < k+u:=fun h=>hc j hj q u hu h hs
 have:cnt v j ≤ (S.filter (Cst (P.getD j 0))).card:=by
   have e:cnt v j=(v.filter (fun w=>w.c.testBit (5*j))).length:=by
     clear hr hw
     induction v with
     | nil=>rfl
     | cons w v ih =>
       rw[cnt_cons,ih,List.filter_cons,fl]
       cases w.c.testBit (5*j)<;>simp;omega
   rw[e,← lLM W.s,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))];apply Finset.card_le_card;intro x hx;simp only[lMT,lMM,lMF]at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma guard_ok {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hr:StOk P T l k t z v S) (hm:Min R m T k' t S) (hk:k' ≤ k) :
   Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=hr.bud;have hle:=cnt_le X hr.rep hr.wok hc hm hk;rw[nl,hz,X.hg,pk_guard];· simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma child_sound {f:ℕ->List W->Bool} {z t k k':ℕ} {r:List W} {S:Finset ℕ}
   {mk:(List W->Bool)->Bool} (hmk:∀ h,mk h=h r)
   (hr:StOk P T l k t z r S) (hm:Min R m T k' t S) (hk:k' ≤ k) (h:child f g mk z=false):f z r=false:=by
 simp only[child,bR,st_eq,guard_ok X hr hm hk,cond_true,hmk]at h;exact h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma bi_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hb:Bi R d' a.s c.s S S')
   (hl:Live R m T k' t S') (ha:a ∈ v) (hc:c ∈ v) (hka:ka=decide (a.s ∈ S')) (hkc:kc=decide (c.s ∈ S'))
   (hsh:Shape (opW d' a c) a c v ka kc r) :
   StOk P T l k t (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' /\
   Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:=by
 obtain⟨b,hb15,hcl,hz⟩:=hs.bud;have hle:=cnt_le X hs.rep hs.wok hcl hm (by omega);have hab:a.s≠c.s:=hb.1;have hfr:=hb.fresh hl hm.2;have hfS:(opW d' a c).s ∉ S:=by rw[opW_s];exact fun h=>hfr (sub_C _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc;have wo:=opW_ok d' wa wc;have hrep:Rep r S':=by
   refine hsh.rep hs.rep ha hc hab hfS fun x=>?_
   obtain⟨_,U,e1,e2,_⟩:=hb;rw[opW_s]at hfS ⊢;rw[e2,Finset.mem_insert]
   constructor
   · rintro (h|h)
     · exact Or.inl h
     · refine Or.inr ⟨by rw[e1];simp[h],?_,?_⟩
       · rintro rfl;rw[hka,e2];simp[h]
       · rintro rfl;rw[hkc,e2];simp[h]
   · rintro (h|⟨h,f1,f2⟩)
     · exact Or.inl h
     · rw[e1]at h;simp only[Finset.mem_insert]at h
       rcases h with h|h|h
       · have:=f1 h;rw[hka,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · have:=f2 h;rw[hkc,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · exact Or.inr h
 have hwok:∀ w ∈ r,WOk P w:=fun w hw=>(hsh.mem hw).elim (fun e=>e ▸ wo) (hs.wok w);have hgood:∀ w ∈ r,Good l w.s:=fun w hw=>by
   rcases hsh.mem hw with rfl|h
   · rw[opW_s];exact op_good _ (hs.good a ha) (hs.good c hc)
   · exact hs.good w h
 let b':ℕ->ℕ:=fun j=>b j - max (fl a j) (fl c j)
 have hcl':Cl P T k t b' S':=by
   intro j hj q u hu hq hsol;have hl1:=hle j hj;have h2:=cnt_two ha hc hs.rep.1 hab j;simp only[b']at hq
   by_cases hkill:a.c.testBit (5*j)=true\/c.c.testBit (5*j)=true
   · refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
     have:1 ≤ max (fl a j) (fl c j):=by
       rcases hkill with h|h<;>simp[fl,h]
     have:=fl_le a j;have:=fl_le c j;omega
   · push Not at hkill
     refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
     have e1:fl a j=0:=by simp[fl,hkill.1]
     have e2:fl c j=0:=by simp[fl,hkill.2]
     rw[e1,e2]at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2;have hle':=cnt_le X hrep hwok hcl' hmin hk;have num:∀ j < P.length,1 ≤ 16+b j - cnt v j+fl a j*fl c j/\fl (opW d' a c) j ≤ 1 /\
     16 ≤ 16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j/\16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j < 32 /\
     16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
   intro j hj;have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_two ha hc hs.rep.1 hab j;have q4:=hb15 j hj;have q5:=hsh.cnt j;have q6:=fl_le a j;have q7:=fl_le c j;have q8:=fl_le (opW d' a c) j;simp only[b']at q2 ⊢
   generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
   interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1:z+(a.c&&&c.c) - (opW d' a c).c=pk P.length (fun j=>16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j):=by
   rw[hz,fl_and wa,fl_pk wo,pk_add,pk_sub];intro j hj;have:=num j hj;omega
 refine⟨⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩,?_⟩
 · have:=hb15 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     · simp[pk]
     · exact fl_pk wa
   have ec:(bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):=by
     cases kc
     · simp[pk]
     · exact fl_pk wc
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp[fl_le]
   have le2:∀ j,(bif kc then fl c j else 0) ≤ 1:=fun j=>by cases kc<;>simp[fl_le]
   rw[ea,ec,pk_sub,pk_sub]
   · exact pk_congr fun j hj=>(num j hj).2.2.2.2
   · intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   · intro j hj;have:=num j hj;have:=le1 j;omega
 · rw[e1,nl,X.hg,pk_guard];· simp
   intro j hj;have:=num j hj;omega
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma rect_ok {t k k' z:ℕ} {r:List W} {S:Finset ℕ} (hr:StOk P T l k t z r S) (hm:Min R m T k' t S) (hk:k' ≤ k)
   (hn:r.length+t=k+1):rect (pos' t) l (wst (pos' t) l r) r []=false:=by
 cases hrect:rect (pos' t) l (wst (pos' t) l r) r [] with
 | false=>rfl
 | true =>
     exfalso
     have hs:=hm.size;have hcard:=hr.rep.card;have hpos:0 < S.card:=hm.1.pos;have htight:S.card+t=k'+1:=by omega
     rw[rect_false (o:=wst (pos' t) l r)]at hrect;· simp at hrect
     · have hnd:r.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hr.rep.1
       refine hnd.imp_of_mem fun {a b} ha hb' hab=>?_
       by_contra hhit
       rw[Bool.not_eq_false]at hhit;obtain⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec hhit;have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i=true->AA.testBit i=true:=by
         intro w i hi;simp only[nl,tBA,sp_bit,bAT]at hi;exact (X.lg i hi.1.1).2
       obtain⟨i2,b1,b2,b3⟩:=flag_seg segX_ok (hu b.s) hs1 x1;obtain⟨i1,a1,a2,a3⟩:=flag_seg segX_ok (hu a.s) hs1 x2;obtain⟨j2,d1,d2,d3⟩:=flag_seg segY_ok (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=flag_seg segY_ok (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=uq_of hr.rep ha a3;obtain⟨l2,u2⟩:=uq_of hr.rep hb' b3;obtain⟨l3,u3⟩:=uq_of hr.rep ha c3;obtain⟨l4,u4⟩:=uq_of hr.rep hb' d3;have g1:∀ w ∈ S,w.testBit i1=w.testBit i2:=by
         intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw;exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
       have g2:∀ w ∈ S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
         intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw;exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
       have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
       rcases Nat.eq_zero_or_pos t with rfl|htp
       · have hd':pos' 0=false:=by simp[pos']
         rw[hd']at u1 u2 u3 u4;exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
           ma mb hab g1 g2 u1 u2 u3 u4
       · have hd':pos' t=true:=by simp[pos',htp]
         rw[hd']at u1 u2 u3 u4;exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
           ma mb hab g1 g2 u1 u2 u3 u4
     · simp
lemma hit_ht {k t z:ℕ} {r:List W} {S:Finset ℕ} {d:Bool} (hr:StOk P T l k t z r S) {a b:W} (ha:a ∈ r) (hb:b ∈ r)
   (h:hit (flag false l (wst d l r) a) (flag false l (wst d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec h;have hu:∀ w,∀ i,(Nat.land (sp false l w) (wst d l r)).testBit i=true->AA.testBit i=true:=by
   intro w i hi;simp only[nl,tBA,sp_bit,bAT]at hi;exact (X.lg i hi.1.1).2
 have uq:∀ {w:W} {i:ℕ},w ∈ r->(Nat.land (sp false l w.s) (wst d l r)).testBit i=true ->
     l.testBit i=true/\Uq NN d S w.s i/\w.s.testBit i=true:=by
   intro w i hw hi;have hi2:=hi;simp only[nl,tBA,sp_bit,bAT]at hi2;obtain⟨⟨hl,hs⟩,ho⟩:=hi2;have hsd:sepb NN d w.s i=true:=by
     cases d
     · exact hs
     · exact sepb_weak _ hs
   obtain⟨q1,q2⟩:=uq_of hr.rep hw (d:=d) (l:=l) (i:=i) (by
     simp only[nl,tBA,sp_bit,bAT];exact⟨⟨hl,hsd⟩,ho⟩)
   refine⟨q1,q2,?_⟩
   revert hs;simp only[sepb,cond_false];cases w.s.testBit i<;>simp
 obtain⟨i1,a1,a2,a3⟩:=flag_seg segX_ok (hu a.s) hs1 x1;obtain⟨i2,b1,b2,b3⟩:=flag_seg segX_ok (hu b.s) hs1 x2;obtain⟨j1,c1,c2,c3⟩:=flag_seg segY_ok (hu a.s) hs2 y1;obtain⟨j2,d1,d2,d3⟩:=flag_seg segY_ok (hu b.s) hs2 y2;obtain⟨l1,u1,p1⟩:=uq ha a3;obtain⟨l2,u2,p2⟩:=uq hb b3;obtain⟨l3,u3,p3⟩:=uq ha c3;obtain⟨l4,u4,p4⟩:=uq hb d3
 refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma nk_ok {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hm:Min R m T k' t S)
   (hx:k' ≤ S.card+t) (hst:flk l (wst (pos' t) l v) v star=false):NK R m T k' t S:=by
 rw[flk_eq]at hst;have hsz:=hm.size;have av:∀ a:ℕ,a ∈ S->∃ p q:ℕ,p ∈ S/\q ∈ S/\p≠q/\p≠a/\q≠a/\Ht NN m T (pos' t) S p q:=by
   intro a ha;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha;obtain⟨p,q,hpq,hh,h1,h2⟩:=star_false (F:=flag false l (wst (pos' t) l v)) (a:=wa) hs.rep.nodup hst;have hp:p ∈ v:=hpq.subset (by simp);have hq:q ∈ v:=hpq.subset (by simp);have hne:p≠q:=by
     have:=hs.rep.nodup.sublist hpq
     simpa using this
   refine⟨p.s,q.s,hs.rep.mem.2 ⟨p,hp,rfl⟩,hs.rep.mem.2 ⟨q,hq,rfl⟩,fun e=>hne (hs.rep.inj hp hq e),fun e=>h1 (hs.rep.inj hp hwa e),
     fun e=>h2 (hs.rep.inj hq hwa e),hit_ht X hs hp hq hh⟩
 have he:∀ t',pos' t=true\/t=t'->pos' t=true\/t'=0:=by
   intro t' h
   rcases h with h|h
   · exact Or.inl h
   · subst h
     rcases Nat.eq_zero_or_pos t with h|h
     · exact Or.inr h
     · exact Or.inl (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a ∈ U->b ∉ U->False:=by
   rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
   have hab:=hb.1;have hfS:op d a b ∉ insert a (insert b U):=fun h=>hb.fresh hl hm.2 (sub_C _ _ (by simpa using h));have hf:op d a b ∉ U:=fun h=>hfS (by simp[h]);have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl));rw[Finset.card_insert_of_notMem hf]at h1;rw[eS,Finset.card_insert_of_notMem hbU]at hx;obtain⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
   have:=ht_bi hab (Or.inr rfl) hl hp hq (fun e=>absurd e hpa) (fun _=>hbU) (fun e=>absurd e hqa) (fun _=>hbU) hh
   have m1:=phi_mem (g:=op d a b) hp;have m2:=phi_mem (g:=op d a b) hq;have hne:(if p=a\/p=b then op d a b else p)≠(if q=a\/q=b then op d a b else q):=by
     simp only[hpa,hqa,false_or];have h1':p=b\/p ∈ U:=by simp at hp;tauto
     have h2':q=b\/q ∈ U:=by simp at hq;tauto
     split_ifs with r s s
     · exact absurd (r.trans s.symm) hpq
     · intro e;exact hf (e ▸ h2'.resolve_left s)
     · intro e;exact hf (e ▸ h1'.resolve_left r)
     · exact hpq
   have k1:=h3 _ m1 _ m2 hne this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 · intro d a b S1 k0 hk' hb hl
   by_contra hc
   obtain⟨hab,U,e1,e2,hal⟩:=id hb;have hfS:op d a b ∉ S:=fun h=>hb.fresh hl (by rw[← hk'];exact hm.2) (sub_C _ _ (by simpa using h));have hf:op d a b ∉ U:=fun h=>hfS (by rw[e1];simp[h]);have hs1:=(hb.min hl (by rw[← hk'];exact hm.2)).size.1;have hcS1:S1.card=U.card+1:=by rw[e2,Finset.card_insert_of_notMem hf]
   by_cases ha:a ∈ U
   · by_cases hbU:b ∈ U
     · have:S=U:=by rw[e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem ha]
       rw[this]at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
   · by_cases hbU:b ∈ U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,Finset.insert_comm]) (by rw[e2,op_comm]) hbU ha
     · have:S.card=U.card+2:=by
         rw[e1,Finset.card_insert_of_notMem (by simp[hab,ha]),Finset.card_insert_of_notMem hbU]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl
   by_contra hc
   obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm.2 (sub_C _ _ (by simp[h]));have ha:a ∈ U:=by
     by_contra ha
     rw[Finset.card_insert_of_notMem hf,Finset.card_insert_of_notMem ha]at hc;omega
   have eS:insert a U=U:=Finset.insert_eq_of_mem ha;obtain⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (Or.inl rfl);rw[Finset.card_insert_of_notMem hf]at h1;rw[eS]at hx;obtain⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp);have hpos:pos' (t0+1)=true:=by simp[pos']
   rw[hpos]at hh
   have:=ht_un hp hq (fun e=>absurd e hpa) (fun e=>absurd e hqa) hh
   simp only[hpa,hqa,if_false]at this;have m1:p ∈ insert (a^^^m) U:=by rw[eS]at hp;simp[hp]
   have m2:q ∈ insert (a^^^m) U:=by rw[eS]at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 hpq this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
lemma tst_sound {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hm:Min R m T k' t S) (hk:k' ≤ k) :
   ∃ y,(∀ F:ℕ->Bool,tst (pos' t) l (k+1 - t) v F=F y)/\(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card;have e:∀ F:ℕ->Bool,tst (pos' t) l (k+1 - t) v F=bif Nat.beq v.length (k+1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
     (bif Nat.beq (v.length+1) (k+1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
       (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0):=by
   intro F;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (F 0) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
       (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length+1) (k+1 - t)))
     (Bool.rec (motive:=fun _=>Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k+1 - t)):Bool)=_
   rw[bR,bR,bR,bR,bR]
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
   have h1':=Nat.eq_of_beq_eq_true h1;have hr:=rect_ok X hs hm hk (by omega);exact⟨0,fun F=>by rw[e,h1,hr];rfl,Or.inl rfl⟩
 | false =>
   cases h2:Nat.beq (v.length+1) (k+1 - t) with
   | false=>exact⟨0,fun F=>by rw[e,h1,h2];rfl,Or.inl rfl⟩
   | true =>
     have h2':=Nat.eq_of_beq_eq_true h2;have hbip:bip l (wst (pos' t) l v) v []=false:=by
       obtain⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=pos' t) hm.1 hm.2 (by
         rcases Nat.eq_zero_or_pos t with h|h
         · exact Or.inr h
         · exact Or.inl (by simp[pos',h]))
       refine bip_aux (col:=f) v [] [] ?_ (by simp) (by simp) ?_
       · intro w hw
         have:=q2 w.s (hs.rep.mem.2 ⟨w,hw,rfl⟩);omega
       · have hnd:v.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
         refine hnd.imp_of_mem fun {a b} ha hb hab hh=>?_
         exact q3 b.s (hs.rep.mem.2 ⟨b,hb,rfl⟩) a.s (hs.rep.mem.2 ⟨a,ha,rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
     cases h3:flk l (wst (pos' t) l v) v star with
     | true=>exact⟨0,fun F=>by rw[e,h1,h2,hbip,h3];rfl,Or.inl rfl⟩
     | false=>exact⟨1,fun F=>by rw[e,h1,h2,hbip,h3];rfl,Or.inr ⟨rfl,by omega,nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z:ℕ} {v:List W} {S:Finset ℕ} {b:Bool} (hs:StOk P T l k t z v S) (hl:Live R m T k' t S)
   (h:cv (pos' t) l v b=false):b=false:=by
 have hcov:Nat.beq (cov (pos' t) l v) l=true:=by
   rw[nBE];apply Nat.eq_of_testBit_eq;intro i
   cases hli:l.testBit i with
   | false =>
     by_contra hc
     obtain⟨w,_,hw⟩:=(cov_bit _ _ _ _).1 (by simpa using hc);rw[sp_bit,hli]at hw;simp at hw
   | true =>
     rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli;obtain⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,hs1];rfl⟩
 simp only[cv,bR,hcov,cond_true]at h
 cases hp:pos' t<;>rw[hp]at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma gate_sound {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=pos' t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a ∈ v) (hc:c ∈ v)
   (hp:pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
   ∃ z' r,f z' r=false/\StOk P T l k t z' r S'/\∀ w ∈ r,w=opW d' a c\/w ∈ v:=by
 subst hd hn;have hmin:=hb.min hl hm.2;have hpos:=hl.pos;have hfr:=hb.fresh hl hm.2;have hosS:∀ w ∈ v,w.s≠(opW d' a c).s:=fun w hw e=>hfr (by
   rw[← opW_s,← e];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0:(opW d' a c).s≠0:=fun e=>hfr (by rw[← opW_s,e];simp[C]);have ho1:(opW d' a c).s≠m:=fun e=>hfr (by rw[← opW_s,e];simp[C]);obtain⟨r0,hr0,hins⟩:=ins_spec (opW d' a c) v hosS;obtain⟨s1,s2,s3,s4⟩:=shape_all hosS hr0 hs.rep.1 ha hc hb.1;have hp:=pair_false hp d'
 generalize hoa:dfc (pos' t) d' l (wst (pos' t) l v) a c=da at hp
 generalize hoc:dfc (pos' t) d' l (wst (pos' t) l v) c a=dc at hp
 have filt:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
     dfc (pos' t) d' l (wst (pos' t) l v) x y=0:=by
   intro x y hu;unfold dfc
   generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)=u at *
   cases d'
   · simp only[Bool.cond_false,nl,nx]at hu ⊢
     apply Nat.eq_of_testBit_eq;intro i
     have:=hu i
     rw[tBX,tBA];cases h1:u.testBit i<;>simp_all
   · simp only[Bool.cond_true,nl,nsr]at hu ⊢
     apply Nat.eq_of_testBit_eq;intro i
     have:=hu i
     rw[tBA,Nat.testBit_shiftRight];cases h1:u.testBit i<;>simp_all
 have fa:a.s ∉ S'->da=0:=fun h=>by
   rw[← hoa];exact filt fun i hi=>drop_ok X hs.rep hb hl ha h hi
 have fc:c.s ∉ S'->dc=0:=fun h=>by
   rw[← hoc];exact filt fun i hi=>drop_ok X hs.rep hb.symm hl hc h hi
 have b0:∀ {q:ℕ},q=0->Nat.beq q 0=true:=fun h=>by rw[h];rfl
 have hput:∀ h,put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h=h r0:=fun h=>by
   rw[put_eq (by cases d'<;>rfl) (by cases d'<;>rfl) ho0 ho1,hins]
 have hv2:2 ≤ v.length:=by
   rw[← hs.rep.card]
   have:({a.s,c.s}:Finset ℕ) ⊆ S:=by
     intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
   have h2:=Finset.card_le_card this;rwa[Finset.card_pair hb.1]at h2
 have hpr:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have main:∀ {ka kc:Bool} {r:List W},ka=decide (a.s ∈ S')->kc=decide (c.s ∈ S')->Shape (opW d' a c) a c v ka kc r ->
     r.length=S'.card/\StOk P T l k t (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' /\
     ∀ w ∈ r,w=opW d' a c\/w ∈ v:=by
   intro ka kc r h1 h2 h3
   have:=(bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
   exact⟨this.rep.card.symm,this,fun w hw=>h3.mem hw⟩
 have hguard:Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:=by
   by_cases q1:a.s ∈ S'<;>by_cases q2:c.s ∈ S'
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2
 have fin:∀ {z':ℕ} {r:List W} {mk:(List W->Bool)->Bool},(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w ∈ r,w=opW d' a c\/w ∈ v) ->
     child f g mk z'=false->∃ z' r,f z' r=false/\StOk P T l k t z' r S'/\∀ w ∈ r,w=opW d' a c\/w ∈ v :=
   fun {z' r mk} h1 h2 h3 h4=>⟨z',r,child_sound X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1:a.s ∈ S'<;>by_cases q2:c.s ∈ S'
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s4
   have hlen:=s4.len;simp at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>by omega)) hguard
   exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s2
   have hlen:=s2.len;simp only[Bool.cond_true,Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>Or.inr (fc q2))) hguard
   exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s3
   have hlen:=s3.len;simp only[Bool.cond_true,Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>Or.inl (fa q1))) hguard
   exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s1
   have hlen:=s1.len;simp only[Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>⟨fa q1,fc q2⟩) (fun h=>Or.inl (fa q1))) hguard;exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma un_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {a:W} {ka:Bool}
   (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hb:Un m a.s S S')
   (hl:Live R m T k' t S') (ha:a ∈ v) (hka:ka=decide (a.s ∈ S'))
   (hsh:bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
   StOk P T l k t (z - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,hb15,hcl,hz⟩:=hs.bud;have hle:=cnt_le X hs.rep hs.wok hcl hm (by omega);have hfr:=hb.fresh hl hm.2;have hfS:a.s^^^m ∉ S:=fun h=>hfr (sub_C _ _ (by simpa using h));have wa:=hs.wok a ha;have haS:a.s ∈ S:=hb.sub.1;have wo:WOk P (notW m a):=by
   refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,fun j hj h=>?_,fun j hj h=>?_⟩
   · change (a.s^^^m)&&&_=_
     rw[and_neg (X.hP j hj).1,wa.cb j hj h];simp
   · change (a.s^^^m)&&&_=_
     rw[and_neg (X.hP j hj).1,wa.ca j hj h];simp
 have hov:((notW m a :: v).map W.s).Nodup:=by
   simp only[List.map_cons,List.nodup_cons]
   refine⟨fun hm=>hfS ?_,hs.rep.1⟩
   rw[← hs.rep.2];simpa[notW] using hm
 have hov2:∀ x,x ∈ (notW m a :: v).map W.s<->x=a.s^^^m\/x ∈ S:=fun x=>by
   rw[← hs.rep.2];simp[notW]
 have hS':∀ x,x ∈ S'<->x=a.s^^^m\/(x ∈ S/\(x=a.s->ka=true)):=by
   intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,Finset.mem_insert]
   constructor
   · rintro (h|h)
     · exact Or.inl h
     · refine Or.inr ⟨by rw[e1];simp[h],?_⟩
       rintro rfl;rw[hka,e2];simp[h]
   · rintro (h|⟨h,f1⟩)
     · exact Or.inl h
     · rw[e1]at h;simp only[Finset.mem_insert]at h
       rcases h with h|h
       · have:=f1 h;rw[hka,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · exact Or.inr h
 have hne:a.s≠a.s^^^m:=fun e=>hfS (e ▸ haS);have hrep:Rep r S':=by
   cases hkk:ka with
   | true =>
     rw[hkk]at hsh hS';have hn:=(hsh.map W.s).nodup_iff.2 hov
     refine⟨hn,Finset.ext fun x=>?_⟩
     rw[lMT,(hsh.map W.s).mem_iff,hov2,hS'];simp
   | false =>
     rw[hkk]at hsh hS';have hn:=(hsh.map W.s).nodup_iff.2 hov;simp only[List.map_cons,List.nodup_cons]at hn
     refine⟨hn.2,Finset.ext fun x=>?_⟩
     have hx:=(hsh.map W.s).mem_iff (a:=x);rw[hov2]at hx;simp only[List.map_cons,lMC]at hx;rw[lMT,hS']
     constructor
     · intro h1
       rcases hx.1 (Or.inr h1) with e|e
       · exact Or.inl e
       · exact Or.inr ⟨e,fun e=>absurd (e ▸ h1) hn.1⟩
     · rintro (e|⟨e,f1⟩)
       · exact (hx.2 (Or.inl e)).resolve_left fun e'=>hne (e'.symm.trans e)
       · exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 have hmem:∀ w ∈ r,w=notW m a\/w ∈ v:=by
   intro w hw
   have:w ∈ notW m a :: v:=by
     cases hkk:ka<;>rw[hkk]at hsh
     · exact List.Perm.subset hsh (by simp[hw])
     · exact List.Perm.subset hsh hw
   simpa using this
 have hcnt:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
   intro j;have ef:fl (notW m a) j=fl a j:=rfl
   cases hkk:ka<;>rw[hkk]at hsh
   · have:=cnt_perm hsh j;simp only[cnt_cons,ef]at this;simp;omega
   · have:=cnt_perm hsh j;simp only[cnt_cons,ef]at this;simp;omega
 have hwok:∀ w ∈ r,WOk P w:=fun w hw=>(hmem w hw).elim (fun e=>e ▸ wo) (hs.wok w);have hgood:∀ w ∈ r,Good l w.s:=fun w hw=>by
   rcases hmem w hw with rfl|h
   · have hg:=hs.good a ha
     refine⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
     · change (a.s^^^m).testBit i=(a.s^^^m).testBit j
       rw[tBX,tBX,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
     · change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
       rw[tBX,tBX,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
   · exact hs.good w h
 let b':ℕ->ℕ:=b
 have hcl':Cl P T k t b' S':=by
   intro j hj q u hu hq hsol
   by_cases hkill:a.c.testBit (5*j)=true
   · exact hcl j hj q u (by omega) (by dsimp[b']at hq;omega)
       (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
   · exact hcl j hj (q+1) (u+1) (by omega) (by dsimp[b']at hq;omega)
       (hb.stepIm (X.hP j hj).1 hsol)
 have hle':=cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
 refine⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩
 · have:=hb15 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     · simp[pk]
     · exact fl_pk wa
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp[fl_le]
   rw[ea,hz];rw[pk_sub]
   · refine pk_congr fun j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_one ha hs.rep.1 j;have q4:=hb15 j hj;have q5:=hcnt j;have q6:=fl_le a j;simp only[b']at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   · intro j hj;have:=hle j hj;have:=le1 j;omega
end sound
lemma nots_false {f:ℕ->ℕ->List W->Bool} {m g e n z q:ℕ} {v r:List W} (h:nots f m g e n z q v r=false)
   {a:W} (ha:a ∈ r) (hq:a.s+1≠q):ins (notW m a) v (fun v =>
     (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) z else false) then true else
     (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (nots f m g e n z q v r) true (Bool.rec (motive:=fun _=>Bool)
     (st (Nat.xor w.s m) (fun s=>st z (fun z=>ins ⟨s,w.b,w.a,w.c,0⟩ v (fun v =>
       Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
         (child (f s) g (fun h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
         (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
   rw[bR,bR]at h;simp only[st_eq,bR]at h;simp only[lMC]at ha
   rcases ha with rfl|ha
   · rw[Bool.eq_false_iff.2 fun h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false]at h
     cases hh:ins (notW m a) v (fun v =>
       (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) z else false) then true else
       (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false))) with
     | false=>rfl
     | true =>
       have h:(bif ins (notW m a) v (fun v =>
         (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) z else false) then true else
         (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false))) then true
         else nots f m g e n z q v r)=false:=h
       rw[hh]at h;simp at h
   · refine ih ?_ ha
     revert h
     cases nots f m g e n z q v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma nots_sound {f:ℕ->ℕ->List W->Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
   (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a ∈ v) (hq:a.s+1≠q) {rr:List W} (har':a ∈ rr)
   (hp:nots f m g e n z q v rr=false):∃ z' r,f (a.s^^^m) z' r=false/\StOk P T l k t z' r S'/\∀ w ∈ r,w=notW m a\/w ∈ v:=by
 subst hn;have hmin:=hb.min hl hm.2;have hfr:=hb.fresh hl hm.2;have hosS:∀ w ∈ v,w.s≠(notW m a).s:=fun w hw e=>hfr (by
   change a.s^^^m ∈ _
   have:w.s=a.s^^^m:=e
   rw[← this];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,hr0,hins⟩:=ins_spec (notW m a) v hosS;have h:=nots_false hp har' hq;rw[hins]at h;have hl0:r0.length=v.length+1:=by rw[hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:=by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only[List.map_cons,List.nodup_cons,lMM,not_exists,not_and];exact⟨fun w hw=>hosS w hw,hs.rep.1⟩
 have har:a ∈ r0:=hr0.symm.subset (by simp[ha]);have hmem:∀ w ∈ r0,w=notW m a\/w ∈ v:=fun w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s ∈ S'
 · have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp[q1]) hr0
   have hc:=hst.rep.card;have hb1:Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega);rw[hb1]at h;have h:child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c)=false:=by
     revert h;simp only[Bool.cond_true]
     cases child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c)<;>simp
   exact⟨_,_,child_sound X (fun h=>rfl) hst hmin hk h,hst,hmem⟩
 · have hperm:(a :: r0.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW m a :: v):=by
     rw[filter1];exact (filter_perm hnd har).trans hr0
   have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp[q1]) hperm;simp only[Bool.cond_false,Nat.sub_zero]at hst;have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only[List.length_cons]at hlen;have hb1:Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega);rw[hb1]at h;have h:child (f (a.s^^^m)) g (rm a.s a.s r0) z=false:=by
     revert h;simp only[Bool.cond_true]
     cases child (f (a.s^^^m)) g (rm a.s a.s r0) z<;>simp
   exact⟨_,_,child_sound X (rm_eq _ _ _) hst hmin hk h,hst,fun w hw=>hmem w (mF hw)⟩
end sound
lemma mv_false (F:ℕ->ℕ->ℕ->List W->Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) (h:mv F l m g k t z v y=false) :
   node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN=false /\
   ∀ s,t=s+1->nots (fun q z v=>cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
     bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
     else prd s (fun s=>nots (fun q' z v=>cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
       node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
       m g (k - 1 - s - y) v.length z (q+1) v v)))) m g (k - s - y) v.length z 0 v v=false:=by
 change (Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>nots (fun q z v=>cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
     (Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
       node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
       m g (k - 1 - s - y) v.length z (q+1) v v)) true
       (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)):Bool)))) m g (k - s - y) v.length z 0 v v)) true
     (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN):Bool)=false at h
 simp only[bR,pos_eq]at h
 cases h1:node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
 | true=>rw[h1]at h;simp at h
 | false =>
   rw[h1,Bool.cond_false]at h
   refine⟨rfl,?_⟩
   rintro s rfl
   exact h
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma node_bi {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
   {go:(L_meta_35038.X->L_meta_35038.X->Bool)->List L_meta_35038.X->Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=pos' t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
   (hgo:∀ h xs,go h xs=false->∀ a c:W,a ∈ v->c ∈ v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) ->
     h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
   (hp:node f d l m g e n z v go=false):∃ z' r,f z' r=false/\StOk P T l k t z' r S'/\∀ w ∈ r,(w.s=op d' x y/\w.r=0)\/w ∈ v:=by
 rw[node_eq]at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb hl ha hc h
   exact⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw[e,opW_s],by rw[e,opW_r]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
   exact⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw[e,opW_s,op_comm],by rw[e,opW_r]⟩) id⟩
lemma mv_sound (hR:RR R) {F:ℕ->ℕ->ℕ->List W->Bool}
   (hF:∀ (k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false->StOk P T l k t z v S->Cod R v->∀ k' ≤ k,¬ Min R m T k' t S)
   {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hcod:Cod R v) (hlen:2 ≤ v.length)
   (h:mv F l m g k t z v y=false):∀ k' ≤ k,Min R m T k' t S->(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S))->False:=by
 intro k' hk hm hy;obtain⟨hA,hN⟩:=mv_false F l m g k t z v y h;have hcard:=hs.rep.card;have codB:∀ {v r:List W} {o:ℕ},Cod R v->(∀ w ∈ r,(w.s=o/\w.r=0)\/w ∈ v)->Cod R r:=by
   intro v r o hv hr w hw
   rcases hr w hw with ⟨_,h⟩|h
   · exact Or.inl h
   · exact hv w h
 have codU:∀ {v r:List W} {a:W},Cod R v->(∀ w ∈ r,w=notW m a\/w ∈ v)->Cod R r:=by
   intro v r o hv hr w hw
   rcases hr w hw with h|h
   · exact Or.inl (by rw[h];rfl)
   · exact hv w h
 rcases first_move k' t S hm (by omega) with
   ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
   ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs
     refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
     · intro e
       have:a.s=c.s:=congrArg L_meta_35038.X.s e
       exact hb.1 (by rw[← hax,← hcy,this])
     · by_contra hc'
       push Not at hc'
       obtain⟨_,U,_,_,hal⟩:=hb;have h1:a.r=R a.s:=(hcod a ha).resolve_left hc'.1;have h2:c.r=R c.s:=(hcod c hc).resolve_left hc'.2;have g1:a.r≠0:=hc'.1;have g2:c.r≠0:=hc'.2;rw[← hax,← hcy]at hal;exact hR _ _ _ (by rw[← h1];exact g1) (by rw[← h2];exact g2) hal) hA
   exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
 · obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩
   have hl1:=hb.live hl;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=k+1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2;have hm1:=hu.min hl1 hm.2;have hf1:=cv_ok X hst1 hl1 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1
   beta_reduce at hf1
   rw[Bool.cond_eq_ite]at hf1
   split_ifs at hf1 with hf2
   rw[Bool.not_eq_true]at hf2;obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb.1 (by rw[← hcy,← e];rfl)))) hf2
   exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
 · obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩
   have hl1:=hb.live hl;have hl2:=hu'.live hl1;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=k+2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2;have hm1:=hu.min hl2 hm.2;have hf1:=cv_ok X hst1 hl2 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1
   beta_reduce at hf1
   rw[Bool.cond_eq_ite]at hf1
   split_ifs at hf1 with hf2
   obtain⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,hf3,hst2,hmem2⟩:=nots_sound X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1;have hm2:=hu'.min hl1 hm1.2;have hf3:=cv_ok X hst2 hl1 hf3;obtain⟨y2,hF3,hy2⟩:=tst_sound X hst2 hm2 (by omega);have hf3:=(hF3 _).symm.trans hf3
   beta_reduce at hf3
   obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
   exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR:RR R):∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),look l m g fuel k t z v=false->StOk P T l k t z v S->Cod R v ->
   ∀ k' ≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp[look]at h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hm;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1):Bool)=false at h;rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by
       by_contra hc
       rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
     obtain⟨y,hFy,hyk⟩:=tst_sound X hs hm hk;have hy:=(hFy _).symm.trans h
     beta_reduce at hy
     exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma one_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ} {f:ℕ->ℕ->ℕ->List W->Bool}
   (hF:∀ (k t z:ℕ) (v:List W) (S:Finset ℕ),f k t z v=false->StOk P T l k t z v S->(∀ w ∈ v,w.r=R w.s) ->
     ∀ k' ≤ k,Live Z0 m T k' t S->(∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))->False)
   {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hcod:∀ w ∈ v,w.r=R w.s) (hlen:2 ≤ v.length)
   {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))
   (hy:y=0\/(y=1/\v.length+t=k/\NK Z0 m T k' t S))
   (h2:mv (look l m g K) l m g k t z v y=false)
   (h1:∀ a ∈ v,∀ c ∈ v,a.s≠c.s->a.r≠0->c.r≠0->∃ go:(L_meta_35038.X->L_meta_35038.X->Bool)->List L_meta_35038.X->Bool,
     node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go=false /\
     ∀ h,go h (v.map (mkx (pos' t) l (wst (pos' t) l v)))=false ->
       h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c)=false \/
       h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a)=false):False:=by
 have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;have hcard:=hs.rep.card
 rcases front hR2 hl hmW with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hb,hl1⟩
 · exact mv_sound X hR (look_sound X hR K) hs (fun w hw=>Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR,hmin.2⟩ (hy.imp id fun⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨wb,hwb,rfl⟩:=hs.rep.mem.1 hb.sub.2.1;obtain⟨go,hg1,hg2⟩:=h1 wa hwa wb hwb hb.1 (by rw[hcod wa hwa];exact ha) (by rw[hcod wb hwb];exact hb');obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;rw[hs.rep.inj ha hwa hax,hs.rep.inj hc hwb hcy];exact hg2 h hp) hg1
   have hfr:R (op d wa.s wb.s)=0:=by
     by_contra hne
     refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
     have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
     rcases hx' with rfl|hx'
     · exact Or.inl (Or.inl hne)
     · exact Or.inl (Or.inr hx')
   refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
   · intro w hw
     rcases hmem w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,hfr]
     · exact hcod w h
   · intro q hq hs'
     refine hmW (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · have hx':=hb.sub.2.2 hx
       simp only[Finset.mem_insert]at hx'
       rcases hx' with rfl|hx'
       · exact Or.inl rfl
       · exact Or.inr (Or.inl (Or.inr hx'))
     · exact Or.inr (Or.inr hx)
theorem look1_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ}:∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
   look1 l m g K fuel k t z v=false->StOk P T l k t z v S->(∀ w ∈ v,w.r=R w.s) ->
     ∀ k' ≤ k,Live Z0 m T k' t S->(∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp[look1]at h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hl hmW;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
       (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1):Bool)=false at h
   rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by
       by_contra hc
       rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
     have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have hy:=(hFy _).symm.trans h
     beta_reduce at hy
     obtain⟨hy1,hy2⟩:=or_false' X hy
     refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr=>⟨pairsS,hy1,fun h hp=>?_⟩
     exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_35038.X.s e))
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
     (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
   (child (fun z r=>topC l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
   (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma topC_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ × ℕ)}
   (hM:mFull M=true) (h:∀ p ∈ M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk P T l k t z v S) (hcod:∀ w ∈ v,w.r=R w.s)
   {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ)))):False:=by
 simp only[mFull,bAT,lAE,lMR,lAN]at hM;obtain⟨hM1,p0,hp0,hp1⟩:=hM;have un:∀ p ∈ M,2 ≤ v.length/\tst (pos' t) l (k+1 - t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
     (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))=false:=by
   intro p hp;have h:=h p hp;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
     (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1):Bool)=false at h
   rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h
     refine⟨?_,h⟩
     by_contra hc
     rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have un2:=fun p hp=>(hFy _).symm.trans (un p hp).2
 refine one_sound X hR hR2 (K:=K) (f:=look1 l m g K K) (look1_sound X hR hR2 (K:=K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
 · have:=(or_false' X (un2 p0 hp0)).2
   rw[bR,hp1,cond_true]at this;exact this
 · intro a ha c hc hne har hcr
   obtain⟨p,hpM,hpb⟩:=hM1 ((a.s+c.s) % MM) (Nat.mod_lt _ (by decide));rw[← hb_mod]at hpb
   refine⟨_,(or_false' X (un2 p hpM)).1,fun h hp=>?_⟩
   have hpw:=pairsC_false hp
   have:Std.Symm (fun a b:L_meta_35038.X=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) :=
     ⟨fun a b h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
   exact (hpw.imp (S:=fun a b=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) fun h e=>Or.inl (h e)).forall
     (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_35038.X.s e)) hpb
end sound
noncomputable def chk (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):Bool :=
 (fun l=>(fun m=>(fun P=>(fun g=>(fun B=>(fun p =>
   frc (avl P m (rawL E)) (fun v=>st l fun l=>st m fun m=>st g fun g=>st B fun B=>st p fun p =>
     anySub (pos t) l v 0 (fun r=>startv l m g B K t p H ph r)))
   (pwr E Z)) (pL (Q.map fun e=>16+(K - t - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimum {Q:List (ℕ × ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
   (hp:pOk Z Q=true) (hL:L ≤ 16) (hk:k < L)
   (hI:∀ e ∈ Q,∀ q u,u ≤ t->q < e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ) ⊆ WZ [] Z)
   (hl:Live Z0 (mz Z) (tz Z) k t S)
   (lower:∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
   (M:List (ℕ × ℕ)) (hMf:mFull M=true)
   (hchk:∀ p ∈ M,chk [] Q Z (L-1) t p.1 p.2=false):False:=by
 classical
 simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;obtain⟨⟨hp0,hp1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀ e ∈ ([]:List (ℕ × ℕ)),e ∈ six:=by simp
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,fun j hj hs=>lower j hj (hs.mono le_rfl (C_mono hSW))⟩;have hbd:∀ x ∈ S,x&&&mz Z=x:=by
   intro x hx;obtain⟨w,_,rfl⟩:=hSW hx;rw[Nat.and_assoc,Nat.and_self]
 obtain⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd;have hproj:∀ e ∈ Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=by
   intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀ e ∈ Q,∀ q u,u ≤ t->q < e.2+u ->
     ¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S)):=by
   intro e he q u hu hq hs;have h3:=(hproj e he).1;rw[tz_sub h3]at hs;exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
 have htk:=hm.size.2;have hpw:pwr [] Z=0\/pwr [] Z ∈ S:=Or.inl rfl;obtain⟨a1,a2,a3⟩:=avl_spec (PZ Q) (mz Z) (rawL []);set v:=(avl (PZ Q) (mz Z) (rawL [])).filter (fun w=>decide (w.s ∈ S)) with hv;have hsub:v.Sublist (avl (PZ Q) (mz Z) (rawL [])):=List.filter_sublist;have hnd:(v.map W.s).Nodup:=by
   rw[List.Nodup,List.pairwise_map];exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
 have hrep:Rep v S:=by
   refine⟨hnd,Finset.ext fun x=>?_⟩
   rw[lMT,lMM]
   constructor
   · rintro⟨w,hw,rfl⟩
     rw[hv,lMF]at hw;simpa using hw.2
   · intro hx
     obtain⟨w,hw,rfl⟩:=hSW hx;obtain⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx));exact⟨w',by rw[hv,lMF];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have hwok:∀ w ∈ v,WOk (PZ Q) w:=by
   intro w hw;obtain⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _
 have hcod:∀ w ∈ v,w.r=RZ [] Z w.s:=by
   intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
   have:x&&&mz Z ∈ WZ [] Z:=⟨x,hx,rfl⟩
   change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos this]
 have hgood:∀ w ∈ v,Good (lz Z) w.s:=by
   intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wire_good (rawL_sub hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1) ∈ Q:=by
   intro j hj;rw[hPlen]at hj;simp[PZ,lGD,List.getElem?_map,lGE hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
   refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
   · obtain⟨e1,e2⟩:=hPget j hj
     have h3:=hproj _ e2;rw[e1,tz_sub h3.1];exact h3
   · rw[pL_pk,lLM,hPlen]
     refine pk_congr fun j hj=>?_
     rw[lGD,List.getElem?_map,lGE hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L - 1) t (fun j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S:=by
   intro j hj q u hu hq;obtain⟨e1,e2⟩:=hPget j hj;have memj:j < Q.length:=by simpa[PZ] using hj
   have eqj:Q.getD j (0,L-1-t)=Q.getD j (0,L-1):=by
     simp[lGD,lGE memj]
   change q+(L-1-t-(Q.getD j (0,L-1-t)).2)+t < L-1+u at hq;rw[eqj]at hq;rw[e1];exact hno _ e2 q u hu (by omega)
 have hle:=cnt_le X hrep hwok hcl hm (by omega);have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v) v S:=by
   refine⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,?_⟩
   rw[sumc_eq hwok,pk16,pk_sub];intro j hj;have:=hle j hj;omega
 have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v).testBit i=true:=by
   intro i hli
   right
   rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hrep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,pos_eq,hs];rfl⟩
 have hsz:=hm.size.1;have hcard:=hrep.card;have hble:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by
   change v.length ≤ L - 1+1 - t;omega)
 have hhas:hasP (pwr [] Z) v=true:=hasP_ok (hpw.imp id fun h=>hrep.mem.1 h);have all:∀ p ∈ M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v) v=false:=by
   intro p hpM;have h2:=hchk p hpM;simp only[chk,frc_eq,st_eq]at h2;have h3:=anySub_false (by simp) h2 v hsub hcov;simp only[startv,bR,hhas,hble,Bool.cond_true]at h3;exact child_sound X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
 refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod (by omega) hl ?_
 intro q hq hs;rw[RZ_set]at hs
 refine lower q hq (hs.mono le_rfl ?_)
 rintro x ((hx|hx)|hx)
 · exact Or.inl hx
 · exact Or.inl (hSW hx)
 · exact Or.inr hx
end BinarySearch
lemma Steps.signCount {m T q u S} (h:Steps m T q u S):u ≤ q:=by
 induction h<;>omega
def gradedRow (t:ℕ) (e:ℕ × ℕ):ℕ × ℕ:=(e.1,e.2+1-t)
def HasGrade (t:ℕ) (g:ℕ × ℕ):Prop :=
 ∀ q u,u ≤ t->q < g.2+u->¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))
lemma gradeFromFloor {z h t:ℕ} (floor:Imp [] z h) (h0:tz z≠0) (h1:tz z≠mz z)
   (no:∀ S:Finset ℕ,(S:Set ℕ) ⊆ WZ [] z->Live Z0 (mz z) (tz z) h t S->False) :
   HasGrade t (gradedRow t (z,h)):=by
 intro q u hu hq steps;change q < h+1-t+u at hq;change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps;have huq:=steps.signCount
 by_cases cap:t ≤ h+1
 · obtain⟨k,v,S,hk,hv,count,hS,hl⟩:=steps.liveCount
   have hlow:h ≤ k:=by
     by_contra short
     exact floor k (by omega) (hl.sol.mono le_rfl hS)
   have ek:k=h:=by omega
   have ev:v=t:=by omega
   subst k v;have hm:Min Z0 (mz z) (tz z) h t S:=by
     refine⟨hl,fun j hj hs=>floor j hj (hs.mono le_rfl ?_)⟩
     rintro x (hx|hx)
     · exact hS hx
     · exact Or.inr hx
   have hbd:∀ x ∈ S,x&&&mz z=x:=by
     intro x hx
     rcases hS hx with ⟨w,_,rfl⟩|c
     · rw[Nat.and_assoc,Nat.and_self]
     · simp at c;rcases c with rfl|rfl<;>simp
   obtain⟨ha,hb⟩:=hm.proper (by simp only[tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd;apply no S _ hl;intro x hx
   rcases hS hx with h|c
   · exact h
   · simp at c;rcases c with rfl|rfl
     · exact absurd hx ha
     · exact absurd hx hb
 · omega
noncomputable def gradeTest (t:ℕ) (before:List (ℕ × ℕ)) (e:ℕ × ℕ):Bool :=
 let Q:=pr (before.map (gradedRow t)) e.1
 pOk e.1 Q&&(e.2+1 ≤ 16) &&
   (e.2 < t||!BinarySearch.chk [] Q e.1 e.2 t FF 1)
lemma checkedGrade {t:ℕ} {before:List (ℕ × ℕ)} {e:ℕ × ℕ}
   (floor:Imp [] e.1 e.2)
   (prior:∀ x ∈ before,HasGrade t (gradedRow t x))
   (tested:gradeTest t before e=true):HasGrade t (gradedRow t e):=by
 rcases e with ⟨z,h⟩
 let Q:=pr (before.map (gradedRow t)) z
 change pOk z Q&&decide (h+1 ≤ 16)&&(decide (h < t)||!BinarySearch.chk [] Q z h t FF 1)=true at tested;simp only[bAT,decide_eq_true_eq,bOT,Bool.not_eq_true']at tested;obtain⟨⟨hp,hlim⟩,branch⟩:=tested;have pn:=hp;simp only[pOk,bAT,Bool.not_eq_true',lAE]at pn;obtain⟨⟨p0,p1⟩,_⟩:=pn;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 apply gradeFromFloor floor (nb p0) (nb p1);intro S sw hl;have hm:Min Z0 (mz z) (tz z) h t S :=
   ⟨hl,fun j hj hs=>floor j hj (hs.mono le_rfl (C_mono sw))⟩
 rcases branch with lt|chk
 · have:=hm.size.2;omega
 · refine BinarySearch.rejectMinimum (Q:=Q) (L:=h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
   · intro x hx
     obtain⟨y,hy,rfl⟩:=lMM.1 (mF hx);exact prior y hy
   · intro p hp
     simp only[List.mem_singleton]at hp;subst p;simpa using chk
lemma gradeWeak {z h t:ℕ} (floor:Imp [] z h):HasGrade t (z,h-t):=by
 intro q u hu hq st;change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st;change q < h-t+u at hq;have huq:=st.signCount;obtain⟨k,v,S,hk,_,_,hS,hl⟩:=st.liveCount;exact floor k (by omega) (hl.sol.mono le_rfl hS)
open PEqualNP.CircuitLowerBounds
open scoped Classical in
noncomputable def countNot:List Gate->ℕ
 | []=>0
 | g :: gs=>(if g.op=GateOp.not then 1 else 0)+countNot gs
lemma countNotZero (gs:List Gate) (h:∀ i:Fin gs.length,(gs.get i).op≠GateOp.not):countNot gs=0:=by
 induction gs with
 | nil=>rfl
 | cons g gs ih =>
   have hn:g.op≠GateOp.not:=h ⟨0,by simp⟩;have tail:∀ i:Fin gs.length,(gs.get i).op≠GateOp.not:=fun i=>h i.succ;simp[countNot,hn,ih tail]
lemma countNotAtMostOne (gs:List Gate)
   (h:∀ i j:Fin gs.length,(gs.get i).op=GateOp.not->(gs.get j).op=GateOp.not->i=j) :
   countNot gs ≤ 1:=by
 induction gs with
 | nil=>decide
 | cons g gs ih =>
   by_cases hg:g.op=GateOp.not
   · have tail:∀ i:Fin gs.length,(gs.get i).op≠GateOp.not:=by
       intro i hi;have he:=h ⟨0,by simp⟩ i.succ hg hi;have hv:=congrArg Fin.val he;simp at hv
     simp[countNot,hg,countNotZero gs tail]
   · have tail:∀ i j:Fin gs.length,(gs.get i).op=GateOp.not->(gs.get j).op=GateOp.not->i=j:=by
       intro i j hi hj;exact Fin.succ_inj.mp (h i.succ j.succ hi hj)
     simpa[countNot,hg] using ih tail
lemma exSteps (m T:ℕ) (gs:List Gate):∀ (w:List ℕ) (S:Set ℕ),
   (∀ x ∈ w,x ∈ S)->0 ∈ S->m ∈ S ->
   (∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2) ->
   (∃ i,(ex m gs w).getD i 0=T) ->
   ∃ k u,k ≤ gs.length/\u ≤ countNot gs/\Steps m T k u S:=by
 induction gs with
 | nil =>
   rintro w S hw h0 _ _ ⟨i,rfl⟩
   exact⟨0,0,le_rfl,le_rfl,.done (getD_mem hw h0 i)⟩
 | cons g gs ih =>
   intro w S hw h0 hm hg hT;have hgs:=fun x hx=>hg x (List.mem_cons_of_mem _ hx);have rd:=fun i=>getD_mem hw h0 i;have stay:gv m w g ∈ S->∃ k u,k ≤ (g::gs).length/\u ≤ countNot (g::gs)/\Steps m T k u S:=by
     intro h;obtain⟨k,u,hk,hu,st⟩:=ih (w ++ [gv m w g]) S (fun x hx=>by
       simp only[List.mem_append,List.mem_singleton]at hx;exact hx.elim (hw x) (fun e=>e ▸ h)) h0 hm hgs hT
     exact⟨k,u,by simp;omega,by simp only[countNot];omega,st⟩
   obtain⟨k,u,hk,hu,go⟩:=ih (w ++ [gv m w g]) (insert (gv m w g) S) (fun x hx=>by
     simp only[List.mem_append,List.mem_singleton]at hx
     rcases hx with hx|rfl
     · exact Or.inr (hw x hx)
     · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
   obtain⟨hop,_⟩:=hg g List.mem_cons_self;obtain⟨o,l⟩:=g;simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hop
   rcases hop with rfl|rfl|rfl
   · match l with
     | []=>exact stay hm
     | [i]=>exact stay (rd i)
     | i :: j :: _=>exact⟨k+1,u,by simpa using hk,by simpa[countNot] using hu,.bi (d:=false) (rd i) (rd j) go⟩
   · match l with
     | []=>exact stay h0
     | [i]=>exact stay (rd i)
     | i :: j :: _=>exact⟨k+1,u,by simpa using hk,by simpa[countNot] using hu,.bi (d:=true) (rd i) (rd j) go⟩
   · match l with
     | []=>exact stay hm
     | i :: _=>exact⟨k+1,u+1,by simpa using hk,by simp[countNot];omega,.un (rd i) go⟩
theorem stepsBridge (D:PEqualNP.CircuitLowerBounds.Circuit) (hD:PEqualNP.MetaComplexity.FanInTwo D)
   (hf:∀ y:Fin 8->Bool,D.eval (List.ofFn y)=f y) :
   ∃ k u,k ≤ D.size/\u ≤ countNot D.gates/\Steps (mz 0) (tz 0) k u (C (mz 0) (WZ [] 0)):=by
 obtain⟨gates,out⟩:=D
 let row:ℕ->Fin 8->Bool:=fun k v=>(rawP.getD v.val 0).testBit k
 let init:List ℕ:=rawP.map (·&&&mz 0)
 have hinit_sub:∀ x ∈ init,x&&&mz 0=x:=by
   intro x hx;simp only[init,lMM]at hx;obtain⟨w,_,rfl⟩:=hx;rw[Nat.and_assoc,Nat.and_self]
 have hinit_mem:∀ x ∈ init,x ∈ C (mz 0) (WZ [] 0):=by
   intro x hx;simp only[init,lMM]at hx;obtain⟨w,hw,rfl⟩:=hx;exact Or.inl ⟨w,by simp[rawL,hw],rfl⟩
 have hinit_bits:∀ k,(mz 0).testBit k=true->init.map (fun x=>x.testBit k)=List.ofFn (row k):=by
   intro k hk;simp only[init,List.map_map,Function.comp_def,tBA,hk,Bool.and_true];rw[row_list]
 have hout:(ex (mz 0) gates init).getD out 0=tz 0:=by
   rw[← EF_ok];have hsub:∀ x ∈ ex (mz 0) gates init,x&&&mz 0=x:=ex_sub (mz 0) hinit_sub;have hsub':=getD_mem (S:={x|x&&&mz 0=x}) hsub (by simp) out;apply Nat.eq_of_testBit_eq;intro k;have e1:=congrArg (fun x=>x.testBit k) hsub';simp only[tBA]at e1;rw[← e1,tBA]
   cases hk:(mz 0).testBit k with
   | false=>simp
   | true =>
     simp only[Bool.and_true];rw[← getD_map,ex_bit (mz 0) hk gates init hD,hinit_bits k hk];have h:=hf (row k);change (gates.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)])
       (List.ofFn (row k))).getD out false=f (row k) at h
     rw[h];exact (f_bit k).symm
 exact exSteps (mz 0) (tz 0) gates init (C (mz 0) (WZ [] 0))
   hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
   hD ⟨out,hout⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma compareShort {q u budget:ℕ} (hbudget:budget < 16) (hq:q ≤ budget) (hu:u ≤ 1)
   (st:Steps (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0))) (floor:Imp [] 0 15)
   (no:∀ S:Finset ℕ,(S:Set ℕ) ⊆ WZ [] 0->Live Z0 (mz 0) (tz 0) 15 1 S->False):monoResult budget:=by
 obtain⟨k,t,S,hk,ht,_,hS,hl⟩:=st.liveCount;have hlow:15 ≤ k:=by
   by_contra bad
   exact floor k (by omega) (hl.sol.mono le_rfl hS)
 have he:k=15:=by omega
 subst k;have hm:Min Z0 (mz 0) (tz 0) 15 t S:=by
   refine⟨hl,fun j hj hs=>floor j hj (hs.mono le_rfl ?_)⟩
   rintro x (hx|hx)
   · exact hS hx
   · exact Or.inr hx
 have hT:tz 0&&&mz 0=tz 0:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hbd:∀ x ∈ S,x&&&mz 0=x:=by
   intro x hx
   rcases hS hx with ⟨w,_,rfl⟩|c
   · rw[Nat.and_assoc,Nat.and_self]
   · simp at c;rcases c with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (by decide +kernel) (by decide +kernel) hbd;have sw:(S:Set ℕ) ⊆ WZ [] 0:=by
   intro x hx
   rcases hS hx with h|c
   · exact h
   · simp at c;rcases c with rfl|rfl
     · exact absurd hx h0
     · exact absurd hx h1
 by_cases hz:t=0
 · subst t
   obtain⟨gs,out,hg,hlen,valid⟩:=initialMono sw hl;exact⟨gs,out,hg,by omega,valid⟩
 · have he:t=1:=by omega
   exact False.elim (no S sw (he ▸ hl))
def sigV:List ℕ:=[0,2,1,3,7,6,5,4]
def sigZ (Z:ℕ):ℕ :=
 (List.range 8).foldr (fun i acc=>bif Z.testBit i then acc|||(1<<<sigV.getD i i) else acc) 0
def permPack:ℕ:=0x374c1b0cc06ffc02fec170abe6fabe30bbf6fcbef04c0f02c2309c1ef7d76ceb4ed2b62d7b26cab22c6b1ec5b66cdb32cbb46d0b3ed5b5ad4b1346b06c2afec0afb40ce734cf72ccb72bcff38cdb37cd73ecc32fcbb33ccb31cef3cceb2aca6eabbaf3b8ae3b86efbd6f4ba6e8b9ee5b9ae4bb6ecbaef1bcaf0b8312b7addb72dbc3772da36cd8361d7f73db764d8f62dc76fdc36ed9f66d976adaf69d7af6c8720c9b15c5b14c8b27c6718c5f28c7f1ec771bc731ac9325c8f13b7f11c430fc3adad4759d6349d2b48d6f5ad374cd2f5cd434fd3b56d5f55d4f54d4b47b0f44d1742d0f41af6b6aeeadaaeacaaabcac6b0abeaead6b4aceb2aeab8ae6b7aa6a8a9e9da7a9fa829ca86a3a92a5a9aa2a6e99a6a98a5e90a5687a1686a1296a2e8aa2688a3e8ea368ca5292a4e91a0e82a067d9fa7fa027c9ba6f9c2719b6769a66a9ae729e2799ea7b9de6c9ce749d6689926599a6798e62972609525594e619625795a5b96a5997a5f97652945e47964e9064c63d8e9258991d8c62e4461e42936407623e75a3c73dcd731d2739d4745d074dcb729c98be2d8ba2c89a2488e288962b89e2a8a6228862087d4d8754851e1a52d4a85d458554384d418453083d2a4a1274b1294b92b4b5264952448e024fe004e5374d93b4e13d4e93c4d5344cd327cd1d46d1a47d1c4851e4811946117459e693e5078de2785dd771de781df76dda7663f75e3d756368ce388d6348ee378ea398ca318c1c8615c6601c460d827057a5dd7c5e5785f97b5f5765d5745cdb45c5b25bd6e6bd696b563581655896159d645995f5795d571a05b16b6755654d585555456957565525455053d9092e4a636469158a9218890d8671d8470dc2605c55fdbb6e5be6e9c06f5bc6fdb86ddb66d5726cd706c5b05b59f6796a6b96869da56a9a66b1a96a1ab691a3689a156d976559a6599c6659866d9464d926454e8794c866185261c86d468594485142849408053e7e9f87f1f97fdfb7f9fd7ddf67d5f44c6104be0981e0b8220e82a0d832068160480d227b5eb7bdec7c9ee7c5f07a9e97a1e74551444d124390d43d114410c41d054250642d084290440d02405003fcfe3ecfa3f4fc3e4f83dcf63ccf23d4f43c4f01fc7e1ec7a1f47c1e4781dc761cc721d4741c4702fcbe2ecba2f4bc2e4b82dcb62ccb22d4b42c4b00fc3e0ec3a0f43c0e4380dc360cc320d4340c43037cde36cda374dc364d835cd634cd2354d4344d017c5e16c5a1745c1645815c5614c52154541445027c9e26c9a2749c2649825c9624c92254942449007c1e06c1a0741c0641805c1604c1205414044103bcee3acea3b4ec3a4e839ce638ce2394e4384e01bc6e1ac6a1b46c1a46819c6618c6219464184602bcae2acaa2b4ac2a4a829ca628ca2294a4284a00bc2e0ac2a0b42c0a42809c2608c22094240842033cce32cca334cc324c831cc630cc2314c4304c013c4e12c4a1344c1244811c4610c42114441044023c8e22c8a2348c2248821c8620c82214842048003c0e02c0a0340c0240801c0600c020140400400
def permAt (i:ℕ):ℕ:=Nat.land (Nat.shiftRight permPack (Nat.mul 10 i)) 1023
def permBit (i:ℕ):ℕ :=
 if i < NN then permAt i
 else if i < 2*NN then NN+permAt (i - NN)
 else i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma permAt_inv:(List.range NN).all (fun i =>
   let j:=permAt i
   Nat.blt j NN&&Nat.beq (permAt j) i)=true:=by decide +kernel
lemma permAt_lt {i:ℕ} (hi:i < NN):permAt i < NN:=by
 have h:=lAE.1 permAt_inv i (lMR.2 hi);simp only[bAT,nLT,nBE]at h;exact h.1
lemma permAt_invol {i:ℕ} (hi:i < NN):permAt (permAt i)=i:=by
 have h:=lAE.1 permAt_inv i (lMR.2 hi);simp only[bAT,nLT,nBE]at h;exact h.2
lemma permBit_lt_NN {i:ℕ} (hi:i < NN):permBit i < NN:=by
 simp only[permBit,hi,↓reduceIte];exact permAt_lt hi
lemma permBit_shift {i:ℕ} (hi:i < NN):permBit (NN+i)=NN+permBit i:=by
 have h1:¬ (NN+i < NN):=by omega
 have h2:NN+i < 2*NN:=by omega
 simp only[permBit,hi,h1,h2,↓reduceIte,Nat.add_sub_cancel_left]
lemma permBit_invol (i:ℕ):permBit (permBit i)=i:=by
 by_cases h1:i < NN
 · have hlt:=permAt_lt h1
   simp only[permBit,h1,hlt,↓reduceIte];exact permAt_invol h1
 · by_cases h2:i < 2*NN
   · have hsub:i - NN < NN:=by omega
     have hlt:=permAt_lt hsub;have ha1:¬ (NN+permAt (i - NN) < NN):=by omega
     have ha2:NN+permAt (i - NN) < 2*NN:=by omega
     simp only[permBit,h1,h2,ha1,ha2,↓reduceIte,Nat.add_sub_cancel_left];rw[permAt_invol hsub];omega
   · simp only[permBit,h1,h2,↓reduceIte]
lemma permBit_ge {i:ℕ} (hi:2*NN ≤ i):permBit i=i:=by
 have h1:¬ i < NN:=by omega
 have h2:¬ i < 2*NN:=by omega
 simp only[permBit,h1,h2,↓reduceIte]
lemma permBit_lt2 {i:ℕ} (hi:i < 2*NN):permBit i < 2*NN:=by
 by_cases h1:i < NN
 · have:=permBit_lt_NN h1;omega
 · have hsub:i - NN < NN:=by omega
   have hlt:=permAt_lt hsub;simp only[permBit,h1,hi,↓reduceIte];omega
lemma sum_pow_lt (n:ℕ) (f:ℕ->Bool):(∑ i ∈ Finset.range n,if f i then 2 ^ i else 0) < 2 ^ n:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw[Finset.sum_range_succ,pow_succ]
   split_ifs<;>omega
lemma sum_pow_bit (n:ℕ) (f:ℕ->Bool) (k:ℕ) :
   (∑ i ∈ Finset.range n,if f i then 2 ^ i else 0).testBit k=(decide (k < n)&&f k):=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw[Finset.sum_range_succ];set s:=∑ i ∈ Finset.range n,if f i then 2 ^ i else 0;have hs:s < 2 ^ n:=sum_pow_lt n f
   cases hfn:f n with
   | false =>
     simp only[Bool.false_eq_true,↓reduceIte,Nat.add_zero];rw[ih]
     by_cases hk:k < n
     · simp[hk,show k < n+1 by omega]
     · by_cases heq:k=n
       · subst heq;simp[hfn]
       · simp[hk,show ¬ (k < n+1) by omega]
   | true =>
     simp only[↓reduceIte];have hadd:s+2 ^ n=2 ^ n*1+s:=by omega
     rw[hadd,Nat.testBit_two_pow_mul_add _ hs]
     split_ifs with hk
     · rw[ih];simp[hk,show k < n+1 by omega]
     · by_cases heq:k=n
       · subst heq;simp[hfn]
       · have hne:k - n≠0:=by omega
         have h0:(1:ℕ).testBit (k - n)=false:=by
           cases hkn:k - n with
           | zero=>exact absurd hkn hne
           | succ m=>simp[Nat.testBit_succ]
         rw[h0];simp[show ¬ (k < n+1) by omega]
noncomputable def mapS (a:ℕ):ℕ :=
 (a>>>(2*NN)<<<(2*NN))|||∑ i ∈ Finset.range (2*NN),if a.testBit (permBit i) then 2 ^ i else 0
lemma mapS_bit (a i:ℕ):(mapS a).testBit i=a.testBit (permBit i):=by
 unfold mapS;rw[tBO,sum_pow_bit,Nat.testBit_shiftLeft]
 by_cases hi:i < 2*NN
 · have hge:¬ (2*NN ≤ i):=by omega
   simp[hi,hge]
 · have hge:2*NN ≤ i:=by omega
   rw[permBit_ge hge];simp[hi,hge,Nat.testBit_shiftRight,show 2*NN+(i - 2*NN)=i by omega]
lemma mapS_invol (a:ℕ):mapS (mapS a)=a:=by
 apply Nat.eq_of_testBit_eq;intro i;rw[mapS_bit,mapS_bit,permBit_invol]
lemma mapS_inj:Function.Injective mapS:=fun a b h=>by
 have:=congrArg mapS h;rwa[mapS_invol,mapS_invol]at this
lemma mapS_zero:mapS 0=0:=by
 apply Nat.eq_of_testBit_eq;intro i;simp[mapS_bit]
lemma mapS_and (a b:ℕ):mapS (a&&&b)=mapS a&&&mapS b:=by
 apply Nat.eq_of_testBit_eq;intro i;simp[mapS_bit]
lemma mapS_or (a b:ℕ):mapS (a|||b)=mapS a|||mapS b:=by
 apply Nat.eq_of_testBit_eq;intro i;simp[mapS_bit]
lemma mapS_xor (a b:ℕ):mapS (a^^^b)=mapS a^^^mapS b:=by
 apply Nat.eq_of_testBit_eq;intro i;simp[mapS_bit]
lemma mapS_op (d:Bool) (a b:ℕ):mapS (op d a b)=op d (mapS a) (mapS b):=by
 cases d<;>simp[op,mapS_and,mapS_or]
def checkMapS (a b:ℕ):Bool :=
 Nat.beq (Nat.shiftRight a (2*NN)) 0&&Nat.beq (Nat.shiftRight b (2*NN)) 0 &&
 (List.range NN).all (fun i =>
   let j:=permAt i
   (b.testBit i == a.testBit j)&&(b.testBit (NN+i) == a.testBit (NN+j)))
lemma shr_zero_bit {a n i:ℕ} (h:a>>>n=0) (hi:n ≤ i):a.testBit i=false:=by
 have:=congrArg (fun x=>x.testBit (i - n)) h
 rw[Nat.testBit_shiftRight,show n+(i - n)=i by omega]at this
 simpa using this
lemma checkMapS_ok {a b:ℕ} (h:checkMapS a b=true):mapS a=b:=by
 simp only[checkMapS,bAT,nBE,lAE,lMR,beq_iff_eq]at h;obtain⟨⟨ha,hb⟩,hall⟩:=h;apply Nat.eq_of_testBit_eq;intro i;rw[mapS_bit]
 by_cases h1:i < NN
 · simp only[permBit,h1,↓reduceIte];exact (hall i h1).1.symm
 · by_cases h2:i < 2*NN
   · have hsub:i - NN < NN:=by omega
     simp only[permBit,h1,h2,↓reduceIte];have hres:=(hall (i - NN) hsub).2.symm;rwa[show NN+(i - NN)=i by omega]at hres
   · have hge:2*NN ≤ i:=by omega
     rw[permBit_ge hge,shr_zero_bit ha hge,shr_zero_bit hb hge]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkMapS_rawP:(List.range 8).all (fun i =>
   checkMapS (rawP.getD i 0) (rawP.getD (sigV.getD i i) 0))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkMapS_AA:checkMapS AA AA=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkMapS_FPM:checkMapS FPM FPM=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkMapS_TG:checkMapS TG TG=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigZ_invol_chk:(List.range 256).all (fun Z =>
   Nat.blt (sigZ Z) 256&&Nat.beq (sigZ (sigZ Z)) Z)=true:=by decide +kernel
lemma sigZ_lt {Z:ℕ} (hZ:Z < 256):sigZ Z < 256:=by
 have h:=lAE.1 sigZ_invol_chk Z (lMR.2 hZ);simp only[bAT,nLT]at h;exact h.1
lemma sigZ_invol {Z:ℕ} (hZ:Z < 256):sigZ (sigZ Z)=Z:=by
 have h:=lAE.1 sigZ_invol_chk Z (lMR.2 hZ);simp only[bAT,nBE]at h;exact h.2
lemma mapS_rawP {i:ℕ} (hi:i < 8):mapS (rawP.getD i 0)=rawP.getD (sigV.getD i i) 0 :=
 checkMapS_ok (lAE.1 checkMapS_rawP i (lMR.2 hi))
lemma mapS_AA:mapS AA=AA:=checkMapS_ok checkMapS_AA
lemma mapS_FPM:mapS FPM=FPM:=checkMapS_ok checkMapS_FPM
lemma mapS_TG:mapS TG=TG:=checkMapS_ok checkMapS_TG
lemma mapS_FULL:mapS FULL=FULL:=by
 apply Nat.eq_of_testBit_eq;intro i;rw[mapS_bit];unfold FULL;rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
 by_cases hi:i < NN
 · simp[hi,permBit_lt_NN hi]
 · have hge:¬ (permBit i < NN):=fun h=>hi (by have:=permBit_lt_NN h;rwa[permBit_invol]at this)
   simp[hi,hge]
lemma sigV_lt {i:ℕ} (hi:i < 8):sigV.getD i i < 8:=by
 interval_cases i<;>decide
lemma sigV_invol {i:ℕ} (hi:i < 8):sigV.getD (sigV.getD i i) (sigV.getD i i)=i:=by
 interval_cases i<;>decide
lemma sigZ_bit {Z j:ℕ} (hj:j < 8):(sigZ Z).testBit j=Z.testBit (sigV.getD j j):=by
 have aux:∀ (l:List ℕ) (acc:ℕ),
     (l.foldr (fun i a=>bif Z.testBit i then a|||(1<<<sigV.getD i i) else a) acc).testBit j =
     (acc.testBit j||decide (∃ i ∈ l,Z.testBit i=true/\sigV.getD i i=j)):=by
   intro l
   induction l with
   | nil=>intro acc;simp
   | cons a l ih =>
     intro acc;simp only[List.foldr_cons]
     cases hza:Z.testBit a with
     | false =>
       simp only[Bool.cond_false,ih]
       congr 1;simp[hza]
     | true =>
       simp only[Bool.cond_true];rw[tBO,ih,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
       cases h1:acc.testBit j<;>by_cases h2:sigV.getD a a=j <;>
         by_cases h3:∃ i ∈ l,Z.testBit i=true/\sigV.getD i i=j<;>simp[h1,h2,h3,hza,Bool.or_comm]
 unfold sigZ;rw[aux];simp only[Nat.zero_testBit,Bool.false_or]
 cases hz:Z.testBit (sigV.getD j j)
 · simp only[decide_eq_false_iff_not];rintro⟨i,hi,hzi,hij⟩
   have:i=sigV.getD j j:=by rw[← hij,sigV_invol (lMR.1 hi)]
   rw[this,hz]at hzi;exact Bool.noConfusion hzi
 · exact decide_eq_true ⟨sigV.getD j j,lMR.2 (sigV_lt hj),hz,sigV_invol hj⟩
lemma kz_bit (Z k:ℕ):(kz Z).testBit k =
   (FULL.testBit k&&decide (∃ i ∈ List.range 8,Z.testBit i=true /\
     ((rawP.getD i 0).testBit k=true\/(rawP.getD i 0).testBit (NN+k)=true))):=by
 have aux:∀ (l:List ℕ) (acc:ℕ),
     (l.foldr (fun i x=>bif Z.testBit i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) acc).testBit k =
     (acc.testBit k||(FULL.testBit k&&decide (∃ i ∈ l,Z.testBit i=true /\
       ((rawP.getD i 0).testBit k=true\/(rawP.getD i 0).testBit (NN+k)=true)))):=by
   intro l
   induction l with
   | nil=>intro acc;simp
   | cons a l ih =>
     intro acc;simp only[List.foldr_cons]
     cases hza:Z.testBit a with
     | false =>
       simp only[Bool.cond_false,ih]
       congr 2;simp[hza]
     | true =>
       simp only[Bool.cond_true];rw[no,tBO,ih,nl,tBA,no,tBO,nsr,Nat.testBit_shiftRight];have hd:decide (∃ i ∈ a :: l,Z.testBit i=true/\((rawP.getD i 0).testBit k=true\/(rawP.getD i 0).testBit (NN+k)=true)) =
           (((rawP.getD a 0).testBit k||(rawP.getD a 0).testBit (NN+k)) ||
            decide (∃ i ∈ l,Z.testBit i=true/\((rawP.getD i 0).testBit k=true\/(rawP.getD i 0).testBit (NN+k)=true))):=by
         apply Bool.eq_iff_iff.2;simp[hza]
       rw[hd]
       cases acc.testBit k<;>cases FULL.testBit k<;>cases (rawP.getD a 0).testBit k <;>
         cases (rawP.getD a 0).testBit (NN+k) <;>
         cases decide (∃ i ∈ l,Z.testBit i=true/\((rawP.getD i 0).testBit k=true\/(rawP.getD i 0).testBit (NN+k)=true))<;>rfl
 unfold kz;rw[aux];simp
lemma mapS_kz (Z:ℕ):mapS (kz Z)=kz (sigZ Z):=by
 apply Nat.eq_of_testBit_eq;intro k;rw[mapS_bit,kz_bit,kz_bit];have hF:FULL.testBit (permBit k)=FULL.testBit k:=by rw[← mapS_bit,mapS_FULL]
 rw[hF]
 cases hFk:FULL.testBit k with
 | false=>rfl
 | true =>
   have hkNN:k < NN:=by
     by_contra hc
     have:FULL.testBit k=false:=by
       unfold FULL;rw[Nat.testBit_two_pow_sub_one];simp[show ¬ (k < NN) by omega]
     rw[this]at hFk;exact Bool.noConfusion hFk
   simp only[Bool.true_and,decide_eq_decide]
   constructor
   · rintro⟨i,hi,hzi,hbit⟩
     have hi8:i < 8:=lMR.1 hi
     refine⟨sigV.getD i i,lMR.2 (sigV_lt hi8),?_,?_⟩
     · rw[sigZ_bit (sigV_lt hi8),sigV_invol hi8];exact hzi
     · rw[← mapS_rawP hi8,mapS_bit,mapS_bit,permBit_shift hkNN];exact hbit
   · rintro⟨j,hj,hzj,hbit⟩
     have hj8:j < 8:=lMR.1 hj;rw[sigZ_bit hj8]at hzj
     refine⟨sigV.getD j j,lMR.2 (sigV_lt hj8),hzj,?_⟩
     have heq:=mapS_rawP (sigV_lt hj8);rw[sigV_invol hj8]at heq;rw[← heq,mapS_bit,mapS_bit,permBit_shift hkNN]at hbit;exact hbit
lemma mapS_lz (Z:ℕ):mapS (lz Z)=lz (sigZ Z):=by
 simp only[lz,nl,nx,mapS_and,mapS_xor,mapS_AA,mapS_FULL,mapS_kz]
lemma mapS_fz (Z:ℕ):mapS (fz Z)=fz (sigZ Z):=by
 simp only[fz,nl,nx,mapS_and,mapS_xor,mapS_FPM,mapS_FULL,mapS_kz]
lemma mapS_shl_NN {a:ℕ} (ha:∀ i,NN ≤ i->a.testBit i=false):mapS (a<<<NN)=(mapS a)<<<NN:=by
 apply Nat.eq_of_testBit_eq;intro k;rw[mapS_bit,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
 by_cases h1:k < NN
 · have hlt:=permBit_lt_NN h1
   simp[show ¬ (NN ≤ k) by omega,show ¬ (NN ≤ permBit k) by omega]
 · by_cases h2:k < 2*NN
   · have hk:k - NN < NN:=by omega
     have hsh:=permBit_shift hk;rw[show NN+(k - NN)=k by omega]at hsh
     rw[hsh,mapS_bit];simp[show NN ≤ k by omega,show NN ≤ NN+permBit (k - NN) by omega]
   · rw[permBit_ge (by omega),mapS_bit]
     simp only[show NN ≤ k by omega,decide_true,Bool.true_and]
     have hge:NN ≤ k - NN:=by omega
     rw[ha (k - NN) hge,ha (permBit (k - NN)) (by
       by_cases hlt:k - NN < 2*NN
       · have hlt1:¬ (k - NN < NN):=by omega
         simp only[permBit,hlt1,hlt,↓reduceIte];omega
       · rw[permBit_ge (by omega)];exact hge)]
lemma lz_hi_zero (Z i:ℕ) (hi:NN ≤ i):(lz Z).testBit i=false:=by
 simp only[lz,nl,tBA]
 have:AA.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le AA_lt (Nat.pow_le_pow_right (by omega) hi))
 simp[this]
lemma nsl (a b:ℕ):Nat.shiftLeft a b=a<<<b:=rfl
lemma mapS_mz (Z:ℕ):mapS (mz Z)=mz (sigZ Z):=by
 unfold mz;rw[no,no,nsl,mapS_or,mapS_or,mapS_lz,mapS_fz,mapS_shl_NN (lz_hi_zero Z),mapS_lz];rfl
lemma mapS_tz (Z:ℕ):mapS (tz Z)=tz (sigZ Z):=by
 simp only[tz,nl,mapS_and,mapS_TG,mapS_mz]
lemma mapS_WZ (Z:ℕ) {x:ℕ} (hx:x ∈ WZ [] Z):mapS x ∈ WZ [] (sigZ Z):=by
 obtain⟨w,hw,rfl⟩:=hx;simp only[rawL,List.map_nil,List.append_nil]at hw;obtain⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hw;have hi8:i < 8:=by simpa[rawP] using hi
 rw[mapS_and,show rawP[i]=rawP.getD i 0 from by rw[lGD,lGE hi];rfl,mapS_rawP hi8,mapS_mz]
 refine⟨rawP.getD (sigV.getD i i) 0,?_,rfl⟩
 simp only[rawL,List.map_nil,List.append_nil];have hlt:sigV.getD i i < rawP.length:=by simpa[rawP] using sigV_lt hi8
 rw[lGD,lGE hlt];exact List.getElem_mem hlt
lemma mapS_RZ {Z:ℕ} (hZ:sigZ Z=Z) (x:ℕ):RZ [] Z (mapS x)=RZ [] Z x:=by
 unfold RZ;have hiff:mapS x ∈ WZ [] Z<->x ∈ WZ [] Z:=by
   constructor
   · intro h;have:=mapS_WZ Z h;rwa[hZ,mapS_invol]at this
   · intro h;have:=mapS_WZ Z h;rwa[hZ]at this
 by_cases hx:x ∈ WZ [] Z
 · simp[hx,hiff.2 hx]
 · simp[hx,show mapS x ∉ WZ [] Z from fun h=>hx (hiff.1 h)]
lemma mapS_C (Z:ℕ) {S:Set ℕ} {x:ℕ} (hx:x ∈ C (mz Z) S) :
   mapS x ∈ C (mz (sigZ Z)) (mapS '' S):=by
 rcases hx with hx|hx
 · exact Or.inl ⟨x,hx,rfl⟩
 · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hx
   rcases hx with rfl|rfl
   · exact Or.inr (by simp[mapS_zero])
   · exact Or.inr (by simp[mapS_mz])
lemma Sol.mapS {m T q:ℕ} {S:Set ℕ} (h:Sol Z0 m T q S) :
   Sol Z0 (mapS m) (mapS T) q (mapS '' S):=by
 induction h with
 | done h=>exact .done ⟨_,h,rfl⟩
 | un ha _ ih =>
   refine .un ⟨_,ha,rfl⟩ (ih.mono le_rfl ?_)
   rintro _ ⟨y,rfl|hy,rfl⟩
   · exact Or.inl (mapS_xor _ _)
   · exact Or.inr ⟨y,hy,rfl⟩
 | @bi q S d a b ha hb _ _ ih =>
   refine .bi (d:=d) ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩ (al0 d _ _) (ih.mono le_rfl ?_)
   rintro _ ⟨y,rfl|hy,rfl⟩
   · exact Or.inl (mapS_op d _ _)
   · exact Or.inr ⟨y,hy,rfl⟩
lemma Steps.mapS {m T q u:ℕ} {S:Set ℕ} (h:Steps m T q u S) :
   Steps (mapS m) (mapS T) q u (mapS '' S):=by
 induction h with
 | done h=>exact .done ⟨_,h,rfl⟩
 | un ha _ ih =>
   refine .un ⟨_,ha,rfl⟩ (ih.widen ?_)
   rintro _ ⟨y,rfl|hy,rfl⟩
   · exact Or.inl (mapS_xor _ _)
   · exact Or.inr ⟨y,hy,rfl⟩
 | @bi q u S d a b ha hb _ ih =>
   refine .bi (d:=d) ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩ (ih.widen ?_)
   rintro _ ⟨y,rfl|hy,rfl⟩
   · exact Or.inl (mapS_op d _ _)
   · exact Or.inr ⟨y,hy,rfl⟩
lemma Live.mapS {R R':ℕ->ℕ} {m T k t:ℕ} {S:Finset ℕ}
   (hR:∀ d a b,Al R d a b->Al R' d (mapS a) (mapS b))
   (h:Live R m T k t S):Live R' (mapS m) (mapS T) k t (S.image mapS):=by
 classical
 induction h with
 | stop=>simpa using Live.stop
 | @un k t a U _ ih =>
   rw[Finset.image_insert]at ih ⊢;rw[mapS_xor]at ih;exact .un ih
 | @bi k t d a b U hab hal _ ih =>
   rw[Finset.image_insert,Finset.image_insert];rw[Finset.image_insert,mapS_op]at ih;exact .bi (fun e=>hab (mapS_inj e)) (hR d a b hal) ih
lemma sym_imp {Z L:ℕ} (hZ:Z < 256) (h:Imp [] Z L):Imp [] (sigZ Z) L:=by
 intro q hq hs;have hs':=hs.mapS;rw[mapS_mz,mapS_tz,sigZ_invol hZ]at hs'
 refine h q hq (hs'.mono le_rfl ?_)
 rintro _ ⟨y,hy|hy,rfl⟩
 · have:=mapS_WZ (sigZ Z) hy;rw[sigZ_invol hZ]at this;exact Or.inl this
 · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
   rcases hy with rfl|rfl
   · exact Or.inr (by simp[mapS_zero])
   · exact Or.inr (by simp[mapS_mz,sigZ_invol hZ])
lemma sym_grade {Z L:ℕ} (hZ:Z < 256) (h:HasGrade 1 (Z,L)):HasGrade 1 (sigZ Z,L):=by
 intro q u hu hq st;have st':=st.mapS;rw[mapS_mz,mapS_tz,sigZ_invol hZ]at st'
 refine h q u hu hq (st'.widen ?_)
 rintro _ ⟨y,hy|hy,rfl⟩
 · have:=mapS_WZ (sigZ Z) hy;rw[sigZ_invol hZ]at this;exact Or.inl this
 · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
   rcases hy with rfl|rfl
   · exact Or.inr (by simp[mapS_zero])
   · exact Or.inr (by simp[mapS_mz,sigZ_invol hZ])
def segsPermOk (L:List (ℕ × ℕ)):Bool :=
 L.all (fun s=>L.any (fun s' =>
   (List.range (s.2 - s.1 - 1)).all (fun d =>
     let j:=permAt (s.1+1+d)
     Nat.blt s'.1 j&&Nat.blt j s'.2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segsX_perm:segsPermOk segsX=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segsY_perm:segsPermOk segsY=true:=by decide +kernel
lemma same_perm {L:List (ℕ × ℕ)} (hL:segsPermOk L=true) (hLlt:∀ s ∈ L,s.2 ≤ NN)
   {i j:ℕ} (h:Same L i j):Same L (permBit i) (permBit j):=by
 obtain⟨s,hs,h1,h2,h3,h4⟩:=h;have hsNN:=hLlt s hs;have hall:=lAE.1 hL s hs;obtain⟨s',hs',hok⟩:=lAN.1 hall;have hi:permBit i=permAt (s.1+1+(i - s.1 - 1)):=by
   have hlt:i < NN:=by omega
   simp only[permBit,hlt,↓reduceIte,show s.1+1+(i - s.1 - 1)=i by omega]
 have hj:permBit j=permAt (s.1+1+(j - s.1 - 1)):=by
   have hlt:j < NN:=by omega
   simp only[permBit,hlt,↓reduceIte,show s.1+1+(j - s.1 - 1)=j by omega]
 have hpi:=lAE.1 hok (i - s.1 - 1) (lMR.2 (by omega));have hpj:=lAE.1 hok (j - s.1 - 1) (lMR.2 (by omega));simp only[bAT,nLT]at hpi hpj;exact⟨s',hs',by rw[hi];exact hpi.1,by rw[hi];exact hpi.2,by rw[hj];exact hpj.1,by rw[hj];exact hpj.2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segsX_lt:segsX.all (fun s=>Nat.ble s.2 NN)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segsY_lt:segsY.all (fun s=>Nat.ble s.2 NN)=true:=by decide +kernel
lemma mapS_Good {Z s:ℕ} (hZ:sigZ Z=Z) (h:Good (lz Z) (mapS s)):Good (lz Z) s:=by
 have hXlt:∀ p ∈ segsX,p.2 ≤ NN:=fun p hp=>Nat.le_of_ble_eq_true (lAE.1 segsX_lt p hp);have hYlt:∀ p ∈ segsY,p.2 ≤ NN:=fun p hp=>Nat.le_of_ble_eq_true (lAE.1 segsY_lt p hp);have hl:∀ i,(lz Z).testBit i=true->(lz Z).testBit (permBit i)=true:=fun i hi=>by
   rw[← mapS_bit,mapS_lz,hZ];exact hi
 refine⟨fun i j hij hi hj=>?_,fun i j hij hi hj=>?_⟩
 · have h1:=h.1 (permBit i) (permBit j) (same_perm segsX_perm hXlt hij) (hl i hi) (hl j hj)
   rwa[mapS_bit,mapS_bit,permBit_invol,permBit_invol]at h1
 · have hiNN:i < NN:=by obtain⟨p,hp,_,h2,_,_⟩:=hij;have:=hYlt p hp;omega
   have hjNN:j < NN:=by obtain⟨p,hp,_,_,_,h4⟩:=hij;have:=hYlt p hp;omega
   have h1:=h.2 (permBit i) (permBit j) (same_perm segsY_perm hYlt hij) (hl i hi) (hl j hj);rw[mapS_bit,mapS_bit,permBit_shift (permBit_lt_NN hiNN),permBit_shift (permBit_lt_NN hjNN),
       permBit_invol,permBit_invol]at h1
   exact h1
def w0:W:=⟨0,0,0,0,0⟩
lemma pk_bit {n:ℕ} {f:ℕ->ℕ} (hf:∀ j < n,f j < 32) {j r:ℕ} (hj:j < n) (hr:r < 5) :
   (pk n f).testBit (5*j+r)=(f j).testBit r:=by
 induction n with
 | zero=>omega
 | succ n ih =>
   rw[pk_succ];have hlt:pk n f < 2 ^ (5*n):=pk_lt fun i hi=>hf i (by omega);rw[Nat.testBit_two_pow_mul_add _ hlt]
   by_cases hjn:j < n
   · have h1:5*j+r < 5*n:=by omega
     simp only[h1,↓reduceIte];exact ih (fun i hi=>hf i (by omega)) hjn
   · have hjeq:j=n:=by omega
     subst hjeq;have h1:¬ (5*j+r < 5*j):=by omega
     simp only[h1,↓reduceIte,Nat.add_sub_cancel_left]
lemma pk_inj {n:ℕ} {f g:ℕ->ℕ} (hf:∀ j < n,f j < 32) (hg:∀ j < n,g j < 32)
   (heq:pk n f=pk n g):∀ j < n,f j=g j:=by
 intro j hj;apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < 5
 · rw[← pk_bit hf hj hr,← pk_bit hg hj hr,heq]
 · have hpow:32 ≤ 2 ^ r:=Nat.pow_le_pow_right (by omega:1 ≤ 2) (by omega:5 ≤ r)
   have h1:f j < 2 ^ r:=lt_of_lt_of_le (hf j hj) hpow;have h2:g j < 2 ^ r:=lt_of_lt_of_le (hg j hj) hpow;rw[Nat.testBit_lt_two_pow h1,Nat.testBit_lt_two_pow h2]
lemma pk_ge16 {n:ℕ} {f:ℕ->ℕ} (hf:∀ j < n,f j < 32)
   (hg:pk n f&&&pk n (fun _=>16)=pk n (fun _=>16)):∀ j < n,16 ≤ f j:=by
 intro j hj;have h16:∀ i < n,(16:ℕ) < 32:=fun _ _=>by omega
 have hb:=congrArg (fun x=>x.testBit (5*j+4)) hg;rw[tBA,pk_bit hf hj (by omega),pk_bit h16 hj (by omega)]at hb;have h4:(f j).testBit 4=true:=by simpa[show Nat.testBit 16 4=true by decide] using hb
 by_contra hc
 have hlt16:f j < 2 ^ 4:=by omega
 rw[Nat.testBit_lt_two_pow hlt16]at h4;exact Bool.noConfusion h4
def qPermOk (Q:List (ℕ × ℕ)) (qp:List ℕ):Bool :=
 Nat.beq qp.length Q.length &&
 (List.range Q.length).all (fun j =>
   let j2:=qp.getD j j
   Nat.blt j2 Q.length&&Nat.beq (qp.getD j2 j2) j &&
   Nat.beq (Q.getD j2 (0,0)).1 (sigZ (Q.getD j (0,0)).1) &&
   Nat.beq (Q.getD j2 (0,0)).2 (Q.getD j (0,0)).2)
lemma qPermOk_spec {Q:List (ℕ × ℕ)} {qp:List ℕ} (h:qPermOk Q qp=true) :
   qp.length=Q.length /\
   ∀ j < Q.length,
     qp.getD j j < Q.length /\
     qp.getD (qp.getD j j) (qp.getD j j)=j /\
     (Q.getD (qp.getD j j) (0,0)).1=sigZ (Q.getD j (0,0)).1 /\
     (Q.getD (qp.getD j j) (0,0)).2=(Q.getD j (0,0)).2:=by
 simp only[qPermOk,bAT,nBE,lAE,lMR,nLT]at h
 refine⟨h.1,fun j hj=>?_⟩
 obtain⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=h.2 j hj;exact⟨h1,h2,h3,h4⟩
lemma PZ_getD (Q:List (ℕ × ℕ)) {j:ℕ} (hj:j < Q.length) :
   (PZ Q).getD j 0=mz (Q.getD j (0,0)).1:=by
 simp only[PZ,lGD,List.getElem?_map,lGE hj];rfl
lemma bit01_testBit0 (b:Bool):(bit01 b).testBit 0=b:=by cases b<;>rfl
def permQ (qp:List ℕ) (x:ℕ):ℕ :=
 pk qp.length (fun j=>(x.testBit (5*qp.getD j j)).toNat)
lemma isPk_pk01 (n:ℕ) (f:ℕ->Bool):isPk n (pk n (fun j=>(f j).toNat)):=by
 intro i hi;have hlt:∀ j < n,(f j).toNat < 32:=fun j _=>by cases f j<;>simp
 have hbound:pk n (fun j=>(f j).toNat) < 2 ^ (5*n):=pk_lt hlt;have hi5:i < 5*n:=by
   by_contra hc
   have hpow:pk n (fun j=>(f j).toNat) < 2 ^ i:=lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by omega) (by omega));rw[Nat.testBit_lt_two_pow hpow]at hi;simp at hi
 have hj:i / 5 < n:=by omega
 have hr:i % 5 < 5:=Nat.mod_lt _ (by omega);have heq:5*(i / 5)+i % 5=i:=by omega
 rw[← heq,pk_bit hlt hj hr]at hi
 refine⟨?_,hj⟩
 by_contra hne
 have hlt2:(f (i / 5)).toNat < 2 ^ (i % 5):=by
   have:2 ^ 1 ≤ 2 ^ (i % 5):=Nat.pow_le_pow_right (by omega) (by omega)
   cases f (i / 5)<;>simp<;>omega
 rw[Nat.testBit_lt_two_pow hlt2]at hi;simp at hi
lemma permQ_isPk (qp:List ℕ) (x:ℕ):isPk qp.length (permQ qp x) :=
 isPk_pk01 qp.length (fun j=>x.testBit (5*qp.getD j j))
lemma permQ_bit {qp:List ℕ} {x j:ℕ} (hj:j < qp.length) :
   (permQ qp x).testBit (5*j)=x.testBit (5*qp.getD j j):=by
 unfold permQ;have hlt:∀ i < qp.length,(x.testBit (5*qp.getD i i)).toNat < 32:=fun i _=>by
   cases x.testBit (5*qp.getD i i)<;>simp
 have hb:=pk_bit hlt hj (r:=0) (by omega);rw[Nat.add_zero]at hb;rw[hb]
 cases x.testBit (5*qp.getD j j)<;>decide
lemma permQ_zero (qp:List ℕ):permQ qp 0=0:=by
 apply Nat.eq_of_testBit_eq;intro i
 by_cases hi:i % 5=0/\i / 5 < qp.length
 · have heq:5*(i / 5)=i:=by omega
   rw[← heq,permQ_bit hi.2];simp
 · cases h:(permQ qp 0).testBit i with
   | false=>simp
   | true=>exact absurd (permQ_isPk qp 0 i h) hi
lemma permQ_and (qp:List ℕ) (x y:ℕ):permQ qp (x&&&y)=permQ qp x&&&permQ qp y:=by
 apply Nat.eq_of_testBit_eq;intro i;rw[tBA]
 by_cases hi:i % 5=0/\i / 5 < qp.length
 · have heq:5*(i / 5)=i:=by omega
   rw[← heq,permQ_bit hi.2,permQ_bit hi.2,permQ_bit hi.2,tBA]
 · have h0:∀ z,(permQ qp z).testBit i=false:=fun z=>by
     by_contra h;exact hi (permQ_isPk qp z i (by simpa using h))
   rw[h0,h0,h0];rfl
lemma permQ_or (qp:List ℕ) (x y:ℕ):permQ qp (x|||y)=permQ qp x|||permQ qp y:=by
 apply Nat.eq_of_testBit_eq;intro i;rw[tBO]
 by_cases hi:i % 5=0/\i / 5 < qp.length
 · have heq:5*(i / 5)=i:=by omega
   rw[← heq,permQ_bit hi.2,permQ_bit hi.2,permQ_bit hi.2,tBO]
 · have h0:∀ z,(permQ qp z).testBit i=false:=fun z=>by
     by_contra h;exact hi (permQ_isPk qp z i (by simpa using h))
   rw[h0,h0,h0];rfl
noncomputable def permW (qp:List ℕ) (w:W):W :=
 ⟨mapS w.s,permQ qp w.a,permQ qp w.b,permQ qp w.c,w.r⟩
lemma permW_w0 (qp:List ℕ):permW qp w0=w0:=by
 simp[permW,w0,mapS_zero,permQ_zero]
lemma WOk_w0 (P:List ℕ):WOk P w0:=by
 refine⟨fun i hi=>by simp[w0]at hi,fun i hi=>by simp[w0]at hi,by simp[w0],
   fun j _ h=>by simp[w0]at h,fun j _ h=>by simp[w0]at h⟩
lemma permW_mkW {Q:List (ℕ × ℕ)} {qp:List ℕ} (hQ:qPermOk Q qp=true) (s:ℕ) :
   permW qp (mkW (PZ Q) s)=mkW (PZ Q) (mapS s):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;have hmk:∀ t:ℕ,WOk (PZ Q) (mkW (PZ Q) t):=fun t=>mkW_ok (PZ Q) t;have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 have hlt01:∀ b:Bool,bit01 b < 32:=fun b=>by cases b<;>decide
 have hbit:∀ t:ℕ,∀ j < Q.length,
     (mkW (PZ Q) t).a.testBit (5*j)=decide (t&&&mz (Q.getD j (0,0)).1=0) /\
     (mkW (PZ Q) t).b.testBit (5*j)=decide (t&&&mz (Q.getD j (0,0)).1=mz (Q.getD j (0,0)).1):=by
   intro t j hj;have hjP:j < (PZ Q).length:=by rw[hlenP];exact hj
   have hPget:=PZ_getD Q hj;have hPel:(PZ Q)[j]'hjP=(PZ Q).getD j 0:=by
     rw[lGD,lGE hjP];rfl
   constructor
   · change (pL ((PZ Q).map fun n=>bit01 (Nat.beq (Nat.land t n) 0))).testBit (5*j)=_
     rw[pL_pk,lLM,hlenP,← Nat.add_zero (5*j),pk_bit (fun i hi=>by
         have hiP:i < (PZ Q).length:=by rw[hlenP];exact hi
         simp only[lGD,List.getElem?_map,lGE hiP,Option.map_some,Option.getD_some];exact hlt01 _) hj (r:=0) (by omega)]
     rw[lGD,List.getElem?_map,lGE hjP,Option.map_some,Option.getD_some,hPel,hPget,bit01_testBit0,nl];exact Bool.eq_iff_iff.2 (by simp[nBE])
   · change (pL ((PZ Q).map fun n=>bit01 (Nat.beq (Nat.land t n) n))).testBit (5*j)=_
     rw[pL_pk,lLM,hlenP,← Nat.add_zero (5*j),pk_bit (fun i hi=>by
         have hiP:i < (PZ Q).length:=by rw[hlenP];exact hi
         simp only[lGD,List.getElem?_map,lGE hiP,Option.map_some,Option.getD_some];exact hlt01 _) hj (r:=0) (by omega)]
     rw[lGD,List.getElem?_map,lGE hjP,Option.map_some,Option.getD_some,hPel,hPget,bit01_testBit0,nl];exact Bool.eq_iff_iff.2 (by simp[nBE])
 have h1:permQ qp (mkW (PZ Q) s).a=(mkW (PZ Q) (mapS s)).a:=by
   apply Nat.eq_of_testBit_eq;intro i
   by_cases hi:i % 5=0/\i / 5 < Q.length
   · have heq:5*(i / 5)=i:=by omega
     have hj:i / 5 < qp.length:=by rw[hlen];exact hi.2
     rw[← heq,permQ_bit hj];obtain⟨h2lt,_,h2z,_⟩:=hqp (i / 5) hi.2;rw[(hbit s _ h2lt).1,(hbit (mapS s) _ hi.2).1,h2z,← mapS_mz];simp only[decide_eq_decide]
     constructor
     · intro h0;have:=congrArg mapS h0;rwa[mapS_and,mapS_invol,mapS_zero]at this
     · intro h0;have:=congrArg mapS h0;rwa[mapS_and,mapS_invol,mapS_zero]at this
   · have hl:(permQ qp (mkW (PZ Q) s).a).testBit i=false:=by
       by_contra h;have:=permQ_isPk qp _ i (by simpa using h);rw[hlen]at this;exact hi this
     have hr:(mkW (PZ Q) (mapS s)).a.testBit i=false:=by
       by_contra h;have:=(hmk (mapS s)).pa i (by simpa using h);simp[PZ]at this;exact hi this
     rw[hl,hr]
 have h2:permQ qp (mkW (PZ Q) s).b=(mkW (PZ Q) (mapS s)).b:=by
   apply Nat.eq_of_testBit_eq;intro i
   by_cases hi:i % 5=0/\i / 5 < Q.length
   · have heq:5*(i / 5)=i:=by omega
     have hj:i / 5 < qp.length:=by rw[hlen];exact hi.2
     rw[← heq,permQ_bit hj];obtain⟨h2lt,_,h2z,_⟩:=hqp (i / 5) hi.2;rw[(hbit s _ h2lt).2,(hbit (mapS s) _ hi.2).2,h2z,← mapS_mz];simp only[decide_eq_decide]
     constructor
     · intro h0;have:=congrArg mapS h0;rwa[mapS_and,mapS_invol]at this
     · intro h0;have:=congrArg mapS h0;rwa[mapS_and,mapS_invol]at this
   · have hl:(permQ qp (mkW (PZ Q) s).b).testBit i=false:=by
       by_contra h;have:=permQ_isPk qp _ i (by simpa using h);rw[hlen]at this;exact hi this
     have hr:(mkW (PZ Q) (mapS s)).b.testBit i=false:=by
       by_contra h;have:=(hmk (mapS s)).pb i (by simpa using h);simp[PZ]at this;exact hi this
     rw[hl,hr]
 have h3:permQ qp (mkW (PZ Q) s).c=(mkW (PZ Q) (mapS s)).c:=by
   rw[(hmk s).ec,permQ_or,h1,h2,← (hmk (mapS s)).ec]
 show W.mk (mapS s) (permQ qp (mkW (PZ Q) s).a) (permQ qp (mkW (PZ Q) s).b) (permQ qp (mkW (PZ Q) s).c) 3 =
      W.mk (mapS s) (mkW (PZ Q) (mapS s)).a (mkW (PZ Q) (mapS s)).b (mkW (PZ Q) (mapS s)).c 3
 rw[h1,h2,h3]
lemma permW_WOk {Q:List (ℕ × ℕ)} {qp:List ℕ} (hQ:qPermOk Q qp=true) {w:W} (hw:WOk (PZ Q) w) :
   WOk (PZ Q) (permW qp w):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 refine⟨?_,?_,?_,?_,?_⟩
 · rw[hlenP,← hlen];exact permQ_isPk qp w.a
 · rw[hlenP,← hlen];exact permQ_isPk qp w.b
 · simp only[permW,hw.ec,permQ_or]
 · intro j hj hb
   rw[hlenP]at hj;have hj':j < qp.length:=by rw[hlen];exact hj
   simp only[permW]at hb ⊢;rw[permQ_bit hj']at hb;obtain⟨h2lt,_,h2z,_⟩:=hqp j hj;have hP2:=PZ_getD Q h2lt;have hPj:=PZ_getD Q hj;have hca:=hw.ca (qp.getD j j) (by rw[hlenP];exact h2lt) hb;rw[hP2,h2z,← mapS_mz]at hca
   have:=congrArg mapS hca
   rw[mapS_and,mapS_invol,mapS_zero,← hPj]at this;exact this
 · intro j hj hb
   rw[hlenP]at hj;have hj':j < qp.length:=by rw[hlen];exact hj
   simp only[permW]at hb ⊢;rw[permQ_bit hj']at hb;obtain⟨h2lt,_,h2z,_⟩:=hqp j hj;have hP2:=PZ_getD Q h2lt;have hPj:=PZ_getD Q hj;have hcb:=hw.cb (qp.getD j j) (by rw[hlenP];exact h2lt) hb;rw[hP2,h2z,← mapS_mz]at hcb
   have:=congrArg mapS hcb
   rw[mapS_and,mapS_invol,← hPj]at this;exact this
lemma fl_permW {qp:List ℕ} {w:W} {j:ℕ} (hj:j < qp.length) :
   fl (permW qp w) j=fl w (qp.getD j j):=by
 simp only[fl,permW,permQ_bit hj]
lemma cnt_permW {qp:List ℕ} {v:List W} {j:ℕ} (hj:j < qp.length) :
   cnt (v.map (permW qp)) j=cnt v (qp.getD j j):=by
 induction v with
 | nil=>simp[cnt]
 | cons w v ih =>
   simp only[List.map_cons,cnt_cons,fl_permW hj,ih]
lemma WOk_notW {P:List ℕ} {m:ℕ} (hm:∀ j < P.length,P.getD j 0&&&m=P.getD j 0) {w:W} (hw:WOk P w) :
   WOk P ⟨w.s^^^m,w.b,w.a,w.c,0⟩:=by
 refine⟨hw.pb,hw.pa,by rw[hw.ec,Nat.or_comm],?_,?_⟩
 · intro j hj hb
   have hcb:=hw.cb j hj hb;have hpm:=hm j hj;apply Nat.eq_of_testBit_eq;intro i;have h1:=congrArg (fun x=>x.testBit i) hcb;have h2:=congrArg (fun x=>x.testBit i) hpm;simp only[tBA,tBX,Nat.zero_testBit]at h1 h2 ⊢
   cases hP:(P.getD j 0).testBit i<;>cases hws:w.s.testBit i<;>cases hm':m.testBit i<;>simp_all
 · intro j hj ha
   have hca:=hw.ca j hj ha;have hpm:=hm j hj;apply Nat.eq_of_testBit_eq;intro i;have h1:=congrArg (fun x=>x.testBit i) hca;have h2:=congrArg (fun x=>x.testBit i) hpm;simp only[tBA,tBX,Nat.zero_testBit]at h1 h2 ⊢
   cases hP:(P.getD j 0).testBit i<;>cases hws:w.s.testBit i<;>cases hm':m.testBit i<;>simp_all
lemma WOk_andW {P:List ℕ} {a b:W} (ha:WOk P a) (hb:WOk P b) :
   WOk P ⟨a.s&&&b.s,a.a|||b.a,a.b&&&b.b,(a.a|||b.a)|||(a.b&&&b.b),0⟩:=by
 refine⟨isPk_or ha.pa hb.pa,isPk_and ha.pb,rfl,?_,?_⟩
 · intro j hj h
   rw[tBO,bOT]at h
   rcases h with h1|h1
   · rw[Nat.and_assoc,Nat.and_comm b.s,← Nat.and_assoc,ha.ca j hj h1,Nat.zero_and]
   · rw[Nat.and_assoc,hb.ca j hj h1,Nat.and_zero]
 · intro j hj h
   rw[tBA,bAT]at h;rw[Nat.and_assoc,hb.cb j hj h.2,ha.cb j hj h.1]
lemma WOk_orW {P:List ℕ} {a b:W} (ha:WOk P a) (hb:WOk P b) :
   WOk P ⟨a.s|||b.s,a.a&&&b.a,a.b|||b.b,(a.a&&&b.a)|||(a.b|||b.b),0⟩:=by
 refine⟨isPk_and ha.pa,isPk_or ha.pb hb.pb,rfl,?_,?_⟩
 · intro j hj h
   rw[tBA,bAT]at h;rw[Nat.and_or_distrib_right,ha.ca j hj h.1,hb.ca j hj h.2,Nat.zero_or]
 · intro j hj h
   rw[tBO,bOT]at h;rw[Nat.and_or_distrib_right]
   rcases h with h1|h1
   · rw[ha.cb j hj h1]
     apply Nat.eq_of_testBit_eq;intro i;simp only[tBO,tBA]
     cases (P.getD j 0).testBit i<;>simp
   · rw[hb.cb j hj h1]
     apply Nat.eq_of_testBit_eq;intro i;simp only[tBO,tBA]
     cases (P.getD j 0).testBit i<;>simp
lemma fl_and_le_op {P:List ℕ} {a b:W} (ha:WOk P a) (hb:WOk P b) (j:ℕ) :
   ((a.c&&&b.c).testBit (5*j)).toNat ≤
     (((a.a|||b.a)|||(a.b&&&b.b)).testBit (5*j)).toNat /\
   ((a.c&&&b.c).testBit (5*j)).toNat ≤
     (((a.a&&&b.a)|||(a.b|||b.b)).testBit (5*j)).toNat:=by
 rw[ha.ec,hb.ec];simp only[tBA,tBO]
 cases a.a.testBit (5*j)<;>cases a.b.testBit (5*j) <;>
   cases b.a.testBit (5*j)<;>cases b.b.testBit (5*j)<;>simp
lemma StOk_mapS {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z k z1 z2:ℕ} {v1 v2:List W} {S2:Finset ℕ}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hf:∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\z1=pk Q.length f/\z2=pk Q.length (fun j=>f (qp.getD j j)))
   (hv:v2.Perm (v1.map (permW qp)))
   (hw1:∀ w ∈ v1,WOk (PZ Q) w)
   (hs2:StOk (PZ Q) (tz Z) (lz Z) k z2 v2 S2) :
   StOk (PZ Q) (tz Z) (lz Z) k z1 v1 (S2.image mapS):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 obtain⟨f,hflt,hz1,hz2⟩:=hf;have hv_s:(v2.map W.s).Perm ((v1.map W.s).map mapS):=by
   have:=hv.map W.s
   simpa only[List.map_map,Function.comp_def,permW] using this
 have hrep1:Rep v1 (S2.image mapS):=by
   refine⟨?_,?_⟩
   · have hnd2:((v1.map W.s).map mapS).Nodup:=hv_s.nodup_iff.1 hs2.rep.1
     exact List.Nodup.of_map mapS hnd2
   · ext x
     simp only[lMT,fMI,lMM]
     constructor
     · rintro⟨w,hw,rfl⟩
       refine⟨mapS w.s,?_,mapS_invol w.s⟩
       rw[← hs2.rep.2,lMT];exact hv_s.mem_iff.2 (lMM.2 ⟨w.s,lMM.2 ⟨w,hw,rfl⟩,rfl⟩)
     · rintro⟨y,hy,rfl⟩
       rw[← hs2.rep.2,lMT]at hy;obtain⟨s,hs,hsy⟩:=lMM.1 (hv_s.mem_iff.1 hy);obtain⟨w,hw,rfl⟩:=lMM.1 hs;exact⟨w,hw,by rw[← hsy,mapS_invol]⟩
 have hgood1:∀ w ∈ v1,Good (lz Z) w.s:=fun w hw =>
   mapS_Good hZ (hs2.good (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩)))
 obtain⟨b2,hb2le,hcl2,hzb2⟩:=hs2.bud;rw[hlenP]at hzb2;have hb2lt:∀ j < Q.length,16+b2 j - cnt v2 j < 32:=fun j hj=>by
   have:=hb2le j (by rw[hlenP];exact hj);omega
 have hf_eq:∀ j < Q.length,f (qp.getD j j)=16+b2 j - cnt v2 j :=
   pk_inj (fun j hj=>hflt _ (hqp j hj).1) hb2lt (hz2.symm.trans hzb2)
 have hcnt:∀ j < Q.length,cnt v2 (qp.getD j j)=cnt v1 j:=fun j hj=>by
   rw[cnt_perm hv,cnt_permW (by rw[hlen];exact (hqp j hj).1),(hqp j hj).2.1]
 refine⟨hrep1,hw1,hgood1,fun j=>b2 (qp.getD j j),?_,?_,?_⟩
 · intro j hj;rw[hlenP]at hj;exact hb2le _ (by rw[hlenP];exact (hqp j hj).1)
 · intro j hj q hq hsol
   rw[hlenP]at hj;obtain⟨h2lt,_,h2z,_⟩:=hqp j hj;have hP2:=PZ_getD Q h2lt;have hPj:=PZ_getD Q hj;have hsol':=hsol.mapS;rw[hPj,mapS_and,mapS_tz,hZ,mapS_mz,← h2z,← hP2]at hsol'
   refine hcl2 (qp.getD j j) (by rw[hlenP];exact h2lt) q hq (hsol'.mono le_rfl ?_)
   rintro _ ⟨x,hx|hx,rfl⟩
   · rcases hx with ⟨y,hy,rfl⟩
     rcases fMI.1 hy with ⟨y2,hy2,rfl⟩
     exact Or.inl ⟨y2,hy2,by simp only[hPj,hP2,h2z,mapS_and,mapS_invol,mapS_mz]⟩
   · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hx
     rcases hx with rfl|rfl
     · exact Or.inr (Or.inl mapS_zero)
     · exact Or.inr (Or.inr (by simp only[hPj,hP2,mapS_mz,← h2z,Set.mem_singleton_iff]))
 · rw[hlenP,hz1]
   refine pk_congr fun j hj=>?_
   have h1:=hf_eq (qp.getD j j) (hqp j hj).1;rw[(hqp j hj).2.1,hcnt j hj]at h1;exact h1
abbrev SfcE:=ℕ × ℕ × ℕ × ℕ × List W
abbrev SfcT:=List (List (List SfcE))
abbrev SfcP:=ℕ × ℕ × ℕ × ℕ × List ℕ
section sfc_core
def sfcEqW (a b:W):Bool:=Nat.beq a.s b.s&&Nat.beq a.a b.a&&Nat.beq a.b b.b&&Nat.beq a.c b.c&&Nat.beq a.r b.r
lemma sfcEqW_sound {a b:W} (h:sfcEqW a b=true):a=b:=by
 cases a;cases b
 simp only[sfcEqW,bAT,nBE]at h
 rcases h with ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩;rfl
def sfcEqV (u:List W):List W->Bool :=
 List.rec (motive:=fun _=>List W->Bool)
   (fun v=>List.rec (motive:=fun _=>Bool) true (fun _ _ _=>false) v)
   (fun a _ ih v=>List.rec (motive:=fun _=>Bool) false (fun b t _=>Bool.rec (motive:=fun _=>Bool) false (ih t) (sfcEqW a b)) v) u
lemma sfcEqV_sound:∀ (u v:List W),sfcEqV u v=true->u=v:=by
 intro u
 induction u with
 | nil=>intro v h;cases v with|nil=>rfl|cons b t=>exact Bool.noConfusion h
 | cons a u ih =>
   intro v h
   cases v with
   | nil=>exact Bool.noConfusion h
   | cons b t =>
     change Bool.rec (motive:=fun _=>Bool) false (sfcEqV u t) (sfcEqW a b)=true at h
     cases hab:sfcEqW a b with
     | false=>rw[hab]at h;exact Bool.noConfusion h
     | true=>rw[hab]at h;rw[sfcEqW_sound hab,ih t h]
def sfcEqE (e:SfcE) (a k t z:ℕ) (v:List W):Bool :=
 Nat.beq e.1 a&&Nat.beq e.2.1 k&&Nat.beq e.2.2.1 t&&Nat.beq e.2.2.2.1 z&&sfcEqV e.2.2.2.2 v
lemma sfcEqE_sound {e:SfcE} {a k t z:ℕ} {v:List W} (h:sfcEqE e a k t z v=true):e=(a,k,t,z,v):=by
 rcases e with ⟨ea,ek,et,ez,ev⟩
 simp only[sfcEqE,bAT,nBE]at h
 rcases h with ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,h5⟩
 rw[sfcEqV_sound ev v h5]
def sfcHit (T:List SfcE) (a k t z:ℕ) (v:List W):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun e _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (sfcEqE e a k t z v)) T
lemma sfcHit_sound {T:List SfcE} {a k t z:ℕ} {v:List W} (h:sfcHit T a k t z v=true):(a,k,t,z,v) ∈ T:=by
 induction T with
 | nil=>exact Bool.noConfusion h
 | cons e T ih =>
   change Bool.rec (motive:=fun _=>Bool) (sfcHit T a k t z v) true (sfcEqE e a k t z v)=true at h
   cases he:sfcEqE e a k t z v with
   | true=>exact (sfcEqE_sound he) ▸ List.mem_cons_self
   | false=>rw[he]at h;exact List.mem_cons_of_mem _ (ih h)
def sfcGet (L:List (List SfcE)) (i:ℕ):List SfcE :=
 List.rec (motive:=fun _=>ℕ->List SfcE) (fun _=>[]) (fun B _ ih i=>Nat.rec (motive:=fun _=>List SfcE) B (fun j _=>ih j) i) L i
lemma sfcGet_mem:∀ (L:List (List SfcE)) (i:ℕ) (x:SfcE),x ∈ sfcGet L i->∃ B ∈ L,x ∈ B:=by
 intro L
 induction L with
 | nil=>intro i x hx;exact absurd hx lNM
 | cons B L ih =>
   intro i x hx
   cases i with
   | zero=>exact⟨B,List.mem_cons_self,hx⟩
   | succ j=>obtain⟨B',hB',hx'⟩:=ih j x hx;exact⟨B',List.mem_cons_of_mem _ hB',hx'⟩
def sfcGetT (L:SfcT) (i:ℕ):List (List SfcE) :=
 List.rec (motive:=fun _=>ℕ->List (List SfcE)) (fun _=>[]) (fun B _ ih i=>Nat.rec (motive:=fun _=>List (List SfcE)) B (fun j _=>ih j) i) L i
lemma sfcGetT_mem:∀ (L:SfcT) (i:ℕ) (x:List SfcE),x ∈ sfcGetT L i->∃ B ∈ L,x ∈ B:=by
 intro L
 induction L with
 | nil=>intro i x hx;exact absurd hx lNM
 | cons B L ih =>
   intro i x hx
   cases i with
   | zero=>exact⟨B,List.mem_cons_self,hx⟩
   | succ j=>obtain⟨B',hB',hx'⟩:=ih j x hx;exact⟨B',List.mem_cons_of_mem _ hB',hx'⟩
def sfcKey (k z:ℕ):ℕ:=Nat.mod (Nat.add z k) 251
def sfcW (L:SfcT) (a:ℕ) (F:ℕ->ℕ->ℕ->List W->Bool) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (F k t z v) false
   (st (sfcKey k z) fun key=>sfcHit (sfcGet (sfcGetT L (Nat.div key 16)) (Nat.mod key 16)) a k t z v)
def sfcFrc (v:List W):(List W->Bool)->Bool:=List.rec (motive:=fun _=>(List W->Bool)->Bool) (fun h=>h [])
 (fun w _ ih h=>st w.s fun s=>st w.a fun a=>st w.b fun b=>st w.c fun c=>st w.r fun r=>ih fun t=>h (⟨s,a,b,c,r⟩ :: t)) v
lemma sfcFrc_eq (v:List W):∀ h,sfcFrc v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
   intro h;change st w.s (fun s=>st w.a fun a=>st w.b fun b=>st w.c fun c=>st w.r fun r=>sfcFrc v fun t=>h (⟨s,a,b,c,r⟩ :: t))=_;simp only[st_eq];rw[ih]
def sfcFrcB (B:List SfcE):(List SfcE->Bool)->Bool :=
 List.rec (motive:=fun _=>(List SfcE->Bool)->Bool) (fun h=>h [])
   (fun e _ ih h=>st e.1 fun a=>st e.2.1 fun k=>st e.2.2.1 fun t=>st e.2.2.2.1 fun z=>sfcFrc e.2.2.2.2 fun v=>ih fun t'=>h ((a,k,t,z,v) :: t')) B
lemma sfcFrcB_eq (B:List SfcE):∀ h,sfcFrcB B h=h B:=by
 induction B with
 | nil=>intro h;rfl
 | cons e B ih =>
   intro h;change st e.1 (fun a=>st e.2.1 fun k=>st e.2.2.1 fun t=>st e.2.2.2.1 fun z=>sfcFrc e.2.2.2.2 fun v=>sfcFrcB B fun t'=>h ((a,k,t,z,v) :: t'))=_;simp only[st_eq,sfcFrc_eq];rw[ih]
def sfcFrcR (R:List (List SfcE)):(List (List SfcE)->Bool)->Bool :=
 List.rec (motive:=fun _=>(List (List SfcE)->Bool)->Bool) (fun h=>h [])
   (fun B _ ih h=>sfcFrcB B fun B'=>ih fun R'=>h (B' :: R')) R
lemma sfcFrcR_eq (R:List (List SfcE)):∀ h,sfcFrcR R h=h R:=by
 induction R with
 | nil=>intro h;rfl
 | cons B R ih =>
   intro h;change sfcFrcB B (fun B'=>sfcFrcR R fun R'=>h (B' :: R'))=_;rw[sfcFrcB_eq,ih]
def sfcFrcT (L:SfcT):(SfcT->Bool)->Bool :=
 List.rec (motive:=fun _=>(SfcT->Bool)->Bool) (fun h=>h [])
   (fun R _ ih h=>sfcFrcR R fun R'=>ih fun L'=>h (R' :: L')) L
lemma sfcFrcT_eq (L:SfcT):∀ h,sfcFrcT L h=h L:=by
 induction L with
 | nil=>intro h;rfl
 | cons R L ih =>
   intro h;change sfcFrcR R (fun R'=>sfcFrcT L fun L'=>h (R' :: L'))=_;rw[sfcFrcR_eq,ih]
def sfcE0:SfcT:=List.replicate 16 (List.replicate 16 [])
def sfcPut (e:SfcE) (L:List (List SfcE)) (i:ℕ):List (List SfcE) :=
 List.rec (motive:=fun _=>ℕ->List (List SfcE)) (fun _=>[])
   (fun B t ih i=>Nat.rec (motive:=fun _=>List (List SfcE)) ((e :: B) :: t) (fun j _=>B :: ih j) i) L i
def sfcPut2 (e:SfcE) (L:SfcT) (key:ℕ):SfcT :=
 (fun q r=>List.rec (motive:=fun _=>ℕ->SfcT) (fun _=>[])
   (fun T t ih i=>Nat.rec (motive:=fun _=>SfcT) (sfcPut e T r :: t) (fun j _=>T :: ih j) i) L q)
   (Nat.div key 16) (Nat.mod key 16)
def sfcPut_mem_aux {P:SfcE->Prop} {e:SfcE} (he:P e):∀ (L:List (List SfcE)) (i:ℕ),
   (∀ B ∈ L,∀ x ∈ B,P x)->∀ B ∈ sfcPut e L i,∀ x ∈ B,P x:=by
 intro L
 induction L with
 | nil=>intro i _ B hB;exact absurd hB lNM
 | cons B0 t ih =>
   intro i h B hB x hx
   cases i with
   | zero =>
     rcases lMC.1 hB with rfl|h2
     · rcases lMC.1 hx with rfl|hx2
       · exact he
       · exact h B0 List.mem_cons_self x hx2
     · exact h B (List.mem_cons_of_mem _ h2) x hx
   | succ j =>
     rcases lMC.1 hB with rfl|h2
     · exact h _ List.mem_cons_self x hx
     · exact ih j (fun B' hB'=>h B' (List.mem_cons_of_mem _ hB')) B h2 x hx
lemma sfcPut2_pres {P:SfcE->Prop} {e:SfcE} (he:P e) (L:SfcT) (key:ℕ)
   (h:∀ T ∈ L,∀ B ∈ T,∀ x ∈ B,P x):∀ T ∈ sfcPut2 e L key,∀ B ∈ T,∀ x ∈ B,P x:=by
 unfold sfcPut2
 generalize Nat.div key 16=q
 generalize Nat.mod key 16=r
 induction L generalizing q with
 | nil=>intro T hT;exact absurd hT lNM
 | cons T0 t ih =>
   intro T hT
   cases q with
   | zero =>
     rcases lMC.1 hT with rfl|h2
     · exact sfcPut_mem_aux he T0 r (h T0 List.mem_cons_self)
     · exact h T (List.mem_cons_of_mem _ h2)
   | succ j =>
     rcases lMC.1 hT with rfl|h2
     · exact h _ List.mem_cons_self
     · exact ih (fun T' hT'=>h T' (List.mem_cons_of_mem _ hT')) j T h2
lemma sfcE0_pres {P:SfcE->Prop}:∀ T ∈ sfcE0,∀ B ∈ T,∀ x ∈ B,P x:=by
 intro T hT B hB x hx;rw[List.eq_of_mem_replicate hT]at hB;rw[List.eq_of_mem_replicate hB]at hx;exact absurd hx lNM
def sfcMv (len:ℕ) (w:ℕ):List ℕ :=
 Nat.rec (motive:=fun _=>ℕ->List ℕ) (fun _=>[]) (fun _ ih w=>Nat.mod w 4096 :: ih (Nat.div w 4096)) len w
def sfcDec (mask:ℕ) (ws:List ℕ):List (SfcP) :=
 List.rec (motive:=fun _=>List (SfcP)) []
   (fun w _ ih =>
     (Nat.mod w 2,Nat.mod (Nat.div w 2) 16,Nat.mod (Nat.div w 32) 4,mask,
      sfcMv (Nat.mod (Nat.div w 128) 8) (Nat.div w 1024)) :: ih) ws
def sfcNthW (v:List W) (i:ℕ):W :=
 List.rec (motive:=fun _=>ℕ->W) (fun _=>w0) (fun w _ ih i=>Nat.rec (motive:=fun _=>W) w (fun j _=>ih j) i) v i
def sfcNthP (v:List (W × W)) (i:ℕ):W × W :=
 List.rec (motive:=fun _=>ℕ->W × W) (fun _=>(w0,w0)) (fun w _ ih i=>Nat.rec (motive:=fun _=>W × W) w (fun j _=>ih j) i) v i
def sfcSelSym (av:List W) (avP:List ℕ) (mask:ℕ):List (W × W) :=
 (List.rec (motive:=fun _=>ℕ->ℕ->List (W × W)) (fun _ _=>[])
   (fun w _ ih i m =>
     Bool.rec (motive:=fun _=>List (W × W)) (ih (Nat.succ i) (Nat.div m 2))
       ((w,sfcNthW av (avP.getD i i)) :: ih (Nat.succ i) (Nat.div m 2))
       (Nat.beq (Nat.mod m 2) 1)) av) 0 mask
def sfcInsP (o:W × W) (v:List (W × W)):List (W × W) :=
 List.rec (motive:=fun _=>List (W × W)) [o]
   (fun w t ih=>Bool.rec (motive:=fun _=>List (W × W)) (w :: ih)
     (Bool.rec (motive:=fun _=>List (W × W)) (o :: w :: t) (w :: t) (Nat.beq o.1.s w.1.s))
     (Nat.ble w.1.s o.1.s)) v
def sfcRm2P (x y:ℕ) (v:List (W × W)):List (W × W) :=
 List.rec (motive:=fun _=>List (W × W)) []
   (fun w _ ih=>Bool.rec (motive:=fun _=>List (W × W)) (w :: ih) ih (Nat.beq w.1.s x||Nat.beq w.1.s y)) v
def sfcInsW (o:W) (v:List W):List W :=
 List.rec (motive:=fun _=>List W) [o]
   (fun w t ih=>Bool.rec (motive:=fun _=>List W) (w :: ih) (o :: w :: t) (Nat.ble w.s o.s)) v
def sfcSortW (v:List W):List W :=
 List.rec (motive:=fun _=>List W) [] (fun w _ ih=>sfcInsW w ih) v
lemma sfcInsW_perm (o:W) (v:List W):(sfcInsW o v).Perm (o :: v):=by
 induction v with
 | nil=>exact List.Perm.refl _
 | cons w t ih =>
   change (Bool.rec (motive:=fun _=>List W) (w :: sfcInsW o t) (o :: w :: t) (Nat.ble w.s o.s)).Perm (o :: w :: t)
   cases Nat.ble w.s o.s with
   | true=>exact List.Perm.refl _
   | false=>exact (ih.cons w).trans (List.Perm.swap o w t)
lemma sfcSortW_perm (v:List W):(sfcSortW v).Perm v:=by
 induction v with
 | nil=>exact List.Perm.refl _
 | cons w t ih=>exact (sfcInsW_perm w (sfcSortW t)).trans (ih.cons w)
def sfcMkNot (m:ℕ) (a:W):W:=⟨Nat.xor a.s m,a.b,a.a,a.c,0⟩
def sfcMkAnd (a b:W):W:=⟨Nat.land a.s b.s,Nat.lor a.a b.a,Nat.land a.b b.b,Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b),0⟩
def sfcMkOr (a b:W):W:=⟨Nat.lor a.s b.s,Nat.land a.a b.a,Nat.lor a.b b.b,Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b),0⟩
def sfcMoveSym (isBin:Bool) (m g:ℕ) (st0:Bool × ℕ × ℕ × List (W × W)) (c:ℕ):Bool × ℕ × ℕ × List (W × W) :=
 let ok:=st0.1&&Nat.beq (Nat.land st0.2.1 g) g
 let z1:=st0.2.1;let z2:=st0.2.2.1;let ps:=st0.2.2.2
 let pa:=sfcNthP ps (Nat.mod c 16)
 let pb:=sfcNthP ps (Nat.mod (Nat.div c 16) 16)
 let op:=Nat.mod (Nat.div c 256) 4
 let var:=Nat.mod (Nat.div c 1024) 4
 Bool.rec (motive:=fun _=>Bool × ℕ × ℕ × List (W × W))
   (let nw1:=Bool.rec (motive:=fun _=>W) (sfcMkOr pa.1 pb.1) (sfcMkAnd pa.1 pb.1) (Nat.beq op 0)
    let nw2:=Bool.rec (motive:=fun _=>W) (sfcMkOr pa.2 pb.2) (sfcMkAnd pa.2 pb.2) (Nat.beq op 0)
    let ps1:=sfcInsP (nw1,nw2) ps
    let nz1:=Nat.sub (Nat.add z1 (Nat.land pa.1.c pb.1.c)) nw1.c
    let nz2:=Nat.sub (Nat.add z2 (Nat.land pa.2.c pb.2.c)) nw2.c
    Bool.rec (motive:=fun _=>Bool × ℕ × ℕ × List (W × W))
      (Bool.rec (motive:=fun _=>Bool × ℕ × ℕ × List (W × W))
        (Bool.rec (motive:=fun _=>Bool × ℕ × ℕ × List (W × W))
          (ok,Nat.sub (Nat.sub nz1 pa.1.c) pb.1.c,Nat.sub (Nat.sub nz2 pa.2.c) pb.2.c,ps1)
          (ok,Nat.sub nz1 pb.1.c,Nat.sub nz2 pb.2.c,sfcRm2P pa.1.s pa.1.s ps1) (Nat.beq var 2))
        (ok,Nat.sub nz1 pa.1.c,Nat.sub nz2 pa.2.c,sfcRm2P pb.1.s pb.1.s ps1) (Nat.beq var 1))
      (ok,nz1,nz2,sfcRm2P pa.1.s pb.1.s ps1) (Nat.beq var 0))
   (let nw1:=sfcMkNot m pa.1;let nw2:=sfcMkNot m pa.2
    let ps1:=sfcInsP (nw1,nw2) ps
    let nz1:=Bool.rec (motive:=fun _=>ℕ) (Nat.sub z1 pa.1.c) z1 isBin
    let nz2:=Bool.rec (motive:=fun _=>ℕ) (Nat.sub z2 pa.2.c) z2 isBin
    Bool.rec (motive:=fun _=>Bool × ℕ × ℕ × List (W × W))
      (ok,Nat.sub nz1 pa.1.c,Nat.sub nz2 pa.2.c,ps1)
      (ok,nz1,nz2,sfcRm2P pa.1.s pa.1.s ps1) (Nat.beq var 0))
   (Nat.beq op 2)
def sfcRunSym (isBin:Bool) (m g:ℕ) (st0:Bool × ℕ × ℕ × List (W × W)) (cs:List ℕ):Bool × ℕ × ℕ × List (W × W) :=
 List.rec (motive:=fun _=>(Bool × ℕ × ℕ × List (W × W))->Bool × ℕ × ℕ × List (W × W))
   (fun s=>s) (fun c _ ih s=>ih (sfcMoveSym isBin m g s c)) cs st0
def sfcSumc1 (ps:List (W × W)):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun p _ ih=>Nat.add p.1.c ih) ps
def sfcSumc2 (ps:List (W × W)):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun p _ ih=>Nat.add p.2.c ih) ps
def sfcStSym (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (p:SfcP):Bool × SfcE × SfcE :=
 let ps0:=sfcSelSym av avP p.2.2.2.1
 let res:=sfcRunSym isBin m g (true,Nat.sub B (sfcSumc1 ps0),Nat.sub B (sfcSumc2 ps0),ps0) p.2.2.2.2
 let v1:=res.2.2.2.map Prod.fst
 let v2:=sfcSortW (res.2.2.2.map Prod.snd)
 (res.1,(p.1,p.2.1,p.2.2.1,res.2.1,v1),(p.1,p.2.1,p.2.2.1,res.2.2.1,v2))
def sfcAdd (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ)
   (L:SfcT) (P:List (SfcP)):SfcT :=
 List.rec (motive:=fun _=>SfcT->SfcT) (fun L=>L)
   (fun p _ ih L =>
     let r:=sfcStSym isBin av avP m g B p
     Bool.rec (motive:=fun _=>SfcT) (ih L)
       (ih (sfcPut2 r.2.2 (sfcPut2 r.2.1 L (sfcKey r.2.1.2.1 r.2.1.2.2.2.1)) (sfcKey r.2.2.2.1 r.2.2.2.2.2.1))) r.1) P L
def sfcAddF (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ)
   (L:SfcT) (P:List (SfcP))
   (cont:SfcT->Bool):Bool :=
 List.rec (motive:=fun _=>SfcT->Bool) cont
   (fun p _ ih L =>
     (fun r=>Bool.rec (motive:=fun _=>Bool) (ih L)
       (let e1:=r.2.1;let e2:=r.2.2
        st e1.1 fun a1=>st e1.2.1 fun k1=>st e1.2.2.1 fun t1=>st e1.2.2.2.1 fun z1=>sfcFrc e1.2.2.2.2 fun v1 =>
        st e2.1 fun a2=>st e2.2.1 fun k2=>st e2.2.2.1 fun t2=>st e2.2.2.2.1 fun z2=>sfcFrc e2.2.2.2.2 fun v2 =>
        st (sfcKey k1 z1) fun key1=>st (sfcKey k2 z2) fun key2 =>
          ih (sfcPut2 (a2,k2,t2,z2,v2) (sfcPut2 (a1,k1,t1,z1,v1) L key1) key2)) r.1)
     (sfcStSym isBin av avP m g B p)) P L
lemma sfcAddF_eq (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (P:List (SfcP)) :
   ∀ L cont,sfcAddF isBin av avP m g B L P cont=cont (sfcAdd isBin av avP m g B L P):=by
 induction P with
 | nil=>intro L cont;rfl
 | cons p P ih =>
   intro L cont;have hstep:∀ (r:Bool × SfcE × SfcE),
       Bool.rec (motive:=fun _=>Bool) (sfcAddF isBin av avP m g B L P cont)
         (let e1:=r.2.1;let e2:=r.2.2
          st e1.1 fun a1=>st e1.2.1 fun k1=>st e1.2.2.1 fun t1=>st e1.2.2.2.1 fun z1=>sfcFrc e1.2.2.2.2 fun v1 =>
          st e2.1 fun a2=>st e2.2.1 fun k2=>st e2.2.2.1 fun t2=>st e2.2.2.2.1 fun z2=>sfcFrc e2.2.2.2.2 fun v2 =>
          st (sfcKey k1 z1) fun key1=>st (sfcKey k2 z2) fun key2 =>
            sfcAddF isBin av avP m g B (sfcPut2 (a2,k2,t2,z2,v2) (sfcPut2 (a1,k1,t1,z1,v1) L key1) key2) P cont) r.1 =
       cont (Bool.rec (motive:=fun _=>SfcT) (sfcAdd isBin av avP m g B L P)
         (sfcAdd isBin av avP m g B (sfcPut2 r.2.2 (sfcPut2 r.2.1 L (sfcKey r.2.1.2.1 r.2.1.2.2.2.1)) (sfcKey r.2.2.2.1 r.2.2.2.2.2.1)) P) r.1):=by
     rintro⟨b,e1,e2⟩
     cases b
     · exact ih L cont
     · simp only[st_eq,sfcFrc_eq];exact ih _ cont
   exact hstep (sfcStSym isBin av avP m g B p)
def sfcTab (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (bs:List (ℕ × List ℕ)):SfcT :=
 List.rec (motive:=fun _=>SfcT) sfcE0
   (fun b _ ih=>sfcAdd isBin av avP m g B ih (sfcDec b.1 b.2)) bs
def sfcTabF (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (bs:List (ℕ × List ℕ))
   (cont:SfcT->Bool):Bool :=
 List.rec (motive:=fun _=>(SfcT->Bool)->Bool) (fun c=>c sfcE0)
   (fun b _ ih c=>ih fun L=>sfcAddF isBin av avP m g B L (sfcDec b.1 b.2) c) bs (fun L=>sfcFrcT L cont)
lemma sfcTabF_aux (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (bs:List (ℕ × List ℕ)) :
   ∀ c,List.rec (motive:=fun _=>(SfcT->Bool)->Bool) (fun c=>c sfcE0)
     (fun b _ ih c=>ih fun L=>sfcAddF isBin av avP m g B L (sfcDec b.1 b.2) c) bs c =
     c (sfcTab isBin av avP m g B bs):=by
 induction bs with
 | nil=>intro c;rfl
 | cons b bs ih=>intro c;exact (ih _).trans (sfcAddF_eq _ _ _ _ _ _ _ _ _)
lemma sfcTabF_eq (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (bs:List (ℕ × List ℕ)) (cont) :
   sfcTabF isBin av avP m g B bs cont=cont (sfcTab isBin av avP m g B bs):=by
 unfold sfcTabF;rw[sfcTabF_aux,sfcFrcT_eq]
def avPermOk (av:List W) (avP:List ℕ):Bool :=
 Nat.beq avP.length av.length &&
 (List.range av.length).all (fun i =>
   let j:=avP.getD i i
   Nat.blt j av.length&&Nat.beq (avP.getD j j) i &&
   checkMapS (sfcNthW av i).s (sfcNthW av j).s)
lemma sfcNthW_eq_getD (av:List W) (i:ℕ):sfcNthW av i=av.getD i w0:=by
 induction av generalizing i with
 | nil=>rfl
 | cons w t ih =>
   cases i with
   | zero=>rfl
   | succ j=>exact ih j
lemma avPermOk_spec {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ} {avP:List ℕ}
   (hQ:qPermOk Q qp=true) (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true) :
   avP.length=(avl (PZ Q) (mz Z) (rawL [])).length /\
   ∀ i < (avl (PZ Q) (mz Z) (rawL [])).length,
     let av:=avl (PZ Q) (mz Z) (rawL [])
     avP.getD i i < av.length/\avP.getD (avP.getD i i) (avP.getD i i)=i /\
     sfcNthW av (avP.getD i i)=permW qp (sfcNthW av i):=by
 set av:=avl (PZ Q) (mz Z) (rawL []);simp only[avPermOk,bAT,nBE,lAE,lMR,nLT]at hA
 refine⟨hA.1,fun i hi=>?_⟩
 obtain⟨⟨h1,h2⟩,h3⟩:=hA.2 i hi;have hms:mapS (sfcNthW av i).s=(sfcNthW av (avP.getD i i)).s:=checkMapS_ok h3;have hmem:∀ k < av.length,sfcNthW av k ∈ av:=fun k hk=>by
   rw[sfcNthW_eq_getD,lGD,lGE hk];exact List.getElem_mem hk
 obtain⟨_,ha2,_⟩:=avl_spec (PZ Q) (mz Z) (rawL []);obtain⟨x1,_,hx1⟩:=ha2 _ (hmem i hi);obtain⟨x2,_,hx2⟩:=ha2 _ (hmem (avP.getD i i) h1);have hs1:(sfcNthW av i).s=x1&&&mz Z:=by rw[hx1];rfl
 have hs2:(sfcNthW av (avP.getD i i)).s=x2&&&mz Z:=by rw[hx2];rfl
 refine⟨h1,h2,?_⟩
 rw[hx1,hx2,permW_mkW hQ,← hs1,hms,hs2]
def SymStInv (Q:List (ℕ × ℕ)) (qp:List ℕ) (st0:Bool × ℕ × ℕ × List (W × W)):Prop :=
 st0.1=true ->
   (∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\st0.2.1=pk Q.length f/\st0.2.2.1=pk Q.length (fun j=>f (qp.getD j j))) /\
   (∀ p ∈ st0.2.2.2,WOk (PZ Q) p.1/\p.2=permW qp p.1)
lemma sfcNthP_inv {Q:List (ℕ × ℕ)} {qp:List ℕ} {ps:List (W × W)}
   (hps:∀ p ∈ ps,WOk (PZ Q) p.1/\p.2=permW qp p.1) (i:ℕ) :
   WOk (PZ Q) (sfcNthP ps i).1/\(sfcNthP ps i).2=permW qp (sfcNthP ps i).1:=by
 induction ps generalizing i with
 | nil=>exact⟨WOk_w0 (PZ Q),(permW_w0 qp).symm⟩
 | cons p t ih =>
   cases i with
   | zero=>exact hps p List.mem_cons_self
   | succ j=>exact ih (fun x hx=>hps x (List.mem_cons_of_mem _ hx)) j
lemma sfcInsP_inv {P:W × W->Prop} {o:W × W} (ho:P o) {ps:List (W × W)} (hps:∀ p ∈ ps,P p) :
   ∀ p ∈ sfcInsP o ps,P p:=by
 induction ps with
 | nil=>intro p hp;simp[sfcInsP]at hp;exact hp ▸ ho
 | cons w t ih =>
   intro p hp;change p ∈ (Bool.rec (motive:=fun _=>List (W × W)) (w :: sfcInsP o t)
     (Bool.rec (motive:=fun _=>List (W × W)) (o :: w :: t) (w :: t) (Nat.beq o.1.s w.1.s))
     (Nat.ble w.1.s o.1.s)) at hp
   cases h1:Nat.ble w.1.s o.1.s with
   | true =>
     rw[h1]at hp;dsimp only at hp
     cases h2:Nat.beq o.1.s w.1.s with
     | true=>rw[h2]at hp;exact hps p hp
     | false=>rw[h2]at hp;rcases lMC.1 hp with rfl|hp';exact ho;exact hps p hp'
   | false =>
     rw[h1]at hp;dsimp only at hp
     rcases lMC.1 hp with rfl|hp'
     · exact hps _ List.mem_cons_self
     · exact ih (fun x hx=>hps x (List.mem_cons_of_mem _ hx)) p hp'
lemma sfcRm2P_inv {P:W × W->Prop} {x y:ℕ} {ps:List (W × W)} (hps:∀ p ∈ ps,P p) :
   ∀ p ∈ sfcRm2P x y ps,P p:=by
 induction ps with
 | nil=>intro p hp;exact absurd hp lNM
 | cons w t ih =>
   intro p hp;change p ∈ (Bool.rec (motive:=fun _=>List (W × W)) (w :: sfcRm2P x y t) (sfcRm2P x y t) (Nat.beq w.1.s x||Nat.beq w.1.s y)) at hp
   cases h1:(Nat.beq w.1.s x||Nat.beq w.1.s y) with
   | true=>rw[h1]at hp;exact ih (fun z hz=>hps z (List.mem_cons_of_mem _ hz)) p hp
   | false =>
     rw[h1]at hp;dsimp only at hp
     rcases lMC.1 hp with rfl|hp'
     · exact hps _ List.mem_cons_self
     · exact ih (fun z hz=>hps z (List.mem_cons_of_mem _ hz)) p hp'
lemma sfcMoveSym_inv {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hmP:∀ j < (PZ Q).length,(PZ Q).getD j 0&&&mz Z=(PZ Q).getD j 0)
   (isBin:Bool) {st0:Bool × ℕ × ℕ × List (W × W)} (hinv:SymStInv Q qp st0) (c:ℕ) :
   SymStInv Q qp (sfcMoveSym isBin (mz Z) (pL (Q.map fun _=>16)) st0 c):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 have hg_eq:pL (Q.map fun _=>16)=pk Q.length (fun _=>16):=by
   rw[pL_pk,lLM];refine pk_congr fun j hj=>?_;simp only[lGD,List.getElem?_map,lGE hj];rfl
 unfold SymStInv sfcMoveSym;dsimp only;set ok:=st0.1&&Nat.beq (Nat.land st0.2.1 (pL (Q.map fun _=>16))) (pL (Q.map fun _=>16));set pa:=sfcNthP st0.2.2.2 (Nat.mod c 16);set pb:=sfcNthP st0.2.2.2 (Nat.mod (Nat.div c 16) 16);have hok_split:ok=true->st0.1=true/\st0.2.1&&&pk Q.length (fun _=>16)=pk Q.length (fun _=>16):=by
   intro h;simp only[ok,bAT,nBE,nl,hg_eq]at h;exact h
 have hsub_c:∀ (f:ℕ->ℕ) (w:W),WOk (PZ Q) w->(∀ j < Q.length,1 ≤ f j) ->
     pk Q.length f - w.c=pk Q.length (fun j=>f j - fl w j) /\
     pk Q.length (fun j=>f (qp.getD j j)) - (permW qp w).c=pk Q.length (fun j=>f (qp.getD j j) - fl w (qp.getD j j)):=by
   intro f w hw hf1;have hwpc:isPk Q.length w.c:=by rw[← hlenP];exact hw.pc
   have hwpc2:isPk Q.length (permW qp w).c:=by rw[← hlen];exact permQ_isPk qp w.c
   have hwc1:w.c=pk Q.length (fun j=>fl w j):=pk_of hwpc;have hwc2:(permW qp w).c=pk Q.length (fun j=>fl w (qp.getD j j)):=by
     rw[pk_of hwpc2];refine pk_congr fun j hj=>?_;exact fl_permW (by rw[hlen];exact hj)
   constructor
   · rw[hwc1,pk_sub];intro j hj;exact le_trans (fl_le w j) (hf1 j hj)
   · rw[hwc2,pk_sub];intro j hj;exact le_trans (fl_le w _) (hf1 _ (hqp j hj).1)
 cases hop2:Nat.beq (Nat.mod (Nat.div c 256) 4) 2 with
 | true =>
   dsimp only
   cases hvar0:Nat.beq (Nat.mod (Nat.div c 1024) 4) 0 with
   | true =>
     dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;have hf16:∀ j < Q.length,16 ≤ f j:=pk_ge16 hflt (hz1 ▸ hgd);obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);have hnw_ok:WOk (PZ Q) (sfcMkNot (mz Z) pa.1):=WOk_notW hmP hwa;have hnw_eq:sfcMkNot (mz Z) pa.2=permW qp (sfcMkNot (mz Z) pa.1):=by
       rw[hpa2];simp only[sfcMkNot,permW,nx,mapS_xor,mapS_mz,hZ];rfl
     refine⟨?_,sfcRm2P_inv (sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps)⟩
     cases isBin with
     | true=>exact⟨f,hflt,hz1,hz2⟩
     | false =>
       obtain⟨hs1,hs2⟩:=hsub_c f pa.1 hwa (fun j hj=>by have:=hf16 j hj;omega)
       refine⟨fun j=>f j - fl pa.1 j,fun j hj=>by dsimp only;have:=hflt j hj;omega,?_,?_⟩
       · change st0.2.1 - pa.1.c=_;rw[hz1];exact hs1
       · change st0.2.2.1 - pa.2.c=_;rw[hz2,hpa2];exact hs2
   | false =>
     dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;have hf16:∀ j < Q.length,16 ≤ f j:=pk_ge16 hflt (hz1 ▸ hgd);obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);have hnw_ok:WOk (PZ Q) (sfcMkNot (mz Z) pa.1):=WOk_notW hmP hwa;have hnw_eq:sfcMkNot (mz Z) pa.2=permW qp (sfcMkNot (mz Z) pa.1):=by
       rw[hpa2];simp only[sfcMkNot,permW,nx,mapS_xor,mapS_mz,hZ];rfl
     refine⟨?_,sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps⟩
     cases isBin with
     | true =>
       obtain⟨hs1,hs2⟩:=hsub_c f pa.1 hwa (fun j hj=>by have:=hf16 j hj;omega)
       refine⟨fun j=>f j - fl pa.1 j,fun j hj=>by dsimp only;have:=hflt j hj;omega,?_,?_⟩
       · change st0.2.1 - pa.1.c=_;rw[hz1];exact hs1
       · change st0.2.2.1 - pa.2.c=_;rw[hz2,hpa2];exact hs2
     | false =>
       obtain⟨hs1,hs2⟩:=hsub_c f pa.1 hwa (fun j hj=>by have:=hf16 j hj;omega)
       obtain⟨hs1',hs2'⟩:=hsub_c (fun j=>f j - fl pa.1 j) pa.1 hwa (fun j hj=>by have:=hf16 j hj;have:=fl_le pa.1 j;omega)
       refine⟨fun j=>f j - fl pa.1 j - fl pa.1 j,fun j hj=>by dsimp only;have:=hflt j hj;omega,?_,?_⟩
       · change st0.2.1 - pa.1.c - pa.1.c=_;rw[hz1,hs1];exact hs1'
       · change st0.2.2.1 - pa.2.c - pa.2.c=_;rw[hz2,hpa2,hs2];exact hs2'
 | false =>
   dsimp only;set nw1:=Bool.rec (motive:=fun _=>W) (sfcMkOr pa.1 pb.1) (sfcMkAnd pa.1 pb.1) (Nat.beq (Nat.mod (Nat.div c 256) 4) 0);set nw2:=Bool.rec (motive:=fun _=>W) (sfcMkOr pa.2 pb.2) (sfcMkAnd pa.2 pb.2) (Nat.beq (Nat.mod (Nat.div c 256) 4) 0);have hbin_step:∀ (f:ℕ->ℕ),(∀ j < Q.length,f j < 32)->(∀ j < Q.length,16 ≤ f j) ->
       WOk (PZ Q) pa.1->WOk (PZ Q) pb.1->pa.2=permW qp pa.1->pb.2=permW qp pb.1 ->
       WOk (PZ Q) nw1/\nw2=permW qp nw1 /\
       (∀ j < Q.length,f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j < 32) /\
       (∀ j < Q.length,15 ≤ f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j) /\
       Nat.sub (Nat.add (pk Q.length f) (Nat.land pa.1.c pb.1.c)) nw1.c =
         pk Q.length (fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j) /\
       Nat.sub (Nat.add (pk Q.length (fun j=>f (qp.getD j j))) (Nat.land pa.2.c pb.2.c)) nw2.c =
         pk Q.length (fun j=>f (qp.getD j j)+((pa.1.c&&&pb.1.c).testBit (5*qp.getD j j)).toNat - fl nw1 (qp.getD j j)):=by
     intro f hflt hf16 hwa hwb hpa2 hpb2;have hnw_ok:WOk (PZ Q) nw1:=by
       cases h0:Nat.beq (Nat.mod (Nat.div c 256) 4) 0<;>simp only[nw1,h0]
       · exact WOk_orW hwa hwb
       · exact WOk_andW hwa hwb
     have hnw_eq:nw2=permW qp nw1:=by
       cases h0:Nat.beq (Nat.mod (Nat.div c 256) 4) 0 <;>
         simp only[nw1,nw2,h0,hpa2,hpb2,sfcMkAnd,sfcMkOr,permW,mapS_and,mapS_or,permQ_and,permQ_or,nl,no]
     have hle_fl:∀ j,((pa.1.c&&&pb.1.c).testBit (5*j)).toNat ≤ fl nw1 j:=fun j=>by
       cases h0:Nat.beq (Nat.mod (Nat.div c 256) 4) 0<;>simp only[nw1,h0,fl,sfcMkAnd,sfcMkOr,nl,no]
       · exact (fl_and_le_op hwa hwb j).2
       · exact (fl_and_le_op hwa hwb j).1
     have hpk_and1:isPk Q.length (pa.1.c&&&pb.1.c):=isPk_and (by rw[← hlenP];exact hwa.pc);have hand1:pa.1.c&&&pb.1.c=pk Q.length (fun j=>((pa.1.c&&&pb.1.c).testBit (5*j)).toNat):=pk_of hpk_and1;have hpk_and2:isPk Q.length (permQ qp (pa.1.c&&&pb.1.c)):=by rw[← hlen];exact permQ_isPk qp _
     have hand2:pa.2.c&&&pb.2.c=pk Q.length (fun j=>((pa.1.c&&&pb.1.c).testBit (5*qp.getD j j)).toNat):=by
       rw[hpa2,hpb2];simp only[permW,← permQ_and];rw[pk_of hpk_and2]
       refine pk_congr fun j hj=>?_;rw[permQ_bit (by rw[hlen];exact hj)]
     have hpk_wc1:isPk Q.length nw1.c:=by rw[← hlenP];exact hnw_ok.pc
     have hwc1:nw1.c=pk Q.length (fun j=>fl nw1 j):=pk_of hpk_wc1;have hpk_wc2:isPk Q.length (permW qp nw1).c:=by rw[← hlen];exact permQ_isPk qp nw1.c
     have hwc2:nw2.c=pk Q.length (fun j=>fl nw1 (qp.getD j j)):=by
       rw[hnw_eq,pk_of hpk_wc2]
       refine pk_congr fun j hj=>?_;exact fl_permW (by rw[hlen];exact hj)
     refine⟨hnw_ok,hnw_eq,fun j hj=>?_,fun j hj=>?_,?_,?_⟩
     · have:=hflt j hj;have:=hle_fl j;omega
     · have:=hf16 j hj;have:=fl_le nw1 j;omega
     · rw[nl];change pk Q.length f+(pa.1.c&&&pb.1.c) - nw1.c=_
       conv_lhs=>rw[hand1,pk_add,hwc1,pk_sub (fun j hj=>by have:=hf16 j hj;have:=fl_le nw1 j;omega)]
     · rw[nl];change pk Q.length (fun j=>f (qp.getD j j))+(pa.2.c&&&pb.2.c) - nw2.c=_
       conv_lhs=>rw[hand2,pk_add,hwc2,pk_sub (fun j hj=>by have:=hf16 _ (hqp j hj).1;have:=fl_le nw1 (qp.getD j j);omega)]
   cases hv0:Nat.beq (Nat.mod (Nat.div c 1024) 4) 0 with
   | true =>
     dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);obtain⟨hwb,hpb2⟩:=sfcNthP_inv hps (Nat.mod (Nat.div c 16) 16);obtain⟨hnw_ok,hnw_eq,hflt',_,hnz1,hnz2⟩:=hbin_step f hflt (pk_ge16 hflt (hz1 ▸ hgd)) hwa hwb hpa2 hpb2;exact⟨⟨_,hflt',hz1 ▸ hnz1,hz2 ▸ hnz2⟩,sfcRm2P_inv (sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps)⟩
   | false =>
     dsimp only
     cases hv1:Nat.beq (Nat.mod (Nat.div c 1024) 4) 1 with
     | true =>
       dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);obtain⟨hwb,hpb2⟩:=sfcNthP_inv hps (Nat.mod (Nat.div c 16) 16);obtain⟨hnw_ok,hnw_eq,hflt',hf15',hnz1,hnz2⟩:=hbin_step f hflt (pk_ge16 hflt (hz1 ▸ hgd)) hwa hwb hpa2 hpb2;obtain⟨hs1,hs2⟩:=hsub_c (fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j) pa.1 hwa (fun j hj=>by have:=hf15' j hj;omega)
       refine⟨⟨fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j - fl pa.1 j,fun j hj=>by dsimp only;have:=hflt' j hj;omega,?_,?_⟩,sfcRm2P_inv (sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps)⟩
       · change _ - pa.1.c=_;rw[hz1,hnz1];exact hs1
       · change _ - pa.2.c=_;rw[hz2,hnz2,hpa2];exact hs2
     | false =>
       dsimp only
       cases hv2:Nat.beq (Nat.mod (Nat.div c 1024) 4) 2 with
       | true =>
         dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);obtain⟨hwb,hpb2⟩:=sfcNthP_inv hps (Nat.mod (Nat.div c 16) 16);obtain⟨hnw_ok,hnw_eq,hflt',hf15',hnz1,hnz2⟩:=hbin_step f hflt (pk_ge16 hflt (hz1 ▸ hgd)) hwa hwb hpa2 hpb2;obtain⟨hs1,hs2⟩:=hsub_c (fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j) pb.1 hwb (fun j hj=>by have:=hf15' j hj;omega)
         refine⟨⟨fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j - fl pb.1 j,fun j hj=>by dsimp only;have:=hflt' j hj;omega,?_,?_⟩,sfcRm2P_inv (sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps)⟩
         · change _ - pb.1.c=_;rw[hz1,hnz1];exact hs1
         · change _ - pb.2.c=_;rw[hz2,hnz2,hpb2];exact hs2
       | false =>
         dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);obtain⟨hwb,hpb2⟩:=sfcNthP_inv hps (Nat.mod (Nat.div c 16) 16);obtain⟨hnw_ok,hnw_eq,hflt',hf15',hnz1,hnz2⟩:=hbin_step f hflt (pk_ge16 hflt (hz1 ▸ hgd)) hwa hwb hpa2 hpb2;obtain⟨hs1,hs2⟩:=hsub_c (fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j) pa.1 hwa (fun j hj=>by have:=hf15' j hj;omega)
         obtain⟨hs1',hs2'⟩:=hsub_c (fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j - fl pa.1 j) pb.1 hwb (fun j hj=>by have:=hf15' j hj;have:=fl_le pa.1 j;omega)
         refine⟨⟨fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j - fl pa.1 j - fl pb.1 j,fun j hj=>by dsimp only;have:=hflt' j hj;omega,?_,?_⟩,sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps⟩
         · change _ - pa.1.c - pb.1.c=_;rw[hz1,hnz1,hs1];exact hs1'
         · change _ - pa.2.c - pb.2.c=_;rw[hz2,hnz2,hpa2,hs2,hpb2];exact hs2'
lemma sfcRunSym_inv {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hmP:∀ j < (PZ Q).length,(PZ Q).getD j 0&&&mz Z=(PZ Q).getD j 0)
   (isBin:Bool) (cs:List ℕ) :
   ∀ st0,SymStInv Q qp st0->SymStInv Q qp (sfcRunSym isBin (mz Z) (pL (Q.map fun _=>16)) st0 cs):=by
 induction cs with
 | nil=>intro st0 h;exact h
 | cons c cs ih=>intro st0 h;exact ih _ (sfcMoveSym_inv hZ hQ hmP isBin h c)
lemma sfcSelSym_inv {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ} {avP:List ℕ}
   (hQ:qPermOk Q qp=true) (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true) (mask:ℕ) :
   let av:=avl (PZ Q) (mz Z) (rawL [])
   (sfcSelSym av avP mask).length ≤ av.length /\
   ∀ p ∈ sfcSelSym av avP mask,WOk (PZ Q) p.1/\p.2=permW qp p.1:=by
 set av:=avl (PZ Q) (mz Z) (rawL []);obtain⟨_,hA2⟩:=avPermOk_spec hQ hA;obtain⟨_,ha2,_⟩:=avl_spec (PZ Q) (mz Z) (rawL []);have hgo:∀ (L:List W) (i m:ℕ),
     (∀ k < L.length,i+k < av.length/\L.getD k w0=sfcNthW av (i+k)) ->
     let res:=(List.rec (motive:=fun _=>ℕ->ℕ->List (W × W)) (fun _ _=>[])
       (fun w _ ih i m =>
         Bool.rec (motive:=fun _=>List (W × W)) (ih (Nat.succ i) (Nat.div m 2))
           ((w,sfcNthW av (avP.getD i i)) :: ih (Nat.succ i) (Nat.div m 2))
           (Nat.beq (Nat.mod m 2) 1)) L) i m
     res.length ≤ L.length/\∀ p ∈ res,WOk (PZ Q) p.1/\p.2=permW qp p.1:=by
   intro L
   induction L with
   | nil=>intro i m _;exact⟨le_rfl,fun _ h=>absurd h lNM⟩
   | cons w t ih =>
     intro i m hL;have h0:=hL 0 (by simp);have hi:i < av.length:=by omega
     have ht:∀ k < t.length,i+1+k < av.length/\t.getD k w0=sfcNthW av (i+1+k):=fun k hk=>by
       have:=hL (k+1) (by simp;omega)
       simpa[Nat.add_assoc,Nat.add_comm 1 k] using this
     obtain⟨ih1,ih2⟩:=ih (i+1) (m / 2) ht;have hw_eq:w=sfcNthW av i:=by simpa using h0.2
     have hmem:sfcNthW av i ∈ av:=by
       rw[sfcNthW_eq_getD,lGD,lGE hi];exact List.getElem_mem hi
     obtain⟨x,_,hx⟩:=ha2 _ hmem;have hwok:WOk (PZ Q) w:=by rw[hw_eq,hx];exact mkW_ok _ _
     have hp2:sfcNthW av (avP.getD i i)=permW qp w:=by rw[hw_eq];exact (hA2 i hi).2.2
     dsimp only
     cases hm:Nat.beq (Nat.mod m 2) 1 with
     | false=>exact⟨Nat.le_trans ih1 (Nat.le_succ _),ih2⟩
     | true =>
       refine⟨Nat.succ_le_succ ih1,fun p hp=>?_⟩
       rcases lMC.1 hp with rfl|hp'
       · exact⟨hwok,hp2⟩
       · exact ih2 p hp'
 exact hgo av 0 mask (fun k hk=>⟨by omega,by simp[sfcNthW_eq_getD]⟩)
lemma sfcStSym_mirror {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z K0:ℕ} {avP:List ℕ}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true)
   (hmP:∀ j < (PZ Q).length,(PZ Q).getD j 0&&&mz Z=(PZ Q).getD j 0)
   (hK:K0 ≤ 15) (hBlen:(avl (PZ Q) (mz Z) (rawL [])).length ≤ 15)
   (isBin:Bool) (p:SfcP) :
   let r:=sfcStSym isBin (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
              (pL (Q.map fun e=>16+(K0 - e.2))) p
   r.1=true ->
     r.2.2.1=r.2.1.1/\r.2.2.2.1=r.2.1.2.1/\r.2.2.2.2.1=r.2.1.2.2.1 /\
     (∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\r.2.1.2.2.2.1=pk Q.length f /\
       r.2.2.2.2.2.1=pk Q.length (fun j=>f (qp.getD j j))) /\
     r.2.2.2.2.2.2.Perm (r.2.1.2.2.2.2.map (permW qp)) /\
     (∀ w ∈ r.2.1.2.2.2.2,WOk (PZ Q) w):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;set av:=avl (PZ Q) (mz Z) (rawL []);have hav15:av.length ≤ 15:=hBlen;set B:=pL (Q.map fun e=>16+(K0 - e.2));set ps0:=sfcSelSym av avP p.2.2.2.1;obtain⟨hlen0,hps0⟩:=sfcSelSym_inv hQ hA p.2.2.2.1;have hB_pk:B=pk Q.length (fun j=>16+(K0 - (Q.getD j (0,0)).2)):=by
   dsimp only[B];rw[pL_pk,lLM];refine pk_congr fun j hj=>?_;simp only[lGD,List.getElem?_map,lGE hj];rfl
 have hsum1:sfcSumc1 ps0=sumc (ps0.map Prod.fst):=by
   induction ps0 with|nil=>rfl|cons x t ih=>exact congrArg (Nat.add x.1.c) ih
 have hsum2:sfcSumc2 ps0=sumc (ps0.map Prod.snd):=by
   induction ps0 with|nil=>rfl|cons x t ih=>exact congrArg (Nat.add x.2.c) ih
 have hw1_0:∀ w ∈ ps0.map Prod.fst,WOk (PZ Q) w:=fun w hw=>by
   obtain⟨x,hx,rfl⟩:=lMM.1 hw;exact (hps0 x hx).1
 have hmap2:ps0.map Prod.snd=(ps0.map Prod.fst).map (permW qp):=by
   rw[List.map_map];exact List.map_congr_left fun x hx=>(hps0 x hx).2
 have hw2_0:∀ w ∈ ps0.map Prod.snd,WOk (PZ Q) w:=fun w hw=>by
   rw[hmap2]at hw;obtain⟨x,hx,rfl⟩:=lMM.1 hw;exact permW_WOk hQ (hw1_0 x hx)
 have hlen0':ps0.length ≤ 15:=le_trans hlen0 hav15;have hcnt_le:∀ (v:List W) (j:ℕ),cnt v j ≤ v.length:=fun v j=>by
   induction v with|nil=>simp[cnt]|cons w t ih=>rw[cnt_cons,List.length_cons];have:=fl_le w j;omega
 have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 have hinit:SymStInv Q qp (true,Nat.sub B (sfcSumc1 ps0),Nat.sub B (sfcSumc2 ps0),ps0):=by
   intro _
   refine⟨⟨fun j=>16+(K0 - (Q.getD j (0,0)).2) - cnt (ps0.map Prod.fst) j,?_,?_,?_⟩,hps0⟩
   · intro j _;dsimp only;omega
   · change B - sfcSumc1 ps0=_
     rw[hB_pk,hsum1,sumc_eq hw1_0,hlenP,pk_sub];intro j _;have:=hcnt_le (ps0.map Prod.fst) j;rw[lLM]at this;omega
   · change B - sfcSumc2 ps0=_
     rw[hB_pk,hsum2,sumc_eq hw2_0,hlenP,pk_sub (fun j _=>by have:=hcnt_le (ps0.map Prod.snd) j;rw[lLM]at this;omega)]
     refine pk_congr fun j hj=>?_;dsimp only
     rw[(hqp j hj).2.2.2,hmap2,cnt_permW (by rw[hlen];exact hj)]
 have hrun:=sfcRunSym_inv hZ hQ hmP isBin p.2.2.2.2 _ hinit;dsimp only[sfcStSym];intro hok;obtain⟨hf,hps⟩:=hrun hok
 refine⟨rfl,rfl,rfl,hf,?_,fun w hw=>?_⟩
 · have hmap_res:(sfcRunSym isBin (mz Z) (pL (Q.map fun _=>16)) (true,Nat.sub B (sfcSumc1 ps0),Nat.sub B (sfcSumc2 ps0),ps0) p.2.2.2.2).2.2.2.map Prod.snd =
       ((sfcRunSym isBin (mz Z) (pL (Q.map fun _=>16)) (true,Nat.sub B (sfcSumc1 ps0),Nat.sub B (sfcSumc2 ps0),ps0) p.2.2.2.2).2.2.2.map Prod.fst).map (permW qp):=by
     rw[List.map_map];exact List.map_congr_left fun x hx=>(hps x hx).2
   rw[← hmap_res];exact sfcSortW_perm _
 · obtain⟨x,hx,rfl⟩:=lMM.1 hw;exact (hps x hx).1
noncomputable section
def sfcLook (L:SfcT) (l m g:ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih=>sfcW L 0 fun k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def sfcLook1 (L:SfcT) (l m g K:ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih=>sfcW L 1 fun k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (mv (sfcLook L l m g K) l m g k t z v y) true
       (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
def sfcOk (Q:List (ℕ × ℕ)) (Z:ℕ) (e:SfcE):Prop :=
 (e.1=0->∀ S:Finset ℕ,StOk (PZ Q) (tz Z) (lz Z) e.2.1 e.2.2.2.1 e.2.2.2.2 S ->
   Cod (RZ [] Z) e.2.2.2.2->∀ k' ≤ e.2.1,¬ Min (RZ [] Z) (mz Z) (tz Z) k' e.2.2.1 S) /\
 (e.1=1->∀ S:Finset ℕ,StOk (PZ Q) (tz Z) (lz Z) e.2.1 e.2.2.2.1 e.2.2.2.2 S ->
   (∀ w ∈ e.2.2.2.2,w.r=RZ [] Z w.s)->∀ k' ≤ e.2.1,Live Z0 (mz Z) (tz Z) k' e.2.2.1 S ->
   (∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S:Set ℕ))))->False)
def sfcTV (Q:List (ℕ × ℕ)) (Z:ℕ) (L:SfcT):Prop :=
 ∀ T ∈ L,∀ B ∈ T,∀ e ∈ B,sfcOk Q Z e
lemma sfcOk_mirror {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ} {e1 e2:SfcE}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (ha:e2.1=e1.1) (hk:e2.2.1=e1.2.1) (ht:e2.2.2.1=e1.2.2.1)
   (hf:∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\e1.2.2.2.1=pk Q.length f/\e2.2.2.2.1=pk Q.length (fun j=>f (qp.getD j j)))
   (hv:e2.2.2.2.2.Perm (e1.2.2.2.2.map (permW qp)))
   (hw1:∀ w ∈ e1.2.2.2.2,WOk (PZ Q) w)
   (h1:sfcOk Q Z e1):sfcOk Q Z e2:=by
 have hRZ_eq:∀ x,RZ [] Z (mapS x)=RZ [] Z x:=mapS_RZ hZ;have hAl_eq:∀ d a b,Al (RZ [] Z) d a b->Al (RZ [] Z) d (mapS a) (mapS b):=fun d a b hal=>by
   unfold Al at hal ⊢;rwa[hRZ_eq,hRZ_eq]
 constructor
 · intro he2 S2 hs2 hcod2 k' hk' hm2
   rw[ha]at he2;rw[hk]at hk' hs2;rw[ht]at hm2;have hs1:=StOk_mapS hZ hQ hf hv hw1 hs2;have hcod1:Cod (RZ [] Z) e1.2.2.2.2:=fun w hw=>by
     have h2:=hcod2 (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩));simpa only[permW,hRZ_eq] using h2
   have hm1:Min (RZ [] Z) (mz Z) (tz Z) k' e1.2.2.1 (S2.image mapS):=by
     refine⟨?_,fun q hq hs=>?_⟩
     · have hl:=hm2.1.mapS hAl_eq
       rwa[mapS_mz,mapS_tz,hZ]at hl
     · have hs':=hs.mapS
       rw[mapS_mz,mapS_tz,hZ]at hs'
       refine hm2.2 q hq (hs'.mono le_rfl ?_)
       rintro _ ⟨y,hy|hy,rfl⟩
       · obtain⟨z,hz,rfl⟩:=fMI.1 hy
         exact Or.inl (by rwa[mapS_invol])
       · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
         rcases hy with rfl|rfl
         · exact Or.inr (by simp[mapS_zero])
         · exact Or.inr (by simp[mapS_mz,hZ])
   exact h1.1 he2 (S2.image mapS) hs1 hcod1 k' hk' hm1
 · intro he2 S2 hs2 hcod2 k' hk' hl2 hmW2
   rw[ha]at he2;rw[hk]at hk' hs2;rw[ht]at hl2;have hs1:=StOk_mapS hZ hQ hf hv hw1 hs2;have hcod1:∀ w ∈ e1.2.2.2.2,w.r=RZ [] Z w.s:=fun w hw=>by
     have h2:=hcod2 (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩));simpa only[permW,hRZ_eq] using h2
   have hl1:Live Z0 (mz Z) (tz Z) k' e1.2.2.1 (S2.image mapS):=by
     have hl:=hl2.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at hl
   have hmW1:∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ ((S2.image mapS:Finset ℕ):Set ℕ))):=by
     intro q hq hs;have hs':=hs.mapS;rw[mapS_mz,mapS_tz,hZ]at hs'
     refine hmW2 q hq (hs'.mono le_rfl ?_)
     rintro _ ⟨y,(hy|hy)|hy,rfl⟩
     · have:=mapS_WZ Z hy;rw[hZ]at this;exact Or.inl (Or.inl this)
     · obtain⟨z,hz,rfl⟩:=fMI.1 hy
       exact Or.inl (Or.inr (by rwa[mapS_invol]))
     · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
       rcases hy with rfl|rfl
       · exact Or.inr (by simp[mapS_zero])
       · exact Or.inr (by simp[mapS_mz,hZ])
   exact h1.2 he2 (S2.image mapS) hs1 hcod1 k' hk' hl1 hmW1
lemma sfcLook_sound {Q:List (ℕ × ℕ)} {Z:ℕ} {L:SfcT}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z)) (hT:sfcTV Q Z L) :
   ∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
     sfcLook L (lz Z) (mz Z) (pL (Q.map fun _=>16)) fuel k t z v=false ->
     StOk (PZ Q) (tz Z) (lz Z) k z v S->Cod (RZ [] Z) v->∀ k' ≤ k,¬ Min (RZ [] Z) (mz Z) (tz Z) k' t S:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;exact Bool.noConfusion h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hm;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (tst (pos t) (lz Z) (Nat.sub (Nat.succ k) t) v (fun y=>mv (sfcLook L (lz Z) (mz Z) (pL (Q.map fun _=>16)) fuel) (lz Z) (mz Z) (pL (Q.map fun _=>16)) k t z v y)) true (Nat.ble v.length 1))
     false (st (sfcKey k z) fun key=>sfcHit (sfcGet (sfcGetT L (Nat.div key 16)) (Nat.mod key 16)) 0 k t z v):Bool)=false at h
   rw[st_eq]at h
   cases hh:sfcHit (sfcGet (sfcGetT L (Nat.div (sfcKey k z) 16)) (Nat.mod (sfcKey k z) 16)) 0 k t z v with
   | true =>
     obtain⟨B,hB,he⟩:=sfcGet_mem _ _ _ (sfcHit_sound hh);obtain⟨T,hT1,hB1⟩:=sfcGetT_mem _ _ _ hB;exact (hT T hT1 B hB1 _ he).1 rfl S hs hcod k' hk hm
   | false =>
     rw[hh]at h;dsimp only at h;rw[bR,pos_eq]at h
     cases h0:Nat.ble v.length 1 with
     | true=>rw[h0]at h;simp at h
     | false =>
       rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
       obtain⟨y,hFy,hyk⟩:=tst_sound X hs hm hk;have hy:=(hFy _).symm.trans h;beta_reduce at hy;exact mv_sound X (RZ_R [] Z) ih hs hcod hlen hy k' hk hm hyk
lemma sfcLook1_sound {Q:List (ℕ × ℕ)} {Z K:ℕ} {L:SfcT}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z)) (hT:sfcTV Q Z L) :
   ∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
     sfcLook1 L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K fuel k t z v=false ->
     StOk (PZ Q) (tz Z) (lz Z) k z v S->(∀ w ∈ v,w.r=RZ [] Z w.s) ->
     ∀ k' ≤ k,Live Z0 (mz Z) (tz Z) k' t S ->
     (∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S:Set ℕ))))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;exact Bool.noConfusion h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hl hmW;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (tst (pos t) (lz Z) (Nat.sub (Nat.succ k) t) v (fun y =>
       Bool.rec (motive:=fun _=>Bool) (mv (sfcLook L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K) (lz Z) (mz Z) (pL (Q.map fun _=>16)) k t z v y) true
         (node (sfcLook1 L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K fuel (Nat.sub k 1) t) (pos t) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1))
     false (st (sfcKey k z) fun key=>sfcHit (sfcGet (sfcGetT L (Nat.div key 16)) (Nat.mod key 16)) 1 k t z v):Bool)=false at h
   rw[st_eq]at h
   cases hh:sfcHit (sfcGet (sfcGetT L (Nat.div (sfcKey k z) 16)) (Nat.mod (sfcKey k z) 16)) 1 k t z v with
   | true =>
     obtain⟨B,hB,he⟩:=sfcGet_mem _ _ _ (sfcHit_sound hh);obtain⟨T,hT1,hB1⟩:=sfcGetT_mem _ _ _ hB;exact (hT T hT1 B hB1 _ he).2 rfl S hs hcod k' hk hl hmW
   | false =>
     rw[hh]at h;dsimp only at h;rw[bR,pos_eq]at h
     cases h0:Nat.ble v.length 1 with
     | true=>rw[h0]at h;simp at h
     | false =>
       rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
       have hmin:Min Z0 (mz Z) (tz Z) k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have hy:=(hFy _).symm.trans h;beta_reduce at hy;obtain⟨hy1,hy2⟩:=or_false' X hy;have hmW':∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x|RZ [] Z x≠0} ∪ (S:Set ℕ))):=by rwa[RZ_set]
       rcases front (RZ_R2 [] Z) hl hmW' with hlR|⟨k0,d,a,b,S1,rfl,ha',hb',hb,hl1⟩
       · exact mv_sound X (RZ_R [] Z) (sfcLook_sound X hT K) hs (fun w hw=>Or.inr (hcod w hw)) hlen hy2 k' hk ⟨hlR,hmin.2⟩ (hyk.imp id fun⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
       · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
         obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨wb,hwb,rfl⟩:=hs.rep.mem.1 hb.sub.2.1;obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hs.rep.card hmin hk hb hl1 hyk) hb hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
           subst hxs;rw[hs.rep.inj ha hwa hax,hs.rep.inj hc hwb hcy];exact pairs_any hp (fs_mem (List.mem_map_of_mem hwa) (by change wa.r≠0;rw[hcod wa hwa];exact ha'))
             (fs_mem (List.mem_map_of_mem hwb) (by change wb.r≠0;rw[hcod wb hwb];exact hb')) (fun e=>hb.1 (congrArg L_meta_35038.X.s e))) hy1
         have hfr:RZ [] Z (op d wa.s wb.s)=0:=by
           by_contra hne
           refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
           have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
           rcases hx' with rfl|hx'
           · exact Or.inl (Or.inl (by rw[← RZ_set];exact hne))
           · exact Or.inl (Or.inr hx')
         refine ih _ _ _ _ _ hf hst (fun w hw=>?_) k0 (by simpa using hk) hl1 (fun q hq hs'=>?_)
         · rcases hmem w hw with ⟨e1,e2⟩|h
           · rw[e1,e2,hfr]
           · exact hcod w h
         · refine hmW (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
           rintro x ((hx|hx)|hx)
           · exact Or.inr (Or.inl (Or.inl hx))
           · have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
             rcases hx' with rfl|hx'
             · exact Or.inl rfl
             · exact Or.inr (Or.inl (Or.inr hx'))
           · exact Or.inr (Or.inr hx)
def sfcOne (L:SfcT) (l m g K:ℕ) (e:SfcE):Bool :=
 Bool.rec (motive:=fun _=>Bool) (sfcLook1 L l m g K (Nat.succ e.2.1) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)
   (sfcLook L l m g (Nat.succ e.2.1) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) (Nat.beq e.1 0)
def sfcAnyP (L:SfcT) (av:List W) (avP:List ℕ) (m g B l K:ℕ) (P:List (SfcP)):Bool :=
 List.rec (motive:=fun _=>Bool) false
   (fun p _ ih =>
     (fun r=>Bool.rec (motive:=fun _=>Bool) true
       (Bool.rec (motive:=fun _=>Bool) ih true (sfcOne L l m g K r.2.1)) r.1)
     (sfcStSym false av avP m g B p)) P
def sfcBV (Q:List (ℕ × ℕ)) (Z K:ℕ) (avP:List ℕ) (b:ℕ × List ℕ):Prop :=
 ∀ p ∈ sfcDec b.1 b.2,
   let r:=sfcStSym false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
              (pL (Q.map fun e=>16+(K - e.2))) p
   r.1=true->sfcOk Q Z r.2.1/\sfcOk Q Z r.2.2
lemma sfcAdd_tv {Q:List (ℕ × ℕ)} {Z K:ℕ} {avP:List ℕ} (P:List (SfcP)) :
   ∀ L0,sfcTV Q Z L0 ->
     (∀ p ∈ P,
       let r:=sfcStSym false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
         (pL (Q.map fun e=>16+(K - e.2))) p
       r.1=true->sfcOk Q Z r.2.1/\sfcOk Q Z r.2.2) ->
     sfcTV Q Z (sfcAdd false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - e.2))) L0 P):=by
 induction P with
 | nil=>intro L0 hL _;exact hL
 | cons p P ih =>
   intro L0 hL hP;have hp:=hP p List.mem_cons_self;have hP':=fun p' hp'=>hP p' (List.mem_cons_of_mem _ hp');change sfcTV Q Z (Bool.rec (motive:=fun _=>SfcT) _ _ (sfcStSym false _ _ _ _ _ p).1)
   cases hr:(sfcStSym false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - e.2))) p).1 with
   | false=>exact ih L0 hL hP'
   | true =>
     obtain⟨h1,h2⟩:=hp hr;exact ih _ (sfcPut2_pres h2 _ _ (sfcPut2_pres h1 _ _ hL)) hP'
lemma sfcTab_tv {Q:List (ℕ × ℕ)} {Z K:ℕ} {avP:List ℕ} :
   ∀ bs:List (ℕ × List ℕ),(∀ b ∈ bs,sfcBV Q Z K avP b) ->
   sfcTV Q Z (sfcTab false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
     (pL (Q.map fun e=>16+(K - e.2))) bs):=by
 intro bs
 induction bs with
 | nil=>intro _;exact sfcE0_pres
 | cons b bs ih =>
   intro h;exact sfcAdd_tv (sfcDec b.1 b.2) _ (ih fun b' hb'=>h b' (List.mem_cons_of_mem _ hb')) (h b List.mem_cons_self)
def sfcAllB (bs:List (ℕ × List ℕ)) (Q:List (ℕ × ℕ)) (Z K:ℕ) (avP:List ℕ) (b:ℕ × List ℕ):Bool :=
 st (lz Z) fun l=>st (mz Z) fun m=>st (pL (Q.map fun _=>16)) fun g =>
 st (pL (Q.map fun e=>16+(K - e.2))) fun B =>
 frc (avl (PZ Q) m (rawL [])) fun av =>
   sfcTabF false av avP m g B bs fun L=>sfcAnyP L av avP m g B l K (sfcDec b.1 b.2)
lemma mkCtx {Q:List (ℕ × ℕ)} {Z:ℕ} (hp:pOk Z Q=true) :
   Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
 simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
 · rw[hPlen]at hj
   have he:Q.getD j (0,0) ∈ Q:=by simp[lGD,lGE hj]
   have hP:(PZ Q).getD j 0=mz (Q.getD j (0,0)).1:=by simp[PZ,lGD,List.getElem?_map,lGE hj]
   obtain⟨⟨a,b⟩,c⟩:=hp.2 _ he;have ha:=Nat.eq_of_beq_eq_true a;rw[hP,tz_sub ha];exact⟨ha,nb b,nb c⟩
 · rw[pL_pk,lLM,hPlen];refine pk_congr fun j hj=>?_
   rw[lGD,List.getElem?_map,lGE hj];rfl
lemma sfcAllB_val {bs:List (ℕ × List ℕ)} {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z K:ℕ} {avP:List ℕ} {b:ℕ × List ℕ}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z))
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true)
   (hK:K ≤ 15) (hBlen:(avl (PZ Q) (mz Z) (rawL [])).length ≤ 15)
   (hT:∀ b' ∈ bs,sfcBV Q Z K avP b')
   (h:sfcAllB bs Q Z K avP b=false):sfcBV Q Z K avP b:=by
 simp only[sfcAllB,st_eq,frc_eq,sfcTabF_eq]at h;have hTV:=sfcTab_tv bs hT;have hmP:∀ j < (PZ Q).length,(PZ Q).getD j 0&&&mz Z=(PZ Q).getD j 0:=fun j hj=>(X.hP j hj).1;set L:=sfcTab false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(K - e.2))) bs
 intro p hp;dsimp only;intro hok;have hone:sfcOne L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K
     (sfcStSym false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - e.2))) p).2.1=false:=by
   generalize sfcDec b.1 b.2=P at hp h
   induction P with
   | nil=>exact absurd hp lNM
   | cons a P ih =>
     change (Bool.rec (motive:=fun _=>Bool) true
       (Bool.rec (motive:=fun _=>Bool) (sfcAnyP L _ _ _ _ _ _ _ P) true
         (sfcOne L _ _ _ _ (sfcStSym false _ _ _ _ _ a).2.1)) (sfcStSym false _ _ _ _ _ a).1:Bool)=false at h
     cases ha1:(sfcStSym false _ _ _ _ _ a).1 with
     | false=>rw[ha1]at h;exact Bool.noConfusion h
     | true =>
       rw[ha1]at h;dsimp only at h
       cases ha2:sfcOne L _ _ _ _ (sfcStSym false _ _ _ _ _ a).2.1 with
       | true=>rw[ha2]at h;exact Bool.noConfusion h
       | false =>
         rw[ha2]at h;dsimp only at h
         rcases lMC.1 hp with rfl|hp'
         · exact ha2
         · exact ih hp' h
 set r:=sfcStSym false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(K - e.2))) p
 have h1:sfcOk Q Z r.2.1:=by
   unfold sfcOne at hone
   constructor
   · intro ha0 S hs hcod k' hk' hm
     rw[ha0]at hone;exact sfcLook_sound X hTV _ _ _ _ _ S hone hs hcod k' hk' hm
   · intro ha1 S hs hcod k' hk' hl hmW
     rw[ha1]at hone;exact sfcLook1_sound X hTV _ _ _ _ _ S hone hs hcod k' hk' hl hmW
 obtain⟨e1,e2,e3,hf,hv,hw1⟩:=sfcStSym_mirror hZ hQ hA hmP hK hBlen false p hok;exact⟨h1,sfcOk_mirror hZ hQ e1 e2 e3 hf hv hw1 h1⟩
lemma sfcBn {Q:List (ℕ × ℕ)} {Z K:ℕ} {avP:List ℕ} :
   ∀ b ∈ ([]:List (ℕ × List ℕ)),sfcBV Q Z K avP b:=fun _ h=>absurd h lNM
lemma sfcBc {Q:List (ℕ × ℕ)} {Z K:ℕ} {avP:List ℕ} {b:ℕ × List ℕ} {bs:List (ℕ × List ℕ)}
   (h:sfcBV Q Z K avP b) (hs:∀ b' ∈ bs,sfcBV Q Z K avP b') :
   ∀ b' ∈ b :: bs,sfcBV Q Z K avP b':=fun b' hb'=>(lMC.1 hb').elim (fun e=>e ▸ h) (hs b')
def notsSym (allow:List ℕ) (f:ℕ->ℕ->List W->Bool) (m g e n z:ℕ) (v r:List W):Bool :=
 List.rec (motive:=fun _=>Bool) false
   (fun a _ ih=>Bool.rec (motive:=fun _=>Bool) ih true
     (Bool.rec (motive:=fun _=>Bool) false
       (st (Nat.xor a.s m) fun s=>st (Nat.sub z a.c) fun z =>
         ins ⟨s,a.b,a.a,a.c,0⟩ v fun v =>
           Bool.rec (motive:=fun _=>Bool)
             (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))
             true
             (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))
       (allow.any (Nat.beq a.s)))) r
lemma notsSym_eq_nots (allow:List ℕ) (f:ℕ->ℕ->List W->Bool) (m g e n z:ℕ) (v r:List W) :
   notsSym allow f m g e n z v r=nots f m g e n z 0 v (r.filter (fun a=>allow.any (Nat.beq a.s))):=by
 induction r with
 | nil=>rfl
 | cons a r ih =>
   change Bool.rec (motive:=fun _=>Bool) (notsSym allow f m g e n z v r) true _=_;simp only[List.filter_cons]
   cases ha:allow.any (Nat.beq a.s) with
   | false =>
     simp only[ha,Bool.false_eq_true,↓reduceIte];exact ih
   | true =>
     simp only[ha,↓reduceIte];change Bool.rec (motive:=fun _=>Bool) (notsSym allow f m g e n z v r) true _ =
       Bool.rec (motive:=fun _=>Bool) (nots f m g e n z 0 v (r.filter (fun a=>allow.any (Nat.beq a.s)))) true
         (Bool.rec (motive:=fun _=>Bool) _ false (Nat.beq (Nat.succ a.s) 0))
     rw[ih];rfl
def sfcTopSym (L:SfcT) (allow:List ℕ) (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool)
   (tst (pos t) l (Nat.sub (Nat.succ k) t) v fun y =>
     Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false
         (prd t fun s=>notsSym allow (fun q z1 v1 =>
           cv (pos s) l v1 (tst (pos s) l (Nat.sub k s) v1 fun y1 =>
             node (sfcLook L l m g K (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y1) v1.length z1 v1 (pairsP q)))
           m g (Nat.sub (Nat.sub k s) y) v.length z v v) (Nat.beq ph 1))
       true
       (node (sfcLook1 L l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))
   true (Nat.ble v.length 1)
def sfcStartSym (L:SfcT) (allow:List ℕ) (l m g B K t H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
   (child (fun z r=>sfcTopSym L allow l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
   (Nat.ble v.length (Nat.sub (Nat.succ K) t))
def sfcChkB (bs:List (ℕ × List ℕ)) (Q:List (ℕ × ℕ)) (Z K t H ph:ℕ) (avP allowIdx:List ℕ):Bool :=
 st (lz Z) fun l=>st (mz Z) fun m=>st (pL (Q.map fun _=>16)) fun g =>
 st (pL (Q.map fun e=>16+(K - e.2))) fun B =>
 frc (avl (PZ Q) m (rawL [])) fun av =>
   sfcTabF false av avP m g B bs fun L =>
     let allow:=allowIdx.map (fun i=>(sfcNthW av i).s)
     anySub (pos t) l av 0 (fun r=>sfcStartSym L allow l m g B K t H ph r)
def mSymFull (av:List W) (avP:List ℕ) (M:List (ℕ × ℕ)):Bool :=
 (List.range av.length).all (fun i =>
   (List.range av.length).all (fun j =>
     Nat.beq i j ||
     let s1:=(sfcNthW av i).s;let s2:=(sfcNthW av j).s
     let t1:=(sfcNthW av (avP.getD i i)).s;let t2:=(sfcNthW av (avP.getD j j)).s
     M.any (fun p=>hb p.1 (Nat.add s1 s2)||hb p.1 (Nat.add t1 t2))))
def notSymFull (av:List W) (avP allowIdx:List ℕ) (M:List (ℕ × ℕ)):Bool :=
 M.any (fun p=>Nat.beq p.2 1) &&
 (List.range av.length).all (fun i =>
   allowIdx.any (Nat.beq i)||allowIdx.any (Nat.beq (avP.getD i i)))
lemma sfc_imp_t {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z L t:ℕ} {avP allowIdx:List ℕ}
   {bs:List (ℕ × List ℕ)} {M:List (ℕ × ℕ)}
   (ht:t ≤ 1) (hp:pOk Z Q=true) (hL:L ≤ 16) (hZ:sigZ Z=Z)
   (hQ:qPermOk Q qp=true) (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true)
   (hI:∀ e ∈ Q,Imp [] e.1 e.2)
   (hB:∀ b ∈ bs,sfcBV Q Z (L - 1) avP b)
   (hMne:M≠[]) (hM:mSymFull (avl (PZ Q) (mz Z) (rawL [])) avP M=true)
   (hN:t=0\/notSymFull (avl (PZ Q) (mz Z) (rawL [])) avP allowIdx M=true)
   (hchk:∀ p ∈ M,sfcChkB bs Q Z (L - 1) t p.1 p.2 avP allowIdx=false) :
   ∀ k < L,∀ S:Finset ℕ,(S:Set ℕ) ⊆ WZ [] Z ->
     Live Z0 (mz Z) (tz Z) k t S->(∀ q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)))->False:=by
 intro k hkL S hSW hl lower
 classical
 simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;obtain⟨⟨hp0,hp1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hproj:∀ e ∈ Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=fun e he=>by
   obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 set av:=avl (PZ Q) (mz Z) (rawL []);set Ltab:=sfcTab false av avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(L - 1 - e.2))) bs
 set allow:=allowIdx.map (fun i=>(sfcNthW av i).s);have hTV:sfcTV Q Z Ltab:=sfcTab_tv bs hB;obtain⟨a1,a2,a3⟩:=avl_spec (PZ Q) (mz Z) (rawL []);have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1) ∈ Q:=fun j hj=>by
   rw[hPlen]at hj;simp[PZ,lGD,List.getElem?_map,lGE hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
   refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
   · obtain⟨e1,e2⟩:=hPget j hj;have h3:=hproj _ e2;rw[e1,tz_sub h3.1];exact h3
   · rw[pL_pk,lLM,hPlen];refine pk_congr fun j hj=>?_
     rw[lGD,List.getElem?_map,lGE hj];rfl
 have mk_setup:∀ (S':Finset ℕ),(S':Set ℕ) ⊆ WZ [] Z->Live Z0 (mz Z) (tz Z) k t S' ->
     ∃ v':List W,v'.Sublist av/\2 ≤ v'.length /\
       StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S' /\
       (∀ w ∈ v',w.r=RZ [] Z w.s) /\
       ∀ p ∈ M,sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
         (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v'=false:=by
   intro S' hSW' hl';have hm':Min Z0 (mz Z) (tz Z) k t S':=⟨hl',fun j hj hs=>lower j hj (hs.mono le_rfl (C_mono hSW'))⟩;have hbd':∀ x ∈ S',x&&&mz Z=x:=fun x hx=>by
     obtain⟨w,_,rfl⟩:=hSW' hx;rw[Nat.and_assoc,Nat.and_self]
   obtain⟨h0,h1⟩:=hm'.proper hT (nb hp0) (nb hp1) hbd';have hno':∀ e ∈ Q,∀ q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S')):=fun e he q hq hs=>by
     have h3:=(hproj e he).1;rw[tz_sub h3]at hs;exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW')))
   set v':=av.filter (fun w=>decide (w.s ∈ S')) with hv';have hsub:v'.Sublist av:=List.filter_sublist;have hnd:(v'.map W.s).Nodup:=by
     rw[List.Nodup,List.pairwise_map];exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
   have hrep:Rep v' S':=by
     refine⟨hnd,Finset.ext fun x=>?_⟩
     rw[lMT,lMM]
     constructor
     · rintro⟨w,hw,rfl⟩;rw[hv',lMF]at hw;simpa using hw.2
     · intro hx;obtain⟨w,hw,rfl⟩:=hSW' hx
       obtain⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx));exact⟨w',by rw[hv',lMF];exact⟨hw',by simpa[e] using hx⟩,e⟩
   have hwok:∀ w ∈ v',WOk (PZ Q) w:=fun w hw=>by obtain⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _
   have hcod:∀ w ∈ v',w.r=RZ [] Z w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos ⟨x,hx,rfl⟩]
   have hgood:∀ w ∈ v',Good (lz Z) w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wire_good (rawL_sub (by simp) hx) Z
   have hcl:Cl (PZ Q) (tz Z) (L - 1) (fun j=>L - 1 - (Q.getD j (0,L - 1)).2) S':=by
     intro j hj q hq;change q+(L - 1 - (Q.getD j (0,L - 1)).2) < L - 1 at hq;obtain⟨e1,e2⟩:=hPget j hj;rw[e1];exact hno' _ e2 q (by omega)
   have hcnt':∀ j < (PZ Q).length,cnt v' j ≤ L - 1 - (Q.getD j (0,L - 1)).2:=by
     have htk:=hm'.size.2
     have:=cnt_le X hrep hwok hcl hm' (by omega)
     intro j hj;exact this j hj
   have hz_eq:pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v' =
       pk (PZ Q).length (fun j=>16+(L - 1 - (Q.getD j (0,L - 1)).2) - cnt v' j):=by
     rw[sumc_eq hwok,pk16,pk_sub];intro j hj;have:=hcnt' j hj;omega
   have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S' :=
     ⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,hz_eq⟩
   have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v').testBit i=true:=by
     intro i hli;right;rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli;obtain⟨w,hw,hs⟩:=hl'.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hrep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,pos_eq,hs];rfl⟩
   have htop:∀ p ∈ M,sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
       (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v'=false:=by
     intro p hpM;have hc:=hchk p hpM;simp only[sfcChkB,st_eq,frc_eq,sfcTabF_eq]at hc;have hst0:=anySub_false (by simp) hc v' hsub hcov;change (Bool.rec (motive:=fun _=>Bool) false
       (child (fun z r=>sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t z r)
         (pL (Q.map fun _=>16)) (fun h=>h v') (Nat.sub (pL (Q.map fun e=>16+(L - 1 - e.2))) (sumc v')))
       (Nat.ble v'.length (Nat.sub (Nat.succ (L - 1)) t)):Bool)=false at hst0
     have hble:Nat.ble v'.length (Nat.sub (Nat.succ (L - 1)) t)=true :=
       Nat.ble_eq_true_of_le (by change v'.length ≤ L - 1+1 - t;have:=hm'.size;have:=hrep.card;omega)
     rw[hble]at hst0;dsimp only at hst0;have hguard:(pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v')&&&pL (Q.map fun _=>16)=pL (Q.map fun _=>16):=by
       rw[hz_eq,X.hg];exact pk_guard fun j hj=>by have:=hcnt' j hj;omega
     unfold child at hst0;rw[st_eq]at hst0;change Bool.rec (motive:=fun _=>Bool) false _ (Nat.beq _ _)=false at hst0;have hgb:Nat.beq (Nat.land (Nat.sub (pL (Q.map fun e=>16+(L - 1 - e.2))) (sumc v')) (pL (Q.map fun _=>16))) (pL (Q.map fun _=>16))=true:=by
       simp only[nBE,nl];exact hguard
     rw[hgb]at hst0;exact hst0
   have hlen2:2 ≤ v'.length:=by
     obtain⟨p0,hp0⟩:=List.exists_mem_of_ne_nil M hMne;have ht0:=htop p0 hp0;unfold sfcTopSym at ht0
     cases hbl:Nat.ble v'.length 1 with
     | true=>rw[hbl]at ht0;exact Bool.noConfusion ht0
     | false=>by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at hbl;simp at hbl
   exact⟨v',hsub,hlen2,hst,hcod,htop⟩
 have elim_bi:∀ {S':Finset ℕ} {v':List W} {k0:ℕ} {d:Bool} {a b:ℕ} {S1:Finset ℕ} {p:ℕ × ℕ},
     k=k0+1 ->
     StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S' ->
     (∀ w ∈ v',w.r=RZ [] Z w.s)->2 ≤ v'.length ->
     Live Z0 (mz Z) (tz Z) k t S'->(S':Set ℕ) ⊆ WZ [] Z ->
     Bi Z0 d a b S' S1->Live Z0 (mz Z) (tz Z) k0 t S1 ->
     hb p.1 (a+b)=true ->
     sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
       (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v'=false->False:=by
   intro S' v' k0 d a b S1 p hk0 hst hcod hlen hl' hSW' hb' hl1 hpb htop;subst hk0;have hmW':∀ q < k0+1,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S':Set ℕ))):=fun q hq hs =>
     lower q hq (hs.mono le_rfl (C_mono (Set.union_subset Set.Subset.rfl hSW')))
   have hmin':Min Z0 (mz Z) (tz Z) (k0+1) t S':=⟨hl',fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW'))⟩;have hbl:Nat.ble v'.length 1=false:=by
     cases h:Nat.ble v'.length 1 with|false=>rfl|true=>have:=Nat.le_of_ble_eq_true h;omega
   unfold sfcTopSym at htop;rw[hbl]at htop;dsimp only at htop;rw[pos_eq]at htop;obtain⟨y,hFy,hyk⟩:=tst_sound X hst hmin' (by omega);have hy:=(hFy _).symm.trans htop;beta_reduce at hy;have hy1:=(or_false' X hy).1;obtain⟨K0,hK0⟩:∃ j,L - 1=j+1:=⟨L - 2,by omega⟩;obtain⟨wa,hwa,rfl⟩:=hst.rep.mem.1 hb'.sub.1;obtain⟨wb,hwb,rfl⟩:=hst.rep.mem.1 hb'.sub.2.1;have har:wa.r≠0:=by rw[hcod wa hwa,RZ,if_pos (hSW' hb'.sub.1)];decide
   have hbr:wb.r≠0:=by rw[hcod wb hwb,RZ,if_pos (hSW' hb'.sub.2.1)];decide
   have hstK:StOk (PZ Q) (tz Z) (lz Z) (K0+1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S':=by
     rw[← hK0];exact hst
   have hy1':node (sfcLook1 Ltab (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) (L - 1) K0 t) (pos' t) (lz Z) (mz Z)
       (pL (Q.map fun _=>16)) (K0+1 - t - y) v'.length (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v'
       (fun h xs=>pairsC p.1 h (fs xs))=false:=by
     rw[← hK0];simpa[show L - 1 - 1=K0 by omega] using hy1
   obtain⟨z',r,hf,hst1,hmem⟩:=node_bi X hstK hmin' (by omega) rfl rfl
     (NK.sizeB hst.rep.card hmin' (by omega) hb' hl1 (by rw[← hK0];exact hyk)) hb' hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
       subst hxs;rw[hst.rep.inj ha hwa hax,hst.rep.inj hc hwb hcy];have hpw:=pairsC_false hp;have hsym:Std.Symm (fun x y:L_meta_35038.X=>hb p.1 (x.s+y.s)=true->(h x y=false\/h y x=false)) :=
         ⟨fun x y h' e=>(h' (by rw[Nat.add_comm];exact e)).symm⟩
       exact (hpw.imp (S:=fun x y=>hb p.1 (x.s+y.s)=true->(h x y=false\/h y x=false)) fun h' e=>Or.inl (h' e)).forall
         (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwb) hbr)
         (fun e=>hb'.1 (congrArg L_meta_35038.X.s e)) hpb) hy1'
   have hfr:RZ [] Z (op d wa.s wb.s)=0:=by
     by_contra hne
     refine hmW' k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
     have hx':=hb'.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
     rcases hx' with rfl|hx'
     · exact Or.inl (Or.inl (by rw[← RZ_set];exact hne))
     · exact Or.inl (Or.inr hx')
   refine sfcLook1_sound X hTV (L - 1) K0 t z' r S1 hf hst1
     (fun w hw=>?_) k0 (by omega) hl1 (fun q hq hs'=>?_)
   · rcases hmem w hw with ⟨e1,e2⟩|h;rw[e1,e2,hfr];exact hcod w h
   · refine hmW' (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb'.sub.1)) (Or.inl (Or.inr hb'.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · have hx':=hb'.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
       rcases hx' with rfl|hx';exact Or.inl rfl;exact Or.inr (Or.inl (Or.inr hx'))
     · exact Or.inr (Or.inr hx)
 have elim_not:∀ {S':Finset ℕ} {v':List W} {k0:ℕ} {a c:ℕ} {d:Bool} {S1 S2:Finset ℕ} {p0:ℕ × ℕ},
     k=k0+2->t=1 ->
     StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S' ->
     (∀ w ∈ v',w.r=RZ [] Z w.s)->2 ≤ v'.length ->
     Min (RZ [] Z) (mz Z) (tz Z) k t S'->(S':Set ℕ) ⊆ WZ [] Z ->
     Un (mz Z) a S' S1->Bi (RZ [] Z) d (a^^^mz Z) c S1 S2->Live (RZ [] Z) (mz Z) (tz Z) k0 0 S2 ->
     allow.any (Nat.beq a)=true->p0.2=1 ->
     sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p0.1 p0.2 (L - 1) t
       (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v'=false->False:=by
   intro S' v' k0 a c d S1 S2 p0 hk0 ht1 hst hcod hlen hm' hSW' hu hb' hl2 hall hp02 htop;subst hk0 ht1;have hbl:Nat.ble v'.length 1=false:=by
     cases h:Nat.ble v'.length 1 with|false=>rfl|true=>have:=Nat.le_of_ble_eq_true h;omega
   unfold sfcTopSym at htop;rw[hbl]at htop;dsimp only at htop;rw[pos_eq]at htop;obtain⟨y,hFy,hyk⟩:=tst_sound X hst hm' (by omega);have hy:=(hFy _).symm.trans htop;beta_reduce at hy;have hy2:=(or_false' X hy).2;have hp02b:Nat.beq p0.2 1=true:=by simp[nBE,hp02]
   rw[bR,hp02b,cond_true]at hy2;change notsSym allow _ (mz Z) (pL (Q.map fun _=>16)) (L - 1 - 0 - y) v'.length _ v' v'=false at hy2;rw[notsSym_eq_nots]at hy2;have hl1:=hb'.live hl2;obtain⟨wa,hwa,rfl⟩:=hst.rep.mem.1 hu.sub.1;have hwa_f:wa ∈ v'.filter (fun w=>allow.any (Nat.beq w.s)):=lMF.2 ⟨hwa,hall⟩;obtain⟨K0,hK0⟩:∃ j,L - 1=j+2:=⟨L - 3,by omega⟩;have hstK:StOk (PZ Q) (tz Z) (lz Z) (K0+2) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S':=by
     rw[← hK0];exact hst
   have hy2':nots (fun q z1 v1=>cv (pos 0) (lz Z) v1 (tst (pos 0) (lz Z) (K0+2 - 0) v1 fun y1 =>
       node (sfcLook Ltab (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) (K0+2 - 2) 0) (pos 0) (lz Z) (mz Z)
         (pL (Q.map fun _=>16)) (K0+2 - 1 - 0 - y1) v1.length z1 v1 (pairsP q)))
       (mz Z) (pL (Q.map fun _=>16)) (K0+2 - 0 - y) v'.length (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') 0 v'
       (v'.filter (fun w=>allow.any (Nat.beq w.s)))=false:=by
     rw[← hK0];exact hy2
   have hm'1:Min (RZ [] Z) (mz Z) (tz Z) (k0+2) 1 S':=hm';have hyk1:y=0\/(y=1/\v'.length+1=K0+2/\NK (RZ [] Z) (mz Z) (tz Z) (k0+2) 1 S'):=by
     rw[← hK0];exact hyk
   obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=K0+1) hstK hm'1 (by omega) rfl
     (NK.sizeU hst.rep.card hm'1 (by omega) hu hl1 hyk1) hu hl1 hwa (by omega) hwa_f hy2'
   have hm1:=hu.min hl1 hm'1.2;have hf1:=cv_ok X hst1 hl1 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1;beta_reduce at hf1;obtain⟨z',r,hf,hst2,hmem2⟩:=node_bi X hst1 hm1 (by omega) rfl (by omega)
     (NK.sizeB hst1.rep.card hm1 (by omega) hb' hl2 hy1) hb' hl2 (fun h xs hp a c ha hc hax hcy hxs=>by
       subst hxs;exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb'.1 (by rw[← hcy,← e];rfl)))) hf1
   have hcod1:Cod (RZ [] Z) r1:=fun w hw=>by
     rcases hmem1 w hw with h|h;exact Or.inl (by rw[h];rfl);exact Or.inr (hcod w h)
   have hcod2:Cod (RZ [] Z) r:=fun w hw=>by
     rcases hmem2 w hw with ⟨_,h⟩|h;exact Or.inl h;exact hcod1 w h
   exact sfcLook_sound X hTV (L - 1) K0 0 z' r S2 hf hst2 hcod2 k0 (by omega) (hb'.min hl2 hm1.2)
 have hSW2:((S.image mapS:Finset ℕ):Set ℕ) ⊆ WZ [] Z:=by
   intro x hx;obtain⟨y,hy,rfl⟩:=fMI.1 hx
   have:=mapS_WZ Z (hSW hy);rwa[hZ]at this
 have hl2:Live Z0 (mz Z) (tz Z) k t (S.image mapS):=by
   have:=hl.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at this
 obtain⟨v1,hsub1,hlen1,hst1,hcod1,htop1⟩:=mk_setup S hSW hl;obtain⟨v2,hsub2,hlen2,hst2,hcod2,htop2⟩:=mk_setup (S.image mapS) hSW2 hl2;have hmW:∀ q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x|RZ [] Z x≠0} ∪ (S:Set ℕ))):=by
   rw[RZ_set];exact fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono (Set.union_subset Set.Subset.rfl hSW)))
 obtain⟨_,hA2⟩:=avPermOk_spec hQ hA
 rcases front (RZ_R2 [] Z) hl hmW with hlR|⟨k0,d,a,b,S1,hk0,_,_,hb',hl1⟩
 · have hmR:Min (RZ [] Z) (mz Z) (tz Z) k t S:=⟨hlR,fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW))⟩
   rcases first_move k t S hmR (by rw[hst1.rep.card];exact hlen1) with
     ⟨k0,d,a,b,S1,_,hb',_⟩|⟨k0,t0,a,d,c,S1,S2,hk0,ht0,hu,hb',hl2'⟩|⟨_,t0,_,_,_,_,_,_,_,ht0,_,_,_,_,_⟩
   · have ha3:RZ [] Z a≠0:=by rw[RZ,if_pos (hSW hb'.sub.1)];decide
     have hb3:RZ [] Z b≠0:=by rw[RZ,if_pos (hSW hb'.sub.2.1)];decide
     obtain⟨_,_,_,_,hal⟩:=hb';exact RZ_R [] Z d a b ha3 hb3 hal
   · have ht1:t=1:=by omega
     have ht00:t0=0:=by omega
     subst ht00
     rcases hN with ht0'|hNf
     · omega
     simp only[notSymFull,bAT,lAN,nBE,lAE,lMR,bOT]at hNf;obtain⟨⟨p0,hp0M,hp02⟩,hall_i⟩:=hNf;obtain⟨wa,hwa,rfl⟩:=hst1.rep.mem.1 hu.sub.1;obtain⟨i,hi,heqi⟩:=List.mem_iff_getElem.1 (hsub1.subset hwa);have hwa_nth:sfcNthW av i=wa:=by rw[sfcNthW_eq_getD,lGD,lGE hi];exact heqi
     rcases hall_i i hi with ⟨j,hj,hji⟩|⟨j,hj,hji⟩
     · have hall:allow.any (Nat.beq wa.s)=true:=lAN.2 ⟨(sfcNthW av j).s,lMM.2 ⟨j,hj,rfl⟩,by simp[nBE,← hji,hwa_nth]⟩
       exact elim_not hk0 ht1 hst1 hcod1 hlen1 hmR hSW hu hb' hl2' hall hp02 (htop1 p0 hp0M)
     · have hall:allow.any (Nat.beq (mapS wa.s))=true:=by
         refine lAN.2 ⟨(sfcNthW av j).s,lMM.2 ⟨j,hj,rfl⟩,?_⟩
         simp only[nBE];rw[← hji,(hA2 i hi).2.2,hwa_nth];rfl
       have hAl_eq:∀ d x y,Al (RZ [] Z) d x y->Al (RZ [] Z) d (mapS x) (mapS y):=fun d x y h=>by
         unfold Al at h ⊢;rwa[mapS_RZ hZ,mapS_RZ hZ]
       have hmR2:Min (RZ [] Z) (mz Z) (tz Z) k t (S.image mapS):=by
         refine⟨?_,fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW2))⟩
         have:=hmR.1.mapS hAl_eq;rwa[mapS_mz,mapS_tz,hZ]at this
       have hu2:Un (mz Z) (mapS wa.s) (S.image mapS) (S1.image mapS):=by
         obtain⟨U,e1,e2⟩:=hu
         refine⟨U.image mapS,by rw[e1,Finset.image_insert],by rw[e2,Finset.image_insert,mapS_xor,mapS_mz,hZ]⟩
       have hb2:Bi (RZ [] Z) d (mapS wa.s^^^mz Z) (mapS c) (S1.image mapS) (S2.image mapS):=by
         obtain⟨hne,U,e1,e2,hal⟩:=hb'
         refine⟨fun e=>hne (mapS_inj (by rwa[mapS_xor,mapS_mz,hZ])),U.image mapS,?_,?_,?_⟩
         · rw[e1,Finset.image_insert,Finset.image_insert,mapS_xor,mapS_mz,hZ]
         · rw[e2,Finset.image_insert,mapS_op,mapS_xor,mapS_mz,hZ]
         · have h1:=hAl_eq d (wa.s^^^mz Z) c hal;rwa[mapS_xor,mapS_mz,hZ]at h1
       have hl2'':Live (RZ [] Z) (mz Z) (tz Z) k0 0 (S2.image mapS):=by
         have:=hl2'.mapS hAl_eq;rwa[mapS_mz,mapS_tz,hZ]at this
       exact elim_not hk0 ht1 hst2 hcod2 hlen2 hmR2 hSW2 hu2 hb2 hl2'' hall hp02 (htop2 p0 hp0M)
   · omega
 · obtain⟨wa,hwa,rfl⟩:=hst1.rep.mem.1 hb'.sub.1
   obtain⟨wb,hwb,rfl⟩:=hst1.rep.mem.1 hb'.sub.2.1;obtain⟨i,hi,heqi⟩:=List.mem_iff_getElem.1 (hsub1.subset hwa);obtain⟨j,hj,heqj⟩:=List.mem_iff_getElem.1 (hsub1.subset hwb);have hwa_nth:sfcNthW av i=wa:=by rw[sfcNthW_eq_getD,lGD,lGE hi];exact heqi
   have hwb_nth:sfcNthW av j=wb:=by rw[sfcNthW_eq_getD,lGD,lGE hj];exact heqj
   have hij:i≠j:=fun e=>hb'.1 (by rw[← hwa_nth,← hwb_nth,e]);simp only[mSymFull,lAE,lMR,bOT,nBE,lAN]at hM
   rcases hM i hi j hj with heq|⟨p,hpM,hpb|hpb⟩
   · exact absurd heq hij
   · rw[hwa_nth,hwb_nth]at hpb
     exact elim_bi hk0 hst1 hcod1 hlen1 hl hSW hb' hl1 hpb (htop1 p hpM)
   · rw[(hA2 i hi).2.2,(hA2 j hj).2.2,hwa_nth,hwb_nth]at hpb
     have hb2:Bi Z0 d (mapS wa.s) (mapS wb.s) (S.image mapS) (S1.image mapS):=by
       obtain⟨hne,U,e1,e2,_⟩:=hb';exact⟨fun e=>hne (mapS_inj e),U.image mapS,by rw[e1,Finset.image_insert,Finset.image_insert],
         by rw[e2,Finset.image_insert,mapS_op],al0 _ _ _⟩
     have hl1':Live Z0 (mz Z) (tz Z) k0 t (S1.image mapS):=by
       have:=hl1.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at this
     exact elim_bi hk0 hst2 hcod2 hlen2 hl2 hSW2 hb2 hl1' hpb (htop2 p hpM)
lemma imp_of_sym {Q:List (ℕ × ℕ)} {Z L:ℕ} (hp:pOk Z Q=true) (hL:L ≤ 16) (hI:∀ e ∈ Q,Imp [] e.1 e.2)
   (h01:∀ t < L,t ≤ 1->∀ k < L,∀ S:Finset ℕ,(S:Set ℕ) ⊆ WZ [] Z ->
     Live Z0 (mz Z) (tz Z) k t S->(∀ q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)))->False)
   (h2:∀ t < L,2 ≤ t->∃ M:List (ℕ × ℕ),mFull M=true/\∀ p ∈ M,chk [] Q Z (L - 1) t p.1 p.2=false) :
   Imp [] Z L:=by
 intro q hq hsol
 classical
 have hex:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)):=⟨q,hsol⟩;have hqL:Nat.find hex < L:=lt_of_le_of_lt (Nat.find_min' hex hsol) hq;obtain⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live;have hkeq:k=Nat.find hex:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS));have hCS:C (mz Z) (S:Set ℕ) ⊆ C (mz Z) (WZ [] Z):=fun x hx=>hx.elim (fun h=>hS h) Or.inr;have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,fun q' hq' hs=>Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩;simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;obtain⟨⟨hp0,hp1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hbd:∀ x ∈ S,x&&&mz Z=x:=fun x hx=>by
   rcases hS hx with ⟨w,_,rfl⟩|h
   · rw[Nat.and_assoc,Nat.and_self]
   · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd;have hSW:(S:Set ℕ) ⊆ WZ [] Z:=fun x hx=>by
   rcases hS hx with h|h;exact h
   simp at h;rcases h with rfl|rfl;exact absurd hx h0;exact absurd hx h1
 have htk:=hm.size.2
 by_cases ht1:t ≤ 1
 · exact h01 t (by omega) ht1 k (by omega) S hSW hl (fun j hj hs=>Nat.find_min hex (by omega) hs)
 · obtain⟨M,hMf,hchk⟩:=h2 t (by omega) (by omega)
   have hproj:∀ e ∈ Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=fun e he=>by
     obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
   have hno:∀ e ∈ Q,∀ q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):=fun e he q hq hs=>by
     have h3:=(hproj e he).1;rw[tz_sub h3]at hs;exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
   obtain⟨a1,a2,a3⟩:=avl_spec (PZ Q) (mz Z) (rawL []);set v:=(avl (PZ Q) (mz Z) (rawL [])).filter (fun w=>decide (w.s ∈ S)) with hv;have hsub:v.Sublist (avl (PZ Q) (mz Z) (rawL [])):=List.filter_sublist;have hnd:(v.map W.s).Nodup:=by
     rw[List.Nodup,List.pairwise_map];exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
   have hrep:Rep v S:=by
     refine⟨hnd,Finset.ext fun x=>?_⟩
     rw[lMT,lMM]
     constructor
     · rintro⟨w,hw,rfl⟩;rw[hv,lMF]at hw;simpa using hw.2
     · intro hx;obtain⟨w,hw,rfl⟩:=hSW hx
       obtain⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx));exact⟨w',by rw[hv,lMF];exact⟨hw',by simpa[e] using hx⟩,e⟩
   have hwok:∀ w ∈ v,WOk (PZ Q) w:=fun w hw=>by obtain⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _
   have hcod:∀ w ∈ v,w.r=RZ [] Z w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos ⟨x,hx,rfl⟩]
   have hgood:∀ w ∈ v,Good (lz Z) w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wire_good (rawL_sub (by simp) hx) Z
   have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
   have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1) ∈ Q:=fun j hj=>by
     rw[hPlen]at hj;simp[PZ,lGD,List.getElem?_map,lGE hj]
   have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
     refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
     · obtain⟨e1,e2⟩:=hPget j hj;have h3:=hproj _ e2;rw[e1,tz_sub h3.1];exact h3
     · rw[pL_pk,lLM,hPlen];refine pk_congr fun j hj=>?_
       rw[lGD,List.getElem?_map,lGE hj];rfl
   have hcl:Cl (PZ Q) (tz Z) (L - 1) (fun j=>L - 1 - (Q.getD j (0,L - 1)).2) S:=by
     intro j hj q hq;change q+(L - 1 - (Q.getD j (0,L - 1)).2) < L - 1 at hq;obtain⟨e1,e2⟩:=hPget j hj;rw[e1];exact hno _ e2 q (by omega)
   have hle:=cnt_le X hrep hwok hcl hm (by omega);have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v S:=by
     refine⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,?_⟩
     rw[sumc_eq hwok,pk16,pk_sub];intro j hj;have:=hle j hj;omega
   have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v).testBit i=true:=by
     intro i hli;right;rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hrep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,pos_eq,hs];rfl⟩
   have hsz:=hm.size.1;have hcard:=hrep.card;have hble:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by change v.length ≤ L - 1+1 - t;omega);have hhas:hasP (pwr [] Z) v=true:=hasP_ok (Or.inl rfl);have all:∀ p ∈ M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v=false:=by
     intro p hpM;have h2':=hchk p hpM;simp only[chk,frc_eq,st_eq]at h2';have h3:=anySub_false (by simp) h2' v hsub hcov;simp only[startv,bR,hhas,hble,Bool.cond_true]at h3;exact child_sound X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
   refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod (by omega) hl ?_
   intro q' hq' hs;rw[RZ_set]at hs
   refine Nat.find_min hex (show q' < Nat.find hex by omega) (hs.mono le_rfl ?_)
   rintro x ((hx|hx)|hx)
   · exact Or.inl hx
   · exact Or.inl (hSW hx)
   · exact Or.inr hx
end
end sfc_core
namespace BinarySearch
section sfc_bin
lemma StOk_mapS {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z k t z1 z2:ℕ} {v1 v2:List W} {S2:Finset ℕ}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hf:∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\z1=pk Q.length f/\z2=pk Q.length (fun j=>f (qp.getD j j)))
   (hv:v2.Perm (v1.map (permW qp)))
   (hw1:∀ w ∈ v1,WOk (PZ Q) w)
   (hs2:StOk (PZ Q) (tz Z) (lz Z) k t z2 v2 S2) :
   StOk (PZ Q) (tz Z) (lz Z) k t z1 v1 (S2.image mapS):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 obtain⟨f,hflt,hz1,hz2⟩:=hf;have hv_s:(v2.map W.s).Perm ((v1.map W.s).map mapS):=by
   have:=hv.map W.s;simpa only[List.map_map,Function.comp_def,permW] using this
 have hrep1:Rep v1 (S2.image mapS):=by
   refine⟨?_,?_⟩
   · exact List.Nodup.of_map mapS (hv_s.nodup_iff.1 hs2.rep.1)
   · ext x
     simp only[lMT,fMI,lMM]
     constructor
     · rintro⟨w,hw,rfl⟩
       refine⟨mapS w.s,?_,mapS_invol w.s⟩
       rw[← hs2.rep.2,lMT];exact hv_s.mem_iff.2 (lMM.2 ⟨w.s,lMM.2 ⟨w,hw,rfl⟩,rfl⟩)
     · rintro⟨y,hy,rfl⟩
       rw[← hs2.rep.2,lMT]at hy;obtain⟨s,hs,hsy⟩:=lMM.1 (hv_s.mem_iff.1 hy);obtain⟨w,hw,rfl⟩:=lMM.1 hs;exact⟨w,hw,by rw[← hsy,mapS_invol]⟩
 have hgood1:∀ w ∈ v1,Good (lz Z) w.s:=fun w hw =>
   mapS_Good hZ (hs2.good (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩)))
 obtain⟨b2,hb2le,hcl2,hzb2⟩:=hs2.bud;rw[hlenP]at hzb2;have hb2lt:∀ j < Q.length,16+b2 j - cnt v2 j < 32:=fun j hj=>by
   have:=hb2le j (by rw[hlenP];exact hj);omega
 have hf_eq:∀ j < Q.length,f (qp.getD j j)=16+b2 j - cnt v2 j :=
   pk_inj (fun j hj=>hflt _ (hqp j hj).1) hb2lt (hz2.symm.trans hzb2)
 have hcnt:∀ j < Q.length,cnt v2 (qp.getD j j)=cnt v1 j:=fun j hj=>by
   rw[cnt_perm hv,cnt_permW (by rw[hlen];exact (hqp j hj).1),(hqp j hj).2.1]
 refine⟨hrep1,hw1,hgood1,fun j=>b2 (qp.getD j j),?_,?_,?_⟩
 · intro j hj;rw[hlenP]at hj;exact hb2le _ (by rw[hlenP];exact (hqp j hj).1)
 · intro j hj q u hu hq hst
   rw[hlenP]at hj;obtain⟨h2lt,_,h2z,_⟩:=hqp j hj;have hP2:=PZ_getD Q h2lt;have hPj:=PZ_getD Q hj;have hst':=hst.mapS;rw[hPj,mapS_and,mapS_tz,hZ,mapS_mz,← h2z,← hP2]at hst'
   refine hcl2 (qp.getD j j) (by rw[hlenP];exact h2lt) q u hu hq (hst'.widen ?_)
   rintro _ ⟨x,hx|hx,rfl⟩
   · rcases hx with ⟨y,hy,rfl⟩
     rcases fMI.1 hy with ⟨y2,hy2,rfl⟩
     exact Or.inl ⟨y2,hy2,by simp only[hPj,hP2,h2z,mapS_and,mapS_invol,mapS_mz]⟩
   · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hx
     rcases hx with rfl|rfl
     · exact Or.inr (by simp[mapS_zero])
     · exact Or.inr (Or.inr (by simp only[hPj,hP2,mapS_mz,← h2z,Set.mem_singleton_iff]))
 · rw[hlenP,hz1]
   refine pk_congr fun j hj=>?_
   have h1:=hf_eq (qp.getD j j) (hqp j hj).1;rw[(hqp j hj).2.1,hcnt j hj]at h1;exact h1
noncomputable section
def sfcLook (L:SfcT) (l m g:ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih=>sfcW L 0 fun k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def sfcLook1 (L:SfcT) (l m g K:ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih=>sfcW L 1 fun k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (mv (sfcLook L l m g K) l m g k t z v y) true
       (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
def sfcOk (Q:List (ℕ × ℕ)) (Z:ℕ) (e:SfcE):Prop :=
 (e.1=0->∀ S:Finset ℕ,StOk (PZ Q) (tz Z) (lz Z) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 S ->
   Cod (RZ [] Z) e.2.2.2.2->∀ k' ≤ e.2.1,¬ Min (RZ [] Z) (mz Z) (tz Z) k' e.2.2.1 S) /\
 (e.1=1->∀ S:Finset ℕ,StOk (PZ Q) (tz Z) (lz Z) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 S ->
   (∀ w ∈ e.2.2.2.2,w.r=RZ [] Z w.s)->∀ k' ≤ e.2.1,Live Z0 (mz Z) (tz Z) k' e.2.2.1 S ->
   (∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S:Set ℕ))))->False)
def sfcTV (Q:List (ℕ × ℕ)) (Z:ℕ) (L:SfcT):Prop :=
 ∀ T ∈ L,∀ B ∈ T,∀ e ∈ B,sfcOk Q Z e
lemma sfcOk_mirror {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ} {e1 e2:SfcE}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (ha:e2.1=e1.1) (hk:e2.2.1=e1.2.1) (ht:e2.2.2.1=e1.2.2.1)
   (hf:∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\e1.2.2.2.1=pk Q.length f/\e2.2.2.2.1=pk Q.length (fun j=>f (qp.getD j j)))
   (hv:e2.2.2.2.2.Perm (e1.2.2.2.2.map (permW qp)))
   (hw1:∀ w ∈ e1.2.2.2.2,WOk (PZ Q) w)
   (h1:sfcOk Q Z e1):sfcOk Q Z e2:=by
 have hRZ_eq:∀ x,RZ [] Z (mapS x)=RZ [] Z x:=mapS_RZ hZ;have hAl_eq:∀ d a b,Al (RZ [] Z) d a b->Al (RZ [] Z) d (mapS a) (mapS b):=fun d a b hal=>by
   unfold Al at hal ⊢;rwa[hRZ_eq,hRZ_eq]
 constructor
 · intro he2 S2 hs2 hcod2 k' hk' hm2
   rw[ha]at he2;rw[hk]at hk' hs2;rw[ht]at hm2 hs2;have hs1:=StOk_mapS hZ hQ hf hv hw1 hs2;have hcod1:Cod (RZ [] Z) e1.2.2.2.2:=fun w hw=>by
     have h2:=hcod2 (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩));simpa only[permW,hRZ_eq] using h2
   have hm1:Min (RZ [] Z) (mz Z) (tz Z) k' e1.2.2.1 (S2.image mapS):=by
     refine⟨?_,fun q hq hs=>?_⟩
     · have hl:=hm2.1.mapS hAl_eq;rwa[mapS_mz,mapS_tz,hZ]at hl
     · have hs':=hs.mapS;rw[mapS_mz,mapS_tz,hZ]at hs'
       refine hm2.2 q hq (hs'.mono le_rfl ?_)
       rintro _ ⟨y,hy|hy,rfl⟩
       · obtain⟨z,hz,rfl⟩:=fMI.1 hy;exact Or.inl (by rwa[mapS_invol])
       · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
         rcases hy with rfl|rfl
         · exact Or.inr (by simp[mapS_zero])
         · exact Or.inr (by simp[mapS_mz,hZ])
   exact h1.1 he2 (S2.image mapS) hs1 hcod1 k' hk' hm1
 · intro he2 S2 hs2 hcod2 k' hk' hl2 hmW2
   rw[ha]at he2;rw[hk]at hk' hs2;rw[ht]at hl2 hs2;have hs1:=StOk_mapS hZ hQ hf hv hw1 hs2;have hcod1:∀ w ∈ e1.2.2.2.2,w.r=RZ [] Z w.s:=fun w hw=>by
     have h2:=hcod2 (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩));simpa only[permW,hRZ_eq] using h2
   have hl1:Live Z0 (mz Z) (tz Z) k' e1.2.2.1 (S2.image mapS):=by
     have hl:=hl2.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at hl
   have hmW1:∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ ((S2.image mapS:Finset ℕ):Set ℕ))):=by
     intro q hq hs;have hs':=hs.mapS;rw[mapS_mz,mapS_tz,hZ]at hs'
     refine hmW2 q hq (hs'.mono le_rfl ?_)
     rintro _ ⟨y,(hy|hy)|hy,rfl⟩
     · have:=mapS_WZ Z hy;rw[hZ]at this;exact Or.inl (Or.inl this)
     · obtain⟨z,hz,rfl⟩:=fMI.1 hy;exact Or.inl (Or.inr (by rwa[mapS_invol]))
     · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
       rcases hy with rfl|rfl
       · exact Or.inr (by simp[mapS_zero])
       · exact Or.inr (by simp[mapS_mz,hZ])
   exact h1.2 he2 (S2.image mapS) hs1 hcod1 k' hk' hl1 hmW1
lemma sfcLook_sound {Q:List (ℕ × ℕ)} {Z:ℕ} {L:SfcT}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z)) (hT:sfcTV Q Z L) :
   ∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
     sfcLook L (lz Z) (mz Z) (pL (Q.map fun _=>16)) fuel k t z v=false ->
     StOk (PZ Q) (tz Z) (lz Z) k t z v S->Cod (RZ [] Z) v->∀ k' ≤ k,¬ Min (RZ [] Z) (mz Z) (tz Z) k' t S:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;exact Bool.noConfusion h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hm;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (tst (pos t) (lz Z) (Nat.sub (Nat.succ k) t) v (fun y=>mv (sfcLook L (lz Z) (mz Z) (pL (Q.map fun _=>16)) fuel) (lz Z) (mz Z) (pL (Q.map fun _=>16)) k t z v y)) true (Nat.ble v.length 1))
     false (st (sfcKey k z) fun key=>sfcHit (sfcGet (sfcGetT L (Nat.div key 16)) (Nat.mod key 16)) 0 k t z v):Bool)=false at h
   rw[st_eq]at h
   cases hh:sfcHit (sfcGet (sfcGetT L (Nat.div (sfcKey k z) 16)) (Nat.mod (sfcKey k z) 16)) 0 k t z v with
   | true =>
     obtain⟨B,hB,he⟩:=sfcGet_mem _ _ _ (sfcHit_sound hh);obtain⟨T,hT1,hB1⟩:=sfcGetT_mem _ _ _ hB;exact (hT T hT1 B hB1 _ he).1 rfl S hs hcod k' hk hm
   | false =>
     rw[hh]at h;dsimp only at h;rw[bR,pos_eq]at h
     cases h0:Nat.ble v.length 1 with
     | true=>rw[h0]at h;simp at h
     | false =>
       rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
       obtain⟨y,hFy,hyk⟩:=tst_sound X hs hm hk;have hy:=(hFy _).symm.trans h;beta_reduce at hy;exact mv_sound X (RZ_R [] Z) ih hs hcod hlen hy k' hk hm hyk
lemma sfcLook1_sound {Q:List (ℕ × ℕ)} {Z K:ℕ} {L:SfcT}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z)) (hT:sfcTV Q Z L) :
   ∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
     sfcLook1 L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K fuel k t z v=false ->
     StOk (PZ Q) (tz Z) (lz Z) k t z v S->(∀ w ∈ v,w.r=RZ [] Z w.s) ->
     ∀ k' ≤ k,Live Z0 (mz Z) (tz Z) k' t S ->
     (∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S:Set ℕ))))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;exact Bool.noConfusion h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hl hmW;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (tst (pos t) (lz Z) (Nat.sub (Nat.succ k) t) v (fun y =>
       Bool.rec (motive:=fun _=>Bool) (mv (sfcLook L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K) (lz Z) (mz Z) (pL (Q.map fun _=>16)) k t z v y) true
         (node (sfcLook1 L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K fuel (Nat.sub k 1) t) (pos t) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1))
     false (st (sfcKey k z) fun key=>sfcHit (sfcGet (sfcGetT L (Nat.div key 16)) (Nat.mod key 16)) 1 k t z v):Bool)=false at h
   rw[st_eq]at h
   cases hh:sfcHit (sfcGet (sfcGetT L (Nat.div (sfcKey k z) 16)) (Nat.mod (sfcKey k z) 16)) 1 k t z v with
   | true =>
     obtain⟨B,hB,he⟩:=sfcGet_mem _ _ _ (sfcHit_sound hh);obtain⟨T,hT1,hB1⟩:=sfcGetT_mem _ _ _ hB;exact (hT T hT1 B hB1 _ he).2 rfl S hs hcod k' hk hl hmW
   | false =>
     rw[hh]at h;dsimp only at h;rw[bR,pos_eq]at h
     cases h0:Nat.ble v.length 1 with
     | true=>rw[h0]at h;simp at h
     | false =>
       rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
       have hmin:Min Z0 (mz Z) (tz Z) k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have hy:=(hFy _).symm.trans h;beta_reduce at hy;obtain⟨hy1,hy2⟩:=or_false' X hy;have hmW':∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x|RZ [] Z x≠0} ∪ (S:Set ℕ))):=by rwa[RZ_set]
       rcases front (RZ_R2 [] Z) hl hmW' with hlR|⟨k0,d,a,b,S1,rfl,ha',hb',hb,hl1⟩
       · exact mv_sound X (RZ_R [] Z) (sfcLook_sound X hT K) hs (fun w hw=>Or.inr (hcod w hw)) hlen hy2 k' hk ⟨hlR,hmin.2⟩ (hyk.imp id fun⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
       · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
         obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨wb,hwb,rfl⟩:=hs.rep.mem.1 hb.sub.2.1;obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hs.rep.card hmin hk hb hl1 hyk) hb hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
           subst hxs;rw[hs.rep.inj ha hwa hax,hs.rep.inj hc hwb hcy];exact pairs_any hp (fs_mem (List.mem_map_of_mem hwa) (by change wa.r≠0;rw[hcod wa hwa];exact ha'))
             (fs_mem (List.mem_map_of_mem hwb) (by change wb.r≠0;rw[hcod wb hwb];exact hb')) (fun e=>hb.1 (congrArg L_meta_35038.X.s e))) hy1
         have hfr:RZ [] Z (op d wa.s wb.s)=0:=by
           by_contra hne
           refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
           have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
           rcases hx' with rfl|hx'
           · exact Or.inl (Or.inl (by rw[← RZ_set];exact hne))
           · exact Or.inl (Or.inr hx')
         refine ih _ _ _ _ _ hf hst (fun w hw=>?_) k0 (by simpa using hk) hl1 (fun q hq hs'=>?_)
         · rcases hmem w hw with ⟨e1,e2⟩|h
           · rw[e1,e2,hfr]
           · exact hcod w h
         · refine hmW (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
           rintro x ((hx|hx)|hx)
           · exact Or.inr (Or.inl (Or.inl hx))
           · have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
             rcases hx' with rfl|hx'
             · exact Or.inl rfl
             · exact Or.inr (Or.inl (Or.inr hx'))
           · exact Or.inr (Or.inr hx)
def sfcOne (L:SfcT) (l m g K:ℕ) (e:SfcE):Bool :=
 Bool.rec (motive:=fun _=>Bool) (sfcLook1 L l m g K (Nat.succ e.2.1) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)
   (sfcLook L l m g (Nat.succ e.2.1) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) (Nat.beq e.1 0)
def sfcAnyP (L:SfcT) (av:List W) (avP:List ℕ) (m g B l K:ℕ) (P:List (SfcP)):Bool :=
 List.rec (motive:=fun _=>Bool) false
   (fun p _ ih =>
     (fun r=>Bool.rec (motive:=fun _=>Bool) true
       (Bool.rec (motive:=fun _=>Bool) ih true (sfcOne L l m g K r.2.1)) r.1)
     (sfcStSym true av avP m g B p)) P
def sfcBV (Q:List (ℕ × ℕ)) (Z K t0:ℕ) (avP:List ℕ) (b:ℕ × List ℕ):Prop :=
 ∀ p ∈ sfcDec b.1 b.2,
   let r:=sfcStSym true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
              (pL (Q.map fun e=>16+(K - t0 - e.2))) p
   r.1=true->sfcOk Q Z r.2.1/\sfcOk Q Z r.2.2
lemma sfcAdd_tv {Q:List (ℕ × ℕ)} {Z K t0:ℕ} {avP:List ℕ} (P:List (SfcP)) :
   ∀ L0,sfcTV Q Z L0 ->
     (∀ p ∈ P,
       let r:=sfcStSym true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
         (pL (Q.map fun e=>16+(K - t0 - e.2))) p
       r.1=true->sfcOk Q Z r.2.1/\sfcOk Q Z r.2.2) ->
     sfcTV Q Z (sfcAdd true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - t0 - e.2))) L0 P):=by
 induction P with
 | nil=>intro L0 hL _;exact hL
 | cons p P ih =>
   intro L0 hL hP;have hp:=hP p List.mem_cons_self;have hP':=fun p' hp'=>hP p' (List.mem_cons_of_mem _ hp');change sfcTV Q Z (Bool.rec (motive:=fun _=>SfcT) _ _ (sfcStSym true _ _ _ _ _ p).1)
   cases hr:(sfcStSym true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - t0 - e.2))) p).1 with
   | false=>exact ih L0 hL hP'
   | true =>
     obtain⟨h1,h2⟩:=hp hr;exact ih _ (sfcPut2_pres h2 _ _ (sfcPut2_pres h1 _ _ hL)) hP'
lemma sfcTab_tv {Q:List (ℕ × ℕ)} {Z K t0:ℕ} {avP:List ℕ} :
   ∀ bs:List (ℕ × List ℕ),(∀ b ∈ bs,sfcBV Q Z K t0 avP b) ->
   sfcTV Q Z (sfcTab true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
     (pL (Q.map fun e=>16+(K - t0 - e.2))) bs):=by
 intro bs
 induction bs with
 | nil=>intro _;exact sfcE0_pres
 | cons b bs ih =>
   intro h;exact sfcAdd_tv (sfcDec b.1 b.2) _ (ih fun b' hb'=>h b' (List.mem_cons_of_mem _ hb')) (h b List.mem_cons_self)
def sfcAllB (bs:List (ℕ × List ℕ)) (Q:List (ℕ × ℕ)) (Z K t0:ℕ) (avP:List ℕ) (b:ℕ × List ℕ):Bool :=
 st (lz Z) fun l=>st (mz Z) fun m=>st (pL (Q.map fun _=>16)) fun g =>
 st (pL (Q.map fun e=>16+(K - t0 - e.2))) fun B =>
 frc (avl (PZ Q) m (rawL [])) fun av =>
   sfcTabF true av avP m g B bs fun L=>sfcAnyP L av avP m g B l K (sfcDec b.1 b.2)
lemma mkCtx {Q:List (ℕ × ℕ)} {Z:ℕ} (hp:pOk Z Q=true) :
   Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
 simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
 · rw[hPlen]at hj
   have he:Q.getD j (0,0) ∈ Q:=by simp[lGD,lGE hj]
   have hP:(PZ Q).getD j 0=mz (Q.getD j (0,0)).1:=by simp[PZ,lGD,List.getElem?_map,lGE hj]
   obtain⟨⟨a,b⟩,c⟩:=hp.2 _ he;have ha:=Nat.eq_of_beq_eq_true a;rw[hP,tz_sub ha];exact⟨ha,nb b,nb c⟩
 · rw[pL_pk,lLM,hPlen];refine pk_congr fun j hj=>?_
   rw[lGD,List.getElem?_map,lGE hj];rfl
lemma sfcAllB_val {bs:List (ℕ × List ℕ)} {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z K t0:ℕ} {avP:List ℕ} {b:ℕ × List ℕ}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z))
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true)
   (hK:K - t0 ≤ 15) (hBlen:(avl (PZ Q) (mz Z) (rawL [])).length ≤ 15)
   (hT:∀ b' ∈ bs,sfcBV Q Z K t0 avP b')
   (h:sfcAllB bs Q Z K t0 avP b=false):sfcBV Q Z K t0 avP b:=by
 simp only[sfcAllB,st_eq,frc_eq,sfcTabF_eq]at h;have hTV:=sfcTab_tv bs hT;have hmP:∀ j < (PZ Q).length,(PZ Q).getD j 0&&&mz Z=(PZ Q).getD j 0:=fun j hj=>(X.hP j hj).1;set L:=sfcTab true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(K - t0 - e.2))) bs
 intro p hp;dsimp only;intro hok;have hone:sfcOne L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K
     (sfcStSym true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - t0 - e.2))) p).2.1=false:=by
   generalize sfcDec b.1 b.2=P at hp h
   induction P with
   | nil=>exact absurd hp lNM
   | cons a P ih =>
     change (Bool.rec (motive:=fun _=>Bool) true
       (Bool.rec (motive:=fun _=>Bool) (sfcAnyP L _ _ _ _ _ _ _ P) true
         (sfcOne L _ _ _ _ (sfcStSym true _ _ _ _ _ a).2.1)) (sfcStSym true _ _ _ _ _ a).1:Bool)=false at h
     cases ha1:(sfcStSym true _ _ _ _ _ a).1 with
     | false=>rw[ha1]at h;exact Bool.noConfusion h
     | true =>
       rw[ha1]at h;dsimp only at h
       cases ha2:sfcOne L _ _ _ _ (sfcStSym true _ _ _ _ _ a).2.1 with
       | true=>rw[ha2]at h;exact Bool.noConfusion h
       | false =>
         rw[ha2]at h;dsimp only at h
         rcases lMC.1 hp with rfl|hp'
         · exact ha2
         · exact ih hp' h
 set r:=sfcStSym true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(K - t0 - e.2))) p
 have h1:sfcOk Q Z r.2.1:=by
   unfold sfcOne at hone
   constructor
   · intro ha0 S hs hcod k' hk' hm
     rw[ha0]at hone;exact sfcLook_sound X hTV _ _ _ _ _ S hone hs hcod k' hk' hm
   · intro ha1 S hs hcod k' hk' hl hmW
     rw[ha1]at hone;exact sfcLook1_sound X hTV _ _ _ _ _ S hone hs hcod k' hk' hl hmW
 obtain⟨e1,e2,e3,hf,hv,hw1⟩:=sfcStSym_mirror hZ hQ hA hmP hK hBlen true p hok;exact⟨h1,sfcOk_mirror hZ hQ e1 e2 e3 hf hv hw1 h1⟩
lemma sfcBn {Q:List (ℕ × ℕ)} {Z K t0:ℕ} {avP:List ℕ} :
   ∀ b ∈ ([]:List (ℕ × List ℕ)),sfcBV Q Z K t0 avP b:=fun _ h=>absurd h lNM
lemma sfcBc {Q:List (ℕ × ℕ)} {Z K t0:ℕ} {avP:List ℕ} {b:ℕ × List ℕ} {bs:List (ℕ × List ℕ)}
   (h:sfcBV Q Z K t0 avP b) (hs:∀ b' ∈ bs,sfcBV Q Z K t0 avP b') :
   ∀ b' ∈ b :: bs,sfcBV Q Z K t0 avP b':=fun b' hb'=>(lMC.1 hb').elim (fun e=>e ▸ h) (hs b')
def notsSym (allow:List ℕ) (f:ℕ->ℕ->List W->Bool) (m g e n z:ℕ) (v r:List W):Bool :=
 List.rec (motive:=fun _=>Bool) false
   (fun a _ ih=>Bool.rec (motive:=fun _=>Bool) ih true
     (Bool.rec (motive:=fun _=>Bool) false
       (st (Nat.xor a.s m) fun s=>st z fun z =>
         ins ⟨s,a.b,a.a,a.c,0⟩ v fun v =>
           Bool.rec (motive:=fun _=>Bool)
             (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))
             true
             (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))
       (allow.any (Nat.beq a.s)))) r
lemma notsSym_eq_nots (allow:List ℕ) (f:ℕ->ℕ->List W->Bool) (m g e n z:ℕ) (v r:List W) :
   notsSym allow f m g e n z v r=nots f m g e n z 0 v (r.filter (fun a=>allow.any (Nat.beq a.s))):=by
 induction r with
 | nil=>rfl
 | cons a r ih =>
   change Bool.rec (motive:=fun _=>Bool) (notsSym allow f m g e n z v r) true _=_;simp only[List.filter_cons]
   cases ha:allow.any (Nat.beq a.s) with
   | false=>simp only[ha,Bool.false_eq_true,↓reduceIte];exact ih
   | true =>
     simp only[ha,↓reduceIte];change Bool.rec (motive:=fun _=>Bool) (notsSym allow f m g e n z v r) true _ =
       Bool.rec (motive:=fun _=>Bool) (nots f m g e n z 0 v (r.filter (fun a=>allow.any (Nat.beq a.s)))) true
         (Bool.rec (motive:=fun _=>Bool) _ false (Nat.beq (Nat.succ a.s) 0))
     rw[ih];rfl
def sfcTopSym (L:SfcT) (allow:List ℕ) (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool)
   (tst (pos t) l (Nat.sub (Nat.succ k) t) v fun y =>
     Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false
         (prd t fun s=>notsSym allow (fun q z1 v1 =>
           cv (pos s) l v1 (tst (pos s) l (Nat.sub k s) v1 fun y1 =>
             node (sfcLook L l m g K (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y1) v1.length z1 v1 (pairsP q)))
           m g (Nat.sub (Nat.sub k s) y) v.length z v v) (Nat.beq ph 1))
       true
       (node (sfcLook1 L l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))
   true (Nat.ble v.length 1)
def sfcStartSym (L:SfcT) (allow:List ℕ) (l m g B K t H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
   (child (fun z r=>sfcTopSym L allow l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
   (Nat.ble v.length (Nat.sub (Nat.succ K) t))
def sfcChkB (bs:List (ℕ × List ℕ)) (Q:List (ℕ × ℕ)) (Z K t H ph:ℕ) (avP allowIdx:List ℕ):Bool :=
 st (lz Z) fun l=>st (mz Z) fun m=>st (pL (Q.map fun _=>16)) fun g =>
 st (pL (Q.map fun e=>16+(K - t - e.2))) fun B =>
 frc (avl (PZ Q) m (rawL [])) fun av =>
   sfcTabF true av avP m g B bs fun L =>
     let allow:=allowIdx.map (fun i=>(sfcNthW av i).s)
     anySub (pos t) l av 0 (fun r=>sfcStartSym L allow l m g B K t H ph r)
lemma rejectMinimum_sym {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z L k t:ℕ} {S:Finset ℕ}
   {avP allowIdx:List ℕ} {bs:List (ℕ × List ℕ)} {M:List (ℕ × ℕ)}
   (ht:t=1) (hp:pOk Z Q=true) (hL:L ≤ 16) (hk:k < L) (hZ:sigZ Z=Z)
   (hQ:qPermOk Q qp=true) (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true)
   (hI:∀ e ∈ Q,∀ q u,u ≤ t->q < e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1)))
   (hSW:(S:Set ℕ) ⊆ WZ [] Z)
   (hl:Live Z0 (mz Z) (tz Z) k t S)
   (lower:∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
   (hB:∀ b ∈ bs,sfcBV Q Z (L - 1) t avP b)
   (hMne:M≠[]) (hM:mSymFull (avl (PZ Q) (mz Z) (rawL [])) avP M=true)
   (hN:notSymFull (avl (PZ Q) (mz Z) (rawL [])) avP allowIdx M=true)
   (hchk:∀ p ∈ M,sfcChkB bs Q Z (L - 1) t p.1 p.2 avP allowIdx=false):False:=by
 classical
 simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;obtain⟨⟨hp0,hp1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hproj:∀ e ∈ Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=fun e he=>by
   obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 set av:=avl (PZ Q) (mz Z) (rawL []);set Ltab:=sfcTab true av avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(L - 1 - t - e.2))) bs
 set allow:=allowIdx.map (fun i=>(sfcNthW av i).s);have hTV:sfcTV Q Z Ltab:=sfcTab_tv bs hB;obtain⟨a1,a2,a3⟩:=avl_spec (PZ Q) (mz Z) (rawL []);have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1) ∈ Q:=fun j hj=>by
   rw[hPlen]at hj;simp[PZ,lGD,List.getElem?_map,lGE hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
   refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
   · obtain⟨e1,e2⟩:=hPget j hj;have h3:=hproj _ e2;rw[e1,tz_sub h3.1];exact h3
   · rw[pL_pk,lLM,hPlen];refine pk_congr fun j hj=>?_
     rw[lGD,List.getElem?_map,lGE hj];rfl
 have mk_setup:∀ (S':Finset ℕ),(S':Set ℕ) ⊆ WZ [] Z->Live Z0 (mz Z) (tz Z) k t S' ->
     ∃ v':List W,v'.Sublist av/\2 ≤ v'.length /\
       StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v' S' /\
       (∀ w ∈ v',w.r=RZ [] Z w.s) /\
       ∀ p ∈ M,sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
         (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v'=false:=by
   intro S' hSW' hl';have hm':Min Z0 (mz Z) (tz Z) k t S':=⟨hl',fun j hj hs=>lower j hj (hs.mono le_rfl (C_mono hSW'))⟩;have hbd':∀ x ∈ S',x&&&mz Z=x:=fun x hx=>by
     obtain⟨w,_,rfl⟩:=hSW' hx;rw[Nat.and_assoc,Nat.and_self]
   obtain⟨h0,h1⟩:=hm'.proper hT (nb hp0) (nb hp1) hbd';have hno':∀ e ∈ Q,∀ q u,u ≤ t->q < e.2+u->¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S')):=fun e he q u hu hq hs=>by
     have h3:=(hproj e he).1;rw[tz_sub h3]at hs;exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW')))
   set v':=av.filter (fun w=>decide (w.s ∈ S')) with hv';have hsub:v'.Sublist av:=List.filter_sublist;have hnd:(v'.map W.s).Nodup:=by
     rw[List.Nodup,List.pairwise_map];exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
   have hrep:Rep v' S':=by
     refine⟨hnd,Finset.ext fun x=>?_⟩
     rw[lMT,lMM]
     constructor
     · rintro⟨w,hw,rfl⟩;rw[hv',lMF]at hw;simpa using hw.2
     · intro hx;obtain⟨w,hw,rfl⟩:=hSW' hx
       obtain⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx));exact⟨w',by rw[hv',lMF];exact⟨hw',by simpa[e] using hx⟩,e⟩
   have hwok:∀ w ∈ v',WOk (PZ Q) w:=fun w hw=>by obtain⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _
   have hcod:∀ w ∈ v',w.r=RZ [] Z w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos ⟨x,hx,rfl⟩]
   have hgood:∀ w ∈ v',Good (lz Z) w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wire_good (rawL_sub (by simp) hx) Z
   have hcl:Cl (PZ Q) (tz Z) (L - 1) t (fun j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S':=by
     intro j hj q u hu hq;obtain⟨e1,e2⟩:=hPget j hj;have memj:j < Q.length:=by simpa[PZ] using hj
     have eqj:Q.getD j (0,L - 1 - t)=Q.getD j (0,L - 1):=by
       simp[lGD,lGE memj]
     change q+(L - 1 - t - (Q.getD j (0,L - 1 - t)).2)+t < L - 1+u at hq;rw[eqj]at hq;rw[e1];exact hno' _ e2 q u hu (by omega)
   have hcnt':∀ j < (PZ Q).length,cnt v' j ≤ L - 1 - t - (Q.getD j (0,L - 1 - t)).2 :=
     cnt_le X hrep hwok hcl hm' (by omega)
   have hz_eq:pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v' =
       pk (PZ Q).length (fun j=>16+(L - 1 - t - (Q.getD j (0,L - 1 - t)).2) - cnt v' j):=by
     rw[sumc_eq hwok,pk16,pk_sub];intro j hj;have:=hcnt' j hj;omega
   have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v' S' :=
     ⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,hz_eq⟩
   have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v').testBit i=true:=by
     intro i hli;right;rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli;obtain⟨w,hw,hs⟩:=hl'.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hrep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,pos_eq,hs];rfl⟩
   have htop:∀ p ∈ M,sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
       (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v'=false:=by
     intro p hpM;have hc:=hchk p hpM;simp only[sfcChkB,st_eq,frc_eq,sfcTabF_eq]at hc;have hst0:=anySub_false (by simp) hc v' hsub hcov;change (Bool.rec (motive:=fun _=>Bool) false
       (child (fun z r=>sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t z r)
         (pL (Q.map fun _=>16)) (fun h=>h v') (Nat.sub (pL (Q.map fun e=>16+(L - 1 - t - e.2))) (sumc v')))
       (Nat.ble v'.length (Nat.sub (Nat.succ (L - 1)) t)):Bool)=false at hst0
     have hble:Nat.ble v'.length (Nat.sub (Nat.succ (L - 1)) t)=true :=
       Nat.ble_eq_true_of_le (by change v'.length ≤ L - 1+1 - t;have:=hm'.size;have:=hrep.card;omega)
     rw[hble]at hst0;dsimp only at hst0;have hguard:(pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v')&&&pL (Q.map fun _=>16)=pL (Q.map fun _=>16):=by
       rw[hz_eq,X.hg];exact pk_guard fun j hj=>by have:=hcnt' j hj;omega
     unfold child at hst0;rw[st_eq]at hst0;change Bool.rec (motive:=fun _=>Bool) false _ (Nat.beq _ _)=false at hst0;have hgb:Nat.beq (Nat.land (Nat.sub (pL (Q.map fun e=>16+(L - 1 - t - e.2))) (sumc v')) (pL (Q.map fun _=>16))) (pL (Q.map fun _=>16))=true:=by
       simp only[nBE,nl];exact hguard
     rw[hgb]at hst0;exact hst0
   have hlen2:2 ≤ v'.length:=by
     obtain⟨p0,hp0⟩:=List.exists_mem_of_ne_nil M hMne;have ht0:=htop p0 hp0;unfold sfcTopSym at ht0
     cases hbl:Nat.ble v'.length 1 with
     | true=>rw[hbl]at ht0;exact Bool.noConfusion ht0
     | false=>by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at hbl;simp at hbl
   exact⟨v',hsub,hlen2,hst,hcod,htop⟩
 have elim_bi:∀ {S':Finset ℕ} {v':List W} {k0:ℕ} {d:Bool} {a b:ℕ} {S1:Finset ℕ} {p:ℕ × ℕ},
     k=k0+1 ->
     StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v' S' ->
     (∀ w ∈ v',w.r=RZ [] Z w.s)->2 ≤ v'.length ->
     Live Z0 (mz Z) (tz Z) k t S'->(S':Set ℕ) ⊆ WZ [] Z ->
     Bi Z0 d a b S' S1->Live Z0 (mz Z) (tz Z) k0 t S1 ->
     hb p.1 (a+b)=true ->
     sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
       (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v'=false->False:=by
   intro S' v' k0 d a b S1 p hk0 hst hcod hlen hl' hSW' hb' hl1 hpb htop;subst hk0;have hmW':∀ q < k0+1,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S':Set ℕ))):=fun q hq hs =>
     lower q hq (hs.mono le_rfl (C_mono (Set.union_subset Set.Subset.rfl hSW')))
   have hmin':Min Z0 (mz Z) (tz Z) (k0+1) t S':=⟨hl',fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW'))⟩;have hbl:Nat.ble v'.length 1=false:=by
     cases h:Nat.ble v'.length 1 with|false=>rfl|true=>have:=Nat.le_of_ble_eq_true h;omega
   unfold sfcTopSym at htop;rw[hbl]at htop;dsimp only at htop;rw[pos_eq]at htop;obtain⟨y,hFy,hyk⟩:=tst_sound X hst hmin' (by omega);have hy:=(hFy _).symm.trans htop;beta_reduce at hy;have hy1:=(or_false' X hy).1;obtain⟨K0,hK0⟩:∃ j,L - 1=j+1:=⟨L - 2,by omega⟩;obtain⟨wa,hwa,rfl⟩:=hst.rep.mem.1 hb'.sub.1;obtain⟨wb,hwb,rfl⟩:=hst.rep.mem.1 hb'.sub.2.1;have har:wa.r≠0:=by rw[hcod wa hwa,RZ,if_pos (hSW' hb'.sub.1)];decide
   have hbr:wb.r≠0:=by rw[hcod wb hwb,RZ,if_pos (hSW' hb'.sub.2.1)];decide
   have hstK:StOk (PZ Q) (tz Z) (lz Z) (K0+1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v' S':=by
     rw[← hK0];exact hst
   have hy1':node (sfcLook1 Ltab (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) (L - 1) K0 t) (pos' t) (lz Z) (mz Z)
       (pL (Q.map fun _=>16)) (K0+1 - t - y) v'.length (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v'
       (fun h xs=>pairsC p.1 h (fs xs))=false:=by
     rw[← hK0];simpa[show L - 1 - 1=K0 by omega] using hy1
   obtain⟨z',r,hf,hst1,hmem⟩:=node_bi X hstK hmin' (by omega) rfl rfl
     (NK.sizeB hst.rep.card hmin' (by omega) hb' hl1 (by rw[← hK0];exact hyk)) hb' hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
       subst hxs;rw[hst.rep.inj ha hwa hax,hst.rep.inj hc hwb hcy];have hpw:=pairsC_false hp;have hsym:Std.Symm (fun x y:L_meta_35038.X=>hb p.1 (x.s+y.s)=true->(h x y=false\/h y x=false)) :=
         ⟨fun x y h' e=>(h' (by rw[Nat.add_comm];exact e)).symm⟩
       exact (hpw.imp (S:=fun x y=>hb p.1 (x.s+y.s)=true->(h x y=false\/h y x=false)) fun h' e=>Or.inl (h' e)).forall
         (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwb) hbr)
         (fun e=>hb'.1 (congrArg L_meta_35038.X.s e)) hpb) hy1'
   have hfr:RZ [] Z (op d wa.s wb.s)=0:=by
     by_contra hne
     refine hmW' k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
     have hx':=hb'.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
     rcases hx' with rfl|hx'
     · exact Or.inl (Or.inl (by rw[← RZ_set];exact hne))
     · exact Or.inl (Or.inr hx')
   refine sfcLook1_sound X hTV (L - 1) K0 t z' r S1 hf hst1
     (fun w hw=>?_) k0 (by omega) hl1 (fun q hq hs'=>?_)
   · rcases hmem w hw with ⟨e1,e2⟩|h;rw[e1,e2,hfr];exact hcod w h
   · refine hmW' (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb'.sub.1)) (Or.inl (Or.inr hb'.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · have hx':=hb'.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
       rcases hx' with rfl|hx';exact Or.inl rfl;exact Or.inr (Or.inl (Or.inr hx'))
     · exact Or.inr (Or.inr hx)
 have elim_not:∀ {S':Finset ℕ} {v':List W} {k0:ℕ} {a c:ℕ} {d:Bool} {S1 S2:Finset ℕ} {p0:ℕ × ℕ},
     k=k0+2 ->
     StOk (PZ Q) (tz Z) (lz Z) (L - 1) 1 (pL (Q.map fun e=>16+(L - 1 - 1 - e.2)) - sumc v') v' S' ->
     (∀ w ∈ v',w.r=RZ [] Z w.s)->2 ≤ v'.length ->
     Min (RZ [] Z) (mz Z) (tz Z) k 1 S'->(S':Set ℕ) ⊆ WZ [] Z ->
     Un (mz Z) a S' S1->Bi (RZ [] Z) d (a^^^mz Z) c S1 S2->Live (RZ [] Z) (mz Z) (tz Z) k0 0 S2 ->
     allow.any (Nat.beq a)=true->p0.2=1 ->
     sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p0.1 p0.2 (L - 1) 1
       (pL (Q.map fun e=>16+(L - 1 - 1 - e.2)) - sumc v') v'=false->False:=by
   intro S' v' k0 a c d S1 S2 p0 hk0 hst hcod hlen hm' hSW' hu hb' hl2 hall hp02 htop;have hbl:Nat.ble v'.length 1=false:=by
     cases h:Nat.ble v'.length 1 with|false=>rfl|true=>have:=Nat.le_of_ble_eq_true h;omega
   unfold sfcTopSym at htop;rw[hbl]at htop;dsimp only at htop;rw[pos_eq]at htop;obtain⟨y,hFy,hyk⟩:=tst_sound X hst hm' (by omega);have hy:=(hFy _).symm.trans htop;beta_reduce at hy;have hy2:=(or_false' X hy).2;have hp02b:Nat.beq p0.2 1=true:=by simp[nBE,hp02]
   rw[bR,hp02b,cond_true]at hy2;change notsSym allow _ (mz Z) (pL (Q.map fun _=>16)) (L - 1 - 0 - y) v'.length _ v' v'=false at hy2;rw[notsSym_eq_nots]at hy2;have hl1:=hb'.live hl2;obtain⟨wa,hwa,rfl⟩:=hst.rep.mem.1 hu.sub.1;have hwa_f:wa ∈ v'.filter (fun w=>allow.any (Nat.beq w.s)):=lMF.2 ⟨hwa,hall⟩;obtain⟨K0,hK0⟩:∃ j,L - 1=j+2:=⟨L - 3,by omega⟩;have hstK:StOk (PZ Q) (tz Z) (lz Z) (K0+2) 1 (pL (Q.map fun e=>16+(L - 1 - 1 - e.2)) - sumc v') v' S':=by
     rw[← hK0];exact hst
   have hy2':nots (fun q z1 v1=>cv (pos 0) (lz Z) v1 (tst (pos 0) (lz Z) (K0+2 - 0) v1 fun y1 =>
       node (sfcLook Ltab (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) (K0+2 - 2) 0) (pos 0) (lz Z) (mz Z)
         (pL (Q.map fun _=>16)) (K0+2 - 1 - 0 - y1) v1.length z1 v1 (pairsP q)))
       (mz Z) (pL (Q.map fun _=>16)) (K0+2 - 0 - y) v'.length (pL (Q.map fun e=>16+(L - 1 - 1 - e.2)) - sumc v') 0 v'
       (v'.filter (fun w=>allow.any (Nat.beq w.s)))=false:=by
     rw[← hK0];exact hy2
   have hm'1:Min (RZ [] Z) (mz Z) (tz Z) (k0+2) 1 S':=by rw[← hk0];exact hm'
   have hyk1:y=0\/(y=1/\v'.length+1=K0+2/\NK (RZ [] Z) (mz Z) (tz Z) (k0+2) 1 S'):=by
     rw[← hK0,← hk0];exact hyk
   obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=K0+1) hstK hm'1 (by omega) rfl
     (NK.sizeU hst.rep.card hm'1 (by omega) hu hl1 hyk1) hu hl1 hwa (by omega) hwa_f hy2'
   have hm1:=hu.min hl1 hm'1.2;have hf1:=cv_ok X hst1 hl1 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1;beta_reduce at hf1;obtain⟨z',r,hf,hst2,hmem2⟩:=node_bi X hst1 hm1 (by omega) rfl rfl
     (NK.sizeB hst1.rep.card hm1 (by omega) hb' hl2 hy1) hb' hl2 (fun h xs hp a c ha hc hax hcy hxs=>by
       subst hxs;exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb'.1 (by rw[← hcy,← e];rfl)))) hf1
   have hcod1:Cod (RZ [] Z) r1:=fun w hw=>by
     rcases hmem1 w hw with h|h;exact Or.inl (by rw[h];rfl);exact Or.inr (hcod w h)
   have hcod2:Cod (RZ [] Z) r:=fun w hw=>by
     rcases hmem2 w hw with ⟨_,h⟩|h;exact Or.inl h;exact hcod1 w h
   exact sfcLook_sound X hTV (L - 1) K0 0 z' r S2 hf hst2 hcod2 k0 (by omega) (hb'.min hl2 hm1.2)
 have hSW2:((S.image mapS:Finset ℕ):Set ℕ) ⊆ WZ [] Z:=by
   intro x hx;obtain⟨y,hy,rfl⟩:=fMI.1 hx
   have:=mapS_WZ Z (hSW hy);rwa[hZ]at this
 have hl2:Live Z0 (mz Z) (tz Z) k t (S.image mapS):=by
   have:=hl.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at this
 obtain⟨v1,hsub1,hlen1,hst1,hcod1,htop1⟩:=mk_setup S hSW hl;obtain⟨v2,hsub2,hlen2,hst2,hcod2,htop2⟩:=mk_setup (S.image mapS) hSW2 hl2;have hmW:∀ q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x|RZ [] Z x≠0} ∪ (S:Set ℕ))):=by
   rw[RZ_set];exact fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono (Set.union_subset Set.Subset.rfl hSW)))
 obtain⟨_,hA2⟩:=avPermOk_spec hQ hA
 rcases front (RZ_R2 [] Z) hl hmW with hlR|⟨k0,d,a,b,S1,hk0,_,_,hb',hl1⟩
 · have hmR:Min (RZ [] Z) (mz Z) (tz Z) k t S:=⟨hlR,fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW))⟩
   rcases first_move k t S hmR (by rw[hst1.rep.card];exact hlen1) with
     ⟨k0,d,a,b,S1,_,hb',_⟩|⟨k0,t0,a,d,c,S1,S2,hk0,ht0,hu,hb',hl2'⟩|⟨_,t0,_,_,_,_,_,_,_,ht0,_,_,_,_,_⟩
   · have ha3:RZ [] Z a≠0:=by rw[RZ,if_pos (hSW hb'.sub.1)];decide
     have hb3:RZ [] Z b≠0:=by rw[RZ,if_pos (hSW hb'.sub.2.1)];decide
     obtain⟨_,_,_,_,hal⟩:=hb';exact RZ_R [] Z d a b ha3 hb3 hal
   · have ht00:t0=0:=by omega
     subst ht00;simp only[notSymFull,bAT,lAN,nBE,lAE,lMR,bOT]at hN;obtain⟨⟨p0,hp0M,hp02⟩,hall_i⟩:=hN;obtain⟨wa,hwa,rfl⟩:=hst1.rep.mem.1 hu.sub.1;obtain⟨i,hi,heqi⟩:=List.mem_iff_getElem.1 (hsub1.subset hwa);have hwa_nth:sfcNthW av i=wa:=by rw[sfcNthW_eq_getD,lGD,lGE hi];exact heqi
     rcases hall_i i hi with ⟨j,hj,hji⟩|⟨j,hj,hji⟩
     · have hall:allow.any (Nat.beq wa.s)=true:=lAN.2 ⟨(sfcNthW av j).s,lMM.2 ⟨j,hj,rfl⟩,by simp[nBE,← hji,hwa_nth]⟩
       exact elim_not hk0 (ht ▸ hst1) hcod1 hlen1 (ht ▸ hmR) hSW hu hb' hl2' hall hp02 (ht ▸ htop1 p0 hp0M)
     · have hall:allow.any (Nat.beq (mapS wa.s))=true:=by
         refine lAN.2 ⟨(sfcNthW av j).s,lMM.2 ⟨j,hj,rfl⟩,?_⟩
         simp only[nBE];rw[← hji,(hA2 i hi).2.2,hwa_nth];rfl
       have hAl_eq:∀ d x y,Al (RZ [] Z) d x y->Al (RZ [] Z) d (mapS x) (mapS y):=fun d x y h=>by
         unfold Al at h ⊢;rwa[mapS_RZ hZ,mapS_RZ hZ]
       have hmR2:Min (RZ [] Z) (mz Z) (tz Z) k t (S.image mapS):=by
         refine⟨?_,fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW2))⟩
         have:=hmR.1.mapS hAl_eq;rwa[mapS_mz,mapS_tz,hZ]at this
       have hu2:Un (mz Z) (mapS wa.s) (S.image mapS) (S1.image mapS):=by
         obtain⟨U,e1,e2⟩:=hu
         refine⟨U.image mapS,by rw[e1,Finset.image_insert],by rw[e2,Finset.image_insert,mapS_xor,mapS_mz,hZ]⟩
       have hb2:Bi (RZ [] Z) d (mapS wa.s^^^mz Z) (mapS c) (S1.image mapS) (S2.image mapS):=by
         obtain⟨hne,U,e1,e2,hal⟩:=hb'
         refine⟨fun e=>hne (mapS_inj (by rwa[mapS_xor,mapS_mz,hZ])),U.image mapS,?_,?_,?_⟩
         · rw[e1,Finset.image_insert,Finset.image_insert,mapS_xor,mapS_mz,hZ]
         · rw[e2,Finset.image_insert,mapS_op,mapS_xor,mapS_mz,hZ]
         · have h1:=hAl_eq d (wa.s^^^mz Z) c hal;rwa[mapS_xor,mapS_mz,hZ]at h1
       have hl2'':Live (RZ [] Z) (mz Z) (tz Z) k0 0 (S2.image mapS):=by
         have:=hl2'.mapS hAl_eq;rwa[mapS_mz,mapS_tz,hZ]at this
       exact elim_not hk0 (ht ▸ hst2) hcod2 hlen2 (ht ▸ hmR2) hSW2 hu2 hb2 hl2'' hall hp02 (ht ▸ htop2 p0 hp0M)
   · omega
 · obtain⟨wa,hwa,rfl⟩:=hst1.rep.mem.1 hb'.sub.1
   obtain⟨wb,hwb,rfl⟩:=hst1.rep.mem.1 hb'.sub.2.1;obtain⟨i,hi,heqi⟩:=List.mem_iff_getElem.1 (hsub1.subset hwa);obtain⟨j,hj,heqj⟩:=List.mem_iff_getElem.1 (hsub1.subset hwb);have hwa_nth:sfcNthW av i=wa:=by rw[sfcNthW_eq_getD,lGD,lGE hi];exact heqi
   have hwb_nth:sfcNthW av j=wb:=by rw[sfcNthW_eq_getD,lGD,lGE hj];exact heqj
   have hij:i≠j:=fun e=>hb'.1 (by rw[← hwa_nth,← hwb_nth,e]);simp only[mSymFull,lAE,lMR,bOT,nBE,lAN]at hM
   rcases hM i hi j hj with heq|⟨p,hpM,hpb|hpb⟩
   · exact absurd heq hij
   · rw[hwa_nth,hwb_nth]at hpb
     exact elim_bi hk0 hst1 hcod1 hlen1 hl hSW hb' hl1 hpb (htop1 p hpM)
   · rw[(hA2 i hi).2.2,(hA2 j hj).2.2,hwa_nth,hwb_nth]at hpb
     have hb2:Bi Z0 d (mapS wa.s) (mapS wb.s) (S.image mapS) (S1.image mapS):=by
       obtain⟨hne,U,e1,e2,_⟩:=hb';exact⟨fun e=>hne (mapS_inj e),U.image mapS,by rw[e1,Finset.image_insert,Finset.image_insert],
         by rw[e2,Finset.image_insert,mapS_op],al0 _ _ _⟩
     have hl1':Live Z0 (mz Z) (tz Z) k0 t (S1.image mapS):=by
       have:=hl1.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at this
     exact elim_bi hk0 hst2 hcod2 hlen2 hl2 hSW2 hb2 hl1' hpb (htop2 p hpM)
end
end sfc_bin
end BinarySearch
def sfcU1 (w mk:ℕ):ℕ->ℕ->List ℕ->List ℕ
 | 0,_,acc=>acc
 | n+1,x,acc=>sfcU1 w mk n (Nat.shiftRight x w) (Nat.land x mk :: acc)
def sfcU (bs:List (ℕ × ℕ × ℕ)):List ℕ :=
 bs.foldr (fun t acc=>sfcU1 t.1 (Nat.sub (Nat.shiftLeft 1 t.1) 1) t.2.1 t.2.2 acc) []
lemma imp_batch {P:List (ℕ × ℕ)} (hP:∀ e ∈ P,Imp [] e.1 e.2)
   (S:List (ℕ × ℕ)) (hS:S.all (fun e=>okE [] (pr P e.1) e)=true) :
   ∀ e ∈ S,Imp [] e.1 e.2:=fun e he =>
 imp_okE (Or.inl rfl) (lAE.1 hS e he) (fun x hx=>hP x (mF hx))
lemma grade_batch {G:List (ℕ × ℕ)} (hG:∀ e ∈ G,HasGrade 1 e)
   (S:List (ℕ × ℕ)) (hI:∀ e ∈ S,Imp [] e.1 e.2)
   (hS:S.all (fun e=>gradeTest 1 G e)=true) :
   ∀ e ∈ S,HasGrade 1 e:=fun e he =>
 checkedGrade (hI e he) (fun x hx=>by simpa[gradedRow] using hG x hx) (lAE.1 hS e he)
lemma sym_imp_batch {S T:List (ℕ × ℕ)} (hS:∀ e ∈ S,Imp [] e.1 e.2)
   (hT:T.all (fun e=>S.any (fun s=>Nat.beq s.1 e.1&&Nat.beq s.2 e.2) ||
     (Nat.blt e.1 256&&S.any (fun s=>Nat.beq s.1 (sigZ e.1)&&Nat.beq s.2 e.2)))=true) :
   ∀ e ∈ T,Imp [] e.1 e.2:=by
 intro e he;have h:=lAE.1 hT e he;simp only[bOT,bAT,lAN,nBE,nLT]at h
 rcases h with ⟨s,hs,h1,h2⟩|⟨hlt,s,hs,h1,h2⟩
 · have hi:=hS s hs;rwa[h1,h2]at hi
 · have hi:=hS s hs;rw[h1,h2]at hi
   have:=sym_imp (sigZ_lt hlt) hi;rwa[sigZ_invol hlt]at this
lemma sym_grade_batch {S T:List (ℕ × ℕ)} (hS:∀ e ∈ S,HasGrade 1 e)
   (hT:T.all (fun e=>S.any (fun s=>Nat.beq s.1 e.1&&Nat.beq s.2 e.2) ||
     (Nat.blt e.1 256&&S.any (fun s=>Nat.beq s.1 (sigZ e.1)&&Nat.beq s.2 e.2)))=true) :
   ∀ e ∈ T,HasGrade 1 e:=by
 intro e he;have h:=lAE.1 hT e he;simp only[bOT,bAT,lAN,nBE,nLT]at h
 rcases h with ⟨s,hs,h1,h2⟩|⟨hlt,s,hs,h1,h2⟩
 · have hi:=hS s hs;cases e;cases s;simp only at h1 h2;subst h1 h2;exact hi
 · have hi:=hS s hs;cases s;simp only at h1 h2;subst h1 h2
   have:=sym_grade (sigZ_lt hlt) hi;rwa[sigZ_invol hlt]at this
lemma chk_t2_batch {Q:List (ℕ × ℕ)} {Z L:ℕ}
   (h:(List.range (L - 2)).all (fun d=>chk [] Q Z (L - 1) (d+2) FF 1 == false)=true) :
   ∀ t < L,2 ≤ t->∃ M:List (ℕ × ℕ),mFull M=true/\∀ p ∈ M,chk [] Q Z (L - 1) t p.1 p.2=false:=by
 intro t ht h2;have hc:=lAE.1 h (t - 2) (lMR.2 (by omega));simp only[beq_iff_eq,show t - 2+2=t by omega]at hc
 exact⟨[(FF,1)],ffull,fun p hp=>by simp only[List.mem_singleton]at hp;subst hp;exact hc⟩
def P5:List (ℕ × ℕ):=[]
abbrev G5:=P5
lemma P5ok:∀ e ∈ P5,Imp [] e.1 e.2:=by simp [P5]
lemma G5ok:∀ e ∈ G5,HasGrade 1 e:=by simp [G5,P5]
def P3c:List (ℕ × ℕ):=[(7,7),(11,7),(14,7),(19,7),(21,7),(22,7),(25,7),(26,6),(28,7),(35,7),(37,7),(38,7),(41,7),(42,6),(44,7),(49,5),(50,6),(52,7),(56,5),(81,6),(82,7),(84,7),(88,6),(97,5),(98,7),(104,6),(112,5),(145,5),(146,7),(152,5),(176,5)]
set_option maxHeartbeats 0 in
lemma P3cok:∀ e ∈ P3c,Imp [] e.1 e.2:=imp_batch P5ok P3c (by decide +kernel)
set_option maxHeartbeats 0 in
lemma G3cok:∀ e ∈ P3c,HasGrade 1 e:=grade_batch G5ok P3c P3cok (by decide +kernel)
def P3:List (ℕ × ℕ):=[(7,7),(11,7),(13,7),(14,7),(19,7),(21,7),(22,7),(25,7),(26,6),(28,7),(35,7),(37,7),(38,7),(41,7),(42,6),(44,7),(49,5),(50,6),(52,7),(56,5),(67,7),(69,7),(70,7),(73,7),(74,7),(76,6),(81,6),(82,7),(84,7),(88,6),(97,5),(98,7),(100,7),(104,6),(112,5),(131,7),(133,7),(134,7),(137,7),(138,7),(140,6),(145,5),(146,7),(148,7),(152,5),(161,6),(162,7),(164,7),(168,6),(176,5),(193,5),(194,7),(196,6),(200,5),(208,5),(224,5)]
abbrev G3:=P3
set_option maxHeartbeats 0 in
lemma P3ok:∀ e ∈ P3,Imp [] e.1 e.2:=sym_imp_batch P3cok (by decide +kernel)
set_option maxHeartbeats 0 in
lemma G3ok:∀ e ∈ G3,HasGrade 1 e:=sym_grade_batch G3cok (by decide +kernel)
def P2a:List (ℕ × ℕ):=[(3,10),(9,10),(10,9),(17,9),(18,10),(20,10),(24,9)]
def P2b:List (ℕ × ℕ):=[(33,9),(34,9),(36,10),(40,8),(48,8),(80,9),(96,8),(144,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P2aok:∀ e ∈ P2a,Imp [] e.1 e.2:=imp_batch P3ok P2a (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P2bok:∀ e ∈ P2b,Imp [] e.1 e.2:=imp_batch P3ok P2b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G2aok:∀ e ∈ P2a,HasGrade 1 e:=grade_batch G3ok P2a P2aok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G2bok:∀ e ∈ P2b,HasGrade 1 e:=grade_batch G3ok P2b P2bok (by decide +kernel)
abbrev Q6:=pr P3 6
def avP6:List ℕ:=[4,3,2,1,0,5]
def qp6:List ℕ:=[0,1,5,4,3,2]
def alN6:List ℕ:=[0,1,2,5]
lemma hZ6:sigZ 6=6:=by decide
set_option maxHeartbeats 0 in
lemma hp6:pOk 6 Q6=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hQ6:qPermOk Q6 qp6=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hA6:avPermOk (avl (PZ Q6) (mz 6) (rawL [])) avP6=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hB6:(avl (PZ Q6) (mz 6) (rawL [])).length ≤ 15:=by decide +kernel
lemma xP6:Ctx (PZ Q6) (lz 6) (mz 6) (pL (Q6.map fun _=>16)) (tz 6):=mkCtx hp6
def b_a_0:ℕ × List ℕ:=(63,sfcU [(36,16,0x34c710111314b48111310f44111204b54910358f4811125874c510258348110258344110250344110258b4c91024c34411025434411025834c11025034811034c714111318f44111),(44,6,0x4c61074418f0ca4c74418f59258f4c98f5965875018f5925874c18f50354f4418e),(48,35,0x258a5874418f258a5474418f25924cb4c58f254a5874418f15d358b5418f250e5874818f258e5074818f25d358b4818f358e58b4418f35925874418f25d354f4418f359258b4418f355258b4418f354e5874418f358e5874418f350a5874818f358a5874818f25cf50b4818f25cb4c74418f25cf50b4418f25024c74418e255358b4818f254a50b4418e24c250b4418e358e54b4418f35965074818f155350b5418f35925474418f25464c74418e25d354b4818f354a5874818f350e58b4418f25cf50b5018f350e5874418f258f50f4418e),(56,5,0x54e54a4c74420d55250a5474420d50e50a4c74420d45450a1474820c5d65cf50b5420d),(60,4,0x155254e4c74420d254e50a4c74420d255250a4c74420d159658e5874820d)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_a_0:sfcBV (Q6) 6 10 avP6 b_a_0:=sfcAllB_val xP6 hZ6 hQ6 hA6 (by decide) hB6 (sfcBn) (by decide +kernel)
def b_a_1:ℕ × List ℕ:=(63,sfcU [(36,28,0x14c70c11110cb4811120cb44111210744111158754911159354111258744111258b4411125875011125934c111258f4c91125874c11125934c911358f44111359344111358b4811135875491134c744111350b44111350f54111358b5011135874c91135974c111358f4c111358748111358b44111358744111358b4c511),(44,2,0x50a1474818f55350b4818f),(48,18,0x250a4c74418f255250b4418f254e4c74418f154e54b4418f15525474418f259350b4818f254e5074818f354e50b4418f150e50b4418f250a5474418f35524c74418f250e4c74418f254a4c74418f258e5874818f259258b4c58f15d758b5418f25d750b5418f35965874818f)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_a_1:sfcBV (Q6) 6 10 avP6 b_a_1:=sfcAllB_val xP6 hZ6 hQ6 hA6 (by decide) hB6 (sfcBc v_a_0 (sfcBn)) (by decide +kernel)
def b_a_2:ℕ × List ℕ:=(63,sfcU [(36,21,0x214748111258f48111258b4c51125874811124c744111250b44111359748111350b54111254744111254b44111250748111250f4811124cb4c511350b48111358f54111354f44111358b54111354b48111350b50111359354111350f44111)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_a_2:sfcBV (Q6) 6 10 avP6 b_a_2:=sfcAllB_val xP6 hZ6 hQ6 hA6 (by decide) hB6 (sfcBc v_a_0 (sfcBc v_a_1 (sfcBn))) (by decide +kernel)
def bs_a:List (ℕ × List ℕ):=[b_a_0,b_a_1,b_a_2]
lemma bsOk_a:∀ b ∈ bs_a,sfcBV (Q6) 6 10 avP6 b:=sfcBc v_a_0 (sfcBc v_a_1 (sfcBc v_a_2 (sfcBn)))
def M_a:List (ℕ × ℕ):=[(0x400400001040000000000100000000411000040000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_a_0:sfcChkB bs_a (Q6) 6 10 0 0x400400001040000000000100000000411000040000 0 avP6 alN6=false:=by decide +kernel
lemma rAll_a:∀ p ∈ M_a,sfcChkB bs_a (Q6) 6 10 0 p.1 p.2 avP6 alN6=false:=fun p hp=>by simp only [M_a,List.mem_singleton] at hp;subst hp;exact r_a_0
def b_b_0:ℕ × List ℕ:=(63,sfcU [(32,9,0x5431413154b1493154f14d314c30c131503101314cb0c93144304131483081314c70c531),(36,9,0x258750131258744131258b44131258f48131258b4c53124c744131250b44131358f44131350b54131),(44,2,0x5925874c1af59258f4c9af),(48,1,0x1596587481af)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_b_0:sfcBV (Q6) 6 10 avP6 b_b_0:=sfcAllB_val xP6 hZ6 hQ6 hA6 (by decide) hB6 (sfcBn) (by decide +kernel)
def b_b_1:ℕ × List ℕ:=(63,sfcU [(36,7,0x15935413115875493125874813125874c13125934c131258f4c93125934c931)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_b_1:sfcBV (Q6) 6 10 avP6 b_b_1:=sfcAllB_val xP6 hZ6 hQ6 hA6 (by decide) hB6 (sfcBc v_b_0 (sfcBn)) (by decide +kernel)
def bs_b:List (ℕ × List ℕ):=[b_b_0,b_b_1]
lemma bsOk_b:∀ b ∈ bs_b,sfcBV (Q6) 6 10 avP6 b:=sfcBc v_b_0 (sfcBc v_b_1 (sfcBn))
def M_b:List (ℕ × ℕ):=[(0x400400001040000000000100000000411000040000,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_b_0:sfcChkB bs_b (Q6) 6 10 1 0x400400001040000000000100000000411000040000 1 avP6 alN6=false:=by decide +kernel
lemma rAll_b:∀ p ∈ M_b,sfcChkB bs_b (Q6) 6 10 1 p.1 p.2 avP6 alN6=false:=fun p hp=>by simp only [M_b,List.mem_singleton] at hp;subst hp;exact r_b_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_6:Imp [] 6 11:=by
 refine imp_of_sym (Q:=pr P3 6) (Z:=6) (L:=11) hp6 (by decide) (fun e he=>P3ok e (mF he)) (fun t _ ht1=>?_) (chk_t2_batch (by decide +kernel))
 interval_cases t
 · exact sfc_imp_t (by decide) hp6 (by decide) hZ6 hQ6 hA6 (fun e he=>P3ok e (mF he)) bsOk_a (by decide) (by decide +kernel) (Or.inl rfl) rAll_a
 · exact sfc_imp_t (by decide) hp6 (by decide) hZ6 hQ6 hA6 (fun e he=>P3ok e (mF he)) bsOk_b (by decide) (by decide +kernel) (Or.inr (by decide +kernel)) rAll_b
def b_c_0:ℕ × List ℕ:=(63,sfcU [(32,6,0x45b1013244304133483081334c70c53341b1493245b14932),(36,32,0x204b5493225874c53225834413225834813225434813224c344132250344132245b10132240580912241b14932245b14932304b54932248580912250348132258b4c93225834c13225835013225434413224c74c532340b5493224130c53230058091234074c532244181512248181512d80b5019020835013220074c532200b54932300b54932358f04133310b54133),(44,31,0xca4c7441b14c6107441b145454b149b048d8074c590593193441b158f18f441b1597197481b158b18b481b1181597541b00d180354990451803501904cb0cb541b10518034c59058b18b4c1b158f18f501b15d750f541b15d35874c9b15d758f4c1b104d80b4c5900918034c5900c181b4c5900c580f4c590091803549900c98075499010980754990011807501905518034c59049f4c7101b050354f441b0543593441b050358f441b0),(48,79,0x1596587481b1340854b149b034c4543141b1344854b149b021cd80b4c590200d80b4c590200d8074c590245454b149b03508503101b135044c30c1b125924cb4c5b1254a587441b1258e507481b13484543141b1250e587481b11592587501b115965874c1b1204181b4c590200580f549902596587501b124488074c59021d18034c5902592507481b12596547441b1258e4cb4c5b1259654b441b1259250f481b1218d80b4c590240580b54990219180354990200580f4c590241608d80190248480b54990240480b54990218980754990245a18980590241210d80190249a18580990241a18d80190200980754990240e04d8019024088074c590244e0c980590244c80350190240c8035019025cf50b481b125d354f441b1350a587481b1354e587441b1155350b541b125cb4c7441b13596507481b1255358b481b125cf50b441b1358e54b441b1354a507481b1358e547441b1358a507481b1359650f481b1254f4cb541b1359254b441b1254a50b441b02542587481b025d750b441b124c258b441b0354e587481b124c250b441b025024c7441b025464c7441b025cf4c7441b125d34c7441b1350a587441b12502587441b0358e587501b1250258b441b024c2587441b02593587481b1254a147481b1258f50f441b0),(56,32,0x50e50a4c74422f55250a5474422f45450a1474822e5415925874422e50158e58b4422e5144c21074422e5144820cb4422e5145021474822e5d65d350b4822f5db54e58b4422f5d65d350f4422f5d65cf50b5422f5db50a5875022f5da5cf54b4822f5d358a5874822f50f10e58b4422f54b14a5874822f50f10e5874422f5d758e50b4422f5d758a5874c22f5d750a5874c22f5da5cb5474822f5d754a5874c22f5d25cf4cb4c22f50354e50b4422e5d25cf4cb5022f5db4ca5875022f5d25cf4cb5422f5d25cf4cb4822f5d25cf4cb4422f5d65cb5074422f5d74ca5874c22f),(60,20,0x255250a4c74422f159658e5874822f159258a5874422f158e58a5874422f258e50a4c74422f259250a4c74422f254c54b14b4822f254b4c45031022f254e58a4c74422f159254e5874822f159258e4c74422f159650a5874422f255250a5874422f259654e4c74422f159658a4c74422f250254e4c74422e250e54a4c74422f254d50e50b4422e150e50a5474422f155258a5474422f),(68,1,0x54a54e50a4c7442ac)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_c_0:BinarySearch.sfcBV (Q6) 6 11 1 avP6 b_c_0:=BinarySearch.sfcAllB_val xP6 hZ6 hQ6 hA6 (by decide) hB6 (BinarySearch.sfcBn) (by decide +kernel)
def b_c_1:ℕ × List ℕ:=(63,sfcU [(32,2,0x54f14d3354314133),(36,10,0x20058091220418151220858091220818151234c744133350b4413335470c13330cb54133318f4413334c714133),(44,15,0x596587501b159258f4c9b15925874c1b150a147481b15d750b541b15d358b481b154b14b481b150f10f441b155350b481b150f5470c9b150f10f541b15d758f4c9b15d75874c1b14c2107441b04820cb441b0),(48,88,0x35524c7441b11592587441b1158e58b441b134c4503101b11596587441b1250e4c7441b1250a547441b11552547441b1150e50b441b135084c30c1b1350c4c30c1b13504503101b1254e587481b1258a4c7441b1258e4c7441b1258a547441b1259250b441b1250a587441b11592587481b1159658b441b1158e58b4c5b1159258f481b1310e58b441b1258f14b481b1314a587481b1310e587441b13552587441b1258b4c7101b1258a587441b1259258b4c5b1258e587481b115925874c1b1259258f4c9b1159258f4c9b1255250b441b11596587501b125925874c1b135924c7441b1358e50b441b1259358b481b1359650b441b115db58f541b135964c7441b125cf54b481b125db54b481b1350a587501b125d750f441b125d350f441b1350e587441b1350e58b441b1354a587481b125cf50b501b125d354b481b125db54f441b125d350b481b125d750b481b1354e58b441b115d74cb541b125d34cb481b125d750b4c1b125cf4cb441b115d358b4c1b115db58b4c1b1355258b441b125cb507441b115db4cb541b125cb547481b115d358b501b115d758b541b115d358b541b13592547441b115d758f441b115db58b481b125d750b541b1358e58b441b13596587481b13592587441b125d358b481b1354a5874c1b125cf4cb501b1350e587501b125d74cb4c1b125d34cb4c1b1254f4cb501b1359258b441b125d34cb501b125cf54b4c1b115db587481b1),(56,1,0x54e54a4c74422f),(60,1,0x254e50a4c74422f)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_c_1:BinarySearch.sfcBV (Q6) 6 11 1 avP6 b_c_1:=BinarySearch.sfcAllB_val xP6 hZ6 hQ6 hA6 (by decide) hB6 (BinarySearch.sfcBc v_c_0 (BinarySearch.sfcBn)) (by decide +kernel)
def b_c_2:ℕ × List ℕ:=(63,sfcU [(32,3,0x503101334cb0c9334c30c133),(36,67,0x258f48133258744133258b4c533258748133258b4413315875493315935413325934c93325874c133258750133258f4c93325934c133254744133250f48133350b5413324cb4c533314b48133310f44133358f4813321474813320cb4413310cb48133358b48133358f4413321074413314c70c133359344133310f54133354b0c13335530c13335470c933354710133358b4c533358b44133358744133359748133358b5413334cb54133358f54133358b4c13334cb4c13335874813334c71013334cb44133350b4c133350744133358f50133350f4413334cb48133354748133359348133358f4c53335974413334cb5013335934c93335934c133358f4c93335875013335874c133358754933359354133350b50133350f54133358b5013335874c93335974c133358f4c133),(48,6,0x154e54b441b1254e4c7441b1254e507481b1254a4c7441b1250a4c7441b1354e50b441b1)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_c_2:BinarySearch.sfcBV (Q6) 6 11 1 avP6 b_c_2:=BinarySearch.sfcAllB_val xP6 hZ6 hQ6 hA6 (by decide) hB6 (BinarySearch.sfcBc v_c_0 (BinarySearch.sfcBc v_c_1 (BinarySearch.sfcBn))) (by decide +kernel)
def b_c_3:ℕ × List ℕ:=(63,sfcU [(36,7,0x24c744133250b44133254b44133250748133350b48133354b48133354f44133)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_c_3:BinarySearch.sfcBV (Q6) 6 11 1 avP6 b_c_3:=BinarySearch.sfcAllB_val xP6 hZ6 hQ6 hA6 (by decide) hB6 (BinarySearch.sfcBc v_c_0 (BinarySearch.sfcBc v_c_1 (BinarySearch.sfcBc v_c_2 (BinarySearch.sfcBn)))) (by decide +kernel)
def bs_c:List (ℕ × List ℕ):=[b_c_0,b_c_1,b_c_2,b_c_3]
lemma bsOk_c:∀ b ∈ bs_c,BinarySearch.sfcBV (Q6) 6 11 1 avP6 b:=BinarySearch.sfcBc v_c_0 (BinarySearch.sfcBc v_c_1 (BinarySearch.sfcBc v_c_2 (BinarySearch.sfcBc v_c_3 (BinarySearch.sfcBn))))
def M_c:List (ℕ × ℕ):=[(0x1000000000000100000000411000000000,0),(0x400400000040000000000000000000000000040000,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_c_0:BinarySearch.sfcChkB bs_c (Q6) 6 11 1 0x1000000000000100000000411000000000 0 avP6 alN6=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_c_1:BinarySearch.sfcChkB bs_c (Q6) 6 11 1 0x400400000040000000000000000000000000040000 1 avP6 alN6=false:=by decide +kernel
lemma rAll_c:∀ p ∈ M_c,BinarySearch.sfcChkB bs_c (Q6) 6 11 1 p.1 p.2 avP6 alN6=false:=by
 intro p hp;simp only [M_c,lMC,List.not_mem_nil,or_false] at hp
 rcases hp with rfl | rfl
 · exact r_c_0
 · exact r_c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_6:HasGrade 1 (6,11):=by
 apply gradeFromFloor (t:=1) p_6 (by decide +kernel) (by decide +kernel)
 intro S sw hl
 exact BinarySearch.rejectMinimum_sym (Q:=pr G3 6) (L:=12) rfl hp6 (by decide) (by decide) hZ6 hQ6 hA6 (fun e he=>G3ok e (mF he)) sw hl p_6 bsOk_c (by decide) (by decide +kernel) (by decide +kernel) rAll_c
def P2:List (ℕ × ℕ):=[(3,10),(5,10),(6,11),(9,10),(10,9),(12,9),(17,9),(18,10),(20,10),(24,9),(33,9),(34,9),(36,10),(40,8),(48,8),(65,9),(66,10),(68,9),(72,8),(80,9),(96,8),(129,9),(130,10),(132,10),(136,9),(144,8),(160,9),(192,8)] ++ P3
abbrev G2:=P2
set_option maxHeartbeats 0 in
lemma P2ok:∀ e ∈ P2,Imp [] e.1 e.2:=by
 intro e he;rcases List.mem_append.1 he with h|h
 · exact sym_imp_batch (S:=(6,11)::(P2a++P2b)) (fun x hx=>by rcases lMC.1 hx with rfl|hx;exact p_6;rcases List.mem_append.1 hx with h1|h2;exact P2aok x h1;exact P2bok x h2) (by decide +kernel) e h
 · exact P3ok e h
set_option maxHeartbeats 0 in
lemma G2ok:∀ e ∈ G2,HasGrade 1 e:=by
 intro e he;rcases List.mem_append.1 he with h|h
 · exact sym_grade_batch (S:=(6,11)::(P2a++P2b)) (fun x hx=>by rcases lMC.1 hx with rfl|hx;exact g_6;rcases List.mem_append.1 hx with h1|h2;exact G2aok x h1;exact G2bok x h2) (by decide +kernel) e h
 · exact G3ok e h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_2:Imp [] 2 12:=imp_okE (e:=(2,12)) (Q:=pr P2 2) (Or.inl rfl) (by decide +kernel) (fun e he=>P2ok e (mF he))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_2:HasGrade 1 (2,12):=checkedGrade (before:=G2) (e:=(2,12)) p_2 (fun e he=>by simpa [gradedRow] using G2ok e he) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_8:Imp [] 8 12:=imp_okE (e:=(8,12)) (Q:=pr P2 8) (Or.inl rfl) (by decide +kernel) (fun e he=>P2ok e (mF he))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_8:HasGrade 1 (8,12):=checkedGrade (before:=G2) (e:=(8,12)) p_8 (fun e he=>by simpa [gradedRow] using G2ok e he) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_16:Imp [] 16 12:=imp_okE (e:=(16,12)) (Q:=pr P2 16) (Or.inl rfl) (by decide +kernel) (fun e he=>P2ok e (mF he))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_16:HasGrade 1 (16,12):=checkedGrade (before:=G2) (e:=(16,12)) p_16 (fun e he=>by simpa [gradedRow] using G2ok e he) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_32:Imp [] 32 11:=imp_okE (e:=(32,11)) (Q:=pr P2 32) (Or.inl rfl) (by decide +kernel) (fun e he=>P2ok e (mF he))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_32:HasGrade 1 (32,11):=checkedGrade (before:=G2) (e:=(32,11)) p_32 (fun e he=>by simpa [gradedRow] using G2ok e he) (by decide +kernel)
abbrev Q1:=pr P2 1
def avP1:List ℕ:=[5,3,2,1,6,0,4]
def qp1:List ℕ:=[1,0,2,6,5,4,3,7,9,8,23,22,24,18,17,19,27,14,13,15,26,21,11,10,12,25,20,16]
def alN1:List ℕ:=[0,1,2,4]
lemma hZ1:sigZ 1=1:=by decide
set_option maxHeartbeats 0 in
lemma hp1:pOk 1 Q1=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hQ1:qPermOk Q1 qp1=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hA1:avPermOk (avl (PZ Q1) (mz 1) (rawL [])) avP1=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hB1:(avl (PZ Q1) (mz 1) (rawL [])).length ≤ 15:=by decide +kernel
lemma xP1:Ctx (PZ Q1) (lz 1) (mz 1) (pL (Q1.map fun _=>16)) (tz 1):=mkCtx hp1
def b_d_0:ℕ × List ℕ:=(127,sfcU [(32,2,0x45f1411451f14114),(36,24,0x350b4411535034c515358b44115359304115201359114308354114354b4c51535cb4c51520074c514208354114354354114354b44115350b4851534cb4411535cb44115354b5451534835411430c714115354b58515354b4851534535911430074c514205359114341359114),(44,75,0x45f0c31459255f0c31459250358f501925035cf501925db587501935975075019349f0c31459251f0c31459259f0c3145925d358b485935435d7441926135cb485934a34c7141924c35cf501925035cf441925835d74419250354f541924c358f5019250350f5019250358f441924c354f441925875d7545925875d7485925634c7141925875975859245710b541925435d34419258754f58592583597441926035d3501926035db4419258754f4c5925475d74c592503593441925475d7485925c35db441924cb54f04192507553485924cb5cf0419254b5d7041926135931459260b58b1459260b50b145925835db501924c358f441925035d3501924c350f501924c35cf44192503553441925035d3441925435974419254b54b0c5925475974859260b50b141926035831459260f50f14592607103485924cb58f04192607587141925434830c59250b553041925435c30c5925835db4419250b5d30419260318b5019254b5970419258b5db041926075071419210b4074c592603483145924cb50f041924c350f441926074871419260f58f1459254310b50192),(48,131,0x210a5cf5099221014c354992258a5874419325965875019325cb5074419324c25d750192161b5c34c59325874c744192260f58f50192354e58b44193159354b5419325d659750192254a50b4419225934c354593250358750192254b4c74419325ca50b44192258a50b4419225074835019225d15535019225cf4c744193261358f50193258f5874419335da50750193259654b54593259350f44193261b50f50193254b4c75419325ca54b44192254250b4419215525075019325c64c744192258b4c74419325d354f54593254650b48592161b5d348593258a54b44192260f4c74419325864c74419225c25874419225c25875019225425874419225ca58b4419225cf5474419325c658744192254258b4419224c250b4419224c65075019225ca54b54592258f5c74419325c258b4419221c31034419225cb4c75019325cf50b14193261b54f5419325d750b14193260f54744193258d4c350992258a5d75099225465cf4859226075474419225cd4c35099225c14c350992254658f4859225865cf4859225c658f4859224635931419225825d75019220c34c35419225855cf5859225cd54750992258d54750992361b50f44193258254b4419235db5c34c59324c155350192250254b4419225c25975019225825cb44192261f5874419315d758314593155318b5019325024c74419225d354f4419325825c74419215d758f1459315d35831459325d34c314593261b5875019326134c74419325050c74c59235d658b44193260b5875019325d34c74419335da5875019315db58744193359254b44193261b10b5019315975875019325d355344192161b5d354593359650b44193354e5cb4419325cb5075019335965c75419335d64c74419335d650b4419326134c354593258f5c354593161b5c354593161f5c74419335525c754193354e5c74419335cf4c750193161f5d70419325975075419316175cf4419335924c744193261355344192310a58750193258359344192161f5cb50193260b54b54192258f50b5419335d254b44193161b5c30c593161b5c75419325db5c75019325435874419235925cb44193161f5c750193),(56,48,0x59250a5874421150061b5cf5021054e54a4c7442115ce5ca4c74421158e58a4c74421150e50a4c7442115d65d254b4c6115d654a5c74421159154e54b546115d65d2507502115d250a5c7442115d25ce50b486115da5d65875021159654a5874421161a61354f546115da5ca587442115d158e5cb546115d95965c7542115da58a5c7442115855d65cf486105c25d54c350a1058461354f5861060e61b58f502105c25da58744210581596587442105c25da58b442105db5d2587502115db50a5875021161b5965c7442115c15da5cb442105975ce5075021161f5d6587442115c15da5c74421061a60b5474421159758e5075021161b5ce5075021161b5d25875021161b54a5c75421165f61358b5021161a6134c75021161354e5cb546115db54a5c75421165f61754b542116025d718b5021061a61354f442116165d718b502105c161b5d34421065f5db5d344211),(60,23,0x25945965875021025905525075021024c45525075021025805965875021020415925874421025d95965874421135d959258744211161b5925c744211161e61b50b50211161660b58744211261b50a58750211258a5cb4c74421015db59258744211161b5d258744211261f50a58750211261b58e50750211261d5d358b50211159754e58744211161754a5c754211161a60b4c74421125925cb4c744211161e61b4c750211261a5d34c750211),(72,1,0x14d21085d65cf50a8e)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_d_0:sfcBV (Q1) 1 12 avP1 b_d_0:=sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (sfcBn) (by decide +kernel)
def b_d_1:ℕ × List ℕ:=(127,sfcU [(36,72,0x24c35011434c314515350744115358f14515350f14515350b14115350754115359314115358314515350b14515348314515350714115310348515358b1451535535451535975451534cb5411535871411535cb5011535975851534871411535d35451534c71411535c35491535075011534cb5011535d70c51535034851535d70411535c348515310b50115254344114359748515358f54515355348515359704115254758514350f5011535cb5451535d304115358b4851535530411534830c51535c30c51525c35011425c34411435db04115354f04115358f04115310b54115354b0c51525474c514350f0411535cf0411535474c51435cb4851534074c514258b5091424c35411425474851425034411425cb5091424130c51424c34411425835011425035011425475451425c748514258344114258748514250748514245f14114),(44,16,0x61b5cf5019361b5d35099361b54758d935d354f54593596587501936134c3585935d34c35459361354f5859361b59758d9361b5c35099361b5d3501936175c34c59361358f5859361b5c3551935525075019361b5c750193),(48,126,0x15925874419325ce4c744193258e4c74419325d718b5019325d658750193254e4c74419325d154750993250a58744193250e4c74419325d65075019315da5d750193259250b4419315ce5cb44193161f5d74419315965874419315d65c744193250a5c744193261b58f5019315525875019315494c35099325d654b4c593258e50b48593154e54b44193158e58b4419315d25c74419315d65cf4859315d25c75419325ce50b48593259654b4419325965075019325915475099335925c74419315da5cb4419315da5c744193150e50b4419325da5874419325d658f50993354e58744193161b5cf54593254a58744193258a4c744193261b50b5019325d54c35099325d250b44193260b58744193250a4c74419315d25cf4859325ca5874419325d654b4419325cb5474419325d654b5459325da58b4419335965c74419325cb4c744193258a5c74419325da5875019325d158f54593261b54b54193154e54b4c59335d54c354993154e54b5459335925874419335d658744193161b5d34419335d25874419315d65c75419315ce5cb5459325d254b4c593355258744193254a4c744193261b58b5019335d95c358d9335d25875019325d250750193158e54b54593261b59744193254a5c74419325934c74419325ca4c74419315965c75419335d958f54593350a5875019325db5d350193261b5474419335895c358d93350a5c75419316135cb54193261354f5459316175c74419325d250b48593158e5cb54593161b5c74419325db50b50193359658744193261b54f5459316175c754193361b50b54193159754f4419315975cf5019325934c75419315d358b50193159758f50193354a5c754193358e5075019335ce50750193260b4c744193260f4c354593354e5cb54593361f50b50193361358b50193261b4c75019325d34c750193261b59754993361b4c74419326134c750193260b54744193361b4c354593161b5cf4419335db5d344193361b59344193361758744193261354f4419335d75c744193359358744193261b54f44193361f4c750193),(60,2,0x21085d65cf50a1034545d65cf50a10)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_d_1:sfcBV (Q1) 1 12 avP1 b_d_1:=sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (sfcBc v_d_0 (sfcBn)) (by decide +kernel)
def b_d_2:ℕ × List ℕ:=(127,sfcU [(36,78,0x25874411535931451535874411525d750115350b5011535534411535cf5011535d75411535cf44115318b50115250b44115358f44115354f54115258f50915358f5011535d75491535db44115350b54115354f44115354b54115359744115350f4411535c35091535cb54115258b4411525875011535d74411535d75451535d34411535d74c51535d74851535d35091515d758d1535c34c515358b5011534c74411535c35451535474411535d35011535d35491535c75411534c34c515354f4c51534c75411535c74411525d75511534c354515354754915358750115254b4c515359758d15354f54515358f5851535cf5451535d348515258f4851525c75411534c75011534c35851525cb44115359754915354f5851525cf4851535c750115254b54515250b48515254b4411514c35091525c74411525cb5451525975011524c74411515c358d1515535011525075011515cf58515158f54515154750915),(44,1,0x5d65cf50993)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_d_2:sfcBV (Q1) 1 12 avP1 b_d_2:=sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (sfcBc v_d_0 (sfcBc v_d_1 (sfcBn))) (by decide +kernel)
def b_d_3:ℕ × List ℕ:=(127,sfcU [(36,1,0x25d750915)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_d_3:sfcBV (Q1) 1 12 avP1 b_d_3:=sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (sfcBc v_d_0 (sfcBc v_d_1 (sfcBc v_d_2 (sfcBn)))) (by decide +kernel)
def bs_d:List (ℕ × List ℕ):=[b_d_0,b_d_1,b_d_2,b_d_3]
lemma bsOk_d:∀ b ∈ bs_d,sfcBV (Q1) 1 12 avP1 b:=sfcBc v_d_0 (sfcBc v_d_1 (sfcBc v_d_2 (sfcBc v_d_3 (sfcBn))))
def M_d:List (ℕ × ℕ):=[(0x400000000001044000000000004004000400001400440000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_d_0:sfcChkB bs_d (Q1) 1 12 0 0x400000000001044000000000004004000400001400440000 0 avP1 alN1=false:=by decide +kernel
lemma rAll_d:∀ p ∈ M_d,sfcChkB bs_d (Q1) 1 12 0 p.1 p.2 avP1 alN1=false:=fun p hp=>by simp only [M_d,List.mem_singleton] at hp;subst hp;exact r_d_0
def b_e_0:ℕ × List ℕ:=(127,sfcU [(32,3,0x54314135443041354c70c535),(36,45,0x258b44135250b44135254b5453524c350134158f5453535d75493524c744135254b4c535254b4413525cb4413515cf5853534cb54135258f5093514c35093525474c534258f48535250b4853525074853415475093525834413425034413435d74853525cf4853535c354935358f5013525cb50934359758535258b50934254758534354f5453525c74853425474853425c35013420135913425835013425c34413424c34413425874853424c35413425434413425035013425475453435c348535350348535359314535),(44,9,0x596587501b3552507501b34518035419248d8074c59258b4c3145b361b5cf501b361b5c3551b361b5c3509b361b59758db3),(48,25,0x1592587441b315d65c7441b315965c7541b325da587501b325d6507501b315da5d7501b31596587441b315d25c7541b32596507501b31552587501b325cb507441b3159758b501b3260f503545b3161b5d3545b316175c3545b3358a507501b33552587441b325db4cb501b325d6587501b335ce587501b315975cb501b325db5cf501b3354e5c7541b315d65c7541b335525cb545b3),(56,1,0x61a61354f54231)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_e_0:sfcBV (Q1) 1 12 avP1 b_e_0:=sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (sfcBn) (by decide +kernel)
def b_e_1:ℕ × List ℕ:=(127,sfcU [(32,1,0x54714535),(36,31,0x25874413525875013525d75013525c75413525d75513525975013525c74413525075013535534413515c358d3515535013525cb5453535874413515d758d3535d744135354b5413535074413535974413535535453535d75453534cb5013535075413535cb5413535c35453535d35453535974853535cb50135358b5013535cf5013535c350935359758d35),(44,1,0x5d65cf509b3),(48,1,0x261b54f541b3)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_e_1:sfcBV (Q1) 1 12 avP1 b_e_1:=sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (sfcBc v_e_0 (sfcBn)) (by decide +kernel)
def b_e_2:ℕ × List ℕ:=(127,sfcU [(36,3,0x35d754135354f5413525d750935)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_e_2:sfcBV (Q1) 1 12 avP1 b_e_2:=sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (sfcBc v_e_0 (sfcBc v_e_1 (sfcBn))) (by decide +kernel)
def bs_e:List (ℕ × List ℕ):=[b_e_0,b_e_1,b_e_2]
lemma bsOk_e:∀ b ∈ bs_e,sfcBV (Q1) 1 12 avP1 b:=sfcBc v_e_0 (sfcBc v_e_1 (sfcBc v_e_2 (sfcBn)))
def M_e:List (ℕ × ℕ):=[(0x400000000001044000000000004004000400001400440000,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_e_0:sfcChkB bs_e (Q1) 1 12 1 0x400000000001044000000000004004000400001400440000 1 avP1 alN1=false:=by decide +kernel
lemma rAll_e:∀ p ∈ M_e,sfcChkB bs_e (Q1) 1 12 1 p.1 p.2 avP1 alN1=false:=fun p hp=>by simp only [M_e,List.mem_singleton] at hp;subst hp;exact r_e_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_1:Imp [] 1 13:=by
 refine imp_of_sym (Q:=pr P2 1) (Z:=1) (L:=13) hp1 (by decide) (fun e he=>P2ok e (mF he)) (fun t _ ht1=>?_) (chk_t2_batch (by decide +kernel))
 interval_cases t
 · exact sfc_imp_t (by decide) hp1 (by decide) hZ1 hQ1 hA1 (fun e he=>P2ok e (mF he)) bsOk_d (by decide) (by decide +kernel) (Or.inl rfl) rAll_d
 · exact sfc_imp_t (by decide) hp1 (by decide) hZ1 hQ1 hA1 (fun e he=>P2ok e (mF he)) bsOk_e (by decide) (by decide +kernel) (Or.inr (by decide +kernel)) rAll_e
def b_f_0:ℕ × List ℕ:=(127,sfcU [(32,2,0x45f1413651f14136),(36,11,0x20135913630835413634135913634535913620535913620835413620074c536d80b5419430074c536354b58537354b48537),(44,91,0x518034c5940118075419404d80b4c594041817541940818174c5941498075919414d80359194503593441b458b483145b545710b541b45435d7441b4503103485b550358f501b450b4830c5b54c35cf501b44c354f441b44c358f501b41c181754194081817541945035cf501b45475d74c5b459f0c3145b449f0c3145b4507553485b4503553441b45035d3441b4543597441b44c350f501b44c358f441b44c350f441b45835db441b410b4074c5b4613593141b4463593141b46035db441b40c580f4c5945d358b485b5613593145b460318b501b45475d7485b4563593141b450358f441b408081f141945035d3501b46074c7141b4547597485b45835db501b4583597441b44c35cf441b4587597585b46135cb485b5583183441b460b58b145b454b54b0c5b454b5d7041b450350f501b45535d70c5b460b50b141b44cb5cf041b460b50b145b44cb54f041b4603583145b45435c30c5b450b5d3041b4607587141b4607507141b4603483145b460f58f145b460f50f145b4607487141b454310b501b46035d3501b450b553041b44cb58f041b454b597041b4607103485b44cb50f041b458b5db041b45434830c5b450354f541b45875d7485b45835d7441b46034c3145b45875d7545b454310b541b450b593041b45435d3441b45498075919458754f585b458754f4c5b45c35db441b4),(48,234,0x2091803541943484543141b53504543141b5208181359194204181359194204181754194145180354194201180754194148d8074c59424518035419430088074c594200d80b5419420088074c59421cb0098059421014c3549b4204c8035419425cf4c7441b53508547145b52542587441b425c2587441b43548443041b520518034c594214f04d801943550443041b5208580b141943590443041b53548547145b5258d80b5419425c2587501b4214b0098059420818131419421cb10980594358c443041b53588443041b521018131419435084c70c5b5248d80359194258a50b441b4254a50b441b425518034c59426118034c59421cf10d8019424c25d7501b425d18034c59425918034c59425ca50b441b4254b4c7441b5254258b441b434044c70c5b424918034c59425cd80b5419420818174c594244d80b541942040813591941552507501b52503587501b4261358f501b5208081359194250d80b5419424d18034c59425934c3545b5260d80b5419425d6597501b4244d80359194254d80b5419425c98075919425ca54b441b425474c3545b525050c74c5b4254250b441b4258a54b441b414575d7541b421cf04d80194250d8035919425864c7441b42507483501b4260f58f501b425c64c7441b425874c7441b425c258b441b425ca58b441b4258f587441b5254650b485b425c6587441b425ca54b545b435044c70c5b424c250b441b424c6507501b4204d80b4c5943508443041b5200580b0c59425d1553501b425d3503485b525c980714194350c443041b5304c80354194258f507441b5250358b501b424c98075919435c54c3509b521cd8030c59425c2597501b434c8443041b5250980759194258b4c7441b516175c3485b5240d80b54194248d8074c59434088074c59435488074c59424518034c59424098075919425cd80359194344c8035419424c1553501b4260f4c7441b521c3103441b424c98071419425098071419425035c7501b42503587441b434488074c594350849f141b415835d7541b4359658f485b5208081f1419415db58f545b5258d4c3509b42463593141b425cd4c3509b4254658f485b4350e5cb441b5254980714194354c80354194258f5c7441b5340c80354194254d8035919420408130c594344849f141b425c658f485b42607547441b421c18170c59430044c70c5b420418170c5942549807591942607507501b4258d547509b425c3507441b420c34c3541b425c14c3509b425cd547509b424c35d7441b42503507441b4258a5d7509b42583507441b425d354f441b525825d7501b4100d80b5419425865cf485b430918035419435db4c7441b535cf50b501b524808135919424408135919410918034c59410518034c594258254b441b42613553485b42613553545b435db503485b535974cb541b5258b5c3485b435535c7541b524c3597441b435d358b501b5250254b441b435975c7441b525825cb441b425825c7441b435474c3545b525024c7441b4350f587501b526134c3545b5161f5d7041b5261b597041b5359254b441b525835c7441b4354e5c7441b525035c7441b426134c7441b514834cb501b425d34c7441b52503547441b42583587441b435d35c7501b52603587501b42603587441b435d650b441b5359650b441b5360f503545b5359758b441b535db4c3585b52543587441b435cf4c7501b535cf507441b535924c7441b5360f50b501b5260b54b541b435d64c7441b516175cf441b5355358b501b535975cb545b525d3553441b42613553441b42603507541b4258f50b541b535535cb501b535cf503485b535975c3485b5148354b541b4161b5d3549b526074c7541b425c318b501b435d254b441b52583593441b4358f503545b514c354f541b4258b50b541b414834cb541b435975cb441b5254f587441b5260310b501b4260350b501b435d650b485b5),(56,318,0x59250a5874423359154e54b5463354e54a4c7442335ce5ca4c74423350e50a4c74423358e58a4c7442335d65d254b4c6335d654a5c7442334c70c4543142335d250a5c7442335d65d2507502335d25ce50b486335d95965c75423359654a587442335da5ca587442335d158e5cb546335da58a5c74423361a61354f5463354714044304232581596587442325c25da587442325c25da58b442325c25d54c350a3249a14d80b442125db5d2587502334994598034421258580a5cb50a125c15da5cb4423255f480543142325c15da5c74423250c80b4c74c61250c80b5474c61255f550543142324908074c74c612452091807542124518024c354212491806507486124508034c35421261e60b587442335da5cb5474423345e1d18074421259f5045471463250d80a4c3502124d88074c34421249980258b4421258c80b5474c6124c604181b50a126188075c3442125908075435421261f5d65874423349980250b4421254f14c443042335975ce5075023360e61b58f502324d08074c354212558807543442124c604181f50a125da5cb5075023361a6134cb5023361b5965c7442335888075d74c61259f484547146324998025cb4421250c80b4074c61249980254b442125db58e5875023361b5ce587502334908074835421259758e5075023361a60b587502335188075034421261a60b50750233543140443042325d88075834421244c80b4074c61261b5965cf486335db58a587502335db50e5875023349e1cd80b442124d080b547486125965cb507502335da5cb4c75023361b5d254b5463359f5445471463250c80b4c75461261660b5075423361660b507442334118065874421260c80b5c75461261a5d35c350a335da60b587502334d080b407486125974ca50750233211807593442124598025874421240d80a50b4421260c80b547586124598024c74421261b5ce5075023361a60b5474423344d80a50b4861248d80654b4c61265f5db5c34c63344c8075cb4c6124598025c74421249080b40748612411806587502124518025c75421261b5d25875023365f61754b5423365f61358b5023358614d80b5861261a61354f4423361b54e5c754233418803547442124108034c75421261b54a5c75423361354e5cb546335475944430423254e04d803592125ca1c980750a12502091807542124ca08181b50a124c604181b54a1254a08580b5921254600580b592125d21c98075921258a14980750a126575935cb5423354a14181b50a124ca00980750a12542151807442125c21d18074421258214d80b442125ca1d180350a1254a15180350a125c21cd80b4421250a05180350a12592109807592124ca08181f50a1254a14181f50a124c604181350a124ca08181350a1254a009807592125d21cd803592125c61cd80b4861258614d80b4861261a6134c7502334c600d80b48612546151803586124c600d80b586125c21d180750212542151807502125020918075021260a1c181350a124c600d80b4c61255210d803592125ca1c181f50a1261a58f5c3546335461418175861259660b5075023350604181358e1250a08181b58e1214181a5474c6120918025474c61265f5db5d3442335db54a5c75423314581a5034421254a0098075521265f5db5c30c63354e04d8035521255210d8035521250604181b58e125921098075521265f5db5d35463354600580b552125c61c181f4861254614181f4861248604181f4861254a08580b5521255210580b5521254614181b4861254604180f5521248604181b4861254a08180f5521254604181f552125c61c181748612546141817486124860418174861254a15180354a124ca00980754a126061c1813486124860418134861245880354b4421254a08181f552125c61d1803486125461518034861255210181f5521258a14980754a125ce1c181758e1254614181b5861250a08181758e12546151803546124c604181354a1248604181b5861250604181758e125c61c1817586125c61d18034c6125ce1c580b58e12486041817586126061c1813586124860418135861250a08580b58e12486041813546125c61c580f5861250600580b58e1254614580f586124860418175461248600580f586125ce1c980758e1250a00980758e1258214d80b502125c61d1803586125c21cd80b502124860418174c6124c20c980f5021254214980f502125c61c18174c612546141817546125c21c980f502124c20c181350212091802547586126021c1813502124c20c181b5021254214181b502124c20c181f5021254214181f502125c21c181f502125c21c581744212542145817442125ce1cd80358e1250e04d80358e124588035cb4421254a14181f54a124c20c980f542124ca08181354a124ca08181f54a124c604181f54a1254a14181754a124ca08181754a124c604181754a1250a05180354a125c161b5c7442320c181a547586120818124c35021261f5ca587502334c20c1817542120918025475461245880350b4421265f5935c35463348600580f5461254614580f546124588034cb4421248604181f5461254614181f546124188035c74421214181a5035021208181a5c3502124188034c7442126025d718b502320c58125434421248600580f4c61241080758750212410807507542124108035c7542120c181a543442124188035074421244c80754b4c61240c80b5034c6120c18125474861244c80b50b4861254214980f4421245880358b442125c21c980f442125c21c181f442126021c581344212616613503486331c181258b50a1254214181f4421254214181b442125421418175421258214d80b5421265f61758b5023304d80a4c3542125c961b5c34863208e5465cf486320c181a5c34421208181a5c3442120c58165834421208181a5434421214581e503442120c58124c3442126165d718b502326015d7583146326155d7583146321c1812583502125c161b5d34423265f5935c75423308c5035cf442320c58165034421265b6075035463361f58f507542335db60f5075023361354e5cb4423365f5db5d3486330c181e5834421265f5db5c34863365f5db5c354a33),(60,119,0x25905525075023225945965875023225805965875023224c455250750232240c0918034c612241009180350a12259458b18b5023324908034c35421225da59658750233210181841f14612240e04d8035921215db50a5c754233159658a5874423315da5d650750233241e1cd80358e12240c0918035461215d658a5c744233250061b5c750232210181a1834421224ca00980f54212210181851f14612210181849f14612259058b4c31463320415925874423215925ca5874423315d258a5c744233261d5d358b5023321c98065cf50a12161b5925c74423315d450b5c30c63325d450b10b50233261f10a5875023315db10a5c75423325d959658744233159754c54714633161a6134cb54233159754e58b4423335d959258744233359450b5c30c63335d850b10b50233159754e5874423320088050c74c612161a60b50744233261b58a50750233159458b5831463320098040c74c612258a5cb4c74423235d450b10b54233161b5d258744233161660b5874423315965ca58744233161b50a5c754233161e61b10b5023321498000c74c612161d5d35c354633261a58f50354633159058b5831463315db59258744233254a48c80354212261b58e50750233254a4c88074c612214180c0c74c612204180c0c74c61221498040c74c612259350e5874423325925cb4c744233355354454314233210980449f1421225da58b50744233261a58b5074423325db5ce5875023315da5cb50744233261e5cb50744233161e60b5074423315965cb54744233161b5d258b44233261f5525874423324c644c80354212161b50e5c74423316166134cb5423325025cb5074423224c24088074c61226165cb5074423325525cb4c74423325965cb50744233250261b58750232260a58b50744232261254b4c754233261a5d34cb50233159258f50354633161658f5c35463315db5d258744233161754a5c75423335525ca58744233161a5d35c34863335d95d25c744233261b4ca50750233259350e58b4423325d75525c744233161260f50354633161a60b4c74423315975ca5875023315975ce5875023325db5ce50750233161f5525c744233161e61b4cb5023315d260f58b50233355258a5c74423315db50e58744233148350854314232259660f5074423326165cf5074423316165cf5c744233260e58b5074423315db4ca5c754233161e61b4c750233261f4ca58750233161b5c54c354a33261a5d34c750233),(68,28,0x59658f508543142b14d45044c30c3146b055e58f508543142b055058b18a507502b10918005d65cf50a905d6597508543142b0591804596587502904118045965875029059660f58a507502b161e60f58a507502b108c5855d65cf486b055808e5855cf586b0558407004547146b0518443040543142b0558443040543142b05584c70c4547146b059450b10a587502b15d65ce5cb507442b161d6135ca587502b161e61b50a587502b15da6134ca587502b14c88045634c7142904c88044a34c7142904d40c74c4543142b054065f613587502b04d85c04c30c3146b05d660e5cb507442b15965ce58b507442b1),(72,12,0x14d80c450d8074c69014180c450d8074c6902597490518543142b014d21085d65cf50ab021d18005d65cf50a9021c98045d65cf50a9014580c450d8074c690155859f500543142b020418145d65cf50a9015d85975ca507502b115405d3550543142b0359450061b5cf502b0),(92,2,0x5594d859f5085431432e00051409058461354f5872e)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_f_0:BinarySearch.sfcBV (Q1) 1 13 1 avP1 b_f_0:=BinarySearch.sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (BinarySearch.sfcBn) (by decide +kernel)
def b_f_1:ℕ × List ℕ:=(127,sfcU [(36,27,0x24c35013625034413625434413625c34413625474853624c344136258b5093625475453625074853625cb5093635435413634074c536358b14537245f14136348314537350714137354b4c53724130c536358b4853720858091635970413735530413734830c537354f0413735cb48537354b0c53725530c536),(44,13,0x61b59758db55d354f545b54518035419461b5c3551b555f0c3145b445f0c3145b44c70c7141b56175c34c5b558b583145b50918034c5940c18174c59461b5c7501b504d80b54194),(48,139,0x1592587441b515d65c7441b5259180354194200d8074c5941552587501b51596587441b5261b58f501b5254e4c7441b525d718b501b515d65c7541b52596507501b53544543141b515d7583145b5200980759194249180354194209180754194161f5d7441b5258e50b485b515965c7541b515d25c7441b5250a5c7441b515494c3509b5200d80b4c594214d80b5419415ce5cb545b52591547509b5210a5cf509b4154e54b441b52151807541942596587501b521c18174c594210d8035919415da5cb441b515da5c7441b5254a587441b521098071419420418174c59425d54c3509b5250a4c7441b5240e04d8019415d358b501b5210980759194240d8074c594261b597441b525d654b441b5161b5c34c5b5354c547145b5261b54b541b530c4543141b5161b5cf545b5261f587441b525cb4c7441b535965c7441b5258a5c7441b525cb547441b525ca587441b5161b5d3441b5158e5cb545b525d654b545b5159754f545b5161b5d3545b5254a5c7441b535d2587441b5261354f545b535525cb441b5159754f441b5161b5c7541b5161b5c7441b535d54c3549b525d250b485b5159354b541b515db4c7541b5350e58b441b5350e587441b535da587501b5261b547441b5261b4cb501b5161b5c3485b5358a587501b5261b50f501b516175cf545b5354a5c7541b525d34cb501b535d658f485b525cb4c7501b535965c7541b525534c7541b534ca5c7541b516175c7441b5260b507541b5361b4cb541b5259654b545b535965cb441b5361f553441b525db507501b535525c7441b5161b5c30c5b5161b5d3485b525d354f545b5361b593441b52617507541b515974cb501b525d35c3485b5261b597485b515db507541b5354e5cb545b525db50f501b515d3583145b52617507441b52597507541b535db5d3441b5361b507441b535965cb545b5260b547441b5260b507501b5361b10b541b515975c7501b5361b4c7441b525465cf485b435db5c34c5b535d75c7441b536174cb541b525d34c3145b515d758f145b535975c3545b535db507441b5361f507441b535935c7541b535cf507501b53617587441b53597587441b5361758b501b535935cb541b5361b503485b535db5c3549b5361f4c7501b5361f4cb501b535db5d3485b5350f507541b5),(56,14,0x50061b5cf502325da5d6587502335044c30c3146335db5ce587502335db50a5875023359f5005431423259f440543142325d3550543142325d65cb5074423359758a507502335db4ca587502335db5ca587502335d65cf50b1423350b10a5c754233),(60,13,0x34145d65cf50a32155058b18b50233261f50a58750233255058b4c314633261d6135cb50233261b50a5875023325da6134cb50233259350e5c75423325d65cb5074423325ce5cb50744233355258a58744233159660f58b5023325d755258744233),(68,1,0x9058461354f586b0)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_f_1:BinarySearch.sfcBV (Q1) 1 13 1 avP1 b_f_1:=BinarySearch.sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (BinarySearch.sfcBc v_f_0 (BinarySearch.sfcBn)) (by decide +kernel)
def b_f_2:ℕ × List ℕ:=(127,sfcU [(36,31,0x25474c53625834413625475853625c35013634835413625c74853625035013625835013625874853624c354136350b4413735034c53735474c536358b44137200580916350b1453731034853734871413735cb4c53734cb44137350b48537354b4413735cb44137354b5453735cb5453735d70413735d304137358f04137350f0413735cf04137251f14136),(44,12,0x5d34c3545b561b5c3509b56134c3585b548d8074c59461b54758db561b5d3501b561358f585b55db587501b54a34c7141b451f0c3145b45634c7141b45035cf441b4),(48,137,0x25ce4c7441b5258e4c7441b515d25c7541b525d6507501b5250a587441b521c980759194259250b441b5200580b5919421cd8035919420c18175419425da587441b5250e4c7441b520c980f5419425d654b4c5b53550547145b53594443041b5354c443041b525ce50b485b5354e58b441b525488074c59421cd80b4c594158e58b441b521418175419425da58b441b5208580b591943040543141b421d18034c59415ce5cb441b524088074c594258a4c7441b5158e54b545b5200580f4c59425d250b441b5259654b441b5258d8074c594254c80354194244c80354194354e587441b5261b58b501b5150e50b441b535925c7441b5161b5c3549b5161b5c3545b5204d8035919425d2507501b535d2587501b535d958f545b5154e54b4c5b515d25cf485b525d158f545b5254a4c7441b535d6587441b5154e54b545b525d254b4c5b535d658b441b5260b587441b5258f503545b525cf547441b525db5d3501b515db587441b535d95c358db5358e587501b5260b507441b515d35c3545b525ca4c7441b535895c358db525d35c3509b5161f5c7441b525934c7541b535d254b545b525cb507501b5261b507501b524488074c59425cf5c7441b5260b4c7541b516175c7541b525934c7441b53596587441b535d258b441b5254b4c7541b5261b10b501b516175c3545b51597587501b5359658b441b5259350f441b5240c8035419425534c7441b52613503485b5258f5c3545b5261b54f545b525db58f501b525db58b501b525db547441b5159758f501b5361358b501b515975cf501b5350e5c7441b53553587141b535904c70c5b5260f4c3545b526134c7501b5261b597545b5260b587501b5350e587501b5358e507501b534ca507501b5261b4c7501b535ce507501b5260f547441b5260b4c7441b525db4c7501b5161f5c7501b525db5c7501b5161b5cf441b525d34c7501b5261b597549b535c54c3549b52617503485b5361b4c3545b5361754b541b5314c443041b53607503545b52597503485b5241210d80194361b50f441b535d35cb501b5358f507541b535db50f441b535935c3545b53613507541b5261354f441b53593503545b53553587441b53593587441b535db5d3545b5261b54f441b535db5c3485b5),(56,15,0x61a61354f542335855d65cf4863259f4c45471463255f4405431423259f4045471463255f4c45431423255f5005431423255318a5075023359658b507442335975ca5075023358b18a507502335db10a5875023350b10a5875023308e5855cf5863265f61358750233),(60,13,0x25975085431423334545d65cf50a32359455250750233154355054314232161e61b50b50233258f50854314233259450b10b50233159754e5c75423316135ca5875023326134ca58750233260e5cb50744233161f5ca50750233161a6134c754233)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_f_2:BinarySearch.sfcBV (Q1) 1 13 1 avP1 b_f_2:=BinarySearch.sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (BinarySearch.sfcBc v_f_0 (BinarySearch.sfcBn)) (by decide +kernel)
def b_f_3:ℕ × List ℕ:=(127,sfcU [(32,1,0x44304137),(36,58,0x250b4413725d75513735d74413735931453725c74413724c744137354b54137254b44137254b4c537354f5453715c358d37354f4413735d754537359744137254b54537158f54537358f50137250b4853714c350937359758d3735d34413735cf44137350f44137358f4413735db4413734c354537358314537358f14537258f4853735871413734c34c537354f4c53735c74413735d35453734c74413735c75413735c35453735c35493735cf5453735930413735975453735d35013735034853735d35493735c34853734c358537354754937358f54537358f5853735d34853734c750137350f5013735534853735d70c53735c75013735db0413735975493730c714137),(44,12,0x596587501b5552507501b561b5cf501b5518543141b458b4c3145b54c30c3145b561b5d3509b558b18b501b5597507501b550b10b541b550b10b501b550b5c30c5b5),(48,72,0x3508543141b515da5d7501b525d6587501b5350c547145b525da587501b53550543141b5261b54f541b5258a587441b525cf507441b53592587441b53440543141b416135cb501b515d65cf485b525db5cf501b525cb507441b5358a507501b534c4543141b525d658f509b535ce587501b5261b50b501b5261354f541b5260f503545b525d7507441b5355258b441b516135cb541b5354e5c7541b535925cb441b525db4cb501b535d95cf585b53552587441b5159758b501b525db50b501b526134c7541b535da507501b5261b587501b515975cb501b5161f5cb501b5350a5c7541b5350a587501b534ca587501b53500543141b4260f587441b5260f58b501b526134cb501b51597547441b535ca507501b5310a587501b525db5cb501b535965cf485b525db10b501b525cf587441b5350e5c7541b5258b507441b526134cb541b525534c3145b535525c7541b52597507441b52518543141b4260f507441b5155318b501b5361b50b541b535525cb545b53613587501b5361f50b501b535ca587501b525cf50b141b5310a5c7541b5318a507501b5360f507541b5361b4c7541b525855cf585b425d750b141b5),(56,1,0x58461354f58632),(60,1,0x21085d65cf50a32)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_f_3:BinarySearch.sfcBV (Q1) 1 13 1 avP1 b_f_3:=BinarySearch.sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (BinarySearch.sfcBc v_f_0 (BinarySearch.sfcBc v_f_1 (BinarySearch.sfcBc v_f_2 (BinarySearch.sfcBn)))) (by decide +kernel)
def b_f_4:ℕ × List ℕ:=(127,sfcU [(32,3,0x547145374c70c53754314137),(36,48,0x25874413725d750137358744137258750137258b4413725c75413735d75413715d758d37350b5413735075413735cf50137258f50937354f5413725cb4413725975013735d75493735534413734c31453715535013725075013735074413735d74c53735cb54137350b50137318b50137358b5013735c34c53725cb5453734cb54137355354537350f14537350b1413725cf4853734c71413735c35093735875013735cb5013734c75413735474413735d748537359758537359314137310b5413734cb50137310b5013735974853735075013735c30c537),(44,2,0x5d65cf509b561354f585b5),(48,1,0x25d1547509b5)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_f_4:BinarySearch.sfcBV (Q1) 1 13 1 avP1 b_f_4:=BinarySearch.sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (BinarySearch.sfcBc v_f_0 (BinarySearch.sfcBc v_f_1 (BinarySearch.sfcBc v_f_2 (BinarySearch.sfcBc v_f_3 (BinarySearch.sfcBn))))) (by decide +kernel)
def b_f_5:ℕ × List ℕ:=(127,sfcU [(36,5,0x25d75093715cf5853715475093735d350937354f58537)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_f_5:BinarySearch.sfcBV (Q1) 1 13 1 avP1 b_f_5:=BinarySearch.sfcAllB_val xP1 hZ1 hQ1 hA1 (by decide) hB1 (BinarySearch.sfcBc v_f_0 (BinarySearch.sfcBc v_f_1 (BinarySearch.sfcBc v_f_2 (BinarySearch.sfcBc v_f_3 (BinarySearch.sfcBc v_f_4 (BinarySearch.sfcBn)))))) (by decide +kernel)
def bs_f:List (ℕ × List ℕ):=[b_f_0,b_f_1,b_f_2,b_f_3,b_f_4,b_f_5]
lemma bsOk_f:∀ b ∈ bs_f,BinarySearch.sfcBV (Q1) 1 13 1 avP1 b:=BinarySearch.sfcBc v_f_0 (BinarySearch.sfcBc v_f_1 (BinarySearch.sfcBc v_f_2 (BinarySearch.sfcBc v_f_3 (BinarySearch.sfcBc v_f_4 (BinarySearch.sfcBc v_f_5 (BinarySearch.sfcBn))))))
def M_f:List (ℕ × ℕ):=[(0x1000400000,0),(0x40000,0),(0x4000000000000004000000000000000000,0),(0x400000000001040000000000000000000000000000000000,0),(0x4000000400000400000000,0),(0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_f_0:BinarySearch.sfcChkB bs_f (Q1) 1 13 1 0x1000400000 0 avP1 alN1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_f_1:BinarySearch.sfcChkB bs_f (Q1) 1 13 1 0x40000 0 avP1 alN1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_f_2:BinarySearch.sfcChkB bs_f (Q1) 1 13 1 0x4000000000000004000000000000000000 0 avP1 alN1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_f_3:BinarySearch.sfcChkB bs_f (Q1) 1 13 1 0x400000000001040000000000000000000000000000000000 0 avP1 alN1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_f_4:BinarySearch.sfcChkB bs_f (Q1) 1 13 1 0x4000000400000400000000 0 avP1 alN1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_f_5:BinarySearch.sfcChkB bs_f (Q1) 1 13 1 0x0 1 avP1 alN1=false:=by decide +kernel
lemma rAll_f:∀ p ∈ M_f,BinarySearch.sfcChkB bs_f (Q1) 1 13 1 p.1 p.2 avP1 alN1=false:=by
 intro p hp;simp only [M_f,lMC,List.not_mem_nil,or_false] at hp
 rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
 · exact r_f_0
 · exact r_f_1
 · exact r_f_2
 · exact r_f_3
 · exact r_f_4
 · exact r_f_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_1:HasGrade 1 (1,13):=by
 apply gradeFromFloor (t:=1) p_1 (by decide +kernel) (by decide +kernel)
 intro S sw hl
 exact BinarySearch.rejectMinimum_sym (Q:=pr G2 1) (L:=14) rfl hp1 (by decide) (by decide) hZ1 hQ1 hA1 (fun e he=>G2ok e (mF he)) sw hl p_1 bsOk_f (by decide) (by decide +kernel) (by decide +kernel) rAll_f
def P1:List (ℕ × ℕ):=[(1,13),(2,12),(4,12),(8,12),(16,12),(32,11),(64,11),(128,12)] ++ P2
abbrev G1:=P1
lemma P1ok:∀ e ∈ P1,Imp [] e.1 e.2:=by
 intro e he;rcases List.mem_append.1 he with h|h
 · refine sym_imp_batch (S:=[(1,13),(2,12),(8,12),(16,12),(32,11)]) ?_ (by decide +kernel) e h
   intro x hx;simp only [lMC,lNM,or_false] at hx
   rcases hx with rfl | rfl | rfl | rfl | rfl
   · exact p_1
   · exact p_2
   · exact p_8
   · exact p_16
   · exact p_32
 · exact P2ok e h
set_option maxHeartbeats 0 in
lemma G1ok:∀ e ∈ G1,HasGrade 1 e:=by
 intro e he;rcases List.mem_append.1 he with h|h
 · refine sym_grade_batch (S:=[(1,13),(2,12),(8,12),(16,12),(32,11)]) ?_ (by decide +kernel) e h
   intro x hx;simp only [lMC,lNM,or_false] at hx
   rcases hx with rfl | rfl | rfl | rfl | rfl
   · exact g_1
   · exact g_2
   · exact g_8
   · exact g_16
   · exact g_32
 · exact G2ok e h
abbrev Q0:=pr P1 0
def avP0:List ℕ:=[5,3,2,1,6,0,4,7]
def qp0:List ℕ:=[0,2,1,3,7,6,5,4,9,8,10,11,13,12,29,31,30,32,23,25,24,26,35,18,20,19,21,34,28,14,16,15,17,33,27,22,36,38,37,39,72,71,73,74,76,75,57,56,58,59,61,60,86,88,87,89,47,46,48,49,51,50,81,83,82,84,66,68,67,69,91,41,40,42,43,45,44,77,79,78,80,62,64,63,65,90,52,54,53,55,85,70]
def alN0:List ℕ:=[0,1,2,4,7]
lemma hZ0:sigZ 0=0:=by decide
set_option maxHeartbeats 0 in
lemma hp0:pOk 0 Q0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hQ0:qPermOk Q0 qp0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hA0:avPermOk (avl (PZ Q0) (mz 0) (rawL [])) avP0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hB0:(avl (PZ Q0) (mz 0) (rawL [])).length ≤ 15:=by decide +kernel
lemma xP0:Ctx (PZ Q0) (lz 0) (mz 0) (pL (Q0.map fun _=>16)) (tz 0):=mkCtx hp0
def b_g_0:ℕ × List ℕ:=(255,sfcU [(36,3,0x34830c519310b54119208354118),(44,1,0x58754f4c596),(48,127,0x21014c35499625c74c34419625c75034419625c74834c19625c74c34c196254f4cb44197254f40b54996154359344196354f4cb54197248f40b5499625474c34419625cf50b4419725cb40748596254f44b5499620c34c35419634814c35499625074834c196254b40748596148350b5419625cb50748596250b4074c59635014c354996258f40b54996110359344196258f44b54996359358b4c197258f50b54996355358b4419734824c354196150359344196260f50b4419725cf50b5099614834cb54196260b4074859614c358f4419626074c34419635db4c34c597355250b4419726075034419626075834419625d348f50d96260b50748596260b5874859625cf54b4c197254f4cb4c19724834cb5419635c14c35499636174cb5419735d350b5019725024c744196148358b4c196260f50b54996248350b54196260f40b5499625c75434419624c358f4419625874c34419626075834c19624c358f4c196258b4074859625874835419625874c35419634ca5c74419726074c34c19635974cb5419730824c35419625cf44b5099625cf40b5099625cb54748596360f50b5419714c358f4c196258f50b4c19714c350f44196258b4c74c59624c350f4419624834cb4c196355250b4859714c354f4419635d350b4c19735db50b4c19725c258744196359758f4c19725825cb4419614834c34c59614834cb4c19624834c34c59625c258b4419636174cb4419715075d34859615435974419624c354f4419624c758f5059615035d34419615475974859615835db4419624c35c35499614c35cf4c19624c35cf4c19615835db4c19624835c34859614c35cf4419625030835419624c354f5419614c354f5419624834cb5019624c350f50196148354b5419624c358f5019614834c35059615075534859625425874419624c15535019614835cb5419624c754f4c59625464c74c19614835cb4c19624c75c754996150b55354996354f5c34859735535cb4419715035534419624c354f4c19624c35cf44196360f4cb4c19735cf4cb4c197360f58b4c19714c754f4c596),(56,65,0x5d358a4c74c21550358e50b4421455350a4c7442156135ca4c74c2155435924c7442145c75924c7442145d354e58b442150825d34c34c61455350a4c74c2155d25cf4cb442156175925c7442155d358a4c7442156135ca4c74421559659350f4c2155d25ce50b486155d35525874421461260f4cb4421561f5ca5874421561e60f58b4421554155350b5021459350e54b4421559750e5474c21560a6134c34c6145db50e5875021555254e4c74c2155974ca5474c21559758a5474c21561661350b4861561260f50b486156166134cb4c21560f58e5cb4421450159758f5021458a5934c34c61460b5ce50b442145035ce50b442145416135cb542145da5ca5874421561750a5c74421558b54e50b442145875da4c7442145415d358b442145416135cb442145db4ca587502155c15da5cb4421461f58a5c74421554159354b4c21461661358f4c21558b5da50b442146075d24c7442145465524c74c2145c25da587442144c25d354f442145435d24c7442146135925c74421459750a5474c2154c354e50b4421450159754f4c21461654f5c34861554b59650b442145da58a5c74421550261358f4421459654a587442154c261358f442144c254350f4421450254355344214),(60,109,0x15415925874421425ce58e4c744214150e50a58744215250e58a4c744215258e50e4c744214159250a58744215250e50a4c74421534c159258744214250258e4c744214254b4c65874421415d74ca58744215258d50e50b44214250e5ca4c744215258650a4c74421425ce50e4c744214110159258744214255250e4c74c215258a50a4c744214304159258744214250020348354214259250a5c74421524c02034835421414c750e58744214255150e50b44215250250e4c744214254e58a4c744215254e50e4c74421415d258a5c744215258159258744214250e54a4c744215254a50a4c74421415da50a5c744215254658e50b48614150e50a5c74421525c650a4c74421425865ce4c74421425c658e4c744214254658e4c74c21425865ca4c74421425c650a58744214155254e4c74c21525c15ce5cb4421425c658a4c74421425d258e50b48615258e54e4c74c214250254e4c74421425d258e4c74c21525ca50a4c744214359254a4c744215359254e4c744215258158e58b4421425cd58e58b4421425025ce4c74421425ca58a4c744214258654e4c744214258e54e4c74421425d75524c74421525d354e50b4421525cd50e50b44214254a50a5874421425ca50a5874421435925ce4c74421525804834cb4421425804c350f44214254250a58744214254259250b4421425ce58e4c74c214254f4ca5c754215254154e54b44214254e50e4c74c21425c158e58b4421426175924c744215260f58a4c74c21515db5924c744215359750e58744215161758e5c744215258a54a4c744214254150e50b4421415965d354f44215359550e50b4421535da50e4c74421535d258a4c74421535925ca4c744215254a59250b44214258a54250b4421425cc50358f44214258048350b44214161f5ca4c74c21525d955350b50215155350a58750215359250e4c74421515db50e58744215261f58a4c74c215355258a4c74421535d558e58b44215159754e58b44215354e50a5874421525004834cb4421425804c354f4421425404c350f4c21415d75ca5874421525c04834cb4421425c448750b4861425c048358b4421425c048350b4421425c04c358f4421425c04c350f4421425404c350f44214258050355344214),(68,11,0x58a58e50a4c74429259258e50a4c74429358659250a4c7442925ca5ce50a4c74429254a54e50a4c7442925ce58e5ca4c7442925d25ce50a4c74429354655258e4c74c29258159650a587442925c65d250a4c7442925415d25ce4c744292),(72,11,0x254c50e50a4c744292258c50e50a4c744292258c58e58a4c74429225845ce5ca4c744292258458e58a4c744292254859250a58744292254059250a58744292250054e54a4c744292254454e54a4c744292254c54e54a4c74429215d55ce5ca58744293),(92,3,0x55d45c5e11c25834431000059d55c5e11c25834431000055d45c5e020358344310)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_g_0:sfcBV (Q0) 0 14 avP0 b_g_0:=sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (sfcBn) (by decide +kernel)
def b_g_1:ℕ × List ℕ:=(255,sfcU [(36,3,0x34074c51835474c518308354118),(44,20,0x50358f4419650358f501966135cb485975035cf4419650354f54196503593441964c358f4419650350f5019650354f4c1964c358f501964c354f44196543597441964c35cf4c1964c350f441965035d344196507553485964c35cf441965835db44196503553441964c354f4c196),(48,187,0x350e5874419725074835419625d34cb4c197254f4cb54197358a4c74c197155258750197359250b44197350e58b4419725864c744196350a4c744197259350f4419725ce50b48597260f58f4419625d34cb4419725c350f4419626134cb44197350a5874419725cf50f44196350e50b4419726134cb54197259350f4c19725d350b4859725d35cb48597354e58b44197355258f4859734ca5874419725c34cb44196350e5cb44197258a50b44196350a4c74c19725d35c34859726134cb4c197261350b48597250350b50196155350b4419716135cb4c197261358f4c19735ca58744197350e5c744197254b4cb5419625c64c74419625965474c19725c350b4419615974cb5019735925c744197260f58b4419724c250b4419625d34cb50197254f4cb5019715d25cf48597250350b5419635ca4c74c197358a4c744197359750f4419735d258f4859735d35cb4c197355258b4419716135cb4419725cf4cb44197360f4cb5419734ca5474c197254358f4419635ca4c744197359350b54197250e4c74c197260f4cb4419725cb4cb4c196155350b4c197361f50f44197159750f5019735d74cb4419715d358b4419725db54b4c197260f58b4c197261750b4419725835934419616175c34859725cb50b4419635d258b4419725974cb4c197260f50f4419615525474c19725cf54f44196261f58b44197161f5cb44197350e54b44197159754f4c197254350f4419625cb4cb4419634ca58750197254b4cb44196350e5474c19716135cb4c59735524c74c19725434cb4419615da5c74419725d355344196359758f4419725c35cf44196250350b44196359650b48597260358f44196250350b4c19625d250b48597358a5c744197350a5c744197260b4cb4419625c350b5019635db50f44197350e5875019726034cb44196254f5c348597261758f4c197258358f44196260f50b4859725435cf4419625c354f44196254354f4419625c350f50196258f50f44196258350f44196260b4cb5419626034cb4c196261750b48597260350f44196260b4cb4c19634ca5c75419725cf54f4c19635d354b4c19726174cb4c19725035cb54196350a5474c197159750b50197361758f4419725035cb4c19626034c34c59625c35534419624c35534419625c34cb50196258b4cb54196260b4c34c596258b4c34c596258358f4c196260358f4c196260f58f4c19625cb54b4c19625834cb4c196358a5474c197161f5cb4c197258358b4c196254658f4859625c658744196258b50b54196258b4cb4c196155350b50197258d4c35099625ca50b4419625c658f48596259750b4c19725ca58b44196350e5c754197250358b44196259750f4c19735da4c74c197254b4cb4c196254358b4419625c35d34419635d75cb4419724c35534c196258350f4c19625035cb44196260b50b4419625db50f50197254650b4859625c35cb44196260358b4419625435cb44196254355344196260750b48596260b50b4859625db4cb50197254a50b4419625475cb48596260b58b44196254250b44196258f50f4c196260350b44196),(56,16,0x50e50a4c74421558e58a4c74421559250a587442155ce5ca4c7442156166134c34c6155d250a5c7442156175ce50b4421561358e5cb4421559258f4c34c61559354a4c74c21559758e5474c2155db50a587502155965d354f4c2155d25ce4c74c21554e54a4c74421561750a5c754215),(60,28,0x258e50a4c744215159258e4c74421525ce50a4c744215258e5ca4c744215259250a4c744215254e50a4c74421525ce58a4c744215155254e4c74421515ce5ca5874421515925ca5874421515d25ce4c744215159254a5874421525d158e58b44215159650a58744215159754e58744215255258e4c74c215158e58a5c74421525d250a4c744215258e54a4c744215259154e54b4421525d250a5874421515d754e58744215154e54a5874421525da50a5874421515da5ca4c74421525da58a4c744215259654a4c74421535d55ce5cb44215)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_g_1:sfcBV (Q0) 0 14 avP0 b_g_1:=sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (sfcBc v_g_0 (sfcBn)) (by decide +kernel)
def b_g_2:ℕ × List ℕ:=(255,sfcU [(36,36,0x34835411825834411834cb5411925cf4851924c34411834cb4411924c34c118358b44119350b4411925034411824c350118258b5091835db4c11925074851824c354118350b4851934cb4c119350b4c11925434411825474851825835011825c34c11835974851934cb5011925c34411825c748518350f4c11935cb4c119350f5011925434c11825474c51835534851935c34851935d34851935cb4411935cb4c519),(44,6,0x5525474c1975965875019759754f4c1976175c34c5975934c3505976175cf4c197),(48,83,0x159258744197258e50b48597258e4c744197250e4c74419725ce4c744197158e58b44197258e4c74c197358e50b4419735ce5874419715ce5cb4419735924c74419725ce4c74c197250a58744197354e5874419725d34c34c59725da5874419735524c744197250a4c74419726134c34c597150e50b4419725d354f4c197358e5c74419735c94c35499725524c74c197258a4c74419735ce50b4419725934c34c59716175cf44197159658744197354a4c74c197358e5cb44197354e50b4419725d354f4419716135cb5419735d754f4419725da58b4419735525874419726174c34c597258f4c34c597259250b44197159354b5419735ce58b4419715d25c754197261358f4419735da4c744197358e54b4419725db4c35059735925cb4419735964c744197359650b4419735964c74c19735d24c744197159754f44197154e54b4c597359254b4419725ca4c74419715da5cb44197159354b4c19725d34c350597259154f5059725ca58744197154e54b44197358e5474c197258f50b54197159758f5019735d258744197250a5c744197254a4c74419715d25c74419725d250b44197350a5875019725d24c74c197155258f50997254e4c74c197259758f4c197258a5c74419725db50b5019715514c35099735da50b44197259654b44197254a58744197350a5c754197254e4c744197)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_g_2:sfcBV (Q0) 0 14 avP0 b_g_2:=sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (sfcBc v_g_0 (sfcBc v_g_1 (sfcBn))) (by decide +kernel)
def b_g_3:ℕ × List ℕ:=(255,sfcU [(36,48,0x258744119250b4411924c744119358f44119258b44119250b48519258f48519258f5091924c74c11935cf44119350f4411925cb44119354f54119354f44119358f4c11934c34c519155350919350b5411935cf4c11935cb5411914c35091935db44119359744119254b4411935c754919354f4c11925534c11925d34c11935c35491934c350519354b5411925c754119258750119358f50519254b4c519355344119358f5011925c744119354b4c119354f4c51935974c119350b50119154f5051935d34411925474c11935c34c519155350119355354919)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_g_3:sfcBV (Q0) 0 14 avP0 b_g_3:=sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (sfcBc v_g_0 (sfcBc v_g_1 (sfcBc v_g_2 (sfcBn)))) (by decide +kernel)
def b_g_4:ℕ × List ℕ:=(255,sfcU [(32,1,0x34409b)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_g_4:sfcBV (Q0) 0 14 avP0 b_g_4:=sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (sfcBc v_g_0 (sfcBc v_g_1 (sfcBc v_g_2 (sfcBc v_g_3 (sfcBn))))) (by decide +kernel)
def bs_g:List (ℕ × List ℕ):=[b_g_0,b_g_1,b_g_2,b_g_3,b_g_4]
lemma bsOk_g:∀ b ∈ bs_g,sfcBV (Q0) 0 14 avP0 b:=sfcBc v_g_0 (sfcBc v_g_1 (sfcBc v_g_2 (sfcBc v_g_3 (sfcBc v_g_4 (sfcBn)))))
def M_g:List (ℕ × ℕ):=[(0x410001000000010000000050000000040104000000045,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_g_0:sfcChkB bs_g (Q0) 0 14 0 0x410001000000010000000050000000040104000000045 0 avP0 alN0=false:=by decide +kernel
lemma rAll_g:∀ p ∈ M_g,sfcChkB bs_g (Q0) 0 14 0 p.1 p.2 avP0 alN0=false:=fun p hp=>by simp only [M_g,List.mem_singleton] at hp;subst hp;exact r_g_0
def b_h_0:ℕ × List ℕ:=(255,sfcU [(36,11,0x34835413834cb4413934074c538350b44139350b48539358b44139350b4c13935cb4413935cb4c539d80b54196208354138),(44,21,0x503593441b64c358f441b650350f501b650b4830c5b76135cb485b7543597441b64c350f441b65835db441b64c354f441b64c358f501b64c35cf4c1b6507553485b64c35cf441b6503553441b65035d3441b64c354f4c1b650358f501b650354f541b650354f4c1b650b10b541b758754f4c5b6),(48,39,0x350e587441b720918035419625864c7441b625d34cb4c1b7358a4c74c1b73552587441b7350e58b441b7258a50b441b6250e4c74c1b725c64c7441b624c250b441b6214d80b5419635974cb541b725464c74c1b635db50f441b725c6587441b625024c7441b6254250b441b635db4cb4c1b7355258b441b7258d4c3509b625c658f485b6254650b485b624c1553501b615525474c1b725c2587441b6254658f485b635924c7441b725ca58b441b6254a50b441b625ca50b441b6258a54b441b6359650b441b725c258b441b6254258b441b625825cb441b635cf4cb4c1b735925cb441b7350a5c7541b7),(56,20,0x59250a5874423550e50a4c74423558e58a4c7442355ce5ca4c74423555254e4c74c2355d25ce50b4863554e54a4c7442355d25ce4c74c2355da5ca587442355465524c74c2345d250a5c7442355c25da587442345974ca5474c2355c25da58b442345c15da5cb442345da58a5c74423559758a5474c23559654a587442355db4ca587502355db50e58750235),(68,2,0x59c08c50358f442b259c08c5035cf442b2)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_h_0:sfcBV (Q0) 0 14 avP0 b_h_0:=sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (sfcBn) (by decide +kernel)
def b_h_1:ℕ × List ℕ:=(255,sfcU [(32,1,0x4c70c539),(36,25,0x25834413824c35413824c344138250344138354f5413935534413924c34c138358f50139258b5093835c354939350f4c139350b5013935cb4853924c350138354b4c13934830c539250748538310b5413935534c13925c74853825474853825835013825c34c13825c344138254344138),(44,8,0x50358f441b6596587501b759754f4c1b75035cf441b65934c3505b76175c34c5b76175cf4c1b75525474c1b7),(48,53,0x258e4c7441b71592587441b725ce4c7441b7250e4c7441b7258e4c74c1b7258e50b485b7250a587441b7250a4c7441b7150e50b441b7259250b441b7158e58b441b7155258f509b721014c3549b6258a4c7441b715ce5cb441b725ca4c7441b71596587441b725ce50b485b725ca587441b715514c3509b7254e4c74c1b71552587501b725ce4c74c1b7254e4c7441b7154e54b4c5b725524c74c1b7154e54b441b715d25cf485b725965474c1b7254a4c7441b715974cb501b7250a5c7441b715d25c7541b725da587441b725d250b441b715d25c7441b7259154f505b734ca5474c1b715da5c7441b734ca587501b7258a5c7441b725d250b485b725d24c74c1b7254a587441b734ca5c7541b725db4cb501b725da58b441b715da5cb441b725974cb4c1b7259654b441b7350e587501b7260f58b4c1b7358a5474c1b7)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_h_1:sfcBV (Q0) 0 14 avP0 b_h_1:=sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (sfcBc v_h_0 (sfcBn)) (by decide +kernel)
def b_h_2:ℕ × List ℕ:=(255,sfcU [(36,52,0x350f44139258744139358f44139350b5413934cb5413935cf44139258f48539358f4c13934c34c53934cb4c139354f4413925cf4853924c744139250b44139258f50939250b4853924c74c13935cf4c13935535493935cb4c139258b4413935c754939354f4c539354f4c139350f5013935cb5413935534853935c34853935db4c13935974413935d34413935db44139155350939354b5413935d34853935974853935c34c53935974c13925c74413925cb4413915535013925d34c13934c350539258750139254b44139358f50539259750139254b4c53914c35093925474c13934cb5013925c754139)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_h_2:sfcBV (Q0) 0 14 avP0 b_h_2:=sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (sfcBc v_h_0 (sfcBc v_h_1 (sfcBn))) (by decide +kernel)
def b_h_3:ℕ × List ℕ:=(255,sfcU [(32,1,0x3440bb)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_h_3:sfcBV (Q0) 0 14 avP0 b_h_3:=sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (sfcBc v_h_0 (sfcBc v_h_1 (sfcBc v_h_2 (sfcBn)))) (by decide +kernel)
def bs_h:List (ℕ × List ℕ):=[b_h_0,b_h_1,b_h_2,b_h_3]
lemma bsOk_h:∀ b ∈ bs_h,sfcBV (Q0) 0 14 avP0 b:=sfcBc v_h_0 (sfcBc v_h_1 (sfcBc v_h_2 (sfcBc v_h_3 (sfcBn))))
def M_h:List (ℕ × ℕ):=[(0x410001000000010000000050000000040104000000045,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_h_0:sfcChkB bs_h (Q0) 0 14 1 0x410001000000010000000050000000040104000000045 1 avP0 alN0=false:=by decide +kernel
lemma rAll_h:∀ p ∈ M_h,sfcChkB bs_h (Q0) 0 14 1 p.1 p.2 avP0 alN0=false:=fun p hp=>by simp only [M_h,List.mem_singleton] at hp;subst hp;exact r_h_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseFloor:Imp [] 0 15:=by
 refine imp_of_sym (Q:=pr P1 0) (Z:=0) (L:=15) hp0 (by decide) (fun e he=>P1ok e (mF he)) (fun t _ ht1=>?_) (chk_t2_batch (by decide +kernel))
 interval_cases t
 · exact sfc_imp_t (by decide) hp0 (by decide) hZ0 hQ0 hA0 (fun e he=>P1ok e (mF he)) bsOk_g (by decide) (by decide +kernel) (Or.inl rfl) rAll_g
 · exact sfc_imp_t (by decide) hp0 (by decide) hZ0 hQ0 hA0 (fun e he=>P1ok e (mF he)) bsOk_h (by decide) (by decide +kernel) (Or.inr (by decide +kernel)) rAll_h
def b_i_0:ℕ × List ℕ:=(255,sfcU [(44,11,0x4d80b4c5980818174c5980418175419850b10b541b96035db441b80918034c59858754f4c5b854310b541b80c580f4c5985434830c5b8583597441b8),(48,164,0x34824c3541b825cb407485b814834cb541b81503593441b8250b4074c5b8254f44b549b8248350b541b814c358f441b830918035419825074834c1b835424c3541b824834cb541b8260b407485b825cb507485b814c350f441b824c358f441b8258f40b549b8254f4cb441b93546507485b8148358b4c1b824c358f4c1b824834cb4c1b8d80b593442162607503441b8258f50b549b81543593441b82607583441b814c358f4c1b814834c34c5b815835db441b8258f44b549b826074c3441b8258b407485b835014c3549b825cf50b509b8980f59344216260b507485b826075834c1b814c35cf441b8204d80b4c59825c2587441b824c350f501b815075d3485b825d348f50db825874834c1b815035d3441b814834cb4c1b8260b587485b825c7543441b8354f4cb541b924835c3485b8304c8035419814835cb541b825874c3541b81543597441b820818174c598148354b541b815835db4c1b820c34c3541b814c354f441b824c35cf441b824c354f441b814835cb4c1b8150b553549b8258d8074c59814834c3505b824c354f4c1b825c258b441b824c75c7549b824c754f4c5b825cf50b441b91507553485b825874c3441b82607483541b824c358f501b824c35cf4c1b824c758f505b81503553441b81547597485b830824c3541b824c354f541b824c35c3549b825c75434c1b814c35cf4c1b826074834c1b824834cb501b815435974c1b835c14c3549b81103593441b82587503441b825464c74c1b8260b4074c5b8258b4074c5b8d80a4c35421625cf44b509b8250b553549b825cb547485b8148354b4c1b825cf40b509b834c3593441b82503553441b824835cb541b814c75c7549b82507553485b814c354f4c1b8240d8074c59814c754f4c5b824835cb4c1b824835c34c5b8248350b501b826074c34c1b825d340f50db834ca5c7441b9355358b441b9254350b441b8258d54f505b8d8094c354a16260f44b549b8350358b4c1b8254f40b509b8254f44b509b8248d8074c598258b507485b825d344f50db820518034c5982543083541b81451803541983543593441b82503083541b824c1553501b8260f50b441b93507483541b8355250b441b924d344f50db825874c34c1b82542587441b824d340f50db8204c80354198258b4c74c5b834c34c3541b835d350b4c1b9254f4cb4c1b925c3103441b834c350b541b8244c803541983603593441b834c358b4c1b8248f40b509b821474c3441b8214b407485b820824c3541b8254c80354198360f50b541b9249340f50db835414c3549b8258f50b4c1b9359758f4c1b935535cb441b935db50b4c1b9355250b485b9354f5c3485b936174cb441b9355350b441b9355354b4c1b9),(56,113,0x11d8035934421649d803593442165c15da5cb4423615d8035934421609180f50b542165c25da5874423655350a4c74423750358e50b4423601180f4c35421645580350b542165c15da5c74423614581b593442164d180b50b5421609980358b4c2160d8803593442164dd8075034421605180250748616491806507486165d25cf4cb442375c25da58b442360825d34c34c63604d80a5074861655350a4c74c2370d150358f4423661260f4cb442375d358a4c7442375974ca5474c23709180f58b4c2166135ca4c74423705180f4c3442165435924c74423605180f503442165c75924c7442364d88074c3442166158074835421651d803593442164908074c74c6160d34814c354a360d15035cf4423618581b5934421651880750344216109817583442160c181b50b5421604981758344216495807483542164d58074c74c61661f5ca587442371865c74834c23661e60f58b442376175925c7442374d08074c35421659180b4074c61645080b4074861655254e4c74c2374dd8075c34421605480358b4c2165d3552587442364d180b4074c61658159658744236490807483542160418164c3542161825c74c34c23654155350b5023660a6134c34c6360818165074861650159758f502365465524c74c23610981350b5421661260f50b4863759350e54b4423745180f4c35421660f58e5cb4423661661350b486375416135cb542365035ce50b442365875da4c74423659654a587442376166134cb4c23705180f4c3542165415d358b4423658a5934c34c63660b5ce50b4423661750a5c7442375416135cb442364c254350f4423658b54e50b4423661f58a5c74423705180f4835421661661358f4c23750159754f4c23654159354b4c2366075d24c74423654a14358f4423658b5da50b4423604d813483542166135925c7442364c354e50b4423654214b4cb54236502543553442365435d24c7442364c25d354f4423608181b4c3542164d180b4c74c6165816175cf4423659750a5474c23761654f5c34863750159750f502366026174c34c6366575d35cb4c23754b59650b442364c261358f4423650261358f4423658f5db50f44236),(60,180,0x154159258744236159250a5874423725ce58e4c744236150e50a5874423720918024c354216258e50e4c744236250e58a4c74423720918014c354a1624988075834421634c15925874423614508034c354216250e50a4c74423725804c350f4423621518014c354a1620908034c354216240408580f4c616250258e4c74423615d74ca58744237258d50e50b4423621418154c354a16249880359344216258650a4c744236110159258744236254b4c658744236245880359344216304159258744236d80820358344294255150e50b44237258a50a4c74423625ce50e4c74423625908034c354216250e5ca4c744237254658e4c74c236258048350b44236259350e5874423735da50e4c744237254e50e4c744236355258a4c744237248c80b50b54216248400980f54216249880750344216214181e08354216250250e4c744236251880758344216259350e58b4423724108074c74c616200d80a4c35421625804834cb4423614d080b4074861614ca10a58f50a36254e58a4c744237200d80b59344216149080b4074861614c750e58744236d8095925874429424988074c344216259080748354216980c2035834429425d88074c34421624d880758344216255880359344216251880359344216344159258744236241180650748616254658e50b48636244c8024c35421625810424c744236161260f58b4c237249080b4074861615db5924c74423725d88075034421626108074835421624d58034c354216214900d80b54216258108250b44236250e54a4c74423725c650a4c744236259758a4c74c23725815925874423625d254f4cb5023725cd58e58b44236258050355344236150e50a5c744237255358a4c74c23725865ca4c74423625ca50a4c744236258e54e4c74c236258e54e4c74423625025ce4c74423624908074c35421625c658a4c74423625d354e50b4423725c15ce5cb44236254a50a4c74423625c650a5874423625cd50e50b4423625c658e4c74423625804c354f44236250254e4c744236254259250b4423625865ce4c74423625c048358b4423625d258e50b48637155254e4c74c23715db50e58744237254a50a58744236258d80a4c35421625ca50a58744236218181b4c35421625ca58a4c744236254150e50b4423624d080748354216354e50a5874423726058124c344216359254a4c74423715965d34cb5023725c158e58b44236254d80a4c354216258158e58b44236359250e4c74423725004834cb4423625d34ca5474c23725d258e4c74c23725c04c358f4423625ce58e4c74c23624d34044c70c63616174ca5c754237258a54a4c744236254154e54b4423620d58074c35421625c58124c344216258654e4c744236254e50e4c74c236214e5c354f4423625404c350f4c23615974ca5474c23725c048350b44236254250a5874423626058125834421625058125834421626175924c74423725c448750b4863625c04834cb44236258c50b4830c63735d258a4c744237d80a5864c74429425cf50e5cb44236258d80a4c34c21625cd80a4c34c216359750e58744237219180f4c354216210181b4c35421615d75ca58744237159750e58750237261358a4c74c237254650e4c74c236359750e58b44237258154e54b44236258d54e54b44236d80a5c65874429425404c350f4423624c58124c34421625858124c344216260d80a4c354216254a59250b44236260d80a4c34c216258a54250b44236d80a5c64c744294244181258b50a16248181258b50a16261758a4c74c237259358a4c74c23725858125834421624c58125834421625c04c350f44236581658a50b4429425db50e5474c23725965d34cb4c237159659350f44237261354f4cb4c237),(68,226,0x59258e50a4c7442b549d8015925874429458a58e50a4c7442b415d8015925874429458659250a4c7442b45e0207502583442b41445d358a4c74c2b408c4d18064c7442940148051835834c29418d809592587442940c5819592587442945e2500203483542b44998002035834429459210181a04b54a945618005035934429445980259250b44294185819592587442945ca5ce50a4c7442b450c05180f583442945ce58e5ca4c7442b4461800503593442944a1800503593442945e24c0203483542b454a54e50a4c7442b45d88052035834429449d8011c25834429461c8074c2583442945d25ce50a4c7442b55e02074c2583442b459d8011c2583442944d080a48f40b54a945620108074c3542944dc8025074835429449c801203583442945e02025c74c3442b451c802547483542945e02065c7503442b44e08025474c34429444880e54f40b54a9450c80a50350b5429456080148350b5429446080148350b542944d080a54b407486944dc8074c2583442944d48075824c34c29445009580350b5429461c8075025834429445d8011c2583442944998025864c7442945a08025c74834c2944d201080b407486945a08025c750344294490806507483542945148065c74c34c2945d88075824c3442944d144850b4830c6b44d080b40650b4869461c8075425834429461c8025474835429454655258e4c74c2b40c44e1803583442940844a1803583442944998025c6587442944d080b4065074869445980258a50b442944d14518024c3542944118065864c7442945415d25ce4c7442b41498041035934429449c80358250b442945c65d250a4c7442b44d980050358f442945a08025cb4074c6944998024c250b442944998025c64c74429458e14d8094c354a9454d80a4c250b4429440d80a58a50b442944800c181f4c34c69448000581758b442945908054c354f542945861198025874429449080254f40b54a9458e15180658f4869449980250a5874429454a14980e58b442945da14d80a4c3542945d259250a5c7442b44618025024c7442944598025ca50b44294410806507483542944188065c74c344294542151806587442944a080350250b4429441c8025c74c3442945218005435d34429410851d803407486944d180050354f542944988034c250b4429454980c50350f502944988034c258b442944608035024c7442940c581050358f4429449080b40650b486944c010d80b58f442944c000581758f442940c44dd8034c3442944598025ca58b4429458a11980258b442940c58125864c74429449d80258254b4429458159650a587442b44800c18174cb542945006175ce50b442b44c401180f4cb542944c010d80b58f4c2944d98005035cf4429454a14181e58b442944c010581758f4c29445d8025825c7442940804958034c3542940844a5803503442944c20c18154c354a9458e14980658f50a9449080260f40b54a9449d8025825cb442940c84dd8034074869441c8025874835429408449d8034c3442944a080350258b442945c980c50358f442945861198024c74429459d8005c35db4429445c8035824c7442944d18065024c74429454655250e4c74c2b44c480a60f50b54a944a180250254b44294411805592587442944108074c65874429444e0c18164c3542944c880e4c350f442944d080b4065cf486944d080b40658f486944c401180f58b4c2944da14d80a4c3442944c880e54350f4429414581a5024c74429414581e5024c7442945da14980658b50a944c401180f50b5429458014d80b593442945da14d80a5834429410181050350f5029414d80850350f5029450c80a4834c34c6944da14d80a4c3502945da14d80a583502940c58105035cf4429450c80a50350b4429458214d80a4c74429414181e58a50b442940c58125c64c7442944608025cb4074c69449614181e4c3442945d615180258b50a9458980c50354f542940c58165864c74429461f50e5ca587442b544e0c58124c34c29414181a4c250b4429458a14c80f58b4429449614181a4c34429441c802547483542940c58165024c7442944961458164c3442945d61418164c35429449a14d80a4c3442940c58125c65874429410181850350f50294504081817553486945da54f4ca587502b54c010d80b50f442944c000581750f442944800c58174cb4c2944c401180f4cb4c2944c401180f5cb4c29454214980e583442944c010581754f4c2944c401180f4c34c6945080c181755354a944c010d80b5cf442944c20c18164c35429458214d80a4c3542944c401180f5cb542944c410181754f4c694500005817553442944800418174c34c6944c410d80b5c754a945d955350a587502b561e60f58a4c74c2b561f50e58a5c7442b55db55358a5474c2b558214d80a4c35029458214d80a5835029454214181a4c35029454214980e5835029454214181a543442945421458165834429454214980e5434429454214181e583442944c20c181a5c34c29454614181a54748694546151802547486944c20c980e5c34c29454214181e4c34429458a14980658b50a9454214181a4c3442944c20c181e4c34c2945421458164c34429454a15180258b50a945421418164c3542944c20c181a4c34c2944c20c18164c34c29458214d80a4c3442940c581450359344294),(72,21,0x151c0108074c354294151c80050359344294258c50e50a4c7442b4258c58e58a4c7442b4258458e58a4c7442b425845ce5ca4c7442b421018185e204b54a94205c0108074c354294208581959258744294254059250a587442b4254859250a587442b4254c54e54a4c7442b4250054e54a4c7442b4254454e54a4c7442b435905ce5ca4c7442b5259014581e5034429415d55ce5ca587442b515945d354e58b442b5259555254e4c7442b515d558e58a5c7442b5355050e50a4c7442b5),(92,12,0x59d45c5e11c25834433200059d49c5e11c25834433200055d45c5e11c25834433200059d55c5e11c25834433200055d45c5e0203583443324d945859c08c50358f443b04d945859c08c5035cf443b055945859c08c50358f443b000050d80850e50a4c74431200250808450e50a4c74433200059c08e5cc50358f4433255945859c08c5035cf443b0)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_0:BinarySearch.sfcBV (Q0) 0 15 1 avP0 b_i_0:=BinarySearch.sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sfcBn) (by decide +kernel)
def b_i_1:ℕ × List ℕ:=(255,sfcU [(36,4,0x310b5413b20835413a30835413a35474c53a),(44,21,0x4c358f441b84c350f441b8543597441b8503593441b85835db441b84c358f501b84c354f441b84c35cf4c1b84c354f4c1b8507553485b8503553441b85035d3441b84c35cf441b850354f541b850b4830c5b90518034c59850354f4c1b85c35db441b80c18174c5985435d3441b848d8074c598),(48,193,0x2507483541b825864c7441b825c74c3441b825c7503441b825c74834c1b825cf50f441b826134cb4c1b9258a50b441b824c250b441b8254f40b549b825d34cb4c1b926134cb541b925c74c34c1b8248f40b549b8254b407485b825474c3441b825c350f441b83406507485b8148350b541b825024c7441b8254b4cb541b825c64c7441b8259350f441b925c34cb441b824c350f441b8250350b541b8254358f441b834814c3549b825825cb441b834ca587441b924834c34c5b825c350b441b8204181754198350a4c7441b9359250b441b925c354f441b8258d4c3509b825cb50b441b8250350b441b8254350f441b8258f50f441b825cb4cb441b825c658f485b8258254b441b825d34cb441b925cb4cb4c1b8200d80b5419825c35cf441b825434cb441b8254b4cb441b8350e50b441b925cf54f441b82491803541982587483541b8350a587441b926134cb441b9260f50f441b8250254b441b825d3553441b825c3553441b825825c7441b8260b4cb441b82583593441b825d350b485b914c354f541b8260350f441b8250350b501b8350e54b441b9260f50b549b8260f40b549b8240d80b5419835d74cb441b925cf4cb441b9250350b4c1b8254354f441b8260f58f4c1b8250358b441b8260358f441b835d258f485b925435cf441b8155350b441b9261358f4c1b9260b4cb4c1b8260b4cb541b826034cb4c1b8258350f441b824c3553441b8100d80b54198254658f485b825cf54f4c1b826034c34c5b825c350f501b825035cb4c1b8254250b441b825035cb541b8260358f4c1b835d35cb4c1b9260f4cb441b9350a4c74c1b925c6587441b8258358f441b826034cb441b825c350b501b8581b5934421635da4c74c1b925c35d3441b8258d80b54198260b4c34c5b8258b4c34c5b8254358b441b8258b50b541b8254d80b54198250d80b54198359358b4c1b9258b4cb541b8355258f485b935d350b501b925c34cb501b815d358b441b9258358f4c1b8254258b441b825ca58b441b835ca587441b9258a54b441b8314d80b541982543553441b825035cb441b8260f58b441b925cb54b4c1b825cf54b4c1b936174cb541b926174cb4c1b9254650b485b8261350b485b925ca50b441b8361f4cb4c1b925c35cb441b8359350b541b9358a4c7441b9258358b4c1b816135cb441b925834cb4c1b8258b4cb4c1b8261758f4c1b925435cb441b8254a50b441b824c3597441b834044c70c5b8250354b4c1b82503597441b816175c3485b924c35d3441b8250354b541b8261750b441b9261f58b441b925974cb4c1b935ca4c7441b9161f5cb441b925035db441b824c35db4c1b8155350b4c1b924c35974c1b8359750f441b9155350b501b9360f4cb541b9261750b485b935db50f4c1b9254b4cb501b8254b5c3485b8260b58b441b8260b50b441b825d34cb501b9260358b441b8254b4cb4c1b8358a5c7441b916135cb4c5b925cf4830c5b9350a5c7441b9258f50f4c1b8260750b485b824c35534c1b825475cb485b835974cb4c1b9260350b441b8258350f4c1b8260b50b485b835d75cb441b9260f50b485b9259750b4c1b9159750b501b9350a5474c1b935d354b4c1b9354f4cb4c1b9),(56,52,0x59250a5874423758e58a4c7442375ce5ca4c7442374958034c3542164518024c3542165d358a4c74c23745d8035934421614d80b593442166135ca4c74c23749080b4074861654e54a4c74423749d807583442165da5ca587442375d25ce50b486375d25ce4c74c2374dd807583442164518014c354a165d354e58b44237502091803542165d88075834421618d80b5934421601180f50b542160c581b593442165d250a5c74423759758e5474c2374508034c354216207502583442365db50a5875023759758a5474c2376166134c34c6374c20c980f5421651580b407486165db50e587502374d080b4074861604d813583442164d580b4074861610181b50b542164958074c3542165965d354f4c23759258f4c34c6374dd8074c3442166175ce50b442375db4ca5875023749d8075034421649d8074c34421661358e5cb4423759354a4c74c2375da58a5c74423759659350f4c23759750e5474c23761750a5c75423758214d80b44216),(60,103,0x210181a04b54a1624918024c35421614518024c35421625918024c354216214d8094c354a1620948074c34c21620948075834c21620908074c354216159258e4c744237214880f40b54a1625ce50a4c744237258e5ca4c744237215080b4074861621188074c344216214480f54b54a1625908074c354216254e50a4c74423720c18154c354a1615ce5ca5874423725ce58a4c74423715925ca5874423724908034c354216155254e4c744237159650a5874423721188075834421620948075c34c216255080b4074861620c880f40b54a16208480f50b54a16215080748354216215080b5874861635925ca4c74423725d158e58b44237255258e4c74c237214880f44b54a1625d080b40748616214480f58b50a1635925ce4c74423715d25ce4c74423725d75524c74423715974ca58750237250020348354236159254a58744237159754e58744237359650e4c744237250c80b4074c616158e58a5c74423715d258a5c744237214181a4c35021625d250a4c74423715d754e58744237255250e4c74c237259154e54b44237258e54a4c744237159754e58b4423725da58a4c74423715da5ca4c744237259250a5c744237261f50e5874423725d250a58744237154e54a5874423725d254f5c348637214181a54344216359558e58b44237261f50e58b44237161f50e5cb44237214980e58350216161f50e5c74423725db4ca5474c23725da50a58744237350e5ca58744237259654a4c744237214d80a4c35021625cc50358f44236359254e4c744237214181e4c344216214980e54344216214d80a58344216254f4ca5c754237214181a54748616214d80a4c35421625da54f4cb50237214181e5834421626535cf4cb4c237161758e5c744237359550e50b44237214d80a4c344216254f4ca5875023721458164c34421615965d354f4423720c18164c35421621518025474861615da50a5c744237260f58a4c74c237214181a4c344216359650a4c744237214980e5834421620c18164c34c21620c181a4c34c21635d558e58b44237350e58a5c744237159758a5474c23721418164c354216),(72,1,0x254c50e50a4c7442b4),(92,4,0x145859c08c50358f4433200145859c08c5035cf443320014d859c08c5035cf443320014d859c08c50358f44332)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_1:BinarySearch.sfcBV (Q0) 0 15 1 avP0 b_i_1:=BinarySearch.sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sfcBc v_i_0 (BinarySearch.sfcBn)) (by decide +kernel)
def b_i_2:ℕ × List ℕ:=(255,sfcU [(32,1,0x4c70c53b),(36,14,0x25834413a25034413a24c34c13a258b5093a25c34413a24c35013a25434413a350b4c13b25434c13a25474c53a35cb4413b35435413a34830c53b20858091a),(44,6,0x5525474c1b950358f501b850350f501b859754f4c1b95934c3505b96175cf4c1b9),(48,66,0x1592587441b9158e58b441b9250a587441b9258e4c74c1b9258a4c7441b9209180354198358a4c74c1b9214d80b5419825ca4c7441b91552587501b935ce587441b925ce4c74c1b9259180354198354e58b441b92141817541983552587441b9254e4c7441b925d250b441b935524c7441b9358e5c7441b9250a5c7441b915da5cb441b9354e50b441b925d24c74c1b915514c3509b935c94c3549b9254a4c7441b925d35c3485b9258a5c7441b9154e54b4c5b9355258b441b9259154f505b935d24c7441b935964c74c1b9154e54b441b9350e587501b9359650b441b935db4c34c5b9358a5474c1b935d2587441b9350a587501b9159758f501b925db4c3505b9359254b441b934ca587501b935974cb541b9259350f4c1b925db50b501b9159354b541b9159354b4c1b925d34c3505b935964c7441b9259758f4c1b915d25c7541b9360f4cb4c1b9359650b485b9350e5c7541b9260f58b4c1b9254f4cb501b9259654b441b935524c74c1b9159754f4c1b915974cb501b9350e5474c1b9360f58b4c1b9361758f441b9),(60,1,0x258e50a4c744237),(68,1,0x59c08c50358f442b4)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_2:BinarySearch.sfcBV (Q0) 0 15 1 avP0 b_i_2:=BinarySearch.sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sfcBc v_i_0 (BinarySearch.sfcBc v_i_1 (BinarySearch.sfcBn))) (by decide +kernel)
def b_i_3:ℕ × List ℕ:=(255,sfcU [(36,15,0x34835413a24c34413a34074c53a34cb4413b350b4413b25c74853a358b4413b350b4853b25474853a25835013a25c34c13a24c35413a25074853ad80b5419835cb4c53b),(44,4,0x596587501b9451803541986135cb485b96175c34c5b9),(48,69,0x25ce4c7441b9350e587441b915ce5cb441b925da587441b9254f4cb541b9350e58b441b925ce50b485b925ca587441b9155258f509b9260f58f441b820c980f54198354e587441b91596587441b920c18175419835925c7441b915d25cf485b925d354f441b915da5c7441b915d25c7441b935d754f441b916135cb4c1b9159754f441b925da58b441b916135cb541b926134c34c5b9254e4c74c1b935da4c7441b925524c74c1b9350e5cb441b9250e4c74c1b935ce50b441b925d354f4c1b9354a4c74c1b9261358f441b925d250b485b925934c34c5b9358e5cb441b935ce58b441b9254a587441b9350e5c7441b935ca4c74c1b935925cb441b935cf4cb4c1b9358e5474c1b916175cf441b9258f4c34c5b9350a5c7541b925965474c1b925d35cb485b9359758f441b926174c34c5b9361f50f441b9358e54b441b9258f50b541b924c35db441b8161f5cb4c1b925db54b4c1b935db50f441b935d258b441b9254f5c3485b934ca5c7541b935da50b441b915525474c1b935db4cb4c1b9159750f501b9259750f4c1b925db50f501b934ca5474c1b925db4cb501b9),(56,1,0x50e50a4c744237),(60,1,0x259250a4c744237),(68,1,0x59c08c5035cf442b4)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_3:BinarySearch.sfcBV (Q0) 0 15 1 avP0 b_i_3:=BinarySearch.sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sfcBc v_i_0 (BinarySearch.sfcBc v_i_1 (BinarySearch.sfcBn))) (by decide +kernel)
def b_i_4:ℕ × List ℕ:=(255,sfcU [(36,29,0x25874413b350b5413b24c74c13b354f4413b25cb4413b35cf4c13b35cb5413b14c35093b25c74413b35534413b354f4c53b35cb4c13b25875013b35534853b254b4413b350f4c13b35974413b35c34853b35d34853b358f5053b35c35493b34c35053b154f5053b34cb5013b25474c13b354b4c13b350b5013b15535013b25975013b),(44,1,0x50358f441b8),(48,2,0x21014c3549b835924c7441b9)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_4:BinarySearch.sfcBV (Q0) 0 15 1 avP0 b_i_4:=BinarySearch.sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sfcBc v_i_0 (BinarySearch.sfcBc v_i_1 (BinarySearch.sfcBc v_i_2 (BinarySearch.sfcBc v_i_3 (BinarySearch.sfcBn))))) (by decide +kernel)
def b_i_5:ℕ × List ℕ:=(255,sfcU [(36,24,0x34cb5413b258b4413b358f4c13b34cb4c13b354f5413b35db4413b35c75493b354f4c13b35535493b35d34413b15535093b25c75413b358f5013b25d34c13b350f5013b254b4c53b35db4c13b25534c13b354b5413b35cb4853b35974853b35974c13b35c34c53b25975053b),(44,1,0x5035cf441b8),(48,8,0x250e4c7441b9258e4c7441b9258e50b485b9250a4c7441b9150e50b441b9259250b441b9358e50b441b925d34c34c5b9)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_5:BinarySearch.sfcBV (Q0) 0 15 1 avP0 b_i_5:=BinarySearch.sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sfcBc v_i_0 (BinarySearch.sfcBc v_i_1 (BinarySearch.sfcBc v_i_2 (BinarySearch.sfcBc v_i_3 (BinarySearch.sfcBn))))) (by decide +kernel)
def b_i_6:ℕ × List ℕ:=(255,sfcU [(36,10,0x24c74413b358f4413b350f4413b250b4413b258f4853b34c34c53b35cf4413b250b4853b25cf4853b258f5093b)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_6:BinarySearch.sfcBV (Q0) 0 15 1 avP0 b_i_6:=BinarySearch.sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sfcBc v_i_0 (BinarySearch.sfcBc v_i_1 (BinarySearch.sfcBc v_i_2 (BinarySearch.sfcBc v_i_3 (BinarySearch.sfcBc v_i_4 (BinarySearch.sfcBc v_i_5 (BinarySearch.sfcBn))))))) (by decide +kernel)
def b_i_7:ℕ × List ℕ:=(255,sfcU [(32,1,0x3440bd)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_7:BinarySearch.sfcBV (Q0) 0 15 1 avP0 b_i_7:=BinarySearch.sfcAllB_val xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sfcBc v_i_0 (BinarySearch.sfcBc v_i_1 (BinarySearch.sfcBc v_i_2 (BinarySearch.sfcBc v_i_3 (BinarySearch.sfcBc v_i_4 (BinarySearch.sfcBc v_i_5 (BinarySearch.sfcBc v_i_6 (BinarySearch.sfcBn)))))))) (by decide +kernel)
def bs_i:List (ℕ × List ℕ):=[b_i_0,b_i_1,b_i_2,b_i_3,b_i_4,b_i_5,b_i_6,b_i_7]
lemma bsOk_i:∀ b ∈ bs_i,BinarySearch.sfcBV (Q0) 0 15 1 avP0 b:=BinarySearch.sfcBc v_i_0 (BinarySearch.sfcBc v_i_1 (BinarySearch.sfcBc v_i_2 (BinarySearch.sfcBc v_i_3 (BinarySearch.sfcBc v_i_4 (BinarySearch.sfcBc v_i_5 (BinarySearch.sfcBc v_i_6 (BinarySearch.sfcBc v_i_7 (BinarySearch.sfcBn))))))))
def M_i:List (ℕ × ℕ):=[(0x40000000000000000000000,0),(0x410001000000010000000010000000040104000000045,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_i_0:BinarySearch.sfcChkB bs_i (Q0) 0 15 1 0x40000000000000000000000 0 avP0 alN0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_i_1:BinarySearch.sfcChkB bs_i (Q0) 0 15 1 0x410001000000010000000010000000040104000000045 1 avP0 alN0=false:=by decide +kernel
lemma rAll_i:∀ p ∈ M_i,BinarySearch.sfcChkB bs_i (Q0) 0 15 1 p.1 p.2 avP0 alN0=false:=by
 intro p hp;simp only [M_i,lMC,List.not_mem_nil,or_false] at hp
 rcases hp with rfl | rfl
 · exact r_i_0
 · exact r_i_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma signedImpossible (S:Finset ℕ) (sw:(S:Set ℕ) ⊆ WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 15 1 S):False:=
 BinarySearch.rejectMinimum_sym (Q:=pr G1 0) (L:=16) rfl hp0 (by decide) (by decide) hZ0 hQ0 hA0 (fun e he=>G1ok e (mF he)) sw hl baseFloor bsOk_i (by decide) (by decide +kernel) (by decide +kernel) rAll_i
end PEqualNP.Outside.L_meta_35038

open PEqualNP.Outside.L_meta_35038 in
theorem PEqualNP.Outside.L_meta_35038 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
 intro gates o hg one hf
 by_cases size : 16 ≤ gates.length
 · exact ⟨CC,23,by simp [CC],size,fun x=>(CC_f x).trans (dec_f x).symm⟩
 · have hD : PEqualNP.MetaComplexity.FanInTwo ⟨gates,o⟩ := by
    intro g h
    refine ⟨?_,(hg g h).2⟩
    rcases (hg g h).1 with e|e|e <;> simp [e]
   obtain ⟨q,u,hq,hu,st⟩ := stepsBridge ⟨gates,o⟩ hD (fun x=>(hf x).trans (dec_f x))
   change q ≤ gates.length at hq
   change u ≤ countNot gates at hu
   obtain ⟨gs,out,hm,hlen,eval⟩ := compareShort (by omega) hq (hu.trans (countNotAtMostOne gates one)) st baseFloor signedImpossible
   exact ⟨gs,out,hm,hlen,fun x=>(eval x).trans (dec_f x).symm⟩
