import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1
import Mathlib

/-!
# Brandt Cycle-Length Interval Theorem (`Erdos65.erdos_65.parts.ii.R1.H2.R1.H2`)
-/

namespace Erdos65Part1
section GraphHelpers
variable {V:Type*}
private lemma a0 {G:SimpleGraph V} {u v:V} (h:G.Adj u v):G.Adj v u:=
 G.symm.symm u v h
private lemma a1 [DecidableEq V] (s:Finset V) (p:V->Prop) [DecidablePred p] :
  (s.filter p).card+(s.filter (fun z=>¬ p z)).card=s.card:=by
 rw[← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp=>hnp hp)];congr 1;ext x;simp only[Finset.mem_union,Finset.mem_filter];tauto
private lemma a2 {G:SimpleGraph V} {s:Set V} {m:ℕ}
  (hm:m∈(G.induce s).cycleLengths):m∈G.cycleLengths:=by
 rcases hm with ⟨a,w,hw,rfl⟩;let emb:=SimpleGraph.Embedding.induce (G:=G) s;exact ⟨emb a,w.map emb.toHom,hw.map emb.injective,by simp⟩
private lemma a3 {G:SimpleGraph V} {S:Set V} {u w:V}
  (p:G.Walk u w) (hu:u∈S) (hw:w∉S) :
  ∃ a∈S,∃ b∉S,G.Adj a b:=by
 induction p with
 | nil=>exact absurd hu hw
 | @cons x y z hxy rest ih=>
  by_cases hy:y∈S
  . exact ih hy hw
  . exact ⟨x,hu,y,hy,hxy⟩
private lemma a4 {G:SimpleGraph V} {S:Set V}
  (hconn:G.Connected) (hS:S.Nonempty) (hSc:Sᶜ.Nonempty) :
  ∃ a∈S,∃ b∉S,G.Adj a b:=by
 rcases hS with ⟨u,hu⟩;rcases hSc with ⟨w,hw⟩;obtain ⟨p⟩:=hconn u w;exact a3 p hu hw
private lemma a5 [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (v:V) :
  G.degree v<=Fintype.card V-1:=by
 rw[← G.card_neighborFinset_eq_degree]
 have hsub:G.neighborFinset v⊆Finset.univ.erase v:=by
  intro u hu;rw[Finset.mem_erase,SimpleGraph.mem_neighborFinset] at *
  exact ⟨(G.ne_of_adj hu).symm,Finset.mem_univ u⟩
 calc (G.neighborFinset v).card
   <=(Finset.univ.erase v).card:=Finset.card_le_card hsub
  _=Fintype.card V-1:=by simp
private lemma a6 [Fintype V]
  (G:SimpleGraph V) [DecidableRel G.Adj] :
  2*G.edgeSet.ncard=∑ v:V,G.degree v:=by
 classical
 rw[← G.coe_edgeFinset,Set.ncard_coe_finset,← G.sum_degrees_eq_twice_card_edges]
private lemma a7 [Fintype V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (v:V) :
  2*(G.induce ({v}:Set V)ᶜ).edgeSet.ncard+2*G.degree v=2*G.edgeSet.ncard:=by
 classical
 let s:Set V:=({v}:Set V)ᶜ;change 2*(G.induce s).edgeSet.ncard+2*G.degree v=2*G.edgeSet.ncard;rw[a6,a6]
 have hdeg:∀ u:s,
   (G.induce s).degree u+(if G.Adj u.1 v then 1 else 0)=G.degree u.1:=by
  intro u;rw[← (G.induce s).card_neighborFinset_eq_degree,← G.card_neighborFinset_eq_degree]
  have hcard:((G.induce s).neighborFinset u).card=((G.neighborFinset u.1).erase v).card:=by
   refine Finset.card_bij (fun x _=>x.1) ?_ ?_ ?_
   . intro x hx;rw[SimpleGraph.mem_neighborFinset] at hx;rw[Finset.mem_erase,SimpleGraph.mem_neighborFinset];exact ⟨x.2,hx⟩
   . intro x _ y _ hxy;exact Subtype.ext hxy
   . intro x hx;rw[Finset.mem_erase,SimpleGraph.mem_neighborFinset] at hx;exact ⟨⟨x,hx.1⟩,by rw[SimpleGraph.mem_neighborFinset];exact hx.2,rfl⟩
  rw[hcard];by_cases hadj:G.Adj u.1 v
  .
   rw[if_pos hadj];have hmem:v∈G.neighborFinset u.1:=by rw[SimpleGraph.mem_neighborFinset];exact hadj
   exact Finset.card_erase_add_one hmem
  .
   rw[if_neg hadj,add_zero];have hmem:v∉G.neighborFinset u.1:=by rw[SimpleGraph.mem_neighborFinset];exact hadj
   rw[Finset.erase_eq_of_notMem hmem]
 have hsum1:∑ u:s,((G.induce s).degree u+(if G.Adj u.1 v then 1 else 0))=
   ∑ u:s,G.degree u.1:=Finset.sum_congr rfl fun u _=>hdeg u
 rw[Finset.sum_add_distrib] at hsum1
 have hind:∑ u:s,(if G.Adj u.1 v then (1:ℕ) else 0)=G.degree v:=by
  rw[← G.card_neighborFinset_eq_degree,← Finset.card_filter];refine Finset.card_bij (fun x _=>x.1) ?_ ?_ ?_
  . intro x hx;rw[Finset.mem_filter] at hx;rw[SimpleGraph.mem_neighborFinset];exact a0 hx.2
  . intro x _ y _ hxy;exact Subtype.ext hxy
  . intro x hx;rw[SimpleGraph.mem_neighborFinset] at hx;refine ⟨⟨x,(G.ne_of_adj hx).symm⟩,?_,rfl⟩;rw[Finset.mem_filter];exact ⟨Finset.mem_univ _,a0 hx⟩
 have hrest:∑ u:s,G.degree u.1+G.degree v=∑ u:V,G.degree u:=by
  have heq:∑ u:s,G.degree u.1=∑ u∈Finset.univ.erase v,G.degree u:=by
   refine Finset.sum_bij (fun x _=>x.1) ?_ ?_ ?_ ?_
   . intro x _;rw[Finset.mem_erase];exact ⟨x.2,Finset.mem_univ _⟩
   . intro x _ y _ hxy;exact Subtype.ext hxy
   . intro x hx;rw[Finset.mem_erase] at hx;exact ⟨⟨x,hx.1⟩,Finset.mem_univ _,rfl⟩
   . intro _ _;rfl
  rw[heq,Finset.sum_erase_add _ _ (Finset.mem_univ v)]
 omega
private lemma a8 [Fintype V]
  (G:SimpleGraph V) (A:Set V)
  (hsep:∀ x∈A,∀ y∉A,¬ G.Adj x y) :
  2*(G.induce A).edgeSet.ncard+2*(G.induce Aᶜ).edgeSet.ncard=2*G.edgeSet.ncard:=by
 classical
 rw[a6,a6,
   a6]
 have hdegA:∀ x:A,(G.induce A).degree x=G.degree x.1:=by
  intro x;rw[← (G.induce A).card_neighborFinset_eq_degree,← G.card_neighborFinset_eq_degree];refine Finset.card_bij (fun y _=>y.1) ?_ ?_ ?_
  . intro y hy;rw[SimpleGraph.mem_neighborFinset] at hy ⊢;exact hy
  . intro y _ z _ hyz;exact Subtype.ext hyz
  .
   intro y hy;rw[SimpleGraph.mem_neighborFinset] at hy
   have hyA:y∈A:=by by_contra hnot;exact hsep x.1 x.2 y hnot hy
   exact ⟨⟨y,hyA⟩,by rw[SimpleGraph.mem_neighborFinset];exact hy,rfl⟩
 have hdegAc:∀ x:(Aᶜ:Set V),(G.induce Aᶜ).degree x=G.degree x.1:=by
  intro x;rw[← (G.induce Aᶜ).card_neighborFinset_eq_degree,← G.card_neighborFinset_eq_degree];refine Finset.card_bij (fun y _=>y.1) ?_ ?_ ?_
  . intro y hy;rw[SimpleGraph.mem_neighborFinset] at hy ⊢;exact hy
  . intro y _ z _ hyz;exact Subtype.ext hyz
  .
   intro y hy;rw[SimpleGraph.mem_neighborFinset] at hy
   have hyAc:y∈Aᶜ:=by intro hyA;exact hsep y hyA x.1 x.2 (a0 hy)
   exact ⟨⟨y,hyAc⟩,by rw[SimpleGraph.mem_neighborFinset];exact hy,rfl⟩
 simp_rw [hdegA,hdegAc]
 have h1:∑ x:A,G.degree x.1=∑ x∈Finset.univ.filter (·∈A),G.degree x:=by
  refine Finset.sum_bij (fun x _=>x.1) ?_ ?_ ?_ ?_
  . intro x _;rw[Finset.mem_filter];exact ⟨Finset.mem_univ _,x.2⟩
  . intro x _ y _ hxy;exact Subtype.ext hxy
  . intro x hx;rw[Finset.mem_filter] at hx;exact ⟨⟨x,hx.2⟩,Finset.mem_univ _,rfl⟩
  . intro _ _;rfl
 have h2:∑ x:(Aᶜ:Set V),G.degree x.1=
   ∑ x∈Finset.univ.filter (fun z=>¬ z∈A),G.degree x:=by
  refine Finset.sum_bij (fun x _=>x.1) ?_ ?_ ?_ ?_
  . intro x _;rw[Finset.mem_filter];exact ⟨Finset.mem_univ _,x.2⟩
  . intro x _ y _ hxy;exact Subtype.ext hxy
  . intro x hx;rw[Finset.mem_filter] at hx;exact ⟨⟨x,hx.2⟩,Finset.mem_univ _,rfl⟩
  . intro _ _;rfl
 rw[h1,h2,Finset.sum_filter_add_sum_filter_not]
private lemma a9 [Fintype V]
  (G:SimpleGraph V) (v:V) (A B:Set V)
  (hAv:v∉A) (hBv:v∉B) (hAB:Disjoint A B)
  (hcover:∀ x:V,x=v\/x∈A\/x∈B)
  (hsep:∀ x∈A,∀ y∈B,¬ G.Adj x y) :
  2*(G.induce (A∪{v}:Set V)).edgeSet.ncard+
   2*(G.induce (B∪{v}:Set V)).edgeSet.ncard=2*G.edgeSet.ncard:=by
 classical
 let V₁:Set V:=A∪{v};let V₂:Set V:=B∪{v};change 2*(G.induce V₁).edgeSet.ncard+2*(G.induce V₂).edgeSet.ncard=2*G.edgeSet.ncard
 rw[a6,a6,
   a6]
 have hdegA:∀ x:V₁,x.1∈A->(G.induce V₁).degree x=G.degree x.1:=by
  intro x hxA;rw[← (G.induce V₁).card_neighborFinset_eq_degree,← G.card_neighborFinset_eq_degree];refine Finset.card_bij (fun y _=>y.1) ?_ ?_ ?_
  . intro y hy;rw[SimpleGraph.mem_neighborFinset] at hy ⊢;exact hy
  . intro y _ z _ hyz;exact Subtype.ext hyz
  .
   intro y hy;rw[SimpleGraph.mem_neighborFinset] at hy
   have hyV1:y∈V₁:=by
    rcases hcover y with rfl|hyA|hyB
    . exact Or.inr rfl
    . exact Or.inl hyA
    . exact absurd hy (hsep x.1 hxA y hyB)
   exact ⟨⟨y,hyV1⟩,by rw[SimpleGraph.mem_neighborFinset];exact hy,rfl⟩
 have hdegB:∀ x:V₂,x.1∈B->(G.induce V₂).degree x=G.degree x.1:=by
  intro x hxB;rw[← (G.induce V₂).card_neighborFinset_eq_degree,← G.card_neighborFinset_eq_degree];refine Finset.card_bij (fun y _=>y.1) ?_ ?_ ?_
  . intro y hy;rw[SimpleGraph.mem_neighborFinset] at hy ⊢;exact hy
  . intro y _ z _ hyz;exact Subtype.ext hyz
  .
   intro y hy;rw[SimpleGraph.mem_neighborFinset] at hy
   have hyV2:y∈V₂:=by
    rcases hcover y with rfl|hyA|hyB
    . exact Or.inr rfl
    . exact absurd (a0 hy) (hsep y hyA x.1 hxB)
    . exact Or.inl hyB
   exact ⟨⟨y,hyV2⟩,by rw[SimpleGraph.mem_neighborFinset];exact hy,rfl⟩
 have hv1:v∈V₁:=Or.inr rfl;have hv2:v∈V₂:=Or.inr rfl
 have hdegv:(G.induce V₁).degree ⟨v,hv1⟩+(G.induce V₂).degree ⟨v,hv2⟩=G.degree v:=by
  rw[← (G.induce V₁).card_neighborFinset_eq_degree,
    ← (G.induce V₂).card_neighborFinset_eq_degree,← G.card_neighborFinset_eq_degree]
  have h1:((G.induce V₁).neighborFinset ⟨v,hv1⟩).card=
    ((G.neighborFinset v).filter (·∈A)).card:=by
   refine Finset.card_bij (fun y _=>y.1) ?_ ?_ ?_
   .
    intro y hy;rw[SimpleGraph.mem_neighborFinset] at hy;rw[Finset.mem_filter,SimpleGraph.mem_neighborFinset];refine ⟨hy,?_⟩;rcases y.2 with hyA|hyV
    . exact hyA
    . exact absurd (Set.mem_singleton_iff.mp hyV) (G.ne_of_adj hy).symm
   . intro y _ z _ hyz;exact Subtype.ext hyz
   . intro y hy;rw[Finset.mem_filter,SimpleGraph.mem_neighborFinset] at hy;exact ⟨⟨y,Or.inl hy.2⟩,by rw[SimpleGraph.mem_neighborFinset];exact hy.1,rfl⟩
  have h2:((G.induce V₂).neighborFinset ⟨v,hv2⟩).card=
    ((G.neighborFinset v).filter (fun z=>¬ z∈A)).card:=by
   refine Finset.card_bij (fun y _=>y.1) ?_ ?_ ?_
   .
    intro y hy;rw[SimpleGraph.mem_neighborFinset] at hy;rw[Finset.mem_filter,SimpleGraph.mem_neighborFinset];refine ⟨hy,?_⟩;rcases y.2 with hyB|hyV
    . exact fun hyA=>Set.disjoint_left.mp hAB hyA hyB
    . exact absurd (Set.mem_singleton_iff.mp hyV) (G.ne_of_adj hy).symm
   . intro y _ z _ hyz;exact Subtype.ext hyz
   .
    intro y hy;rw[Finset.mem_filter,SimpleGraph.mem_neighborFinset] at hy
    have hyB:y∈B:=by
     rcases hcover y with rfl|hyA|hyB
     . exact absurd hy.1 (G.loopless.irrefl y)
     . exact absurd hyA hy.2
     . exact hyB
    exact ⟨⟨y,Or.inl hyB⟩,by rw[SimpleGraph.mem_neighborFinset];exact hy.1,rfl⟩
  rw[h1,h2,a1]
 have hsum1:∑ x:V₁,(G.induce V₁).degree x=
   ∑ x∈Finset.univ.filter (·∈A),G.degree x+(G.induce V₁).degree ⟨v,hv1⟩:=by
  rw[← Finset.sum_erase_add _ _ (Finset.mem_univ ⟨v,hv1⟩)];congr 1;refine Finset.sum_bij (fun x _=>x.1) ?_ ?_ ?_ ?_
  .
   intro x hx;rw[Finset.mem_erase] at hx;rw[Finset.mem_filter];refine ⟨Finset.mem_univ _,?_⟩;rcases x.2 with hxA|hxV
   . exact hxA
   . exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hxV)) hx.1
  . intro x _ y _ hxy;exact Subtype.ext hxy
  . intro x hx;rw[Finset.mem_filter] at hx;refine ⟨⟨x,Or.inl hx.2⟩,?_,rfl⟩;rw[Finset.mem_erase];refine ⟨fun h=>hAv ?_,Finset.mem_univ _⟩;have hxv:x=v:=congrArg Subtype.val h;exact hxv ▸ hx.2
  .
   intro x hx;rw[Finset.mem_erase] at hx;rcases x.2 with hxA|hxV
   . exact hdegA x hxA
   . exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hxV)) hx.1
 have hsum2:∑ x:V₂,(G.induce V₂).degree x=
   ∑ x∈Finset.univ.filter (·∈B),G.degree x+(G.induce V₂).degree ⟨v,hv2⟩:=by
  rw[← Finset.sum_erase_add _ _ (Finset.mem_univ ⟨v,hv2⟩)];congr 1;refine Finset.sum_bij (fun x _=>x.1) ?_ ?_ ?_ ?_
  .
   intro x hx;rw[Finset.mem_erase] at hx;rw[Finset.mem_filter];refine ⟨Finset.mem_univ _,?_⟩;rcases x.2 with hxB|hxV
   . exact hxB
   . exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hxV)) hx.1
  . intro x _ y _ hxy;exact Subtype.ext hxy
  . intro x hx;rw[Finset.mem_filter] at hx;refine ⟨⟨x,Or.inl hx.2⟩,?_,rfl⟩;rw[Finset.mem_erase];refine ⟨fun h=>hBv ?_,Finset.mem_univ _⟩;have hxv:x=v:=congrArg Subtype.val h;exact hxv ▸ hx.2
  .
   intro x hx;rw[Finset.mem_erase] at hx;rcases x.2 with hxB|hxV
   . exact hdegB x hxB
   . exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hxV)) hx.1
 have hABsum:∑ x∈Finset.univ.filter (·∈A),G.degree x+
   ∑ x∈Finset.univ.filter (·∈B),G.degree x+G.degree v=∑ x:V,G.degree x:=by
  have hdisj:Disjoint (Finset.univ.filter (·∈A)) (Finset.univ.filter (·∈B)):=by rw[Finset.disjoint_left];intro x hxA hxB;rw[Finset.mem_filter] at hxA hxB;exact Set.disjoint_left.mp hAB hxA.2 hxB.2
  rw[← Finset.sum_union hdisj]
  have hunion:Finset.univ.filter (·∈A)∪Finset.univ.filter (·∈B)=Finset.univ.erase v:=by
   ext x
   simp only[Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,
    and_true]
   constructor
   .
    rintro (hxA|hxB)
    . exact fun h=>hAv (h ▸ hxA)
    . exact fun h=>hBv (h ▸ hxB)
   .
    intro hxv;rcases hcover x with rfl|hxA|hxB
    . exact absurd rfl hxv
    . exact Or.inl hxA
    . exact Or.inr hxB
  rw[hunion,Finset.sum_erase_add _ _ (Finset.mem_univ v)]
 omega
end GraphHelpers
section a10
variable {V:Type*}
private structure a10 (G:SimpleGraph V) (m:ℕ) where
 val:Fin (m+1)->V
 inj:Function.Injective val
 adj:∀ i:Fin m,G.Adj (val i.castSucc) (val i.succ)
private def a10.tail {G:SimpleGraph V} {m:ℕ} (p:a10 G (m+1)):a10 G m where
 val i:=p.val i.succ
 inj _ _ h:=Fin.succ_injective _ (p.inj h)
 adj i:=p.adj i.succ
private def a10.toWalk {G:SimpleGraph V} :
  ∀ {m:ℕ} (p:a10 G m),G.Walk (p.val 0) (p.val (Fin.last m))
 | 0,_=>SimpleGraph.Walk.nil
 | _+1,p=>
  SimpleGraph.Walk.cons (by simpa using p.adj 0:G.Adj (p.val 0) (p.val (Fin.succ 0)))
   p.tail.toWalk
private lemma a10.toWalk_length {G:SimpleGraph V} :
  ∀ {m:ℕ} (p:a10 G m),p.toWalk.length=m
 | 0,_=>rfl
 | _+1,p=>congrArg (·+1) (a10.toWalk_length p.tail)
private lemma a10.toWalk_support {G:SimpleGraph V} :
  ∀ {m:ℕ} (p:a10 G m),p.toWalk.support=List.ofFn p.val
 | 0,p=>by simp[a10.toWalk,List.ofFn_succ]
 | _+1,p=>by change p.val 0 :: p.tail.toWalk.support=List.ofFn p.val;rw[a10.toWalk_support p.tail,List.ofFn_succ (f:=p.val)];rfl
private lemma a10.mem_toWalk_edges {G:SimpleGraph V} :
  ∀ {m:ℕ} (p:a10 G m) {e:Sym2 V},
   e∈p.toWalk.edges->∃ i:Fin m,e=s(p.val i.castSucc,p.val i.succ)
 | 0,_,_,he=>by simp[a10.toWalk] at he
 | _+1,p,e,he=>by
  change e∈s(p.val 0,p.val (Fin.succ 0)) :: p.tail.toWalk.edges at he;rw[List.mem_cons] at he;rcases he with rfl|htail
  . exact ⟨0,rfl⟩
  . rcases a10.mem_toWalk_edges p.tail htail with ⟨i,hi⟩;exact ⟨i.succ,hi⟩
private lemma a10.toCycle {G:SimpleGraph V} {m:ℕ} (p:a10 G m)
  (hm:2<=m) (hclose:G.Adj (p.val (Fin.last m)) (p.val 0)) :
  m+1∈G.cycleLengths:=by
 refine ⟨p.val (Fin.last m),SimpleGraph.Walk.cons hclose p.toWalk,?_,?_⟩
 .
  rw[SimpleGraph.Walk.cons_isCycle_iff];refine ⟨?_,?_⟩
  . rw[SimpleGraph.Walk.isPath_def,p.toWalk_support];exact List.nodup_ofFn.mpr p.inj
  .
   intro hmem;rcases p.mem_toWalk_edges hmem with ⟨i,hi⟩;rw[Sym2.eq_iff] at hi;rcases hi with ⟨h1,_⟩|⟨h1,h2⟩
   .
    have:=congrArg Fin.val (p.inj h1)
    simp at this;omega
   . have h1':=congrArg Fin.val (p.inj h1);have h2':=congrArg Fin.val (p.inj h2);simp at h1' h2';omega
 . rw[SimpleGraph.Walk.length_cons,p.toWalk_length]
private def a10.cons {G:SimpleGraph V} {m:ℕ} (p:a10 G m)
  (w:V) (hw:w∉Set.range p.val) (hadj:G.Adj w (p.val 0)):a10 G (m+1) where
 val i:=Fin.cases w p.val i
 inj:=by
  intro a b hab;cases a using Fin.cases <;> cases b using Fin.cases
  . rfl
  . exact absurd ⟨_,hab.symm⟩ hw
  . exact absurd ⟨_,hab⟩ hw
  . exact congrArg Fin.succ (p.inj hab)
 adj i:=by
  cases i using Fin.cases
  . exact hadj
  . exact p.adj _
private def a10.pref {G:SimpleGraph V} {m r:ℕ} (p:a10 G m) (hr:r<=m) :
  a10 G r where
 val i:=p.val ⟨i.val,by omega⟩
 inj a b hab:=Fin.ext (by
  have:=congrArg Fin.val (p.inj hab)
  simpa using this)
 adj i:=by have h:=p.adj ⟨i.val,by omega⟩;simpa using h
private lemma a11 {n c a b:ℕ} (hc:c < n) (ha:a < n) (hb:b < n)
  (h:(c+a) % n=(c+b) % n):a=b:=by
 have h1:c+a < n\/(n<=c+a/\c+a-n < n):=by omega
 have h2:c+b < n\/(n<=c+b/\c+b-n < n):=by omega
 rcases h1 with h1|⟨h1l,h1u⟩ <;> rcases h2 with h2|⟨h2l,h2u⟩
 . rw[Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at h;omega
 . rw[Nat.mod_eq_of_lt h1,Nat.mod_eq_sub_mod h2l,Nat.mod_eq_of_lt h2u] at h;omega
 . rw[Nat.mod_eq_sub_mod h1l,Nat.mod_eq_of_lt h1u,Nat.mod_eq_of_lt h2] at h;omega
 .
  rw[Nat.mod_eq_sub_mod h1l,Nat.mod_eq_of_lt h1u,
   Nat.mod_eq_sub_mod h2l,Nat.mod_eq_of_lt h2u] at h;omega
private def a10.extendCycle {G:SimpleGraph V} {m:ℕ} (p:a10 G m)
  (hclose:G.Adj (p.val 0) (p.val (Fin.last m)))
  (idx:Fin (m+1)) (w:V) (hw:w∉Set.range p.val)
  (hadj:G.Adj (p.val idx) w):a10 G (m+1) where
 val:=Fin.cases w
  (fun t:Fin (m+1)=>p.val ⟨(idx.val+t.val) % (m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩)
 inj:=by
  intro a b hab;cases a using Fin.cases with
  | zero=>
   cases b using Fin.cases with
   | zero=>rfl
   | succ j=>exact absurd ⟨_,hab.symm⟩ hw
  | succ i=>
   cases b using Fin.cases with
   | zero=>exact absurd ⟨_,hab⟩ hw
   | succ j=>
    have hmod:(idx.val+i.val) % (m+1)=(idx.val+j.val) % (m+1):=by
     have:=congrArg Fin.val (p.inj hab)
     simpa using this
    exact congrArg Fin.succ (Fin.ext (a11 idx.isLt i.isLt j.isLt hmod))
 adj i:=by
  cases i using Fin.cases with
  | zero=>
   have h0:(⟨(idx.val+0) % (m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩:Fin (m+1))=idx:=
    Fin.ext (by simp[Nat.mod_eq_of_lt idx.isLt])
   change G.Adj w (p.val ⟨(idx.val+0) % (m+1),_⟩);rw[h0];exact a0 hadj
  | succ j=>
   change G.Adj
    (p.val ⟨(idx.val+j.val) % (m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩)
    (p.val ⟨(idx.val+(j.val+1)) % (m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩)
   set a:=(idx.val+j.val) % (m+1) with ha_def;have ha_lt:a < m+1:=Nat.mod_lt _ (Nat.succ_pos m)
   have hmod_step:(idx.val+(j.val+1)) % (m+1)=(a+1) % (m+1):=by rw[show idx.val+(j.val+1)=(idx.val+j.val)+1 by omega,Nat.add_mod,← ha_def];simp
   by_cases ha_eq:a=m
   .
    have hnext:(idx.val+(j.val+1)) % (m+1)=0:=by rw[hmod_step,ha_eq];simp
    have h1:(⟨a,ha_lt⟩:Fin (m+1))=Fin.last m:=Fin.ext ha_eq
    have h2:(⟨(idx.val+(j.val+1)) % (m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩ :
      Fin (m+1))=0:=Fin.ext hnext
    rw[h1,h2];exact a0 hclose
   .
    have ha_m:a < m:=by omega
    have hnext:(idx.val+(j.val+1)) % (m+1)=a+1:=by rw[hmod_step,Nat.mod_eq_of_lt (by omega)]
    have h1:(⟨a,ha_lt⟩:Fin (m+1))=(⟨a,ha_m⟩:Fin m).castSucc:=rfl
    have h2:(⟨(idx.val+(j.val+1)) % (m+1),Nat.mod_lt _ (Nat.succ_pos m)⟩ :
      Fin (m+1))=(⟨a,ha_m⟩:Fin m).succ:=Fin.ext hnext
    rw[h1,h2];exact p.adj ⟨a,ha_m⟩
end a10
section HamiltonianEndpoint
private lemma a12 {r d:ℕ} (H:SimpleGraph (Fin (r+1)))
  [DecidableRel H.Adj]
  (hr:2<=r) (hd:r+2<=2*d)
  (hchain:∀ i:Fin r,H.Adj i.castSucc i.succ)
  (hclose:H.Adj 0 (Fin.last r))
  (hdeg:∀ i:Fin (r+1),i≠Fin.last r->
   (∃ q:a10 H r,q.val 0=i/\q.val (Fin.last r)=Fin.last r)->
   d<=H.degree i) :
  ∀ i:Fin (r+1),i≠Fin.last r->
   ∃ q:a10 H r,q.val 0=i/\q.val (Fin.last r)=Fin.last r:=by
 classical
 have hadj_step:∀ a b:Fin (r+1),a.val+1=b.val\/b.val+1=a.val->H.Adj a b:=by
  intro a b h;rcases h with h|h
  .
   have ha:a.val < r:=by omega
   have h1:a=(⟨a.val,ha⟩:Fin r).castSucc:=Fin.ext rfl;have h2:b=(⟨a.val,ha⟩:Fin r).succ:=Fin.ext h.symm;rw[h1,h2];exact hchain ⟨a.val,ha⟩
  .
   have hb:b.val < r:=by omega
   have h1:b=(⟨b.val,hb⟩:Fin r).castSucc:=Fin.ext rfl;have h2:a=(⟨b.val,hb⟩:Fin r).succ:=Fin.ext h.symm;rw[h1,h2];exact a0 (hchain ⟨b.val,hb⟩)
 let X:Fin (r+1)->Prop:=fun i=>
  ∃ q:a10 H r,q.val 0=i/\q.val (Fin.last r)=Fin.last r
 have hX0:X 0:=⟨⟨id,Function.injective_id,fun i=>hchain i⟩,rfl,rfl⟩
 have hXlast:X ⟨r-1,by omega⟩:=by
  refine ⟨⟨fun t=>if t.val < r then ⟨r-1-t.val,by omega⟩ else Fin.last r,?_,?_⟩,?_,?_⟩
  .
   intro a b hab;by_cases ha:a.val < r <;> by_cases hb:b.val < r <;> simp only[ha,hb,↓reduceIte] at hab
   . have:=congrArg Fin.val hab;simp at this;exact Fin.ext (by omega)
   . have:=congrArg Fin.val hab;simp[Fin.last] at this;omega
   . have:=congrArg Fin.val hab;simp[Fin.last] at this;omega
   . exact Fin.ext (by omega)
  .
   intro t;have ht:t.val < r:=t.isLt;by_cases ht1:t.val+1 < r
   . simp only[Fin.val_castSucc,ht,↓reduceIte,Fin.val_succ,ht1];exact hadj_step _ _ (Or.inr (by simp;omega))
   . simp only[Fin.val_castSucc,ht,↓reduceIte,Fin.val_succ,ht1];have h0:(⟨r-1-t.val,by omega⟩:Fin (r+1))=0:=Fin.ext (by simp;omega);rw[h0];exact hclose
  . simp only[Fin.val_zero,show 0 < r by omega,↓reduceIte,Nat.sub_zero]
  . simp[Fin.last]
 by_contra hnotall;push Not at hnotall;rcases hnotall with ⟨i₀,hi₀_ne,hi₀_notX⟩
 have hex:∃ n:ℕ,∃ hn:n < r,¬ X ⟨n,by omega⟩:=by
  refine ⟨i₀.val,?_,?_⟩
  .
   have:=i₀.isLt
   have:i₀.val≠r:=fun h=>hi₀_ne (Fin.ext h)
   omega
  .
   rintro ⟨q,hq0,hqlast⟩
   exact hi₀_notX q (by simpa using hq0) hqlast
 let s:=Nat.find hex;have hs_spec:∃ hn:s < r,¬ X ⟨s,by omega⟩:=Nat.find_spec hex;rcases hs_spec with ⟨hs_lt,hs_notX⟩
 have hs_min:∀ n < s,∀ hn:n < r,X ⟨n,by omega⟩:=by intro n hns hn;by_contra hnot;exact Nat.find_min hex hns ⟨hn,hnot⟩
 have hs_pos:1<=s:=by
  by_contra h0;have hs0:s=0:=by omega
  apply hs_notX;simpa[hs0] using hX0
 have hs_le:s<=r-2:=by
  by_contra hge;have hsr:s=r-1:=by omega
  apply hs_notX;simpa[hsr] using hXlast
 let y:Fin (r+1):=⟨s,by omega⟩;let b₁:Fin (r+1):=⟨s-1,by omega⟩;let aₚ:Fin (r+1):=⟨r-1,by omega⟩;let z:Fin (r+1):=Fin.last r;have hb₁_X:X b₁:=hs_min (s-1) (by omega) (by omega);have haₚ_X:X aₚ:=hXlast
 have hdeg_b₁:d<=H.degree b₁:=
  hdeg b₁ (by intro h;have:=congrArg Fin.val h;simp[b₁,Fin.last] at this;omega) hb₁_X
 have hdeg_aₚ:d<=H.degree aₚ:=
  hdeg aₚ (by intro h;have:=congrArg Fin.val h;simp[aₚ,Fin.last] at this;omega) haₚ_X
 let φ:Fin (r+1)->Fin (r+1):=fun k=>
  if hk1:k.val+1 < s then ⟨k.val+1,by omega⟩
  else if k.val=r then 0
  else ⟨k.val-1,by have:=k.isLt;omega⟩
 let S₁:Finset (Fin (r+1)):=(H.neighborFinset b₁).erase y;let S₂:Finset (Fin (r+1)):=(H.neighborFinset aₚ).erase z
 have hy_mem:y∈H.neighborFinset b₁:=by rw[SimpleGraph.mem_neighborFinset];exact hadj_step b₁ y (Or.inl (by simp[b₁,y];omega))
 have hz_mem:z∈H.neighborFinset aₚ:=by rw[SimpleGraph.mem_neighborFinset];exact hadj_step aₚ z (Or.inl (by simp[aₚ,z,Fin.last];omega))
 have hcard_S₁:d-1<=S₁.card:=by
  dsimp only [S₁]
  have:=Finset.card_erase_add_one hy_mem
  rw[H.card_neighborFinset_eq_degree] at this;omega
 have hcard_S₂:d-1<=S₂.card:=by
  dsimp only [S₂]
  have:=Finset.card_erase_add_one hz_mem
  rw[H.card_neighborFinset_eq_degree] at this;omega
 have hS₁_ne:∀ k∈S₁,k.val≠s/\k.val≠s-1:=by intro k hk;rw[Finset.mem_erase,SimpleGraph.mem_neighborFinset] at hk;refine ⟨fun h=>hk.1 (Fin.ext h),fun h=>?_⟩;have hkb:k=b₁:=Fin.ext h;exact H.loopless.irrefl b₁ (hkb ▸ hk.2)
 have hφ_inj:Set.InjOn φ S₁:=by intro k₁ hk₁ k₂ hk₂ heq;have h1:=hS₁_ne k₁ hk₁;have h2:=hS₁_ne k₂ hk₂;have hk₁_lt:=k₁.isLt;have hk₂_lt:=k₂.isLt;have hv:=congrArg Fin.val heq;simp only[φ] at hv;split_ifs at hv <;> simp at hv <;> exact Fin.ext (by omega)
 have hφ_mem:∀ k∈S₁,φ k∈(Finset.univ.erase z).erase aₚ:=by
  intro k hk;have h1:=hS₁_ne k hk;have hk_lt:=k.isLt;rw[Finset.mem_erase,Finset.mem_erase];refine ⟨?_,?_,Finset.mem_univ _⟩
  . intro h;have hv:=congrArg Fin.val h;simp only[φ,aₚ] at hv;split_ifs at hv <;> simp at hv <;> omega
  . intro h;have hv:=congrArg Fin.val h;simp only[φ,z,Fin.last] at hv;split_ifs at hv <;> simp at hv <;> omega
 have hS₂_sub:S₂⊆(Finset.univ.erase z).erase aₚ:=by intro k hk;rw[Finset.mem_erase,SimpleGraph.mem_neighborFinset] at hk;rw[Finset.mem_erase,Finset.mem_erase];exact ⟨fun h=>H.loopless.irrefl aₚ (h ▸ hk.2),hk.1,Finset.mem_univ _⟩
 have hdisj:Disjoint (S₁.image φ) S₂:=by
  rw[Finset.disjoint_left];intro u hu1 hu2;rw[Finset.mem_image] at hu1;rcases hu1 with ⟨k,hkS₁,rfl⟩;have hkne:=hS₁_ne k hkS₁
  have hk_b1:H.Adj b₁ k:=by rw[Finset.mem_erase,SimpleGraph.mem_neighborFinset] at hkS₁;exact hkS₁.2
  have hk_ap:H.Adj aₚ (φ k):=by rw[Finset.mem_erase,SimpleGraph.mem_neighborFinset] at hu2;exact hu2.2
  have hk_lt:=k.isLt;apply hs_notX;change X y;by_cases hcase1:k.val+1 < s
  ·
   have hφ_eq:φ k=⟨k.val+1,by omega⟩:=by simp only[φ];rw[dif_pos hcase1]
   rw[hφ_eq] at hk_ap
   let f:Fin (r+1)->Fin (r+1):=fun t=>
    if ht1:t.val<=r-1-s then ⟨s+t.val,by omega⟩
    else if ht2:t.val<=r-2-k.val then ⟨k.val+1+(t.val-(r-s)),by omega⟩
    else if ht3:t.val < r then ⟨r-1-t.val,by omega⟩
    else z
   refine ⟨⟨f,?_,?_⟩,?_,?_⟩
   . intro a b hab;have ha:=a.isLt;have hb:=b.isLt;have hv:=congrArg Fin.val hab;simp only[f,z,Fin.last] at hv;split_ifs at hv <;> simp at hv <;> exact Fin.ext (by omega)
   .
    intro t;have ht:=t.isLt;simp only[f,Fin.val_castSucc,Fin.val_succ];by_cases h1:t.val < r-1-s
    .
     have h1a:t.val<=r-1-s:=by omega
     have h1b:t.val+1<=r-1-s:=by omega
     simp only[h1a,h1b,↓reduceDIte];exact hadj_step _ _ (Or.inl (by simp;omega))
    .
     by_cases h2:t.val=r-1-s
     .
      have h2a:t.val<=r-1-s:=by omega
      have h2b:¬ t.val+1<=r-1-s:=by omega
      have h2c:t.val+1<=r-2-k.val:=by omega
      simp only[h2a,h2b,h2c,↓reduceDIte];have he1:(⟨s+t.val,by omega⟩:Fin (r+1))=aₚ:=Fin.ext (by simp[aₚ];omega)
      have he2:(⟨k.val+1+(t.val+1-(r-s)),by omega⟩:Fin (r+1))=
        ⟨k.val+1,by omega⟩:=Fin.ext (by simp;omega)
      rw[he1,he2];exact hk_ap
     .
      by_cases h3:t.val < r-2-k.val
      .
       have h3a:¬ t.val<=r-1-s:=by omega
       have h3b:t.val<=r-2-k.val:=by omega
       have h3c:¬ t.val+1<=r-1-s:=by omega
       have h3d:t.val+1<=r-2-k.val:=by omega
       simp only[h3a,h3b,h3c,h3d,↓reduceDIte];exact hadj_step _ _ (Or.inl (by simp;omega))
      .
       by_cases h4:t.val=r-2-k.val
       .
        have h4a:¬ t.val<=r-1-s:=by omega
        have h4b:t.val<=r-2-k.val:=by omega
        have h4c:¬ t.val+1<=r-1-s:=by omega
        have h4d:¬ t.val+1<=r-2-k.val:=by omega
        have h4e:t.val+1 < r:=by omega
        simp only[h4a,h4b,h4c,h4d,h4e,↓reduceDIte]
        have he1:(⟨k.val+1+(t.val-(r-s)),by omega⟩:Fin (r+1))=b₁:=
         Fin.ext (by simp[b₁];omega)
        have he2:(⟨r-1-(t.val+1),by omega⟩:Fin (r+1))=k:=
         Fin.ext (by simp;omega)
        rw[he1,he2];exact hk_b1
       .
        by_cases h5:t.val < r-1
        .
         have h5a:¬ t.val<=r-1-s:=by omega
         have h5b:¬ t.val<=r-2-k.val:=by omega
         have h5c:t.val < r:=by omega
         have h5d:¬ t.val+1<=r-1-s:=by omega
         have h5e:¬ t.val+1<=r-2-k.val:=by omega
         have h5f:t.val+1 < r:=by omega
         simp only[h5a,h5b,h5c,h5d,h5e,h5f,↓reduceDIte];exact hadj_step _ _ (Or.inr (by simp;omega))
        .
         have h6a:¬ t.val<=r-1-s:=by omega
         have h6b:¬ t.val<=r-2-k.val:=by omega
         have h6c:t.val < r:=by omega
         have h6d:¬ t.val+1<=r-1-s:=by omega
         have h6e:¬ t.val+1<=r-2-k.val:=by omega
         have h6f:¬ t.val+1 < r:=by omega
         simp only[h6a,h6b,h6c,h6d,h6e,h6f,↓reduceDIte]
         have he1:(⟨r-1-t.val,by omega⟩:Fin (r+1))=0:=
          Fin.ext (by simp;omega)
         rw[he1];exact hclose
   . simp only[f,Fin.val_zero,Nat.zero_le,↓reduceDIte,add_zero,y]
   .
    simp only[f,Fin.val_last];have hnot1:¬ r<=r-1-s:=by omega
    have hnot2:¬ r<=r-2-k.val:=by omega
    have hnot3:¬ r < r:=Nat.lt_irrefl r;simp only[hnot1,hnot2,hnot3,↓reduceDIte,z]
  .
   by_cases hcase2:k.val=r
   ·
    have hφ_eq:φ k=0:=by simp only[φ];rw[dif_neg hcase1,if_pos hcase2]
    rw[hφ_eq] at hk_ap;have hk_eq:k=z:=Fin.ext hcase2;rw[hk_eq] at hk_b1
    let f:Fin (r+1)->Fin (r+1):=fun t=>
     if ht1:t.val<=r-1-s then ⟨s+t.val,by omega⟩
     else if ht2:t.val < r then ⟨t.val-(r-s),by omega⟩
     else z
    refine ⟨⟨f,?_,?_⟩,?_,?_⟩
    . intro a b hab;have ha:=a.isLt;have hb:=b.isLt;have hv:=congrArg Fin.val hab;simp only[f,z,Fin.last] at hv;split_ifs at hv <;> simp at hv <;> exact Fin.ext (by omega)
    .
     intro t;have ht:=t.isLt;simp only[f,Fin.val_castSucc,Fin.val_succ];by_cases h1:t.val < r-1-s
     .
      have h1a:t.val<=r-1-s:=by omega
      have h1b:t.val+1<=r-1-s:=by omega
      simp only[h1a,h1b,↓reduceDIte];exact hadj_step _ _ (Or.inl (by simp;omega))
     .
      by_cases h2:t.val=r-1-s
      .
       have h2a:t.val<=r-1-s:=by omega
       have h2b:¬ t.val+1<=r-1-s:=by omega
       have h2c:t.val+1 < r:=by omega
       simp only[h2a,h2b,h2c,↓reduceDIte]
       have he1:(⟨s+t.val,by omega⟩:Fin (r+1))=aₚ:=
        Fin.ext (by simp[aₚ];omega)
       have he2:(⟨t.val+1-(r-s),by omega⟩:Fin (r+1))=0:=
        Fin.ext (by simp;omega)
       rw[he1,he2];exact hk_ap
      .
       by_cases h3:t.val < r-1
       .
        have h3a:¬ t.val<=r-1-s:=by omega
        have h3b:t.val < r:=by omega
        have h3c:¬ t.val+1<=r-1-s:=by omega
        have h3d:t.val+1 < r:=by omega
        simp only[h3a,h3b,h3c,h3d,↓reduceDIte];exact hadj_step _ _ (Or.inl (by simp;omega))
       .
        have h4a:¬ t.val<=r-1-s:=by omega
        have h4b:t.val < r:=by omega
        have h4c:¬ t.val+1<=r-1-s:=by omega
        have h4d:¬ t.val+1 < r:=by omega
        simp only[h4a,h4b,h4c,h4d,↓reduceDIte]
        have he1:(⟨t.val-(r-s),by omega⟩:Fin (r+1))=b₁:=
         Fin.ext (by simp[b₁];omega)
        rw[he1];exact hk_b1
    . simp only[f,Fin.val_zero,Nat.zero_le,↓reduceDIte,add_zero,y]
    .
     simp only[f,Fin.val_last];have hnot1:¬ r<=r-1-s:=by omega
     have hnot2:¬ r < r:=Nat.lt_irrefl r;simp only[hnot1,hnot2,↓reduceDIte,z]
   ·
    have hks:s+1<=k.val:=by omega
    have hφ_eq:φ k=⟨k.val-1,by omega⟩:=by simp only[φ];rw[dif_neg hcase1,if_neg hcase2]
    rw[hφ_eq] at hk_ap;by_cases hkr:k.val=r-1
    ·
     have hk_eq:k=aₚ:=Fin.ext hkr;rw[hk_eq] at hk_b1
     let f:Fin (r+1)->Fin (r+1):=fun t=>
      if ht1:t.val<=r-1-s then ⟨s+t.val,by omega⟩
      else if ht2:t.val < r then ⟨r-1-t.val,by omega⟩
      else z
     refine ⟨⟨f,?_,?_⟩,?_,?_⟩
     . intro a b hab;have ha:=a.isLt;have hb:=b.isLt;have hv:=congrArg Fin.val hab;simp only[f,z,Fin.last] at hv;split_ifs at hv <;> simp at hv <;> exact Fin.ext (by omega)
     .
      intro t;have ht:=t.isLt;simp only[f,Fin.val_castSucc,Fin.val_succ];by_cases h1:t.val < r-1-s
      .
       have h1a:t.val<=r-1-s:=by omega
       have h1b:t.val+1<=r-1-s:=by omega
       simp only[h1a,h1b,↓reduceDIte];exact hadj_step _ _ (Or.inl (by simp;omega))
      .
       by_cases h2:t.val=r-1-s
       .
        have h2a:t.val<=r-1-s:=by omega
        have h2b:¬ t.val+1<=r-1-s:=by omega
        have h2c:t.val+1 < r:=by omega
        simp only[h2a,h2b,h2c,↓reduceDIte]
        have he1:(⟨s+t.val,by omega⟩:Fin (r+1))=aₚ:=
         Fin.ext (by simp[aₚ];omega)
        have he2:(⟨r-1-(t.val+1),by omega⟩:Fin (r+1))=b₁:=
         Fin.ext (by simp[b₁];omega)
        rw[he1,he2];exact a0 hk_b1
       .
        by_cases h3:t.val < r-1
        .
         have h3a:¬ t.val<=r-1-s:=by omega
         have h3b:t.val < r:=by omega
         have h3c:¬ t.val+1<=r-1-s:=by omega
         have h3d:t.val+1 < r:=by omega
         simp only[h3a,h3b,h3c,h3d,↓reduceDIte];exact hadj_step _ _ (Or.inr (by simp;omega))
        .
         have h4a:¬ t.val<=r-1-s:=by omega
         have h4b:t.val < r:=by omega
         have h4c:¬ t.val+1<=r-1-s:=by omega
         have h4d:¬ t.val+1 < r:=by omega
         simp only[h4a,h4b,h4c,h4d,↓reduceDIte]
         have he1:(⟨r-1-t.val,by omega⟩:Fin (r+1))=0:=
          Fin.ext (by simp;omega)
         rw[he1];exact hclose
     . simp only[f,Fin.val_zero,Nat.zero_le,↓reduceDIte,add_zero,y]
     .
      simp only[f,Fin.val_last];have hnot1:¬ r<=r-1-s:=by omega
      have hnot2:¬ r < r:=Nat.lt_irrefl r;simp only[hnot1,hnot2,↓reduceDIte,z]
    ·
     let f:Fin (r+1)->Fin (r+1):=fun t=>
      if ht1:t.val<=k.val-1-s then ⟨s+t.val,by omega⟩
      else if ht2:t.val<=r-1-s then ⟨r-1+k.val-s-t.val,by omega⟩
      else if ht3:t.val < r then ⟨r-1-t.val,by omega⟩
      else z
     refine ⟨⟨f,?_,?_⟩,?_,?_⟩
     . intro a b hab;have ha:=a.isLt;have hb:=b.isLt;have hv:=congrArg Fin.val hab;simp only[f,z,Fin.last] at hv;split_ifs at hv <;> simp at hv <;> exact Fin.ext (by omega)
     .
      intro t;have ht:=t.isLt;simp only[f,Fin.val_castSucc,Fin.val_succ];by_cases h1:t.val < k.val-1-s
      .
       have h1a:t.val<=k.val-1-s:=by omega
       have h1b:t.val+1<=k.val-1-s:=by omega
       simp only[h1a,h1b,↓reduceDIte];exact hadj_step _ _ (Or.inl (by simp;omega))
      .
       by_cases h2:t.val=k.val-1-s
       .
        have h2a:t.val<=k.val-1-s:=by omega
        have h2b:¬ t.val+1<=k.val-1-s:=by omega
        have h2c:t.val+1<=r-1-s:=by omega
        simp only[h2a,h2b,h2c,↓reduceDIte]
        have he1:(⟨s+t.val,by omega⟩:Fin (r+1))=⟨k.val-1,by omega⟩:=
         Fin.ext (by simp;omega)
        have he2:(⟨r-1+k.val-s-(t.val+1),by omega⟩:Fin (r+1))=aₚ:=
         Fin.ext (by simp[aₚ];omega)
        rw[he1,he2];exact a0 hk_ap
       .
        by_cases h3:t.val < r-1-s
        .
         have h3a:¬ t.val<=k.val-1-s:=by omega
         have h3b:t.val<=r-1-s:=by omega
         have h3c:¬ t.val+1<=k.val-1-s:=by omega
         have h3d:t.val+1<=r-1-s:=by omega
         simp only[h3a,h3b,h3c,h3d,↓reduceDIte];exact hadj_step _ _ (Or.inr (by simp;omega))
        .
         by_cases h4:t.val=r-1-s
         .
          have h4a:¬ t.val<=k.val-1-s:=by omega
          have h4b:t.val<=r-1-s:=by omega
          have h4c:¬ t.val+1<=k.val-1-s:=by omega
          have h4d:¬ t.val+1<=r-1-s:=by omega
          have h4e:t.val+1 < r:=by omega
          simp only[h4a,h4b,h4c,h4d,h4e,↓reduceDIte]
          have he1:(⟨r-1+k.val-s-t.val,by omega⟩:Fin (r+1))=k:=
           Fin.ext (by simp;omega)
          have he2:(⟨r-1-(t.val+1),by omega⟩:Fin (r+1))=b₁:=
           Fin.ext (by simp[b₁];omega)
          rw[he1,he2];exact a0 hk_b1
         .
          by_cases h5:t.val < r-1
          .
           have h5a:¬ t.val<=k.val-1-s:=by omega
           have h5b:¬ t.val<=r-1-s:=by omega
           have h5c:t.val < r:=by omega
           have h5d:¬ t.val+1<=k.val-1-s:=by omega
           have h5e:¬ t.val+1<=r-1-s:=by omega
           have h5f:t.val+1 < r:=by omega
           simp only[h5a,h5b,h5c,h5d,h5e,h5f,↓reduceDIte];exact hadj_step _ _ (Or.inr (by simp;omega))
          .
           have h6a:¬ t.val<=k.val-1-s:=by omega
           have h6b:¬ t.val<=r-1-s:=by omega
           have h6c:t.val < r:=by omega
           have h6d:¬ t.val+1<=k.val-1-s:=by omega
           have h6e:¬ t.val+1<=r-1-s:=by omega
           have h6f:¬ t.val+1 < r:=by omega
           simp only[h6a,h6b,h6c,h6d,h6e,h6f,↓reduceDIte]
           have he1:(⟨r-1-t.val,by omega⟩:Fin (r+1))=0:=
            Fin.ext (by simp;omega)
           rw[he1];exact hclose
     . simp only[f,Fin.val_zero,Nat.zero_le,↓reduceDIte,add_zero,y]
     .
      simp only[f,Fin.val_last];have hnot1:¬ r<=k.val-1-s:=by omega
      have hnot2:¬ r<=r-1-s:=by omega
      have hnot3:¬ r < r:=Nat.lt_irrefl r;simp only[hnot1,hnot2,hnot3,↓reduceDIte,z]
 have hsub:S₁.image φ∪S₂⊆(Finset.univ.erase z).erase aₚ:=by
  intro u hu;rw[Finset.mem_union] at hu;rcases hu with hu1|hu2
  . rw[Finset.mem_image] at hu1;rcases hu1 with ⟨k,hk,rfl⟩;exact hφ_mem k hk
  . exact hS₂_sub hu2
 have hcard_target:((Finset.univ.erase z).erase aₚ).card=r-1:=by
  have hap_mem:aₚ∈Finset.univ.erase z:=by
   rw[Finset.mem_erase]
   exact ⟨by intro h;have:=congrArg Fin.val h;simp[aₚ,z,Fin.last] at this;omega,
    Finset.mem_univ _⟩
  have h1:=Finset.card_erase_add_one hap_mem;have h2:(Finset.univ.erase z).card=r:=by simp
  omega
 have hcard_union:(S₁.image φ∪S₂).card<=r-1:=by
  calc (S₁.image φ∪S₂).card
    <=((Finset.univ.erase z).erase aₚ).card:=Finset.card_le_card hsub
   _=r-1:=hcard_target
 rw[Finset.card_union_of_disjoint hdisj,Finset.card_image_of_injOn hφ_inj] at hcard_union;omega
end HamiltonianEndpoint
section DiracTwoConnected
private lemma a13 {V:Type*} [Fintype V] (G:SimpleGraph V)
  [DecidableEq V] [DecidableRel G.Adj]
  {d:ℕ} (hd:2<=d) (hn:3<=Fintype.card V)
  (hconn:G.Connected)
  (h2conn:∀ v:V,(G.induce ({v}ᶜ:Set V)).Connected)
  (hmindeg:∀ v:V,d<=G.degree v) :
  ∃ m∈G.cycleLengths,min (Fintype.card V) (2*d)<=m:=by
 classical
 have hVne:Nonempty V:=Fintype.card_pos_iff.mp (by omega);let n:=Fintype.card V
 have hlen_le:∀ l,Nonempty (a10 G l)->l<=n:=by
  intro l ⟨p⟩
  have:=Fintype.card_le_of_injective p.val p.inj
  simp only[Fintype.card_fin] at this;omega
 let Slen:Finset ℕ:=(Finset.range (n+1)).filter (fun l=>Nonempty (a10 G l))
 have h0_mem:0∈Slen:=by rw[Finset.mem_filter,Finset.mem_range];refine ⟨by omega,?_⟩;obtain ⟨v₀⟩:=hVne;exact ⟨⟨fun _=>v₀,fun a b _=>Fin.ext (by omega),fun i=>Fin.elim0 i⟩⟩
 let m:=Slen.max' ⟨0,h0_mem⟩;have hm_mem:m∈Slen:=Finset.max'_mem Slen ⟨0,h0_mem⟩;have hm_ex:Nonempty (a10 G m):=(Finset.mem_filter.mp hm_mem).2
 have hm_max:∀ l,Nonempty (a10 G l)->l<=m:=by intro l hl;apply Finset.le_max';rw[Finset.mem_filter,Finset.mem_range];exact ⟨Nat.lt_succ_of_le (hlen_le l hl),hl⟩
 have hnbr_mem:∀ (q:a10 G m) (w:V),G.Adj (q.val 0) w->w∈Set.range q.val:=by intro q w hadj;by_contra hnot;have hle:=hm_max (m+1) ⟨q.cons w hnot (a0 hadj)⟩;omega
 let Srad:Finset ℕ:=(Finset.range (m+1)).filter (fun r=>
  2<=r/\∃ (q:a10 G m) (hr:r < m+1),G.Adj (q.val 0) (q.val ⟨r,hr⟩))
 have hSrad_ne:Srad.Nonempty:=by
  rcases hm_ex with ⟨q₀⟩
  have hdeg0:d<=(G.neighborFinset (q₀.val 0)).card:=by rw[G.card_neighborFinset_eq_degree];exact hmindeg (q₀.val 0)
  have hm_pos:0 < m:=by
   by_contra hm0;have hm0':m=0:=by omega
   have hsub:G.neighborFinset (q₀.val 0)=∅:=by ext w;simp only[SimpleGraph.mem_neighborFinset,Finset.notMem_empty,iff_false];intro hadj;rcases hnbr_mem q₀ w hadj with ⟨i,hi⟩;have hi0:i=0:=Fin.ext (by omega);rw[hi0] at hi;exact G.loopless.irrefl _ (hi ▸ hadj)
   rw[hsub] at hdeg0;simp at hdeg0;omega
  let i1:Fin (m+1):=⟨1,by omega⟩
  have hcard:d-1<=((G.neighborFinset (q₀.val 0)).erase (q₀.val i1)).card:=by
   have:=Finset.pred_card_le_card_erase (s:=G.neighborFinset (q₀.val 0)) (a:=q₀.val i1)
   omega
  have hpos:0 < ((G.neighborFinset (q₀.val 0)).erase (q₀.val i1)).card:=by omega
  rcases Finset.card_pos.mp hpos with ⟨w,hw⟩;rw[Finset.mem_erase,SimpleGraph.mem_neighborFinset] at hw;rcases hnbr_mem q₀ w hw.2 with ⟨j,rfl⟩
  have hj0:j.val≠0:=by
   intro h0
   have:j=0:=Fin.ext h0
   rw[this] at hw;exact G.loopless.irrefl _ hw.2
  have hj1:j.val≠1:=by intro h1;exact hw.1 (congrArg q₀.val (Fin.ext h1))
  refine ⟨j.val,?_⟩;rw[Finset.mem_filter,Finset.mem_range];exact ⟨j.isLt,by omega,q₀,j.isLt,hw.2⟩
 let r:=Srad.max' hSrad_ne;have hr_spec:=Finset.mem_filter.mp (Finset.max'_mem Srad hSrad_ne);have hr_lt:r < m+1:=Finset.mem_range.mp hr_spec.1;have hr_ge:2<=r:=hr_spec.2.1;rcases hr_spec.2.2 with ⟨p,hr_lt',hadj_pr⟩
 have hr_max:∀ (q:a10 G m) (j:Fin (m+1)),G.Adj (q.val 0) (q.val j)->j.val<=r:=by
  intro q j hj;by_cases hj2:2<=j.val
  . apply Finset.le_max';rw[Finset.mem_filter,Finset.mem_range];exact ⟨j.isLt,hj2,q,j.isLt,hj⟩
  . omega
 let pPre:a10 G r:=p.pref (by omega);have hcyc:r+1∈G.cycleLengths:=pPre.toCycle hr_ge (a0 hadj_pr);by_cases hdone:min n (2*d)<=r+1
 . exact ⟨r+1,hcyc,hdone⟩
 exfalso;have hr_lt_n:r+1 < n:=by omega
 have hr_lt_2d:r+2<=2*d:=by omega
 have hr_lt_m:r < m:=by
  by_contra hge;have hrm:r=m:=by omega
  have hcard_range:(Set.range p.val).ncard=m+1:=by
   have:(Set.range p.val)=↑(Finset.univ.image p.val):=by ext x;simp
   rw[this,Set.ncard_coe_finset,Finset.card_image_of_injective _ p.inj,Finset.card_fin]
  have hSc_ne:(Set.range p.val)ᶜ.Nonempty:=by
   by_contra hempty;rw[Set.not_nonempty_iff_eq_empty,Set.compl_empty_iff] at hempty
   have hcard_univ:(Set.univ:Set V).ncard=n:=by rw[← Finset.coe_univ,Set.ncard_coe_finset,Finset.card_univ]
   rw[hempty,hcard_univ] at hcard_range;omega
  have hS_ne:(Set.range p.val).Nonempty:=⟨p.val 0,0,rfl⟩;rcases a4 hconn hS_ne hSc_ne with ⟨u,⟨idx,rfl⟩,w,hw,huw⟩
  have hclose_p:G.Adj (p.val 0) (p.val (Fin.last m)):=by have hlast:(⟨r,hr_lt'⟩:Fin (m+1))=Fin.last m:=Fin.ext hrm;exact hlast ▸ hadj_pr
  have hle:=hm_max (m+1) ⟨p.extendCycle hclose_p idx w hw huw⟩;omega
 let H:SimpleGraph (Fin (r+1)):=G.comap pPre.val;have hchain:∀ i:Fin r,H.Adj i.castSucc i.succ:=fun i=>pPre.adj i;have hcloseH:H.Adj 0 (Fin.last r):=hadj_pr
 have hnbr_in_pre:∀ (i:Fin (r+1)),
   (∃ q:a10 H r,q.val 0=i/\q.val (Fin.last r)=Fin.last r)->
   ∀ w:V,G.Adj (pPre.val i) w->w∈Set.range pPre.val:=by
  intro i ⟨q,hq0,hqlast⟩ w hadjw
  let qFull:a10 G m:={
   val:=fun t=>
    if ht:t.val<=r then pPre.val (q.val ⟨t.val,by omega⟩)
    else p.val t
   inj:=by
    intro a b hab;by_cases ha:a.val<=r <;> by_cases hb:b.val<=r <;> simp only[ha,hb,↓reduceDIte] at hab
    . have h1:=congrArg Fin.val (p.inj hab);have h2:q.val ⟨a.val,by omega⟩=q.val ⟨b.val,by omega⟩:=Fin.ext h1;exact Fin.ext (by simpa using congrArg Fin.val (q.inj h2))
    .
     have h1:=congrArg Fin.val (p.inj hab)
     have:=(q.val ⟨a.val,by omega⟩).isLt
     dsimp at h1;omega
    .
     have h1:=congrArg Fin.val (p.inj hab)
     have:=(q.val ⟨b.val,by omega⟩).isLt
     dsimp at h1;omega
    . exact p.inj hab
   adj:=by
    intro t;have ht:=t.isLt;by_cases h1:t.val < r
    .
     have h1a:t.val<=r:=by omega
     have h1b:t.val+1<=r:=by omega
     simp only[Fin.val_castSucc,Fin.val_succ,h1a,h1b,↓reduceDIte];exact q.adj ⟨t.val,h1⟩
    .
     by_cases h2:t.val=r
     .
      have h2a:t.val<=r:=by omega
      have h2b:¬ t.val+1<=r:=by omega
      simp only[Fin.val_castSucc,Fin.val_succ,h2a,h2b,↓reduceDIte];have hlast:(⟨t.val,by omega⟩:Fin (r+1))=Fin.last r:=Fin.ext h2;rw[hlast,hqlast]
      have hp:pPre.val (Fin.last r)=p.val t.castSucc:=
       congrArg p.val (Fin.ext h2.symm)
      rw[hp];exact p.adj t
     .
      have h3a:¬ t.val<=r:=by omega
      have h3b:¬ t.val+1<=r:=by omega
      simp only[Fin.val_castSucc,Fin.val_succ,h3a,h3b,↓reduceDIte];exact p.adj t
  }
  have hqFull0:qFull.val 0=pPre.val i:=by simp[qFull,hq0]
  have hadj0:G.Adj (qFull.val 0) w:=hqFull0.symm ▸ hadjw;rcases hnbr_mem qFull w hadj0 with ⟨j,rfl⟩;have hj_le:j.val<=r:=hr_max qFull j hadj0;exact ⟨q.val ⟨j.val,by omega⟩,by simp[qFull,hj_le]⟩
 have hdegH:∀ i:Fin (r+1),i≠Fin.last r->
   (∃ q:a10 H r,q.val 0=i/\q.val (Fin.last r)=Fin.last r)->
   d<=H.degree i:=by
  intro i _ hXi;rw[← H.card_neighborFinset_eq_degree]
  have hcard:(H.neighborFinset i).card=(G.neighborFinset (pPre.val i)).card:=by
   refine Finset.card_bij (fun j _=>pPre.val j) ?_ ?_ ?_
   . intro j hj;rw[SimpleGraph.mem_neighborFinset] at hj ⊢;exact hj
   . intro j₁ _ j₂ _ heq;exact pPre.inj heq
   . intro w hw;rw[SimpleGraph.mem_neighborFinset] at hw;rcases hnbr_in_pre i hXi w hw with ⟨j,rfl⟩;exact ⟨j,by rw[SimpleGraph.mem_neighborFinset];exact hw,rfl⟩
  rw[hcard,G.card_neighborFinset_eq_degree];exact hmindeg (pPre.val i)
 have hallX:=a12 H hr_ge hr_lt_2d hchain hcloseH hdegH;let vr:V:=pPre.val (Fin.last r);let G':=G.induce ({vr}ᶜ:Set V);have hG'_conn:G'.Connected:=h2conn vr;let S:Set ({vr}ᶜ:Set V):={x|∃ i:Fin r,pPre.val i.castSucc=x.1}
 have hS_ne:S.Nonempty:=by
  have hne:pPre.val 0≠vr:=fun h=>by
   have:=congrArg Fin.val (pPre.inj h)
   simp[Fin.last] at this;omega
  exact ⟨⟨pPre.val 0,hne⟩,⟨0,by omega⟩,rfl⟩
 have hSc_ne:Sᶜ.Nonempty:=by
  let w₀:=p.val ⟨r+1,by omega⟩
  have hw₀_ne:w₀≠vr:=fun h=>by
   have:=congrArg Fin.val (p.inj h)
   simp[Fin.last] at this
  refine ⟨⟨w₀,hw₀_ne⟩,?_⟩
  rintro ⟨i,hi⟩
  have:=congrArg Fin.val (p.inj hi)
  dsimp at this;omega
 rcases a4 hG'_conn hS_ne hSc_ne with ⟨u,⟨i,hi⟩,w,hwS,huw⟩
 have hi_ne:i.castSucc≠Fin.last r:=by
  intro h
  have:=congrArg Fin.val h
  simp[Fin.last] at this;omega
 have hadj_iw:G.Adj (pPre.val i.castSucc) w.1:=hi.symm ▸ huw;rcases hnbr_in_pre i.castSucc (hallX i.castSucc hi_ne) w.1 hadj_iw with ⟨j,hj⟩
 have hj_lt:j.val < r:=by
  have hne:j≠Fin.last r:=fun h=>w.2 (by simpa[vr,h] using hj.symm)
  have:=j.isLt
  have:j.val≠r:=fun h=>hne (Fin.ext h)
  omega
 exact hwS ⟨⟨j.val,hj_lt⟩,hj⟩
end DiracTwoConnected
theorem erdos_gallai_cycle :
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) (k:ℕ),2<=k->
   k*(Fintype.card V-1) < 2*G.edgeSet.ncard->
   ∃ m∈G.cycleLengths,k < m:=by
 intro V _ G k hk hbound
 suffices hmain:∀ n:ℕ,∀ (W:Type) [Fintype W] (H:SimpleGraph W),
   Fintype.card W=n->
   k*(n-1) < 2*H.edgeSet.ncard->
   ∃ m∈H.cycleLengths,k < m from
  hmain (Fintype.card V) V G rfl hbound
 intro n;induction n using Nat.strong_induction_on with
 | _ n ih=>
  intro W _ H hcard hdens
  classical
  have hedge:2*H.edgeSet.ncard=∑ v:W,H.degree v:=
   a6 H
  have hnk:k+1<=n:=by
   by_contra hle
   have hsum_le:∑ v:W,H.degree v<=n*(n-1):=by
    calc ∑ v:W,H.degree v
      <=∑ _v:W,(n-1):=Finset.sum_le_sum fun v _=>by rw[← hcard];exact a5 H v
     _=n*(n-1):=by simp[hcard]
   have hmul:n*(n-1)<=k*(n-1):=Nat.mul_le_mul_right (n-1) (by omega);omega
  have hn3:3<=n:=by omega
  have hWne:Nonempty W:=Fintype.card_pos_iff.mp (by omega);by_cases hlow:∃ v:W,2*H.degree v<=k
  .
   rcases hlow with ⟨v,hv⟩;let s:Set W:=({v}:Set W)ᶜ
   have hcards:Fintype.card s=n-1:=by
    have:Fintype.card s=(Finset.univ.erase v).card:=by rw[Fintype.card_subtype];congr 1;ext x;simp[s]
    rw[this,Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,hcard]
   have hdel:2*(H.induce s).edgeSet.ncard+2*H.degree v=2*H.edgeSet.ncard:=
    a7 H v
   have hkmul:k*(n-1)=k*((n-1)-1)+k:=by
    have:n-1=(n-1-1)+1:=by omega
    conv_lhs=>rw[this,Nat.mul_add,mul_one]
   have hdens':k*((n-1)-1) < 2*(H.induce s).edgeSet.ncard:=by omega
   rcases ih (n-1) (by omega) s (H.induce s) hcards hdens' with ⟨m,hm,hkm⟩;exact ⟨m,a2 hm,hkm⟩
  push Not at hlow;by_cases hconn:H.Connected
  ·
   by_cases h2conn:∀ v:W,(H.induce ({v}ᶜ:Set W)).Connected
   ·
    let d:=k / 2+1;have hd2:2<=d:=by omega
    have hmindeg:∀ v:W,d<=H.degree v:=fun v=>by
     have:=hlow v;omega
    rcases a13 H hd2 (by omega) hconn h2conn hmindeg with ⟨m,hm,hml⟩;exact ⟨m,hm,by omega⟩
   .
    push Not at h2conn;rcases h2conn with ⟨v,hv_notconn⟩;let sc:Set W:=({v}:Set W)ᶜ
    have hcard_sc:Fintype.card sc=n-1:=by
     have:Fintype.card sc=(Finset.univ.erase v).card:=by rw[Fintype.card_subtype];congr 1;ext x;simp[sc]
     rw[this,Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,hcard]
    have hscne:Nonempty sc:=Fintype.card_pos_iff.mp (by omega);have hnotpre:¬ (H.induce sc).Preconnected:=fun hp=>hv_notconn ⟨hp⟩;simp only[SimpleGraph.Preconnected,not_forall] at hnotpre;rcases hnotpre with ⟨u,w,huw⟩;let A:Set W:={x|∃ hx:x∈sc,(H.induce sc).Reachable u ⟨x,hx⟩};let B:Set W:=sc \ A;have hAv:v∉A:=fun ⟨hx,_⟩=>hx rfl;have hBv:v∉B:=fun ⟨hx,_⟩=>hx rfl;have hAB:Disjoint A B:=Set.disjoint_left.mpr fun _ hxA hxB=>hxB.2 hxA
    have hcover:∀ x:W,x=v\/x∈A\/x∈B:=by
     intro x;by_cases hxv:x=v
     . exact Or.inl hxv
     .
      by_cases hxA:x∈A
      . exact Or.inr (Or.inl hxA)
      . exact Or.inr (Or.inr ⟨hxv,hxA⟩)
    have hsep:∀ x∈A,∀ y∈B,¬ H.Adj x y:=by
     rintro x ⟨hx,hux⟩ y ⟨hy,hynotA⟩ hadj
     exact hynotA ⟨hy,hux.trans (SimpleGraph.Adj.reachable (G:=H.induce sc) hadj)⟩
    let V₁:Set W:=A∪{v};let V₂:Set W:=B∪{v};have huA:u.1∈A:=⟨u.2,SimpleGraph.Reachable.refl u⟩;have hwB:w.1∈B:=⟨w.2,fun ⟨_,h⟩=>huw h⟩
    have hcardA_pos:0 < (Finset.univ.filter (·∈A)).card:=
     Finset.card_pos.mpr ⟨u.1,by simp[huA]⟩
    have hcardB_pos:0 < (Finset.univ.filter (·∈B)).card:=
     Finset.card_pos.mpr ⟨w.1,by simp[hwB]⟩
    have hcardV1:Fintype.card V₁=(Finset.univ.filter (·∈A)).card+1:=by
     rw[Fintype.card_subtype]
     have:Finset.univ.filter (·∈V₁)=insert v (Finset.univ.filter (·∈A)):=by ext x;simp[V₁]
     rw[this,Finset.card_insert_of_notMem (by simp[hAv])]
    have hcardV2:Fintype.card V₂=(Finset.univ.filter (·∈B)).card+1:=by
     rw[Fintype.card_subtype]
     have:Finset.univ.filter (·∈V₂)=insert v (Finset.univ.filter (·∈B)):=by ext x;simp[V₂]
     rw[this,Finset.card_insert_of_notMem (by simp[hBv])]
    have hcardAB:(Finset.univ.filter (·∈A)).card+
      (Finset.univ.filter (·∈B)).card+1=n:=by
     have hdisj:Disjoint (Finset.univ.filter (·∈A)) (Finset.univ.filter (·∈B)):=by rw[Finset.disjoint_left];intro x hxA hxB;rw[Finset.mem_filter] at hxA hxB;exact Set.disjoint_left.mp hAB hxA.2 hxB.2
     rw[← Finset.card_union_of_disjoint hdisj]
     have hunion:Finset.univ.filter (·∈A)∪Finset.univ.filter (·∈B)=
       Finset.univ.erase v:=by
      ext x
      simp only[Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
       Finset.mem_erase,and_true]
      constructor
      .
       rintro (hxA|hxB)
       . exact fun h=>hAv (h ▸ hxA)
       . exact fun h=>hBv (h ▸ hxB)
      .
       intro hxv;rcases hcover x with rfl|hxA|hxB
       . exact absurd rfl hxv
       . exact Or.inl hxA
       . exact Or.inr hxB
     rw[hunion,Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,hcard];omega
    have hcut:2*(H.induce V₁).edgeSet.ncard+2*(H.induce V₂).edgeSet.ncard=
      2*H.edgeSet.ncard:=
     a9 H v A B hAv hBv hAB hcover hsep
    have hkmul:k*(Fintype.card V₁-1)+k*(Fintype.card V₂-1)=k*(n-1):=by rw[← Nat.mul_add];congr 1;omega
    by_cases h1:k*(Fintype.card V₁-1) < 2*(H.induce V₁).edgeSet.ncard
    . rcases ih (Fintype.card V₁) (by omega) V₁ (H.induce V₁) rfl h1 with ⟨m,hm,hkm⟩;exact ⟨m,a2 hm,hkm⟩
    .
     have h2:k*(Fintype.card V₂-1) < 2*(H.induce V₂).edgeSet.ncard:=by omega
     rcases ih (Fintype.card V₂) (by omega) V₂ (H.induce V₂) rfl h2 with ⟨m,hm,hkm⟩;exact ⟨m,a2 hm,hkm⟩
  .
   have hnotpre:¬ H.Preconnected:=fun hp=>hconn ⟨hp⟩;simp only[SimpleGraph.Preconnected,not_forall] at hnotpre;rcases hnotpre with ⟨u,w,huw⟩;let A:Set W:={x|H.Reachable u x}
   have hsep:∀ x∈A,∀ y∉A,¬ H.Adj x y:=fun _ hx y hy hadj=>
    hy (hx.trans hadj.reachable)
   have huA:u∈A:=SimpleGraph.Reachable.refl u;have hwAc:w∈(Aᶜ:Set W):=huw
   have hcardA_pos:0 < Fintype.card A:=
    Fintype.card_pos_iff.mpr ⟨⟨u,huA⟩⟩
   have hcardAc_pos:0 < Fintype.card (Aᶜ:Set W):=
    Fintype.card_pos_iff.mpr ⟨⟨w,hwAc⟩⟩
   have hcard_sum:Fintype.card A+Fintype.card (Aᶜ:Set W)=n:=by
    rw[Fintype.card_subtype,Fintype.card_subtype]
    have:=a1 (Finset.univ:Finset W) (·∈A)
    simpa[hcard] using this
   have hdisj_edge:2*(H.induce A).edgeSet.ncard+2*(H.induce Aᶜ).edgeSet.ncard=
     2*H.edgeSet.ncard:=
    a8 H A hsep
   have hkmul:k*(Fintype.card A-1)+k*(Fintype.card (Aᶜ:Set W)-1)<=
     k*(n-1):=by
    rw[← Nat.mul_add];exact Nat.mul_le_mul_left k (by omega)
   by_cases h1:k*(Fintype.card A-1) < 2*(H.induce A).edgeSet.ncard
   . rcases ih (Fintype.card A) (by omega) A (H.induce A) rfl h1 with ⟨m,hm,hkm⟩;exact ⟨m,a2 hm,hkm⟩
   .
    have h2:k*(Fintype.card (Aᶜ:Set W)-1) < 2*(H.induce Aᶜ).edgeSet.ncard:=by omega
    rcases ih (Fintype.card (Aᶜ:Set W)) (by omega) (Aᶜ:Set W) (H.induce Aᶜ) rfl h2 with
     ⟨m,hm,hkm⟩
    exact ⟨m,a2 hm,hkm⟩
end Erdos65Part1
namespace Erdos65Sec5
open Finset
section
variable {n:ℕ}
private lemma zne {a:ℕ} (h:(a:ZMod n)=0) (h1:0 < a) (h2:a < n):False:=by
 have:=congrArg ZMod.val h;rw[ZMod.val_natCast_of_lt h2,ZMod.val_zero] at this;omega
private lemma zsub {k:ℕ} (hk:k<=n):((n-k:ℕ):ZMod n)=-(k:ZMod n):=
 eq_neg_of_add_eq_zero_left <| by rw[← Nat.cast_add,Nat.sub_add_cancel hk,ZMod.natCast_self]
private lemma zv1 (h:1 < n):(1:ZMod n).val=1:=by simpa using ZMod.val_natCast_of_lt h
private lemma zv2 (h:2 < n):(2:ZMod n).val=2:=by simpa using ZMod.val_natCast_of_lt h
private lemma zvneg (k:ℕ) (h1:0 < k) (h2:k < n):(-(k:ZMod n)).val=n-k:=by rw[← zsub (by omega)];exact ZMod.val_natCast_of_lt (by omega)
private lemma zf {f:ZMod n->Bool} {a b:ZMod n} {v:Bool} (h:a=b) (hb:f b=v):f a=v:=h ▸ hb
private def δ (d:ZMod n->ℕ) (i:ZMod n):ℤ:=(n:ℤ)-(d i:ℤ)-(d (i+1):ℤ)
private structure Base (f:ZMod n->Bool) (d:ZMod n->ℕ)
  (S T:Finset (ZMod n)) (s t q r1 r0:ℕ):Prop where
 hn:7<=n
 s0:f 0=true
 s1:f 1=false
 s2:f 2=true
 s3:f 3=false
 sn2:f ((n-2:ℕ):ZMod n)=true
 sn1:f ((n-1:ℕ):ZMod n)=false
 hS:∀ u,u∈S<->f (u+1)=true
 hT:∀ u,u∈T<->f (u-1)=false
 hp:∀ i,d i+d (i+1)<=n
 ut:∀ i,f i=true->d i+(if i∈T then 0 else 1)<=s
 uf:∀ i,f i=false->d i+(if i∈S then 0 else 1)<=t
 d0:d 0=s
 d1:d 1=t
 dn2:d ((n-2:ℕ):ZMod n)+(if ((n-2:ℕ):ZMod n)∈T then 0 else 1)<=t
 h11:∀ w,f (w-1)=true->f w=true->d w+q<=s+(if f (w-2)=true then 0 else 1)
 h00:∀ w,f w=false->f (w+1)=false->d w+q<=t+(if f (w+2)=false then 0 else 1)
 h3p:∀ w,f (w-2)=true->f (w-1)=true->f w=true->d (w-1)+d w+2*q<=n+2*r1+3
 hU:∀ c∈S∩T,
  let L:=((S \ T).filter fun u:ZMod n=>3<=u.val/\u.val<=c.val).card;let R:=((T \ S).filter fun u:ZMod n=>c.val<=u.val/\u.val<=n-2).card
  d (c+1)+L<=s/\d (c+2)+L+1+(if c+2∈S then 0 else 1)<=s+(if c+1∈T then 1 else 0)/\
  d (c-1)+R<=t/\d (c-2)+R+1+(if c-2∈T then 0 else 1)<=t+(if c-1∈S then 1 else 0)
private lemma Base.hδ {f d S T s t q r1 r0} (b:Base (n:=n) f d S T s t q r1 r0) (i:ZMod n) :
 0<=δ d i:=by have:=b.hp i;simp only[δ];omega
variable [NeZero n]
private lemma zvadd {x:ZMod n} {k:ℕ} (h:x.val+k < n):(x+k).val=x.val+k:=by rw[show x+k=((x.val+k:ℕ):ZMod n) by rw[Nat.cast_add,ZMod.natCast_zmod_val],ZMod.val_natCast_of_lt h]
private lemma zvsub {x:ZMod n} {k:ℕ} (h:k<=x.val):(x-k).val=x.val-k:=by
 rw[show x-k=((x.val-k:ℕ):ZMod n) by rw[sub_eq_iff_eq_add,← Nat.cast_add,Nat.sub_add_cancel h,ZMod.natCast_zmod_val],
  ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt x))]
private lemma card_shift (d:ZMod n) (P Q:ZMod n->Prop) [DecidablePred P] [DecidablePred Q]
  (h:∀ u,P u<->Q (u+d)):(univ.filter P).card=(univ.filter Q).card:=
 card_bij (fun u _=>u+d) (fun u hu=>by simp only[mem_filter,mem_univ,true_and] at hu ⊢;exact (h u).mp hu)
  (fun _ _ _ _=>add_right_cancel) fun v hv=>⟨v-d,by simp only[mem_filter,mem_univ,true_and] at hv ⊢;exact (h _).mpr (by rwa[sub_add_cancel]),sub_add_cancel v d⟩
private lemma card_s {A:Finset (ZMod n)} (d:ZMod n) (P:ZMod n->Prop) [DecidablePred P]
  (h:∀ u,u∈A<->P (u+d)):A.card=(univ.filter P).card:=by
 rw[show A=univ.filter fun u=>P (u+d) by ext u;simp[h]];exact card_shift d _ _ fun _=>Iff.rfl
private lemma card_bool {α:Type*} (A:Finset α) (f:α->Bool) :
  (A.filter fun x=>f x=true).card+(A.filter fun x=>f x=false).card=A.card:=by
 simpa only [Bool.not_eq_true,sum_const,smul_eq_mul,mul_one] using
  sum_filter_add_sum_filter_not A (fun x=>f x=true) (fun _=>(1:ℕ))
private lemma card_bool_l (f:ZMod n->Bool) (P:ZMod n->Prop) [DecidablePred P] :
  (univ.filter fun i=>f i=true/\P (i+1)).card+(univ.filter fun i=>f i=false/\P (i+1)).card=(univ.filter P).card:=by
 have h:=card_bool (univ.filter fun i:ZMod n=>P (i+1)) f;simp only[filter_filter,and_comm] at h;rwa[card_shift 1 (fun i=>P (i+1)) P fun _=>Iff.rfl] at h
private def E2 (f:ZMod n->Bool) (a b:Bool):Finset (ZMod n):=
 univ.filter fun i=>f i=a/\f (i+1)=b
private def E3 (f:ZMod n->Bool) (a b c:Bool):Finset (ZMod n):=
 univ.filter fun i=>f i=a/\f (i+1)=b/\f (i+2)=c
private lemma card_e2 (f:ZMod n->Bool) (a:Bool) :
   (E2 f a true).card+(E2 f a false).card=(univ.filter fun i=>f i=a).card/\
   (E2 f true a).card+(E2 f false a).card=(univ.filter fun i=>f i=a).card:=
 ⟨by simpa only [E2,filter_filter] using card_bool (univ.filter fun i:ZMod n=>f i=a) (fun i=>f (i+1)),
  card_bool_l f (fun i=>f i=a)⟩
private lemma card_e3 (f:ZMod n->Bool) (a:Bool) :
   (E3 f a a true).card+(E3 f a a false).card=(E2 f a a).card/\
   (E3 f true a a).card+(E3 f false a a).card=(E2 f a a).card:=
 ⟨by simpa only [E3,E2,filter_filter,and_assoc] using card_bool (E2 f a a) (fun i=>f (i+2)),
  by simpa only [E3,E2,show ∀ i:ZMod n,i+1+1=i+2 by intro;ring] using card_bool_l f (fun i=>f i=a/\f (i+1)=a)⟩
private lemma sum_E3l (f:ZMod n->Bool) (a b c:Bool) (v:ℤ) :
  ∑ i:ZMod n,(if f (i-1)=a/\f i=b/\f (i+1)=c then v else 0)=((E3 f a b c).card:ℤ)*v:=by
 rw[sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul];congr 2;exact card_shift (-1) _ _ fun u=>by rw[show u+-1+2=u+1 by ring,show u+-1+1=u by ring,show u+-1=u-1 by ring]
private lemma sum_E3r (f:ZMod n->Bool) (a b c:Bool) (v:ℤ) :
  ∑ i:ZMod n,(if f i=a/\f (i+1)=b/\f (i+2)=c then v else 0)=((E3 f a b c).card:ℤ)*v:=by
 simp[sum_ite,E3]
private lemma sum_sorted (g:ZMod n->ℤ) (hnn:∀ i,0<=g i)
  (L:List (ZMod n)) (hch:(L.map ZMod.val).IsChain (· < ·)):(L.map g).sum<=∑ i:ZMod n,g i:=by
 have heq:∀ M:List (ZMod n),M.Nodup->(M.map g).sum=∑ i∈M.toFinset,g i:=by
  intro M;induction M with
  | nil=>intro _;simp
  | cons a t ih=>intro h;rw[List.nodup_cons] at h;simp[List.toFinset_cons,sum_insert,h.1,ih h.2]
 rw[heq L (List.Nodup.of_map ZMod.val ((List.isChain_iff_pairwise.mp hch).imp fun h=>ne_of_lt h))];exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _=>hnn i
private lemma sum_le7 (g:ZMod n->ℤ) (hnn:∀ i,0<=g i) {a b c d e x y:ZMod n}
  (h:a.val < b.val/\b.val < c.val/\c.val < d.val/\d.val < e.val/\e.val < x.val/\x.val < y.val) :
  g a+g b+g c+g d+g e+g x+g y<=∑ i,g i:=by
 have hs:=sum_sorted g hnn [a,b,c,d,e,x,y] (by simp[h]);simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hs;linarith
private lemma exists_rise (g:ZMod n->Bool) (a b:ZMod n)
  (ha:g a=false) (hb:g b=true):∃ i,g i=false/\g (i+1)=true:=by
 by_contra h;push Not at h
 have hind:∀ m:ℕ,g (a+m)=false:=fun m=>by
  induction m with
  | zero=>simpa using ha
  | succ m ih=>
   rw[Nat.cast_add,Nat.cast_one,← add_assoc];cases h':g (a+m+1)
   . rfl
   . exact absurd h' (h _ ih)
 have:=hind (b-a).val;rw[ZMod.natCast_zmod_val,add_sub_cancel,hb] at this;exact Bool.noConfusion this
private lemma Base.e11_val {f d S T s t q r1 r0} (b:Base (n:=n) f d S T s t q r1 r0)
  {p:ZMod n} (h0:f p=true) (h1:f (p+1)=true):4<=p.val/\p.val<=n-3:=by
 have hn:=b.hn;have hl:=ZMod.val_lt p;by_contra h;push Not at h;have hv:p.val=0\/p.val=1\/p.val=2\/p.val=3\/p.val=n-2\/p.val=n-1:=by omega
 have hp:p=(p.val:ZMod n):=(ZMod.natCast_zmod_val p).symm;rcases hv with e|e|e|e|e|e <;> rw[hp,e] at h0 h1
 . simp[b.s1] at h1
 . simp[b.s1] at h0
 . exact absurd h1 (by rw[zf (by norm_num) b.s3];decide)
 . simp[b.s3] at h0
 . exact absurd h1 (by rw[zf (by rw[zsub (by omega),zsub (by omega)];ring) b.sn1];decide)
 . exact absurd h0 (by rw[b.sn1];decide)
private lemma sdiff_ge_2a1 (f:ZMod n->Bool) (S T:Finset (ZMod n))
  (hST:∀ u,u∈S \ T.image (·+1)<->f (u+1)=true/\f (u-2)=true)
  (h00:(E2 f false false).card=0) (h111:(E3 f true true true).card=0) :
  2*(E2 f true true).card<=(S \ T.image (·+1)).card:=by
 have n00:∀ i,f i=false->f (i+1)=true:=fun i hi=>by by_contra h;rw[Bool.not_eq_true] at h;exact absurd (show i∈E2 f false false from mem_filter.mpr ⟨mem_univ _,hi,h⟩) (by rw[card_eq_zero.mp h00];simp)
 have n111:∀ i,f i=true->f (i+1)=true->f (i+2)=false:=fun i h0 h1=>by by_contra h;rw[Bool.not_eq_false] at h;exact absurd (show i∈E3 f true true true from mem_filter.mpr ⟨mem_univ _,h0,h1,h⟩) (by rw[card_eq_zero.mp h111];simp)
 set A:=E2 f true true
 have s1:A⊆S \ T.image (·+1):=fun p hp=>by
  simp only[A,E2,mem_filter,mem_univ,true_and] at hp
  have hm1:f (p-1)=false:=by by_contra h;rw[Bool.not_eq_false] at h;exact absurd (n111 (p-1) h (by simpa using hp.1)) (by rw[zf (by ring) hp.2];decide)
  have hm2:f (p-2)=true:=by by_contra h;rw[Bool.not_eq_true] at h;exact absurd (n00 (p-2) h) (by rw[zf (by ring) hm1];decide)
  exact (hST p).mpr ⟨hp.2,hm2⟩
 have s2:A.image (·+2)⊆S \ T.image (·+1):=fun x hx=>by rcases mem_image.mp hx with ⟨p,hp,rfl⟩;simp only[A,E2,mem_filter,mem_univ,true_and] at hp;exact (hST (p+2)).mpr ⟨n00 (p+2) (n111 p hp.1 hp.2),zf (by ring) hp.1⟩
 have hd:Disjoint A (A.image (·+2)):=Finset.disjoint_left.mpr fun x h1 h2=>by simp only[A,E2,mem_filter,mem_univ,true_and] at h1;rcases mem_image.mp h2 with ⟨p,hp,rfl⟩;simp only[A,E2,mem_filter,mem_univ,true_and] at hp;rw[n111 p hp.1 hp.2] at h1;exact Bool.noConfusion h1.1
 have hc:=card_le_card (union_subset s1 s2);rw[card_union_of_disjoint hd,card_image_of_injective _ fun _ _=>add_right_cancel] at hc;omega
private lemma alg_a_ge_3 (q a1 a0 r1 r0:ℤ)
  (hq:3<=q) (ha0:0<=a0) (ha01:a0<=a1) (hsum:3<=a1+a0)
  (hr1_lo:1<=r1) (hr1_a1:r1<=a1) (hr1_q:r1+2<=q) (hr0_a0:r0<=a0) :
  4*q+2*a1+2*a0-5<=
   (a1-r1)*max (2*q+a0-a1-1) (2*q-2*r1-3)+r1*max 0 (q+a0-a1-1)+
   (a0-r0)*(2*q+a1-a0-1)+r0*(q+a1-a0-1)+
   (r1+r0)*(q-1)+2*(a1-a0)+max 0 (a1-a0+2-q):=by
 set B:=(a0-r0)*(2*q+a1-a0-1)+r0*(q+a1-a0-1)+(r1+r0)*(q-1)+2*(a1-a0);set T:=4*q+2*a1+2*a0-5;have h0:0<=a1-r1:=by linarith
 by_cases hD:a1-a0<=q-2
 .
  suffices T<=(a1-r1)*(2*q+a0-a1-1)+r1*(q+a0-a1-1)+B by
   nlinarith [le_max_left (2*q+a0-a1-1) (2*q-2*r1-3),le_max_right (0:ℤ) (q+a0-a1-1),le_max_left (0:ℤ) (a1-a0+2-q)]
  by_cases ha0z:a0=0
  .
   set u:=a1-3;set v:=q-2-a1;have:0<=u/\0<=v:=by omega
   nlinarith
  .
   by_cases hDeq:a1=a0
   .
    have:2<=a0:=by omega
    nlinarith
   .
    set x:=a0-1;set y:=a1-a0-1;set z:=q-2-(a1-a0);have:0<=x/\0<=y/\0<=z:=by omega
    nlinarith
 .
  push Not at hD;by_cases hD2:a1-a0<=2*r1+2
  .
   suffices T<=(a1-r1)*(2*q+a0-a1-1)+B+(a1-a0+2-q) by
    nlinarith [le_max_left (2*q+a0-a1-1) (2*q-2*r1-3),le_max_left (0:ℤ) (q+a0-a1-1),le_max_right (0:ℤ) (a1-a0+2-q)]
   set c:=2*r1+2-(a1-a0);set d:=(a1-a0)-(q-1);set e:=q-2-r1
   have:0<=c/\0<=d/\0<=e/\2<=c+d+e:=by omega
   have hid:(a1-r1)*(2*q+a0-a1-1)+B+(a1-a0+2-q)-T=
     (a0-r0)+(4*c+4*d+8*e-3)*a0+(c+d+2*e-3)*(c+d+2*e-1)+c*d+d*e+d+e:=by
    dsimp only [B,T];rw[show r1=c+d+e-1 by omega,show q=c+d+2*e+1 by omega,show a1=a0+c+2*d+2*e by omega];ring
   by_cases hb:3<=c+d+2*e
   . nlinarith
   .
    have:e=0/\c+d=2:=by omega
    by_cases hp:1<=a0
    . nlinarith
    .
     have:a0=0/\1<=d:=by omega
     nlinarith
  .
   push Not at hD2
   suffices T<=(a1-r1)*(2*q-2*r1-3)+B+(a1-a0+2-q) by nlinarith [le_max_right (2*q+a0-a1-1) (2*q-2*r1-3),le_max_left (0:ℤ) (q+a0-a1-1),le_max_right (0:ℤ) (a1-a0+2-q)]
   set u:=r1-1;set v:=q-r1-2;set w:=(a1-a0)-(2*r1+3);have:0<=u/\0<=v/\0<=w:=by omega
   nlinarith
private lemma Base.master_deficit {f d S T s t q r1 r0} (b:Base (n:=n) f d S T s t q r1 r0) (a1 a0:ℕ)
  (hs_eq:s=q+a1) (ht_eq:t=q+a0) (hn_eq:n=2*q+a1+a0) (_:3<=q) (_:a0<=a1)
  (h11c:(E2 f true true).card=a1) (h00c:(E2 f false false).card=a0)
  (h111c:(E3 f true true true).card+r1=a1) (h011c:(E3 f false true true).card=r1)
  (h000c:(E3 f false false false).card+r0=a0) (h001c:(E3 f false false true).card=r0)
  (h110c:(E3 f true true false).card=r1) (h100c:(E3 f true false false).card=r0) :
  ((a1:ℤ)-r1)*max (2*(q:ℤ)+a0-a1-1) (2*(q:ℤ)-2*r1-3)+
   (r1:ℤ)*max 0 ((q:ℤ)+a0-a1-1)+
   ((a0:ℤ)-r0)*(2*(q:ℤ)+a1-a0-1)+(r0:ℤ)*((q:ℤ)+a1-a0-1)+
   ((r1:ℤ)+r0)*((q:ℤ)-1)+2*((s:ℤ)-(d 2:ℤ))+((t:ℤ)-(d (-1:ZMod n):ℤ))+
   (if f (-3:ZMod n)=false then (a1:ℤ)-a0 else max 0 ((a1:ℤ)-a0+2-q))+
   (if f (-3:ZMod n)=true/\a1=2/\a0=0/\r1=1/\4<=q then 2 else 0)<=∑ i:ZMod n,δ d i:=by
 have hn:=b.hn;have hn1:((n-1:ℕ):ZMod n)=-1:=by simpa using zsub (n:=n) (k:=1) (by omega)
 have hn2:((n-2:ℕ):ZMod n)=-2:=by simpa using zsub (n:=n) (k:=2) (by omega)
 have sn1':f (-1:ZMod n)=false:=by rw[← hn1];exact b.sn1
 have sn2':f (-2:ZMod n)=true:=by rw[← hn2];exact b.sn2
 let w i:ℤ:=
  (if f (i-1)=true/\f i=true/\f (i+1)=true then max (2*(q:ℤ)+a0-a1-1) (2*(q:ℤ)-2*r1-3) else 0)+
  (if f (i-1)=false/\f i=true/\f (i+1)=true then max 0 ((q:ℤ)+a0-a1-1) else 0)+
  (if f i=false/\f (i+1)=false/\f (i+2)=false then 2*(q:ℤ)+a1-a0-1 else 0)+
  (if f i=false/\f (i+1)=false/\f (i+2)=true then (q:ℤ)+a1-a0-1 else 0)+
  (if f (i-1)=true/\f i=true/\f (i+1)=false then (q:ℤ)-1 else 0)+
  (if f i=true/\f (i+1)=false/\f (i+2)=false then (q:ℤ)-1 else 0)
 have hw:∀ i,w i<=δ d i:=fun i=>by
  have hp:=b.hp i;dsimp only [w];cases h0:f i <;> cases h1:f (i+1)
  .
   simp;cases h2:f (i+2)
   . simp[δ];have c1:=b.h00 i h0 h1;rw[if_pos h2] at c1;have c2:=b.h00 (i+1) h1 (zf (by ring) h2);split_ifs at c2 <;> omega
   . simp[δ];have c1:=b.h00 i h0 h1;have c2:=b.uf (i+1) h1;split_ifs at c1 c2 <;> omega
  . simp[δ];omega
  .
   simp[δ]
   have c1:(if f (i-1)=true then (q:ℤ)-1 else 0)<=(s:ℤ)-d i:=by
    split_ifs with hm
    . have:=b.h11 i hm h0;split_ifs at this <;> omega
    . have:=b.ut i h0;split_ifs at this <;> omega
   have c2:(if f (i+2)=false then (q:ℤ)-1 else 0)<=(t:ℤ)-d (i+1):=by
    split_ifs with h2
    . have:=b.h00 (i+1) h1 (zf (by ring) h2);split_ifs at this <;> omega
    . have:=b.uf (i+1) h1;split_ifs at this <;> omega
   linarith [show (n:ℤ)=(s:ℤ)+t by omega]
  .
   simp;cases hm:f (i-1)
   . simp[δ];have c1:=b.ut i h0;have c2:=b.h11 (i+1) (by simpa using h0) h1;exact ⟨by omega,by split_ifs at c1 c2 <;> omega⟩
   . simp[δ];have c1:=b.h11 i hm h0;have c2:=b.h11 (i+1) (by simpa using h0) h1;rw[if_pos (zf (by ring) hm)] at c2;have c3:=b.h3p (i+1) (zf (by ring) hm) (by simpa using h0) h1;simp only[add_sub_cancel_right] at c3;exact ⟨by split_ifs at c1 <;> omega,by omega⟩
 have he1:w 1+((s:ℤ)-d 2)<=δ d 1:=by dsimp only [w,δ];rw[show (1:ZMod n)+1=2 by norm_num,b.s1,b.s2,b.d1];simp;omega
 have he2:w 2+((s:ℤ)-d 2)<=δ d 2:=by
  dsimp only [w,δ];rw[show (2:ZMod n)-1=1 by ring,show (2:ZMod n)+1=3 by norm_num,b.s1,b.s2,b.s3];simp;split_ifs with h4
  . have c:=b.h00 3 b.s3 (zf (by norm_num) h4);split_ifs at c <;> omega
  . have c:=b.uf 3 b.s3;split_ifs at c <;> omega
 have hen1:w (-1)+((t:ℤ)-d (-1))<=δ d (-1):=by dsimp only [w,δ];rw[show (-1:ZMod n)+1=0 by ring,sn1',b.s0,b.d0];simp;omega
 have hen2:w (-2)+(if f (-3:ZMod n)=false then (a1:ℤ)-a0 else max 0 ((a1:ℤ)-a0+2-q))<=δ d (-2):=by
  dsimp only [w,δ];rw[show (-2:ZMod n)-1=-3 by ring,show (-2:ZMod n)+1=-1 by ring,show (-2:ZMod n)+2=0 by ring,sn2',sn1',b.s0];simp;have hdn1:=b.uf (-1) sn1';cases hm:f (-3:ZMod n)
  . simp;have hd:=b.dn2;rw[hn2] at hd;split_ifs at hd hdn1 <;> omega
  .
   simp;have hnT:((n-2:ℕ):ZMod n)∉T:=by rw[b.hT,hn2,show (-2:ZMod n)-1=-3 by ring,hm];decide
   have hd:=b.dn2;rw[if_neg hnT,hn2] at hd;have hb:=b.h11 (-2) (zf (by ring) hm) sn2';rcases le_total (0:ℤ) ((a1:ℤ)-a0+2-q) with h|h
   . rw[max_eq_right h];split_ifs at hdn1 <;> omega
   . rw[max_eq_left h];split_ifs at hb hdn1 <;> omega
 have hv1:=zv1 (n:=n) (by omega);have hv2:=zv2 (n:=n) (by omega);have hvn2:(-2:ZMod n).val=n-2:=by simpa using zvneg (n:=n) 2 (by omega) (by omega)
 have hvn1:(-1:ZMod n).val=n-1:=by simpa using zvneg (n:=n) 1 (by omega) (by omega)
 have htot:(∑ i:ZMod n,w i)+2*((s:ℤ)-d 2)+((t:ℤ)-d (-1))+
   (if f (-3:ZMod n)=false then (a1:ℤ)-a0 else max 0 ((a1:ℤ)-a0+2-q))+
   (if f (-3:ZMod n)=true/\a1=2/\a0=0/\r1=1/\4<=q then 2 else 0)<=∑ i:ZMod n,δ d i:=by
  by_cases hsp:f (-3:ZMod n)=true/\a1=2/\a0=0/\r1=1/\4<=q
  .
   rw[if_pos hsp];obtain ⟨p,hpE⟩:=card_eq_one.mp (show (E3 f true true true).card=1 by omega);have hp:f p=true/\f (p+1)=true/\f (p+2)=true:=by simpa[E3] using (show p∈E3 f true true true by rw[hpE];simp)
   have hpne:p≠p+1:=fun h=>zne (a:=1) (by push_cast;linear_combination -h) (by omega) (by omega)
   have hE2:E2 f true true={p,p+1}:=(eq_of_subset_of_card_le
    (show ({p,p+1}:Finset (ZMod n))⊆E2 f true true from insert_subset (mem_filter.mpr ⟨mem_univ _,hp.1,hp.2.1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hp.2.1,zf (by ring) hp.2.2⟩)))
    (by rw[card_pair hpne,h11c];omega)).symm
   have hm3:(-3:ZMod n)∈E2 f true true:=mem_filter.mpr ⟨mem_univ _,hsp.1,zf (by ring) sn2'⟩;rw[hE2,mem_insert,mem_singleton] at hm3
   have hp4:p=-4:=by
    rcases hm3 with e|e
    . exfalso;rw[← e] at hp;exact absurd hp.2.2 (by rw[zf (by ring) sn1'];decide)
    . linear_combination -e
   rw[hp4] at hp hE2
   have no11:∀ x:ZMod n,f x=true->f (x+1)=true->x=-4\/x=-3:=fun x h1 h2=>by have hm:x∈E2 f true true:=mem_filter.mpr ⟨mem_univ _,h1,h2⟩;rw[hE2,mem_insert,mem_singleton] at hm;rcases hm with e|e;exact Or.inl e;exact Or.inr (by linear_combination e)
   have hn5:f (-5:ZMod n)=false:=by
    by_contra h;rw[Bool.not_eq_false] at h;rcases no11 (-5) h (zf (by ring) hp.1) with e|e
    . exact zne (a:=1) (by push_cast;linear_combination -e) (by omega) (by omega)
    . exact zne (a:=2) (by push_cast;linear_combination -e) (by omega) (by omega)
   have hn6:f (-6:ZMod n)=true:=by by_contra h;rw[Bool.not_eq_true] at h;exact absurd (show (-6:ZMod n)∈E2 f false false from mem_filter.mpr ⟨mem_univ _,h,zf (by ring) hn5⟩) (by rw[card_eq_zero.mp (show (E2 f false false).card=0 by omega)];simp)
   have hn7:f (-7:ZMod n)=false:=by
    by_contra h;rw[Bool.not_eq_false] at h;rcases no11 (-7) h (zf (by ring) hn6) with e|e
    . exact zne (a:=3) (by push_cast;linear_combination -e) (by omega) (by omega)
    . exact zne (a:=4) (by push_cast;linear_combination -e) (by omega) (by omega)
   have hw6:w (-6)=0:=by dsimp only [w];rw[show (-6:ZMod n)-1=-7 by ring,show (-6:ZMod n)+1=-5 by ring,show (-6:ZMod n)+2=-4 by ring,hn7,hn6,hn5,hp.1];simp
   have hU4:=(b.hU (-4) (by rw[mem_inter,b.hS,b.hT];exact ⟨zf (by ring) hsp.1,zf (by ring) hn5⟩)).2.2.2
   have hδ6:(2:ℤ)<=δ d (-6):=by have hd5:=b.uf (-5) hn5;simp only[δ,show (-6:ZMod n)+1=-5 by ring];rw[show (-4:ZMod n)-2=-6 by ring] at hU4;split_ifs at hU4 hd5 <;> omega
   have hvn6:(-6:ZMod n).val=n-6:=by simpa using zvneg (n:=n) 6 (by omega) (by omega)
   have h5:=sum_sorted (fun i=>δ d i-w i) (fun i=>sub_nonneg.mpr (hw i)) [1,2,-6,-2,-1] (by simp[hv1,hv2,hvn6,hvn2,hvn1];omega);simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sum_sub_distrib] at h5;linarith
  . rw[if_neg hsp];have h4:=sum_sorted (fun i=>δ d i-w i) (fun i=>sub_nonneg.mpr (hw i)) [1,2,-2,-1] (by simp[hv1,hv2,hvn2,hvn1];omega);simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sum_sub_distrib] at h4;linarith
 simp only[w,sum_add_distrib,sum_E3l,sum_E3r,h011c,h001c,h110c,h100c,
  show ((E3 f true true true).card:ℤ)=(a1:ℤ)-r1 by omega,
  show ((E3 f false false false).card:ℤ)=(a0:ℤ)-r0 by omega] at htot;linarith
private lemma Base.case_1_0 {f d S T s t q r1 r0} (b:Base (n:=n) f d S T s t q r1 r0)
  (hs_eq:s=q+1) (ht_eq:t=q) (hn_eq:n=2*q+1) (hd2:d 2<=q-1)
  (h11c:(E2 f true true).card=1) (h00c:(E2 f false false).card=0) :
  2*(n:ℤ)-5<=∑ i:ZMod n,δ d i:=by
 have hn:=b.hn
 have n00:∀ i,f i=false->f (i+1)=true:=fun i hi=>by by_contra h;rw[Bool.not_eq_true] at h;exact absurd (show i∈E2 f false false from mem_filter.mpr ⟨mem_univ _,hi,h⟩) (by rw[card_eq_zero.mp h00c];simp)
 obtain ⟨p,hpE⟩:=card_eq_one.mp h11c;have hp:f p=true/\f (p+1)=true:=by simpa[E2] using (show p∈E2 f true true by rw[hpE];simp)
 have u1:∀ u,f u=true->f (u+1)=true->u=p:=fun u h1 h2=>mem_singleton.mp (hpE ▸ mem_filter.mpr ⟨mem_univ _,h1,h2⟩)
 have pm1:f (p-1)=false:=by by_contra h;rw[Bool.not_eq_false] at h;exact zne (a:=1) (by push_cast;linear_combination -(u1 (p-1) h (by simpa using hp.1))) (by omega) (by omega)
 have pp2:f (p+2)=false:=by by_contra h;rw[Bool.not_eq_false] at h;exact zne (a:=1) (by push_cast;linear_combination u1 (p+1) hp.2 (zf (by ring) h)) (by omega) (by omega)
 have pp3:f (p+3)=true:=zf (by ring) (n00 (p+2) pp2);have hpb:=b.e11_val hp.1 hp.2
 have hp5:p.val≠5:=fun h=>by rw[show p=(5:ZMod n) by rw[← ZMod.natCast_zmod_val p,h];norm_num] at pm1;exact absurd (n00 3 b.s3) (by rw[zf (by norm_num) pm1];decide)
 have hUp:=b.hU p (by rw[mem_inter,b.hS,b.hT];exact ⟨hp.2,pm1⟩);set Ls:=(S \ T).filter fun u:ZMod n=>3<=u.val/\u.val<=p.val;set Rs:=(T \ S).filter fun u:ZMod n=>p.val<=u.val/\u.val<=n-2;set L:=Ls.card;set R:=Rs.card;have hv0:(0:ZMod n).val=0:=ZMod.val_zero;have hv1:=zv1 (n:=n) (by omega);have hv2:=zv2 (n:=n) (by omega);have hvpm2:(p-2).val=p.val-2:=by simpa using zvsub (x:=p) (k:=2) (by omega)
 have hvpm1:(p-1).val=p.val-1:=by simpa using zvsub (x:=p) (k:=1) (by omega)
 have hvp1:(p+1).val=p.val+1:=by simpa using zvadd (x:=p) (k:=1) (by omega)
 have hvp2:(p+2).val=p.val+2:=by simpa using zvadd (x:=p) (k:=2) (by omega)
 have hF:∀ u,f u=false->u∈S \ T:=fun u hu=>by rw[mem_sdiff,b.hS,b.hT,Bool.not_eq_false];refine ⟨n00 u hu,?_⟩;by_contra h;rw[Bool.not_eq_true] at h;have:=n00 (u-1) h;simp[hu] at this
 have hT:∀ u,f u=true->u.val≠p.val->u.val≠p.val+1->u∈T \ S:=fun u hu h1 h2=>by
  rw[mem_sdiff,b.hS,b.hT,Bool.not_eq_true];refine ⟨?_,?_⟩
  .
   by_contra h;rw[Bool.not_eq_false] at h
   have:=congrArg ZMod.val (show u=p+1 by linear_combination u1 (u-1) h (by simpa using hu));omega
  . by_contra h;rw[Bool.not_eq_false] at h;exact h1 (congrArg ZMod.val (u1 u hu h))
 have hLR:q-2<=L+R:=by
  set X:=Ls∪Rs
  have hX:X.card=L+R:=card_union_of_disjoint (Finset.disjoint_left.mpr fun u h1 h2=>by
   simp only[Ls,Rs,mem_filter,mem_sdiff] at h1 h2;exact h1.1.2 h2.1.1)
  let F:Finset ℕ:=[0,1,2,p.val,p.val+1,n-1].toFinset;set E:=univ.filter fun u:ZMod n=>u.val∈F;have hEc:E.card<=6:=(card_le_card_of_injOn ZMod.val (fun _ hu=>(mem_filter.mp hu).2) (fun _ _ _ _ h=>ZMod.val_injective n h)).trans (List.toFinset_card_le _);set Y:=univ \ (E∪X)
  have hY:Y.card<=X.card:=by
   refine card_le_card_of_injOn (·+1) ?_ fun _ _ _ _=>add_right_cancel;intro u hu;simp only[Y,E,F,mem_coe,mem_sdiff,mem_univ,mem_union,mem_filter,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,true_and,not_or] at hu;have hult:=ZMod.val_lt u;have hu1v:(u+1).val=u.val+1:=by simpa using zvadd (x:=u) (k:=1) (by omega)
   simp only[mem_coe,X,mem_union];rcases (show (3<=u.val/\u.val < p.val)\/(p.val+2<=u.val/\u.val<=n-2) by omega) with ⟨hlo,hhi⟩|⟨hlo,hhi⟩
   .
    have hsu:f u=true:=by
     by_contra h;rw[Bool.not_eq_true] at h;exact hu.2 (mem_union_left Rs (mem_filter.mpr ⟨hF u h,hlo,by omega⟩))
    have hsu1:f (u+1)=false:=by by_contra h;rw[Bool.not_eq_false] at h;have:=congrArg ZMod.val (u1 u hsu h);omega
    exact Or.inl (mem_filter.mpr ⟨hF _ hsu1,by omega,by omega⟩)
   .
    have hsu:f u=false:=by
     by_contra h;rw[Bool.not_eq_false] at h;exact hu.2 (mem_union_right Ls (mem_filter.mpr ⟨hT u h (by omega) (by omega),by omega,hhi⟩))
    have hun2:u.val≠n-2:=fun h=>by rw[show u=((n-2:ℕ):ZMod n) by rw[← ZMod.natCast_zmod_val u,h],b.sn2] at hsu;exact Bool.noConfusion hsu
    exact Or.inr (mem_filter.mpr ⟨hT (u+1) (n00 u hsu) (by omega) (by omega),by omega,by omega⟩)
  have h1:Y.card+(E∪X).card=n:=by rw[card_sdiff_add_card_eq_card (subset_univ _),card_univ,ZMod.card]
  have h2:=card_union_le E X;omega
 have hdp:d p<=q+1:=by have:=b.ut p hp.1;split_ifs at this <;> omega
 have hdp1:d (p+1)<=2:=by have:=b.h11 (p+1) (by simpa using hp.1) hp.2;split_ifs at this <;> omega
 have hdp2:d (p+2)+L<=q:=by
  have hnt:p+1∉T:=by rw[b.hT];simp[hp.1]
  have h2:=hUp.2.1;rw[if_neg hnt] at h2;split_ifs at h2 <;> omega
 have hdp3:d (p+3)<=q+1:=by have:=b.ut (p+3) pp3;split_ifs at this <;> omega
 have hdpm1:d (p-1)+R<=q:=by have:=hUp.2.2.1;omega
 have hdpm2:d (p-2)+R<=q:=by have h4:=hUp.2.2.2;split_ifs at h4 <;> omega
 have hd3:d 3<=q:=by have:=b.uf 3 b.s3;split_ifs at this <;> omega
 set Sδ:=∑ i:ZMod n,δ d i;by_cases hp4:p.val=4
 .
  have hL1:L<=1:=by
   have hv3:(3:ZMod n).val=3:=by simpa using ZMod.val_natCast_of_lt (n:=n) (a:=3) (by omega)
   have hsub:Ls⊆{3}:=fun u hu=>by
    simp only[Ls,mem_filter,mem_sdiff,b.hT] at hu;simp only[mem_singleton];rcases (show u.val=3\/u.val=4 by omega) with h|h
    . exact ZMod.val_injective n (by omega)
    . exact absurd (by rw[ZMod.val_injective n (show u.val=p.val by omega)];exact pm1) hu.1.2
   simpa using card_le_card hsub
  have hpm2:p-2=(2:ZMod n):=by rw[show p=(4:ZMod n) by rw[← ZMod.natCast_zmod_val p,hp4];norm_num];norm_num
  have h7:δ d 0+δ d 1+δ d (p-2)+δ d (p-1)+δ d p+δ d (p+1)+δ d (p+2)<=Sδ:=
   sum_le7 (δ d) b.hδ (by omega)
  have hd0:=b.hδ 0;simp only[δ] at h7 hd0
  rw[show (1:ZMod n)+1=2 by norm_num,show p-2+1=p-1 by ring,show p-1+1=p by ring,
    show p+1+1=p+2 by ring,show p+2+1=p+3 by ring,hpm2,b.d1] at h7
  rw[hpm2] at hdpm2;omega
 .
  have h7:δ d 1+δ d 2+δ d (p-2)+δ d (p-1)+δ d p+δ d (p+1)+δ d (p+2)<=Sδ:=
   sum_le7 (δ d) b.hδ (by omega)
  simp only[δ] at h7
  rw[show (1:ZMod n)+1=2 by norm_num,show (2:ZMod n)+1=3 by norm_num,show p-2+1=p-1 by ring,
    show p-1+1=p by ring,show p+1+1=p+2 by ring,show p+2+1=p+3 by ring,b.d1] at h7
  omega
end
theorem caseC_Mn_bound {n:ℕ} [NeZero n] (hn:7<=n)
  (slot:ZMod n->Bool) (deg:ZMod n->ℕ)
  (hs0:slot 0=true) (hs1:slot 1=false)
  (hs2:slot 2=true) (hs3:slot 3=false)
  (hsn2:slot ((n-2:ℕ):ZMod n)=true)
  (hsn1:slot ((n-1:ℕ):ZMod n)=false)
  (S T:Finset (ZMod n))
  (hS_def:S=univ.filter (fun u:ZMod n=>slot (u+1)=true))
  (hT_def:T=univ.filter (fun u:ZMod n=>slot (u-1)=false))
  (s t qS qT r1 r0:ℕ)
  (hs:s=S.card) (ht:t=T.card) (hst:t<=s)
  (hqS:qS=(S.filter (fun u:ZMod n=>u+1∉S)).card)
  (hqT:qT=(T.filter (fun u:ZMod n=>u+1∉T)).card)
  (hr1:r1=(S.filter (fun u:ZMod n=>u-1∉S/\u+1∈S)).card)
  (hr0:r0=(T.filter (fun u:ZMod n=>u-1∉T/\u+1∈T)).card)
  (hB:(S∩T).Nonempty)
  (hpair:∀ i:ZMod n,deg i+deg (i+1)<=n)
  (hub_t:∀ i:ZMod n,slot i=true->deg i+(if i∈T then 0 else 1)<=s)
  (hub_f:∀ i:ZMod n,slot i=false->deg i+(if i∈S then 0 else 1)<=t)
  (hdeg0:deg 0=s) (hdeg1:deg 1=t)
  (hdeg2_S:deg 2+(if (4:ZMod n)∈S then 1 else 0)<=t)
  (hdegn2_S:deg ((n-2:ℕ):ZMod n)+(if ((n-2:ℕ):ZMod n)∈T then 0 else 1)<=t)
  (hdegn1_T:deg ((n-1:ℕ):ZMod n)+(if ((n-3:ℕ):ZMod n)∈T then 1 else 0)<=s)
  (hdeg3_T:deg 3+(if (3:ZMod n)∈S then 0 else 1)<=s)
  (hdeg2_k:deg 2<=(S∩T.image (·+1)).card)
  (hdegn1_k:deg ((n-1:ℕ):ZMod n)<=(S∩T.image (·+1)).card)
  (h11:∀ w:ZMod n,slot (w-1)=true->slot w=true->
   deg w+qT<=s+(if slot (w-2)=true then 0 else 1))
  (h00:∀ w:ZMod n,slot w=false->slot (w+1)=false->
   deg w+qS<=t+(if slot (w+2)=false then 0 else 1))
  (h111_pair:∀ w:ZMod n,slot (w-2)=true->slot (w-1)=true->
   slot w=true->deg (w-1)+deg w+2*qT<=n+2*r1+3)
  (h000_pair:∀ w:ZMod n,slot w=false->slot (w+1)=false->
   slot (w+2)=false->deg w+deg (w+1)+2*qS<=n+2*r0+3)
  (hU:∀ c∈S∩T,
   let L:=((S \ T).filter (fun u:ZMod n=>3<=u.val/\u.val<=c.val)).card;let R:=((T \ S).filter (fun u:ZMod n=>c.val<=u.val/\u.val<=n-2)).card
   deg (c+1)+L<=s/\
   deg (c+2)+L+1+(if c+2∈S then 0 else 1)<=
    s+(if c+1∈T then 1 else 0)/\
   deg (c-1)+R<=t/\
   deg (c-2)+R+1+(if c-2∈T then 0 else 1)<=
    t+(if c-1∈S then 1 else 0)) :
  ∑ i:ZMod n,(deg i+deg (i+1))<=(n-1) ^ 2+4:=by
 have _:True:=by have:=hdegn1_T;have:=hdeg3_T;have:=h000_pair;trivial
 clear hdegn1_T hdeg3_T h000_pair;have hmemS:∀ u,u∈S<->slot (u+1)=true:=fun u=>by rw[hS_def];simp
 have hmemT:∀ u,u∈T<->slot (u-1)=false:=fun u=>by rw[hT_def];simp
 have hmemST:∀ u,u∈S \ T.image (·+1)<->slot (u+1)=true/\slot (u-2)=true:=fun u=>by
  rw[mem_sdiff,hmemS,mem_image];constructor
  .
   rintro ⟨h1,h2⟩;refine ⟨h1,?_⟩
   by_contra h;rw[Bool.not_eq_true] at h;exact h2 ⟨u-1,by rw[hmemT];exact zf (by ring) h,sub_add_cancel u 1⟩
  .
   rintro ⟨h1,h2⟩;refine ⟨h1,fun ⟨v,hv,hvu⟩=>?_⟩
   rw[eq_sub_of_add_eq hvu,hmemT] at hv;exact absurd hv (by rw[zf (by ring) h2];decide)
 have hn1:((n-1:ℕ):ZMod n)=-1:=by simpa using zsub (n:=n) (k:=1) (by omega)
 have hn2:((n-2:ℕ):ZMod n)=-2:=by simpa using zsub (n:=n) (k:=2) (by omega)
 have hsn1':slot (-1:ZMod n)=false:=by rwa[← hn1]
 have hsn2':slot (-2:ZMod n)=true:=by rwa[← hn2]
 have hs_sl:s=(univ.filter fun i:ZMod n=>slot i=true).card:=hs.trans (card_s 1 _ hmemS);have ht_sl:t=(univ.filter fun i:ZMod n=>slot i=false).card:=ht.trans (card_s (-1) _ fun u=>by rw[hmemT,sub_eq_add_neg]);have hst_sum:s+t=n:=by rw[hs_sl,ht_sl,card_bool,card_univ,ZMod.card]
 have hqS_eq:qS=(E2 slot true false).card:=hqS.trans (card_s 1 _ fun u=>by simp[hmemS]);have hqT_eq:qT=(E2 slot false true).card:=hqT.trans (card_s (-1) _ fun u=>by simp[hmemT,sub_eq_add_neg]);set a1:=(E2 slot true true).card;set a0:=(E2 slot false false).card;have he2t:=card_e2 slot true;have he2f:=card_e2 slot false;have he3t:=card_e3 slot true;have he3f:=card_e3 slot false;have hqT_eqS:qT=qS:=by omega
 have h011c:(E3 slot false true true).card=r1:=(hr1.trans (card_s 0 _ fun u=>by simp[hmemS,show u+1+1=u+2 by ring];tauto)).symm
 have h100c:(E3 slot true false false).card=r0:=(hr0.trans (card_s (-2) _ fun u=>by
  rw[mem_filter,hmemT,hmemT,hmemT,show u-1-1=u-2 by ring,show u+1-1=u by ring,
   show u+-2+2=u by ring,show u+-2+1=u-1 by ring,show u+-2=u-2 by ring,Bool.not_eq_false];tauto)).symm
 have hq3:3<=qS:=by
  rw[hqS_eq]
  have hsub:({0,2,-2}:Finset (ZMod n))⊆E2 slot true false:=by
   intro x hx;simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl|rfl
   . exact mem_filter.mpr ⟨mem_univ _,hs0,zf (by norm_num) hs1⟩
   . exact mem_filter.mpr ⟨mem_univ _,hs2,zf (by norm_num) hs3⟩
   . exact mem_filter.mpr ⟨mem_univ _,hsn2',zf (by ring) hsn1'⟩
  have hv0:(0:ZMod n).val=0:=ZMod.val_zero;have hv2:=zv2 (n:=n) (by omega);have hvn2:(-2:ZMod n).val=n-2:=by simpa using zvneg (n:=n) 2 (by omega) (by omega)
  have hc:({0,2,-2}:Finset (ZMod n)).card=3:=by
   simp[show (0:ZMod n)≠2 from fun e=>by have:=congrArg ZMod.val e;omega,
    show (0:ZMod n)≠-2 from fun e=>by have:=congrArg ZMod.val e;omega,
    show (2:ZMod n)≠-2 from fun e=>by have:=congrArg ZMod.val e;omega]
  linarith [card_le_card hsub]
 have hr1_q:r1+2<=qS:=by
  have hsh:(E2 slot true false).card=(univ.filter fun i:ZMod n=>slot (i+1)=true/\slot (i+2)=false).card:=
   (card_shift 1 _ _ fun u=>by rw[show u+1+1=u+2 by ring]).symm
  have hsub:insert (-1:ZMod n) (insert (1:ZMod n) (E3 slot true true false))⊆
    univ.filter fun i:ZMod n=>slot (i+1)=true/\slot (i+2)=false:=by
   intro x hx;simp only[mem_insert,E3,mem_filter,mem_univ,true_and] at hx ⊢;rcases hx with rfl|rfl|hx
   . exact ⟨zf (by ring) hs0,zf (by ring) hs1⟩
   . exact ⟨zf (by norm_num) hs2,zf (by norm_num) hs3⟩
   . exact hx.2
  have hc:=card_le_card hsub;have hne:(-1:ZMod n)≠1:=fun h=>zne (a:=2) (by push_cast;linear_combination -h) (by omega) (by omega);rw[card_insert_of_notMem (by simp[hne,E3,hsn1']),card_insert_of_notMem (by simp[E3,hs1]),← hsh,← hqS_eq] at hc;omega
 have hr1_pos:0 < a1->1<=r1:=fun h=>by obtain ⟨i0,hi0⟩:=card_pos.mp h;simp only[E2,mem_filter,mem_univ,true_and] at hi0;obtain ⟨i,hi,hi'⟩:=exists_rise (fun j=>slot j && slot (j+1)) 1 i0 (by simp[hs1]) (by simp[hi0.1,hi0.2]);simp only[Bool.and_eq_true,Bool.and_eq_false_iff] at hi hi';rw[← h011c];exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi.resolve_right (by rw[hi'.1];decide),hi'.1,zf (by ring) hi'.2⟩⟩
 have hr0_pos:0 < a0->1<=r0:=fun h=>by obtain ⟨i0,hi0⟩:=card_pos.mp h;simp only[E2,mem_filter,mem_univ,true_and] at hi0;obtain ⟨i,hi,hi'⟩:=exists_rise (fun j=>slot j || slot (j+1)) i0 0 (by simp[hi0.1,hi0.2]) (by simp[hs0]);simp only[Bool.or_eq_false_iff,Bool.or_eq_true] at hi hi';have hp:0 < (E3 slot false false true).card:=card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi.1,hi.2,zf (by ring) (hi'.resolve_left (by rw[hi.2];decide))⟩⟩;omega
 have ha_pos:1<=a1+a0:=by
  obtain ⟨c,hc⟩:=hB;rw[mem_inter,hmemS,hmemT] at hc;cases hsc:slot c
  . have:0 < a0:=card_pos.mpr ⟨c-1,mem_filter.mpr ⟨mem_univ _,hc.2,by simpa using hsc⟩⟩;omega
  . have:0 < a1:=card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,hsc,hc.1⟩⟩;omega
 have b:Base slot deg S T s t qS r1 r0:=⟨hn,hs0,hs1,hs2,hs3,hsn2,hsn1,hmemS,hmemT,hpair,hub_t,hub_f,
  hdeg0,hdeg1,hdegn2_S,by simpa[hqT_eqS] using h11,h00,by simpa[hqT_eqS] using h111_pair,hU⟩
 have hmast:=b.master_deficit a1 a0 (by omega) (by omega) (by omega) hq3 (by omega) rfl rfl (by omega) h011c (by omega) (by omega) (by omega) h100c
 have hk_ub:∀ m,m<=(S \ T.image (·+1)).card->deg 2+m<=s/\deg (-1:ZMod n)+m<=s:=fun m hm=>by
  have hk:(S∩T.image (·+1)).card+(S \ T.image (·+1)).card=s:=by rw[hs,card_inter_add_card_sdiff]
  have h2:=hdegn1_k;rw[hn1] at h2;omega
 have hdn1:deg (-1:ZMod n)<=t:=by have:=hub_f _ hsn1';split_ifs at this <;> omega
 have hδ_goal:2*(n:ℤ)-5<=∑ i:ZMod n,δ deg i:=by
  by_cases hbig:3<=a1+a0
  .
   have hr1_1:=hr1_pos (by omega);have hd2:deg 2<=t:=by split_ifs at hdeg2_S <;> omega
   have halg:=alg_a_ge_3 (qS:ℤ) a1 a0 r1 r0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   have he:max (0:ℤ) ((a1:ℤ)-a0+2-qS)<=(if slot (-3:ZMod n)=false then (a1:ℤ)-a0 else max 0 ((a1:ℤ)-a0+2-qS))+
     (if slot (-3:ZMod n)=true/\a1=2/\a0=0/\r1=1/\4<=qS then 2 else 0):=by
    split_ifs <;> first|exact le_max_iff.mpr (Or.inr (by omega))|exact max_le (by omega) (by omega)
   linarith [show 2*(n:ℤ)-5=4*(qS:ℤ)+2*a1+2*a0-5 by omega,
    show (a1:ℤ)-a0<=(s:ℤ)-(deg 2:ℤ) by omega,show (0:ℤ)<=(t:ℤ)-(deg (-1:ZMod n):ℤ) by omega]
  .
   rcases (show (a1=1/\a0=1)\/(a1=2/\a0=0)\/(a1=1/\a0=0) by omega) with ⟨ha1,ha0⟩|⟨ha1,ha0⟩|⟨ha1,ha0⟩
   .
    have hr1_1:r1=1:=by have:=hr1_pos (by omega);omega
    have hr0_1:r0=1:=by have:=hr0_pos (by omega);omega
    have hk1:1<=(S \ T.image (·+1)).card:=by
     obtain ⟨p,hpE⟩:=card_eq_one.mp ha1;have hp:slot p=true/\slot (p+1)=true:=by simpa[E2] using (show p∈E2 slot true true by rw[hpE];simp)
     have u1:∀ u,slot u=true->slot (u+1)=true->u=p:=fun u h1 h2=>mem_singleton.mp (hpE ▸ mem_filter.mpr ⟨mem_univ _,h1,h2⟩)
     have pm1:slot (p-1)=false:=by by_contra h;rw[Bool.not_eq_false] at h;exact zne (a:=1) (by push_cast;linear_combination -(u1 (p-1) h (by simpa using hp.1))) (by omega) (by omega)
     have pp2:slot (p+2)=false:=by by_contra h;rw[Bool.not_eq_false] at h;exact zne (a:=1) (by push_cast;linear_combination u1 (p+1) hp.2 (zf (by ring) h)) (by omega) (by omega)
     cases h1:slot (p-2)
     .
      cases h2:slot (p+3)
      .
       exfalso;have hne:p-2≠p+2:=fun e=>zne (a:=4) (by push_cast;linear_combination -e) (by omega) (by omega)
       have hc:2<=(E2 slot false false).card:=by
        simpa[card_pair hne] using card_le_card (show ({p-2,p+2}:Finset (ZMod n))⊆E2 slot false false from
         insert_subset (mem_filter.mpr ⟨mem_univ _,h1,zf (by ring) pm1⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,pp2,zf (by ring) h2⟩)))
       omega
      . exact card_pos.mpr ⟨p+2,(hmemST _).mpr ⟨zf (by ring) h2,zf (by ring) hp.1⟩⟩
     . exact card_pos.mpr ⟨p,(hmemST _).mpr ⟨hp.2,h1⟩⟩
    have hk:=hk_ub 1 hk1;norm_num [ha1,ha0,hr1_1,hr0_1] at hmast;split_ifs at hmast <;> omega
   .
    have hr0':r0=0:=by omega
    rcases (show r1=2\/r1=1 by have:=hr1_pos (by omega);omega) with hr2|hr1'
    . have hk:=hk_ub 4 (by have:=sdiff_ge_2a1 slot S T hmemST ha0 (by omega);omega);norm_num [ha1,ha0,hr2,hr0'] at hmast;split_ifs at hmast <;> omega
    .
     norm_num [ha1,ha0,hr1',hr0'] at hmast;cases hn3:slot (-3:ZMod n)
     .
      simp only[hn3,ite_true,Bool.false_eq_true,false_and,ite_false,add_zero] at hmast;have hd2:deg 2<=t:=by split_ifs at hdeg2_S <;> omega
      omega
     .
      by_cases hq4:4<=qS
      .
       simp only[hn3,hq4,Bool.true_eq_false,and_self,ite_true,ite_false] at hmast;have hd2:deg 2<=t:=by split_ifs at hdeg2_S <;> omega
       omega
      .
       have h4S:(4:ZMod n)∈S:=by
        have h3:((n-3:ℕ):ZMod n)=-3:=by simpa using zsub (n:=n) (k:=3) (by omega)
        rw[hmemS,show (4:ZMod n)+1=-3 by rw[← h3,show n-3=5 by omega];norm_num];exact hn3
       rw[if_pos h4S] at hdeg2_S;simp only[hn3,hq4,Bool.true_eq_false,and_false,ite_false,add_zero] at hmast;omega
   . have hk:=hk_ub 2 (by have:=sdiff_ge_2a1 slot S T hmemST ha0 (by have:=hr1_pos (by omega);omega);omega);exact b.case_1_0 (by omega) (by omega) (by omega) (by omega) ha1 ha0
 have hsum_eq:(∑ i:ZMod n,((deg i+deg (i+1):ℕ):ℤ))+∑ i:ZMod n,δ deg i=(n:ℤ)*(n:ℤ):=by
  rw[← sum_add_distrib]
  simp only[show ∀ i:ZMod n,((deg i+deg (i+1):ℕ):ℤ)+δ deg i=(n:ℤ) by intro i;simp only[δ];push_cast;ring,
   sum_const,card_univ,ZMod.card,nsmul_eq_mul]
 have hsq:((n:ℤ)-1) ^ 2+4+(2*(n:ℤ)-5)=(n:ℤ)*(n:ℤ):=by ring
 have hn1z:((n-1:ℕ):ℤ)=(n:ℤ)-1:=by omega
 exact Int.ofNat_le.mp (show ((∑ i:ZMod n,(deg i+deg (i+1)):ℕ):ℤ)<=(((n-1) ^ 2+4:ℕ):ℤ) by
  rw[Nat.cast_sum];push_cast at hsum_eq ⊢;rw[hn1z];linarith)
end Erdos65Sec5
namespace Erdos65Sec6
open Finset
private structure Ctx (n:ℕ) [NeZero n] where
  hn:7<=n
  f:ZMod n->Option Bool
  m:ZMod n
  d:ZMod n->ℕ
  hmstar:f m=none
  hother:∀ i:ZMod n,i≠m->(f i).isSome
  hm_lo:3<=m.val
  hm_hi:m.val<=n-2
  hs0:f 0=some true
  hs1:f 1=some false
  hs2:f 2=some true
  hsn1:f ((n-1:ℕ):ZMod n)=some false
  hs3:f 3≠some true
  hsn2:f ((n-2:ℕ):ZMod n)≠some false
  S:Finset (ZMod n)
  T:Finset (ZMod n)
  hS_def:S=Finset.univ.filter (fun u:ZMod n=>f (u+1)=some true)
  hT_def:T=Finset.univ.filter (fun u:ZMod n=>f (u-1)=some false)
  s:ℕ
  t:ℕ
  qS:ℕ
  qT:ℕ
  r1:ℕ
  hs:s=S.card
  ht:t=T.card
  hst:t<=s
  hqS:qS=(S.filter (fun u:ZMod n=>u+1∉S)).card
  hqT:qT=(T.filter (fun u:ZMod n=>u+1∉T)).card
  hr1:r1=(S.filter (fun u:ZMod n=>u-1∉S/\u+1∈S)).card
  hB:(S∩T).Nonempty
  hpair:∀ i:ZMod n,d i+d (i+1)<=n-1
  hub_t:∀ i:ZMod n,f i=some true->d i+(if i∈T then 0 else 1)<=s+1
  hub_f:∀ i:ZMod n,f i=some false->d i+(if i∈S then 0 else 1)<=t+1
  hdeg0:d 0=s
  hdeg1:d 1=t
  hdeg2_S:d 2+(if (4:ZMod n)∈S then 1 else 0)<=t+1
  hdegn2_S:d ((n-2:ℕ):ZMod n)+(if ((n-2:ℕ):ZMod n)∈T then 0 else 1)<=t+1
  hdeg2_k:d 2<=1+(S∩T.image (·+1)).card
  hdegn1_k:d ((n-1:ℕ):ZMod n)<=1+(S∩T.image (·+1)).card
  h11:∀ w:ZMod n,f (w-1)=some true->f w=some true->
      d w+qT<=s+1+(if f (w-2)=some true then 0 else 1)
  h00:∀ w:ZMod n,f w=some false->f (w+1)=some false->
      d w+qS<=t+1+(if f (w+2)=some false then 0 else 1)
  h111_pair:∀ w:ZMod n,f (w-2)=some true->f (w-1)=some true->
      f w=some true->d (w-1)+d w+2*qT<=n+2*r1+5
  hU:∀ c∈S∩T,
      let L:=((S \ T).filter (fun u:ZMod n=>3<=u.val/\u.val<=c.val)).card;let R:=((T \ S).filter (fun u:ZMod n=>c.val<=u.val/\u.val<=n-2)).card
      d (c+1)+L+(if 5<=c.val/\((5:ℕ):ZMod n)∉S∪T then 1 else 0)<=s+1/\
      d (c+2)+L+1+(if c+2∈S then 0 else 1)<=
        s+1+(if c+1∈T then 1 else 0)/\
      d (c-1)+R+(if c.val<=n-4/\((n-4:ℕ):ZMod n)∉S∪T then 1 else 0)<=t+1/\
      d (c-2)+R+1+(if c-2∈T then 0 else 1)<=
        t+1+(if c-1∈S then 1 else 0)
variable {n:ℕ} [NeZero n]
namespace Ctx
variable (C:Ctx n)
private def X:=univ.filter fun i=>C.f i=some true/\C.f (i+1)=some true
private def Y:=univ.filter fun i=>C.f i=some false/\C.f (i+1)=some false
private def P:=univ.filter fun i=>C.f i=some true/\C.f (i-1)≠some true
private def Q:=univ.filter fun i=>C.f i=some false/\C.f (i+1)≠some false
private def J:=univ.filter fun i=>C.f i=some false/\C.f (i+1)=some true
private def A:=C.X.filter fun i=>C.f (i-1)≠some true
private def D (i:ZMod n):=n-1-(C.d i+C.d (i+1))
private def loss:=∑ i,C.D i
private lemma memS (i):i∈C.S<->C.f (i+1)=some true:=by simp[C.hS_def]
private lemma memT (i):i∈C.T<->C.f (i-1)=some false:=by simp[C.hT_def]
private lemma other (i):C.f i=some true\/C.f i=some false\/i=C.m:=by
  by_cases h:i=C.m
  . exact Or.inr (.inr h)
  have:=C.hother i h
  cases e:C.f i with
  | none=>simp[e] at this
  | some v=>cases v<;>simp
include C in
private lemma nm1:((n-1:ℕ):ZMod n)=-1:=by rw[Nat.cast_sub (by have:=C.hn;omega),ZMod.natCast_self,Nat.cast_one,zero_sub]
include C in
private lemma nm2:((n-2:ℕ):ZMod n)=-2:=by rw[Nat.cast_sub (by have:=C.hn;omega),ZMod.natCast_self,Nat.cast_ofNat,zero_sub]
omit [NeZero n] in
private lemma shift {F G:Finset (ZMod n)} (a:ZMod n)
    (h:∀ i,i∈F<->i+a∈G):F.card=G.card:=by
  apply card_bij' (fun i _=>i+a) (fun i _=>i-a)
  . exact fun i hi=>(h i).mp hi
  . intro i hi;rw[h,sub_add_cancel];exact hi
  . intros;simp
  . intros;simp
private lemma counts:C.s+C.t=n-1/\#C.X+C.qS=C.s/\#C.Y+C.qT=C.t/\
    #C.P=C.qS/\#C.Q=C.qT/\#C.A=C.r1:=by
  let F:=univ.filter fun i=>C.f i=some true;let G:=univ.filter fun i=>C.f i=some false
  have f:C.s=F.card:=by rw[C.hs];apply shift 1;simp[C.memS,F]
  have g:C.t=G.card:=by rw[C.ht];apply shift (-1);simp[C.memT,G,sub_eq_add_neg]
  have x:#C.X+C.qS=C.s:=by
    have e:(C.S.filter fun i=>i+1∈C.S).card=#C.X:=by apply shift 1;simp[C.memS,X]
    rw[C.hs,C.hqS,← e,card_filter_add_card_filter_not]
  have y:#C.Y+C.qT=C.t:=by
    have e:(C.T.filter fun i=>i+1∈C.T).card=#C.Y:=by apply shift (-1);simp[C.memT,Y,sub_eq_add_neg,add_assoc]
    rw[C.ht,C.hqT,← e,card_filter_add_card_filter_not]
  have a:#C.A=C.r1:=by rw[C.hr1];symm;apply shift 1;simp[C.memS,A,X,and_left_comm,and_comm]
  refine ⟨?_,x,y,?_,?_,a⟩
  . have d:Disjoint F G:=by simp[disjoint_left,F,G];grind
    have e:F∪G=univ.erase C.m:=by
      ext i
      have:=C.other i
      simp[F,G];grind [hmstar]
    rw[f,g,← card_union_of_disjoint d,e,card_erase_of_mem (mem_univ _),
      card_univ,ZMod.card]
  . have e:(F.filter fun i=>C.f (i-1)=some true).card=#C.X:=by
      apply shift (-1);simp[F,X,sub_eq_add_neg,add_assoc,and_comm]
    have h:=card_filter_add_card_filter_not (s:=F) (fun i=>C.f (i-1)=some true);rw[e,← f,filter_filter] at h;exact Nat.add_left_cancel (h.trans x.symm)
  . rw[C.hqT];symm;apply shift (-1);simp[Q,C.memT,sub_eq_add_neg,add_assoc]
include C in
private lemma distinct:(0:ZMod n)≠2/\(1:ZMod n)≠-1:=by
  have hn:=C.hn
  have h (i j:ℕ) (hi:i<n) (hj:j<n) (hij:i≠j):(i:ZMod n)≠j:=by
    intro e
    have:=congrArg ZMod.val e
    rw[ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at this;contradiction
  rw[← C.nm1]
  exact ⟨by simpa using h 0 2 (by omega) (by omega) (by omega),
    by simpa using h 1 (n-1) (by omega) (by omega) (by omega)⟩
private lemma sj:C.f (-1)=some false/\C.f (-2)≠some false:=by rw[← C.nm1,← C.nm2];exact ⟨C.hsn1,C.hsn2⟩
private lemma inside {c} (h:c∈C.S∩C.T):4<=c.val/\c.val<=n-3:=by
  simp only[mem_inter,memS,memT] at h;have hn:=C.hn;have v:=c.val_lt;have e:=ZMod.natCast_zmod_val c
  have:=C.sj
  by_contra! h'
  have:c.val=0\/c.val=1\/c.val=2\/c.val=3\/
      c.val=n-2\/c.val=n-1:=by omega
  rcases this with z|z|z|z|z|z<;>rw[z] at e <;>
    norm_num [C.nm1,C.nm2] at e<;>rw[← e] at h<;>norm_num at h <;>
    grind [hs0,hs1,hs2,hs3]
private lemma starts:insert 0 (insert 2 C.A)⊆C.P/\
    #(insert 0 (insert 2 C.A))=#C.A+2:=by
  obtain ⟨h02,_⟩:=C.distinct;have h0:=C.hs0;have h1':=C.hs1;have h2:=C.hs2;have h3:=C.hs3;have hl:=C.sj;have a2:(2:ZMod n)∉C.A:=by norm_num [A,X];grind
  have a0:(0:ZMod n)∉C.A:=by simp[A,X,h1']
  constructor
  . intro i hi;simp[A,X,P] at hi ⊢;rcases hi with rfl|rfl|hi<;>norm_num<;>grind
  simp[h02,a0,a2]
private lemma orient :
    C.qS=#C.J+(if C.f (C.m+1)=some true then 1 else 0)/\
    C.qT=#C.J+(if C.f (C.m-1)=some false then 1 else 0):=by
  obtain ⟨_,_,_,p,q,_⟩:=C.counts;let I:=univ.filter fun i=>C.f i=some true/\C.f (i-1)=some false;have ij:#C.J=I.card:=by apply shift 1;simp[J,I,and_comm]
  rw[←p,←q];constructor
  . rw[ij];split
    . have h:C.P=insert (C.m+1) I:=by
        ext u
        have:=C.other (u-1)
        simp[I,P,←sub_eq_iff_eq_add];grind [hmstar]
      rw[h,card_insert_of_notMem (by simp[I,C.hmstar])]
    . congr 1;ext u
      have:=C.other (u-1)
      simp[I,P];grind
  split
  . have h:C.Q=insert (C.m-1) C.J:=by
      ext u
      have:=C.other (u+1)
      simp[J,Q,eq_sub_iff_add_eq];grind [hmstar]
    rw[h,card_insert_of_notMem (by simp[J,C.hmstar])]
  congr 1;ext u
  have:=C.other (u+1)
  simp[J,Q];grind
private lemma runs:3<=C.qS/\3<=C.qT/\C.r1+2<=C.qS/\C.qS<=#C.J+1/\
    C.qT<=#C.J+1/\#C.J<=C.qS/\#C.J<=C.qT:=by
  obtain ⟨_,_,_,p,q,a⟩:=C.counts;obtain ⟨h02,h1⟩:=C.distinct;have h0:=C.hs0;have h1':=C.hs1;have h2:=C.hs2;have h3:=C.hs3;obtain ⟨hl,hl'⟩:=C.sj;obtain ⟨ap,ac⟩:=C.starts
  have:=card_le_card ap
  obtain ⟨c,hc⟩:=C.hB;simp only[mem_inter,memS,memT] at hc
  have pp:∃ i∈C.P,i≠0/\i≠2:=by
    by_cases h:C.f c=some true
    . refine ⟨c,by simp[P,h,hc.2],?_,?_⟩<;>intro e<;>subst c <;>
        norm_num at hc<;>grind
    . refine ⟨c+1,by simp[P,h,hc.1],?_,?_⟩<;>intro e <;>
        replace e:=eq_sub_of_add_eq e<;>norm_num at e<;>subst c<;>norm_num at hc<;>grind
  have qq:∃ i∈C.Q,i≠1/\i≠-1:=by
    by_cases h:C.f c=some false
    . refine ⟨c,by simp[Q,h,hc.1],?_,?_⟩<;>intro e<;>subst c <;>
        norm_num at hc<;>grind
    . refine ⟨c-1,by simp[Q,h,hc.2],?_,?_⟩<;>intro e <;>
        replace e:=sub_eq_iff_eq_add.mp e<;>norm_num at e<;>subst c<;>norm_num at hc<;>grind
  obtain ⟨i,hi,i0,i2⟩:=pp;obtain ⟨j,hj,j1,jl⟩:=qq
  have cp:({i,0,2}:Finset _)⊆C.P:=by simp[P] at hi ⊢;grind
  have cq:({j,1,-1}:Finset _)⊆C.Q:=by simp[Q] at hj ⊢;grind
  have lp:=card_le_card cp;have lq:=card_le_card cq;simp[i0,i2,h02,j1,jl,h1] at lp lq;have o:=C.orient;split_ifs at o<;>omega
private def L (c:ZMod n):=(C.S \ C.T).filter fun u=>3<=u.val/\u.val<=c.val
private def R (c:ZMod n):=(C.T \ C.S).filter fun u=>c.val<=u.val/\u.val<=n-2
private lemma val {i:ZMod n} (h:i.val<n-1):(i+1).val=i.val+1:=by
  rw[← Nat.cast_one (R:=ZMod n),← ZMod.natCast_zmod_val i,← Nat.cast_add,
    ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt i.val_lt]
private lemma cover {c} (hc:c∈C.S∩C.T) :
    #C.J<=(C.L c).card+(C.R c).card+#C.Y+#C.X+2:=by
  obtain ⟨cl,ch⟩:=C.inside hc;let W:=(C.R c).image (·-1)
  have sub:C.J⊆insert 1 (insert (-1) ((C.L c∪W)∪
      (C.Y.image (·+1)∪C.X.image (·-1)))):=by
    intro i hi;simp only[J,mem_filter] at hi;obtain ⟨_,f,g⟩:=hi;simp only[mem_insert,mem_union];by_cases e:i.val=n-1
    . exact .inr (.inl (by rw[← C.nm1,← e,ZMod.natCast_zmod_val]))
    have v:=i.val_lt
    have l:1=i\/3<=i.val:=by
      have z:=ZMod.natCast_zmod_val i;by_contra! h
      have:i.val=0\/i.val=1\/i.val=2:=by omega
      rcases this with u|u|u<;>rw[u] at z<;>norm_num at z<;>grind [hs0,hs2]
    rcases l with rfl|l
    . exact .inl rfl
    right;right;by_cases u:i.val<=c.val
    . by_cases j:i∈C.T
      . exact .inr (.inl (mem_image.mpr ⟨i-1,by simp[Y,(C.memT i).mp j,f],by simp⟩))
      exact .inl (.inl (by simp[L,memS,g,j,l,u]))
    . by_cases j:i+1∈C.S
      . exact .inr (.inr (mem_image.mpr ⟨i+1,by simp[X,g,(C.memS _).mp j],by simp⟩))
      have z:=val (i:=i) (by omega)
      have k:i.val≠n-2:=by intro a;have b:=ZMod.natCast_zmod_val i;rw[a,C.nm2] at b;rw[← b] at f;exact C.sj.2 f
      exact .inl (.inr (mem_image.mpr ⟨i+1,by simp[R,memT,f,j];omega,by simp⟩))
  exact (card_le_card sub).trans (by
    apply (card_insert_le _ _).trans;apply Nat.add_le_add_right;apply (card_insert_le _ _).trans;apply Nat.add_le_add_right;rw[add_assoc _ #C.Y]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))))
private def F (j:ℕ):=∑ i∈range j,C.D i
private lemma mono:Monotone C.F:=by intro i j h;exact sum_le_sum_of_subset (range_mono h)
private lemma edge (i:ℕ) :
    C.F i+(n-1)=C.F (i+1)+C.d i+C.d (i+1:ZMod n):=by
  simp only[F,sum_range_succ,D]
  have:=C.hpair i
  omega
private lemma full:C.F n=C.loss:=by
    unfold F loss;apply sum_bij' (fun (i:ℕ) _=>(i:ZMod n)) (fun i _=>i.val)
    . simp
    . simp[ZMod.val_lt]
    . exact fun i hi=>ZMod.val_natCast_of_lt (mem_range.mp hi)
    . simp
    . simp
private lemma total (h:n-5<=C.F n) :
    ∑ i,(C.d i+C.d (i+1))<=(n-1)^2+4:=by
  rw[C.full] at h
  have u:(∑ i,(C.d i+C.d (i+1)))+C.loss=n*(n-1):=by
    unfold loss D
    rw[← sum_add_distrib,sum_congr rfl (g:=fun _=>n-1)
      (fun i _=>Nat.add_sub_of_le (C.hpair i))]
    simp[ZMod.card]
  have:=C.hn
  generalize he:n-1=M at *
  have:n*M=M^2+M:=by rw[show n=M+1 by omega,add_mul,one_mul,sq]
  omega
private lemma alt (x:#C.X=0) (y:#C.Y=0) :
    C.s=C.t/\C.m∈C.S∩C.T/\C.d 2<C.t/\C.d (-1)<C.t:=by
  have xx (i) (h:C.f i=some true):C.f (i+1)≠some true:=by intro k;exact (card_pos.mpr (show C.X.Nonempty from ⟨i,by simp[X,h,k]⟩)).ne' x
  have yy (i) (h:C.f i=some false):C.f (i+1)≠some false:=by intro k;exact (card_pos.mpr (show C.Y.Nonempty from ⟨i,by simp[Y,h,k]⟩)).ne' y
  obtain ⟨c,hc⟩:=C.hB;have h:=hc;simp only[mem_inter,memS,memT] at h;have g:=yy _ h.2;simp at g;have z:c=C.m:=(C.other _).resolve_left (fun f=>xx _ f h.1) |>.resolve_left g;have m:C.f c=none:=z.symm ▸ C.hmstar;have b:C.f (c+2)≠some true:=by simpa[show c+1+1=c+2 by ring] using xx _ h.1
  have a:C.f (c-2)=some true:=by
    rcases C.other (c-2) with e|e|e
    . exact e
    . exact False.elim (yy _ e (by rw[show c-2+1=c-1 by ring];exact h.2))
    . have:c-2=c:=e.trans z.symm
      exact False.elim (C.distinct.1 (by simpa using (sub_eq_self.mp this).symm))
  have p:=C.hdeg2_k;have q:=C.hdegn1_k;rw[C.nm1] at q;let V:=C.T.image (·+1)
  have w:insert (c-1) (insert (c+1) (C.S∩V))⊆V:=by
    have j:c-2∈C.T:=by
      rw[memT];rcases C.other (c-2-1) with e|e|e
      . exact False.elim (xx _ e (by simpa using a))
      . exact e
      . have:c-2-1=c:=e.trans z.symm
        have u:=C.hn;have v:(3:ZMod n)=0:=by linear_combination -this
        change ((3:ℕ):ZMod n)=0 at v
        have:=congrArg ZMod.val v
        rw[ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at this;omega
    exact insert_subset (mem_image.mpr ⟨_,j,by ring⟩)
      (insert_subset (mem_image.mpr ⟨c,(mem_inter.mp hc).2,rfl⟩) inter_subset_right)
  have l:=card_le_card w;have d:c-1≠c+1:=by intro e;exact C.distinct.1 (by linear_combination e)
  rw[card_insert_of_notMem (by simp[d,memS,m]),
    card_insert_of_notMem (by simp[memS,show c+1+1=c+2 by ring,b])] at l
  have r:V.card<=C.t:=C.ht.symm ▸ card_image_le
  have eq:C.s=C.t:=by
    obtain ⟨_,u,v,p',q',_⟩:=C.counts
    have j:insert (c-1) C.J⊆C.Q:=by simp[J,Q,subset_iff,m,h.2];grind only
    have:=card_le_card j
    rw[card_insert_of_notMem (by simp[J,m])] at this
    have:=C.hst
    have:=C.runs
    omega
  change _<=1+(C.S∩V).card at p q;exact ⟨eq,z ▸ hc,by omega,by omega⟩
private lemma altBonus (x:#C.X=0) (y:#C.Y=0)
    (hc:C.m∈C.S∩C.T) :
    ((C.L C.m).card=1->5<=C.m.val/\((5:ℕ):ZMod n)∉C.S∪C.T)/\
    ((C.R C.m).card=1->C.m.val<=n-4/\((n-4:ℕ):ZMod n)∉C.S∪C.T):=by
  obtain ⟨cl,ch⟩:=C.inside hc;have hn:=C.hn
  have step (i:ℕ) (u:i+1<n) (v:i≠C.m.val) (w:i+1≠C.m.val) :
      (C.f i=some true<->C.f (↑i+1)=some false)/\
      (C.f i=some false<->C.f (↑i+1)=some true):=by
    have d (k:ℕ) (a:k<n) (b:k≠C.m.val):(k:ZMod n)≠C.m:=by intro e;exact b ((ZMod.val_natCast_of_lt a).symm.trans (congrArg _ e))
    have f:=C.other (i:ZMod n);have fi:=d i (by omega) v;have g:=C.other ((i:ZMod n)+1);have h:=d (i+1) u w;simp only[Nat.cast_add,Nat.cast_one] at h;have a:=show (i:ZMod n)∉C.X by simp[card_eq_zero.mp x]
    have b:=show (i:ZMod n)∉C.Y by simp[card_eq_zero.mp y]
    simp[X,Y] at a b;grind only
  have m:=C.hmstar;have z:=ZMod.natCast_zmod_val C.m;have a:=C.hs2;have b:=C.sj.1;constructor
  . intro l;obtain ⟨i,e⟩:=card_eq_one.mp l;have hi:i∈C.L C.m:=by simp[e]
    have ne:i.val≠C.m.val:=fun h=>(mem_sdiff.mp (mem_filter.mp hi).1).2 (by rw[← ZMod.natCast_zmod_val i,h,ZMod.natCast_zmod_val];exact (mem_inter.mp hc).2);simp[L,memS,memT] at hi
    have u:5<=C.m.val:=by
      by_contra! h
      have:i.val=3:=by omega
      rw[show C.m.val=4 by omega] at z;have r:=ZMod.natCast_zmod_val i;rw[this] at r;rw[← r] at hi;rw[← z] at m;norm_num at hi m;grind
    have h:=step 2 (by omega) (by omega) (by omega);have k:=step 3 (by omega) (by omega) (by omega);norm_num at h k
    have r:((3:ℕ):ZMod n)∈C.L C.m:=by simp only[L,mem_filter,mem_sdiff,memS,memT,ZMod.val_natCast_of_lt (by omega:3<n)];norm_num;grind
    refine ⟨u,fun j=>?_⟩;have t:((5:ℕ):ZMod n)∉C.T:=by norm_num [memT];grind
    have q:((5:ℕ):ZMod n)∈C.L C.m:=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_union.mp j).resolve_right t,t⟩,
        by rw[ZMod.val_natCast_of_lt (by omega)];omega⟩
    rw[e,mem_singleton] at q r
    have:=congrArg ZMod.val (q.trans r.symm)
    rw[ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at this;omega
  . intro l;obtain ⟨i,e⟩:=card_eq_one.mp l;have hi:i∈C.R C.m:=by simp[e]
    have ne:i.val≠C.m.val:=fun h=>(mem_sdiff.mp (mem_filter.mp hi).1).2 (by rw[← ZMod.natCast_zmod_val i,h,ZMod.natCast_zmod_val];exact (mem_inter.mp hc).1);simp[R,memS,memT] at hi
    have u:C.m.val<=n-4:=by
      by_contra! h;rw[show C.m.val=n-3 by omega] at z;have r:=ZMod.natCast_zmod_val i
      have:i.val=n-2:=by omega
      rw[this] at r;rw[← r] at hi;simp[Nat.cast_sub (show 3<=n by omega),C.nm2] at z hi;rw[← z] at m;norm_num at hi m;grind
    have h:=step (n-2) (by omega) (by omega) (by omega);have k:=step (n-3) (by omega) (by omega) (by omega);norm_num [Nat.cast_sub (show 3<=n by omega),C.nm2,ZMod.natCast_self] at h k
    have r:((n-2:ℕ):ZMod n)∈C.R C.m:=by simp only[R,mem_filter,mem_sdiff,memS,memT,ZMod.val_natCast_of_lt (by omega:n-2<n)];norm_num [C.nm2];grind
    refine ⟨u,fun j=>?_⟩
    have t:((n-4:ℕ):ZMod n)∉C.S:=by norm_num [memS,Nat.cast_sub (show 4<=n by omega),ZMod.natCast_self];grind
    have q:((n-4:ℕ):ZMod n)∈C.R C.m:=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_union.mp j).resolve_left t,t⟩,
        by rw[ZMod.val_natCast_of_lt (by omega)];omega⟩
    rw[e,mem_singleton] at q r
    have:=congrArg ZMod.val (q.trans r.symm)
    rw[ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at this;omega
private lemma altLoss (x:#C.X=0) (y:#C.Y=0):n-5<=C.F n:=by
  obtain ⟨eq,hc,d2,dn⟩:=C.alt x y;obtain ⟨cl,ch⟩:=C.inside hc;obtain ⟨a,b⟩:=C.altBonus x y hc;obtain ⟨st,_,yt,_⟩:=C.counts;have j:=C.cover hc;have q:=C.runs.2.2.2.2.1;let c:=C.m.val;let l:=(C.L C.m).card;let r:=(C.R C.m).card;have hn:=C.hn;have lo:4<=c:=cl;have hi:c<=n-3:=ch;have m:(c:ZMod n)=C.m:=ZMod.natCast_zmod_val _
  have g (i:ℕ) (u:i<n) (v:i≠c):C.d i<=C.t+1:=by
    rcases C.other i with e|e|e
    . have:=C.hub_t _ e;omega
    . have:=C.hub_f _ e;omega
    exact False.elim (v ((ZMod.val_natCast_of_lt u).symm.trans (congrArg _ e)))
  obtain ⟨u,v,w,z⟩:=C.hU _ hc;change C.d _+l+_<=_ at u;change C.d _+l+1+_<=_ at v;change C.d _+r+_<=_ at w;change C.d _+r+1+_<=_ at z;simp only[memS,memT,sub_add_cancel,add_sub_cancel_right,C.hmstar,reduceCtorEq,if_false] at v z;simp only[mem_inter,memS,memT] at hc;have f:=C.hub_t _ hc.1;have h:=C.hub_f _ hc.2;simp[memS,memT,C.hmstar] at f h
  have gl:C.d (C.m+1)+l<=C.t+(if 2<=l then 1 else 0):=by
    by_cases e:l=1
    . rw[if_pos (a e)] at u;omega
    split<;>omega
  have gr:C.d (C.m-1)+r<=C.t+(if 2<=r then 1 else 0):=by
    by_cases e:r=1
    . rw[if_pos (b e)] at w;omega
    split<;>omega
  have le:C.F (c-1)>=2*r+1:=by
    have e:=C.edge 1;norm_num [C.hdeg1] at e;have k:=C.edge (c-2)
    rw[Nat.cast_sub (by omega),m,Nat.cast_ofNat,show C.m-2+1=C.m-1 by ring,
      show c-2+1=c-1 by omega] at k
    have i:=C.edge (c-3)
    rw[show c-3+1=c-2 by omega,show ((c-3:ℕ):ZMod n)+1=C.m-2 by
      rw[Nat.cast_sub (by omega),m,Nat.cast_ofNat];ring] at i
    have:=g (c-3) (by omega) (by omega)
    have:=C.mono (show 2<=c-2 by omega)
    by_cases t:c=4
    . have:C.m-2=2:=by rw[← m,t];norm_num
      rw[this] at k i z;split at gr<;>omega
    have:=C.mono (show 2<=c-3 by omega)
    split at gr<;>omega
  have ri:C.F n>=C.F (c+1)+2*l+1:=by
    have e:=C.edge (n-1);rw[C.nm1,show n-1+1=n by omega,neg_add_cancel,C.hdeg0] at e;have k:=C.edge (c+1);have i:=C.edge (c+2);simp only[Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,m,show C.m+1+1=C.m+2 by ring] at k i;rw[show c+1+1=c+2 by omega] at k;rw[show c+2+1=c+3 by omega] at i
    have:=C.mono (show c+2<=n-1 by omega)
    by_cases t:c=n-3
    . have:C.m+2=-1:=by
        rw[← m,t,Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_ofNat];ring
      rw[this] at k i v;split at gl<;>omega
    have b':=g (c+3) (by omega) (by omega);rw[Nat.cast_add,m,Nat.cast_ofNat,show C.m+3=C.m+2+1 by ring] at b'
    have:=C.mono (show c+3<=n-1 by omega)
    split at gl<;>omega
  have:=C.mono (show c-1<=c+1 by omega)
  omega
private def W:=univ.filter fun i=>C.f i=some true/\C.f (i+1)=some false
private def B:=C.Y.filter fun i=>C.f (i+2)≠some false
private lemma manyY:#C.Y*(C.qS+C.s-C.t-3)+(#C.Y-#C.B)*C.qS<=∑ i∈C.Y,C.D i/\#C.B+2<=C.qT:=by
  obtain ⟨st,x,y,_,q,a⟩:=C.counts;obtain ⟨qs,qt,ar,u,v,w,z⟩:=C.runs;obtain ⟨_,h1⟩:=C.distinct;have ts:=C.hst;let B:=C.Y.filter fun i=>C.f (i+2)≠some false
  have b:B.card+2<=C.qT:=by
    have e:B.image (·+1)⊆C.Q:=by
      rintro _ h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h;simp[B,Y] at hi;simp[Q,hi.1.2,show i+1+1=i+2 by ring,hi.2]
    have hl:=C.sj
    have g:insert 1 (insert (-1) (B.image (·+1)))⊆C.Q:=by simp only[insert_subset_iff];exact ⟨by norm_num [Q,C.hs1,C.hs2],by simp[Q,hl.1,C.hs0],e⟩
    have l:=card_le_card g
    have k (i) (p:C.f (i-1)≠some false):i∉B.image (·+1):=by simp[B,Y,sub_eq_add_neg] at p ⊢;grind only
    rw[card_insert_of_notMem (by simp[h1,B,Y,C.hs0]),
      card_insert_of_notMem (k (-1) (by norm_num;exact hl.2)),
      card_image_of_injective _ (add_left_injective 1)] at l
    omega
  refine ⟨?_,b⟩;change _+(#C.Y-B.card)*C.qS<=_
  ·
    apply le_trans (b:=∑ i∈C.Y,(C.qS+C.s-C.t-3+if i∉B then C.qS else 0))
    . rw[sum_add_distrib,sum_const,← sum_filter,sum_const,show C.Y.filter (fun i=>i∉B)=C.Y \ B by ext;simp,
        card_sdiff_of_subset (show B⊆C.Y from filter_subset _ _)]
      simp only[smul_eq_mul];exact le_rfl
    apply sum_le_sum;intro i hi;have hi':=hi;simp[Y] at hi;have g:=C.h00 i hi.1 hi.2;have f:=C.hub_f _ hi.2;have h:=C.h00 (i+1) hi.2;rw[show i+1+1=i+2 by ring] at h;simp only[D,B,mem_filter,hi',true_and];by_cases t:C.f (i+2)=some false
    . specialize h t;simp[t] at g ⊢;split at h<;>omega
    simp[t] at g ⊢;omega
private lemma manyX:(#C.X-C.r1)*max (2*C.qT+C.t-C.s-3) (2*C.qT-2*C.r1-6)+
    C.r1*(C.qT+C.t-C.s-3)<=∑ i∈C.X,C.D i:=by
  obtain ⟨st,_,_,_,_,a⟩:=C.counts;let V:=C.X \ C.A;let m:=C.qT+C.t-C.s-3;let k:=max (2*C.qT+C.t-C.s-3) (2*C.qT-2*C.r1-6)
  have xb:#C.A*m<=∑ i∈C.A,C.D i:=by
    unfold m;rw[← smul_eq_mul,← sum_const];apply sum_le_sum;intro i hi
    replace hi:=(mem_filter.mp hi).1
    simp[X] at hi;have g:=C.h11 (i+1) (by simpa using hi.1) hi.2
    have:=C.hub_t _ hi.1
    unfold D;split at g<;>omega
  have vb:V.card*k<=∑ i∈V,C.D i:=by unfold k;rw[← smul_eq_mul,← sum_const];apply sum_le_sum;intro i hi;obtain ⟨hi,h⟩:=mem_sdiff.mp hi;simp[A,hi] at h;simp[X] at hi;have g:=C.h11 (i+1) (by simpa using hi.1) hi.2;rw[show i+1-2=i-1 by ring,if_pos h] at g;have f:=C.h11 i h hi.1;have j:=C.h111_pair (i+1) (by rwa[show i+1-2=i-1 by ring]) (by simpa using hi.1) hi.2;rw[add_sub_cancel_right] at j;unfold D;split at f<;>omega
  have l:=Nat.add_le_add vb xb;have e:C.A⊆C.X:=filter_subset _ _;unfold V at l;rw[sum_sdiff e,card_sdiff_of_subset e,a] at l;exact l
private lemma extra:
    (#C.Y-(if C.qT<C.qS then 0 else 1))*(C.qS-3)+3*(#C.Y+2-C.qT)+
    #C.Y*(C.qS+C.s-C.t-3)<=(∑ i∈C.Y,C.D i)+∑ i∈C.W,C.D i:=by
  obtain ⟨st,_,_,p,_⟩:=C.counts;obtain ⟨qs,_,_,_,_,_,z⟩:=C.runs;obtain ⟨y,b⟩:=C.manyY;let V:=C.Y.filter fun i=>C.f (i-1)=some true
  have l:#C.B<=V.card+(if C.qT<C.qS then 0 else 1):=by
    let U:=C.Y.filter fun i=>C.f (i-1)≠some false
    have e:#C.B=U.card:=by
      have j:(C.Y.filter fun i=>C.f (i+2)=some false).card=
          (C.Y.filter fun i=>C.f (i-1)=some false).card:=by
        apply shift 1;simp[Y,show ∀i:ZMod n,i+1+1=i+2 by intro i;ring,and_assoc,and_comm]
      have f:=card_filter_add_card_filter_not (s:=C.Y) (fun i=>C.f (i+2)=some false);rw[j] at f;exact Nat.add_left_cancel (f.trans (card_filter_add_card_filter_not _).symm)
    rw[e]
    have w:U⊆insert (C.m+1) V:=by
      intro i hi
      have:=C.other (i-1)
      simp[U,V,← sub_eq_iff_eq_add] at hi ⊢;grind only
    split
    . rename_i h
      have k:C.f (C.m+1)=some true:=by
        by_contra r
        have j:#C.P=#C.J:=by
          symm;apply shift 1;intro i
          have:=C.other i
          simp[P,J];grind only
        omega
      exact card_le_card (show U⊆V by
        intro i hi;rcases mem_insert.mp (w hi) with rfl|g
        . simp[U,Y,k] at hi
        exact g)
    exact (card_le_card w).trans (card_insert_le _ _)
  have f:V.card*(C.qS-3)<=∑ i∈C.W,C.D i:=by
    rw[← smul_eq_mul,← sum_const]
    have e:V.image (·-1)⊆C.W:=by
      rintro _ h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h;simp[V,Y] at hi;simp[W,hi]
    apply le_trans _ (sum_le_sum_of_subset e);rw[sum_image (show Function.Injective (fun i:ZMod n=>i-1) from sub_left_injective).injOn];apply sum_le_sum;intro i hi;simp[V,Y] at hi;have g:=C.h00 i hi.1.1 hi.1.2
    have:=C.hub_t _ hi.2
    simp only[D,sub_add_cancel];split at g<;>omega
  have h:=Nat.mul_le_mul_right (C.qS-3)
    (show #C.Y-(if C.qT<C.qS then 0 else 1)<=V.card+(#C.Y-#C.B) by omega)
  rw[add_mul] at h;have a:=Nat.mul_add (#C.Y-#C.B) (C.qS-3) 3;rw[Nat.sub_add_cancel qs,mul_comm _ 3] at a;omega
private lemma budget :
    (C.s-C.d 2)+(C.t-C.d (-1))+
    ((#C.Y-(if C.qT<C.qS then 0 else 1))*(C.qS-3)+3*(#C.Y+2-C.qT)+
    #C.Y*(C.qS+C.s-C.t-3))+
    ((#C.X-C.r1)*max (2*C.qT+C.t-C.s-3) (2*C.qT-2*C.r1-6)+
    C.r1*(C.qT+C.t-C.s-3))<=C.F n:=by
  rw[C.full];have st:=C.counts.1;let I:Finset (ZMod n):={1,-1}
  have e:(C.s-C.d 2)+(C.t-C.d (-1))=∑ i∈I,C.D i:=by simp[I,C.distinct.2,D,C.hdeg0,C.hdeg1,one_add_one_eq_two];omega
  have a:Disjoint C.Y C.W:=by simp[disjoint_left,Y,W];grind
  have b:Disjoint I (C.Y∪C.W):=by simp[I,disjoint_left,Y,W,C.hs0,C.hs1,one_add_one_eq_two,C.hs2,C.sj.1]
  have c:Disjoint (I∪(C.Y∪C.W)) C.X:=by simp[I,disjoint_left,Y,W,X,C.hs1,C.sj.1];grind
  rw[e];apply (Nat.add_le_add (Nat.add_le_add_left C.extra _) C.manyX).trans;rw[← sum_union a,← sum_union b,← sum_union c];exact sum_le_sum_of_subset (subset_univ _)
private lemma lower (a b:ℕ) (u:a<=#C.X) (v:b+C.r1<=#C.X):
    (C.s-C.d 2)+(C.t-C.d (-1))+
    ((#C.Y-(if C.qT<C.qS then 0 else 1))*(C.qS-3)+3*(#C.Y+2-C.qT)+
    #C.Y*(C.qS+C.s-C.t-3))+
    (a*(C.qT+C.t-C.s-3)+b*(2*C.qT+C.t-C.s-3))<=C.F n+b*(C.qT+C.t-C.s-3):=by
  have b0:=C.budget;have a0:=C.counts.2.2.2.2.2;have vc:C.r1<=#C.X:=a0 ▸ card_le_card (show C.A⊆C.X from filter_subset _ _);let t:=C.qT+C.t-C.s-3;let z:=max (2*C.qT+C.t-C.s-3) (2*C.qT-2*C.r1-6);have l:t<=z:=by unfold t z;omega
  have r:C.r1*t+(#C.X-C.r1)*z=#C.X*t+(#C.X-C.r1)*(z-t):=by have h:=congrArg (·*t) (Nat.sub_add_cancel vc);have w:=congrArg ((#C.X-C.r1)*·) (Nat.sub_add_cancel l);simp only[add_mul,mul_add] at h w;omega
  rw[add_comm _ (C.r1*_ ),r] at b0;have p:=Nat.mul_le_mul_right t u;have q:=Nat.mul_le_mul_right (z-t) (show b<=#C.X-C.r1 by omega);have f:=Nat.mul_le_mul_left b (show 2*C.qT+C.t-C.s-3<=z from le_max_left _ _);have g:=congrArg (b*·) (Nat.sub_add_cancel l);rw[mul_add] at g;change _+(a*t+_)<=C.F n+b*t;omega
private lemma many (hy:3<=#C.Y):n-5<=C.F n:=by
  obtain ⟨st,x,y,_,_,a⟩:=C.counts;obtain ⟨qs,qt,u,v,w,j,k⟩:=C.runs;have ts:=C.hst;have r:=card_le_card (show C.A⊆C.X from filter_subset _ _)
  have f (i j:ℕ) (g:i<=#C.X) (l:j+C.r1<=#C.X):
      3*(C.qS+C.s-C.t-3)+3*(#C.Y+2-C.qT)+
      (i*(C.qT+C.t-C.s-3)+j*(2*C.qT+C.t-C.s-3))<=C.F n+j*(C.qT+C.t-C.s-3):=by
    have:=C.lower i j g l
    have:=Nat.mul_le_mul_right (C.qS+C.s-C.t-3) hy
    omega
  by_cases b:2+C.r1<=#C.X
  . have:=f 2 2 (by omega) b;lia
  by_cases e:3<=#C.X
  . have:=f 3 0 e (by omega)
    by_cases h:C.r1<#C.X
    . have:=f 3 1 e (by omega);lia
    lia
  have:=f 2 0 (by omega) (by omega);lia
private def G (i:ℕ):=C.F i+C.d i
private lemma gain (i:ℕ):C.G i+2*C.D i=C.G (i+2):=by
  have a:=C.edge i;have b:=C.edge (i+1);have e:C.F (i+1)=C.F i+C.D i:=by simp[F,sum_range_succ]
  simp only[G,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    show i+1+1=i+2 by omega,show (i:ZMod n)+1+1=i+2 by ring] at a b ⊢
  omega
private lemma jump (i:ℕ):C.G i<=C.G (i+2):=by
  have:=C.gain i;omega
private lemma bridge {a i b:ℕ} (u:a<=i) (v:i<=b) :
    min (C.G a) (C.G (a+1))<=C.G i/\C.G i<=max (C.G b) (C.G (b-1)):=by
  have f (j:ℕ):min (C.G a) (C.G (a+1))<=C.G (a+j):=by
    induction j using Nat.twoStepInduction with
    | zero=>exact min_le_left _ _
    | one=>exact min_le_right _ _
    | more j h _=>exact h.trans (C.jump _)
  have g (j:ℕ) (h:j<=b):C.G (b-j)<=max (C.G b) (C.G (b-1)):=by
    induction j using Nat.twoStepInduction with
    | zero=>exact le_max_left _ _
    | one=>exact le_max_right _ _
    | more j h' _=>
      have k:=C.jump (b-(j+2));rw[show b-(j+2)+2=b-j by omega] at k;exact k.trans (h' (by omega))
  simpa[Nat.add_sub_of_le u,Nat.sub_sub_self v] using
    And.intro (f (i-a)) (g (b-i) (by omega))
private lemma upper (d:C.t+2<=C.s) (i:ZMod n) (u:i.val<=n-2) :
    C.F i.val+C.s<=C.F n+C.d i:=by
  have st:=C.counts.1;have hn:=C.hn;have g:=C.hdegn2_S;have h:=C.edge (n-1);have j:=C.edge (n-2);rw[C.nm1,show n-1+1=n by omega,neg_add_cancel,C.hdeg0] at h;rw[C.nm2,show n-2+1=n-1 by omega,show (-2:ZMod n)+1=-1 by ring] at j;rw[C.nm2] at g
  have:=C.mono (show n-1<=n by omega)
  have:=C.edge i.val
  have z:=(C.bridge (show 0<=i.val+1 by omega) (show i.val+1<=n-1 by omega)).2;simp only[G,ZMod.natCast_zmod_val,C.nm1,Nat.cast_add,Nat.cast_one,show n-1-1=n-2 by omega,C.nm2] at z;rw[ZMod.natCast_zmod_val] at this
  have:C.d (-2)<=C.t+1:=by omega
  have:C.F (n-1)+C.d (-1)<=C.F n+C.t:=by omega
  have:C.F (n-2)+C.d (-2)<=C.F n+C.t:=by omega
  omega
private lemma cheap (d:C.t+2<=C.s) (i:ZMod n) (l:3<=i.val) (u:i.val<=n-2)
    (k:2*C.d i+C.t<=C.s+4\/
      C.f 3=some false/\C.d i+C.d 2<=C.s+2):n-5<=C.F n:=by
  have st:=C.counts.1;have hn:=C.hn;have a:=C.edge 1;have b:=C.edge 2;have f:=C.hdeg2_S;norm_num [C.hdeg1] at a b;have r:=(C.bridge l (le_refl _)).1;norm_num [G] at r;have p:=C.edge 3;norm_num at p
  have:=C.mono (show 2<=3 by omega)
  have:=C.mono (show 3<=4 by omega)
  have:=C.upper d i u
  have:C.d 2<=C.t+1:=by omega
  rcases k with k|⟨k,e⟩
  . omega
  have:=C.hub_f _ k
  omega
private def K:=#(C.S∩C.T.image (·+1))
private lemma caps:C.d (-1)<=C.t/\C.d 2<=C.t+1/\C.d (-1)<=C.K+1/\C.d 2<=C.K+1:=by
  have:=C.hdegn1_k
  rw[C.nm1] at this;have p:=C.hpair (-1);rw[neg_add_cancel,C.hdeg0] at p
  have:=C.counts.1
  have:=C.hdeg2_S
  have:=C.hdeg2_k
  unfold K;omega
private lemma miss (i:ZMod n) (h:C.f (i-1)=some false) (j:C.f (i+2)≠some true):C.K<C.t:=by
  let V:=C.T.image (·+1)
  have s:C.S∩V ⊂ V:=by
    refine ⟨inter_subset_right,fun k=>?_⟩
    have:=(mem_inter.mp (k (mem_image.mpr ⟨i,(C.memT _).mpr h,rfl⟩))).1
    exact j (by simpa[memS,show i+1+1=i+2 by ring] using this)
  exact (card_lt_card s).trans_le (show V.card<=C.t by rw[C.ht];exact card_image_le)
private lemma inner {i:ZMod n} (h:i∈C.X):3<=(i+1).val/\(i+1).val<=n-2:=by
  simp[X] at h;have hn:=C.hn;have e:=ZMod.natCast_zmod_val (i+1);have f:=(i+1).val_lt;by_contra! k
  have:(i+1).val=0\/(i+1).val=1\/(i+1).val=2\/(i+1).val=n-1:=by omega
  have:=C.sj
  rcases ‹_\/_\/_\/_› with b|b|b|b<;>rw[b] at e <;>
    have g:=eq_sub_of_add_eq e.symm<;>norm_num [C.nm1] at g<;>subst i<;>norm_num at h <;>
    grind [hs1]
private lemma inY {i:ZMod n} (hi:i∈C.Y):3<=i.val/\i.val<=n-4:=by
  simp[Y] at hi;have hn:=C.hn;have e:=ZMod.natCast_zmod_val i;have f:=i.val_lt
  have u:3<=i.val/\i.val<=n-2:=by
    by_contra! k
    have:i.val=0\/i.val=1\/i.val=2\/i.val=n-1:=by omega
    rcases this with z|z|z|z<;>rw[z] at e<;>rw[← e] at hi <;>
      norm_num [C.nm1] at hi<;>grind [hs0,hs2]
  have w:=val (i:=i) (by omega);have f:=C.sj;have g:=ZMod.natCast_zmod_val i;have k:=ZMod.natCast_zmod_val (i+1);by_contra! p
  have:i.val=n-2\/(i+1).val=n-2:=by omega
  rcases this with z|z
  . rw[z,C.nm2] at g;grind
  rw[z,C.nm2] at k;grind
private lemma sparse (d:C.t+2<=C.s) (y:#C.Y=0)
    (h3:C.f 3=some false):n-5<=C.F n:=by
  obtain ⟨_,x,t,_,q,_⟩:=C.counts;have r:=C.runs
  have ex:∃ i∈C.X,i-1≠C.m:=by
    by_contra! h;have e:C.X⊆{C.m+1}:=fun i hi=>mem_singleton.mpr (sub_eq_iff_eq_add.mp (h i hi));have l:=card_le_card e;rw[card_singleton] at l;obtain ⟨c,hc⟩:=C.hB;simp only[mem_inter,memS,memT] at hc;rcases C.other c with a|a|a
    . have:=h c (by simp[X,a,hc.1])
      exact absurd hc.2 (by rw[this,C.hmstar];simp)
    . exact (card_pos.mpr (show C.Y.Nonempty from ⟨c-1,by simp[Y,hc.2,a]⟩)).ne' y
    . have m:C.f c=none:=a.symm ▸ C.hmstar
      have j:insert (c-1) C.J⊆C.Q:=by simp[J,Q,subset_iff,m,hc.2];grind only
      have:=card_le_card j
      rw[card_insert_of_notMem (by simp[J,m])] at this;omega
  obtain ⟨i,hi,ne⟩:=ex;have u:=C.inner hi;simp[X] at hi;by_contra bad;apply bad;apply C.cheap d _ u.1 (by omega);right;refine ⟨h3,?_⟩;have h:=C.h11 (i+1) (by simpa using hi.1) hi.2;rw[show i+1-2=i-1 by ring] at h;have g:=C.hdeg2_S;by_cases a:C.f (i-1)=some true
  . rw[if_pos a] at h;omega
  by_cases b:C.f (i+2)=some true
  . have j:=C.h11 (i+2) (by rw[show i+2-1=i+1 by ring];exact hi.2) b;rw[add_sub_cancel_right,if_pos hi.1] at j;have o:=C.inner (i:=i+1) (by simp[X,hi.2,show i+1+1=i+2 by ring,b]);rw[show i+1+1=i+2 by ring] at o;exact False.elim (by apply bad;exact C.cheap d _ o.1 o.2 (.inr ⟨h3,by omega⟩))
  have p:=((C.other _).resolve_left a).resolve_right ne;have j:=C.miss i p b
  have:=C.caps
  rw[if_neg a] at h;omega
private lemma few (p:0<#C.Y) (d:C.t+2<=C.s) (f:2*C.t+C.t<=C.s+2*C.qS) :
    n-5<=C.F n:=by
  obtain ⟨i,hi⟩:=card_pos.mp p;have u:=C.inY hi;simp[Y] at hi;apply C.cheap d _ u.1 (by omega);left;have b:=C.h00 i hi.1 hi.2;split at b<;>omega
private lemma stride {a b:ℕ} (u:a<=b) (p:a%2=b%2): C.G a<=C.G b:=by
  obtain ⟨k,rfl⟩:∃ k,b=a+2*k:=⟨(b-a)/2,by omega⟩;clear u p;induction k with
  | zero=>simp
  | succ k h=>rw[Nat.mul_succ,← add_assoc];exact h.trans (C.jump _)
private lemma oddLoss (i:ZMod n) (l:3<=i.val) (v:i.val<=n-2) (o:i.val%2=1)
    (bad:C.F n<n-5) :
    C.s+C.t+2<=C.d i+C.d 2+C.d (-1)/\
    (C.s≠C.t+1->C.s+C.t+3<=C.d i+C.d 2+C.d (-1)/\
      (C.d i+C.d 2+C.d (-1)=C.s+C.t+3->
        (i.val+3<n->C.G (i.val+3)<=C.G (i.val+1)+1)/\
        (i.val+3=n->C.t<C.d (-2)))):=by
  have hn:=C.hn;have st:=C.counts.1;have ts:=C.hst;have a:=C.edge 1;have b:=C.edge 2;have r:=C.stride l (by omega);norm_num [G,C.hdeg1] at a b r;have g:=C.hdegn2_S;have h:=C.edge (n-1);have j:=C.edge (n-2);rw[C.nm1,show n-1+1=n by omega,neg_add_cancel,C.hdeg0] at h;rw[C.nm2,show n-2+1=n-1 by omega,show (-2:ZMod n)+1=-1 by ring] at j;rw[C.nm2] at g;have e:=C.edge i.val;rw[ZMod.natCast_zmod_val] at e;by_cases k:n%2=1
  . have z:=C.stride (show i.val+1<=n-1 by omega) (by omega);simp only[G,ZMod.natCast_zmod_val,C.nm1,Nat.cast_add,Nat.cast_one] at z;have m:=C.stride (show i.val+1<=n-1 by omega) (by omega);have l:C.G (i.val+1)=C.F (i.val+1)+C.d (i+1):=by simp[G]
    have w:C.G (n-1)=C.F (n-1)+C.d (-1):=by simp[G,C.nm1]
    have p:i.val+3<n->C.G (i.val+3)<=C.G (n-1):=fun _=>C.stride (by omega) (by omega);omega
  have z:=C.stride (show i.val+1<=n-2 by omega) (by omega);simp only[G,ZMod.natCast_zmod_val,C.nm2,Nat.cast_add,Nat.cast_one] at z;have l:C.G (i.val+1)=C.F (i.val+1)+C.d (i+1):=by simp[G]
  have w:C.G (n-2)=C.F (n-2)+C.d (-2):=by simp[G,C.nm2]
  have p:i.val+3<n->C.G (i.val+3)<=C.G (n-2):=fun _=>C.stride (by omega) (by omega);omega
private lemma witnesses (need:C.t+2<=C.s\/C.Y.Nonempty) :
    (∃ i∈C.X,i.val%2=0)\/∃ i∈C.Y,i.val%2=1:=by
  by_contra! h;let B:=univ.filter fun i=>C.f i=some true;have b:C.s=B.card:=by rw[C.hs];apply shift 1;simp[C.memS,B]
  let R:=B.image fun i=>i.val/2
  have j:R.card=B.card:=by
    apply card_image_of_injOn
    have g (i j:ZMod n) (a:i∈B) (b:j∈B) (p:i.val/2=j.val/2) (l:i.val<j.val):False:=by
      have u:=j.val_lt
      have e:i+1=j:=by
        have:=congrArg (fun k:ℕ=>(k:ZMod n)) (show i.val+1=j.val by omega)
        simpa using this
      simp[B] at a b;exact h.1 i (by simp[X,a,e,b]) (by omega)
    intro i a j b p;change i.val/2=j.val/2 at p;rcases lt_trichotomy i.val j.val with l|l|l
    . exact (g i j a b p l).elim
    . exact ZMod.val_injective n l
    exact (g j i b a p.symm l).elim
  have sub:R⊆range (n/2):=by
    rintro _ a
    obtain ⟨i,hi,rfl⟩:=mem_image.mp a;have v:=i.val_lt
    have w:i.val≠n-1:=by intro e;have a:=ZMod.natCast_zmod_val i;rw[e,C.nm1] at a;simp[B,← a,C.sj.1] at hi
    rw[mem_range];omega
  have st:=C.counts.1;have ts:=C.hst
  have:=card_le_card sub
  rw[card_range] at this;have e:R=range (n/2):=eq_of_subset_of_card_le sub (by rw[card_range];omega);obtain ⟨i,hi⟩:=need.resolve_left (by omega);have o:=h.2 i hi;simp[Y] at hi;have u:=i.val_lt
  have w:i.val≠n-1:=by intro k;have a:=ZMod.natCast_zmod_val i;rw[k,C.nm1] at a;simp[← a,C.hs0] at hi
  obtain ⟨k,hk,p⟩:=mem_image.mp (show i.val/2∈R by rw[e,mem_range];omega);simp[B] at hk;have l:=val (i:=i) (by omega)
  have:k=i\/k=i+1:=by
    change k.val/2=i.val/2 at p
    exact (show k.val=i.val\/k.val=(i+1).val by omega).imp
      (fun e=>ZMod.val_injective n e) (fun e=>ZMod.val_injective n e)
  grind only
private lemma tight {i:ZMod n} (g:C.G (i.val+3)<=C.G (i.val+1)+1) :
    n-1<=C.d (i+1)+C.d (i+2):=by
  have e:=C.edge (i.val+1);have f:=C.edge (i.val+2)
  simp only[G,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_zmod_val,
    show i.val+1+1=i.val+2 by omega,show i.val+2+1=i.val+3 by omega,
    show i+1+1=i+2 by ring,show i+2+1=i+3 by ring] at e f g
  omega
private lemma large (y:#C.Y=0) (d:C.t+2<=C.s) (m:C.m=3):n-5<=C.F n:=by
  by_contra! bad
  obtain ⟨j,h,o⟩:=(C.witnesses (.inl d)).resolve_right (by
    rintro ⟨i,hi,_⟩;simp[card_eq_zero.mp y] at hi)
  obtain ⟨l,u⟩:=C.inner h
  have v:j.val<n-1:=by have a:=j.val_lt;by_contra! k;have b:=ZMod.natCast_zmod_val j;rw[show j.val=n-1 by omega,C.nm1] at b;rw[← b] at h;simp[X,C.sj.1] at h
  have p:=val v;obtain ⟨e,g⟩:=(C.oddLoss _ l (by omega) (by omega) bad).2 (by omega);simp[X] at h;have a:=C.h11 (j+1) (by simpa using h.1) h.2;rw[show j+1-2=j-1 by ring] at a;have b:=C.caps;obtain ⟨st,_,yt,_⟩:=C.counts;have qt:=C.runs.2.1
  have k:C.d 2=C.t+1/\C.d (j+1)+C.d 2+C.d (-1)=C.s+C.t+3/\C.f (j-1)≠some true:=by
    split at a
    . omega
    exact ⟨by omega,by omega,by assumption⟩
  have f:C.f (j-1)=some false:=by
    rcases C.other (j-1) with r|r|r
    . exact (k.2.2 r).elim
    . exact r
    rw[m] at r;have t:=C.hdeg2_S;rw[show (4:ZMod n)=j by linear_combination -r,if_pos ((C.memS _).mpr h.2)] at t;omega
  have c:C.f (j+2)=some true:=by
    by_contra r
    have:=C.miss j f r
    omega
  obtain ⟨g1,g2⟩:=g k.2.1;by_cases z:(j+1).val+3=n
  . have t:=C.hdegn2_S;rw[C.nm2] at t;have r:=ZMod.natCast_zmod_val (j+1);rw[show (j+1).val=n-3 by omega,Nat.cast_sub (by omega),ZMod.natCast_self] at r;norm_num at r;have w:C.f (-3)=some true:=r.symm ▸ h.2;norm_num [memT,w] at t
    have:=g2 z
    omega
  have l':(j+1).val+3<n:=by by_contra! r;have i:=ZMod.natCast_zmod_val (j+1);rw[show (j+1).val=n-2 by omega,C.nm2] at i;rw[show j+2=-1 by linear_combination -i,C.sj.1] at c;contradiction
  have t:=C.tight (g1 l');rw[show j+1+1=j+2 by ring,show j+1+2=j+3 by ring] at t;have w:=C.h11 (j+2) (by rw[show j+2-1=j+1 by ring];exact h.2) c;rw[add_sub_cancel_right,if_pos h.1] at w
  have r:C.f (j+3)≠some true:=by
    intro i;have g:=C.h11 (j+3) (by rw[show j+3-1=j+2 by ring];exact c) i;rw[show j+3-2=j+1 by ring,if_pos h.2] at g;have e:=val (i:=j+1) (by omega);rw[show j+1+1=j+2 by ring] at e;have f:=val (i:=j+2) (by omega);rw[show j+2+1=j+3 by ring] at f
    have:=(C.oddLoss (j+3) (by omega) (by omega) (by omega) bad).2 (by omega)
    omega
  rcases (C.other _).resolve_left r with i|i
  . have:=C.hub_f _ i;omega
  rw[m] at i
  have:j=0:=by linear_combination i
  subst j;simp[C.hs1] at h
private lemma oddCap (bad:C.F n<n-5) (p:0<#C.Y) :
    C.t<=C.K+1\/(#C.Y=2/\C.t<=C.K+2/\(C.s≠C.t\/C.qS≠C.qT)):=by
  obtain ⟨st,x,y,_⟩:=C.counts;have ts:=C.hst;have r:=C.runs;have b:=C.caps
  have u:#C.Y<=2:=by by_contra! h;exact bad.not_ge (C.many h)
  rcases C.witnesses (.inr (card_pos.mp p)) with ⟨i,hi,o⟩|⟨i,hi,o⟩
  . obtain ⟨l,w⟩:=C.inner hi
    have v:i.val<n-1:=by have a:=i.val_lt;by_contra! k;have e:=ZMod.natCast_zmod_val i;rw[show i.val=n-1 by omega,C.nm1] at e;rw[← e] at hi;simp[X,C.sj.1] at hi
    have:=val v
    have:=C.oddLoss _ l w (by omega) bad
    simp[X] at hi;have h:=C.h11 (i+1) (by simpa using hi.1) hi.2;split at h<;>omega
  obtain ⟨l,w⟩:=C.inY hi
  have:=C.oddLoss _ l (by omega) o bad
  simp[Y] at hi;have h:=C.h00 i hi.1 hi.2;split at h<;>omega
private lemma evenCap {i:ZMod n} (l:3<=i.val) (v:i.val<=n-2) (o:i.val%2=0)
    (bad:C.F n<n-5):3<=C.d i/\(C.s=C.t+1->C.t+3<=C.d i+C.d (-1)):=by
  have st:=C.counts.1;have ts:=C.hst;have a:=C.edge 1;have r:=C.stride (show 2<=i.val by omega) (by omega);norm_num [G,C.hdeg1] at a r;have h:=C.edge (n-1);rw[C.nm1,show n-1+1=n by omega,neg_add_cancel,C.hdeg0] at h;have e:=C.edge i.val;rw[ZMod.natCast_zmod_val] at e
  have:=C.caps
  by_cases k:n%2=1
  . have z:=C.stride (show i.val+1<=n by omega) (by omega);simp only[G,ZMod.natCast_zmod_val,ZMod.natCast_self,C.hdeg0,Nat.cast_add,Nat.cast_one] at z;omega
  have z:=C.stride (show i.val+1<=n-1 by omega) (by omega);simp only[G,ZMod.natCast_zmod_val,C.nm1,Nat.cast_add,Nat.cast_one] at z;omega
private lemma missY {i:ZMod n} (h:i∈C.Y) (x:#C.X<=1) (d0:C.t<C.s):C.K<C.t:=by
  have pos:=card_pos.mpr (show C.Y.Nonempty from ⟨i,h⟩);by_contra! k
  have g (a) (ha:C.f a=some false):C.f (a+3)=some true:=by
    by_contra p
    have:=C.miss (a+1) (by simpa using ha) (by rwa[show a+1+2=a+3 by ring])
    omega
  simp[Y] at h;have a:=g _ h.1;have b:=g _ h.2;rw[show i+1+3=i+3+1 by ring] at b;have u:i+3∈C.X:=by simp[X,a,b]
  have z:C.X={i+3}:=(eq_of_subset_of_card_le (singleton_subset_iff.mpr u) (by simpa using x)).symm
  have w:C.f (i+2)≠some true:=by
    intro e;have p:i+2∈C.X:=by simp[X,e,show i+2+1=i+3 by ring,a]
    rw[z,mem_singleton] at p;have l:(1:ZMod n)=0:=by linear_combination -p
    have:=C.hs1;rw[l,C.hs0] at this;contradiction
  have d:C.f (i+2)≠some false:=by
    intro e;have p:=g _ e;rw[show i+2+3=i+3+1+1 by ring] at p;have r:i+3+1∈C.X:=by simp[X,b,p]
    rw[z,mem_singleton] at r;have l:(1:ZMod n)=0:=by linear_combination r
    have:=C.hs1;rw[l,C.hs0] at this;contradiction
  have m:=((C.other _).resolve_left w).resolve_left d;have f:C.f (C.m-1)=some false:=by rw[← m,show i+2-1=i+1 by ring];exact h.2
  have o:=C.orient.2;rw[if_pos f] at o
  have:=C.counts
  have:=C.runs
  have:=C.hst
  omega
private lemma isolated (e:#C.X=C.r1) :
    C.K+#C.X<=C.t+(if C.f (C.m+1)=some true then 1 else 0):=by
  have a:C.X=C.A:=(eq_of_subset_of_card_le (show C.A⊆C.X from filter_subset _ _)
    (by rw[e,C.counts.2.2.2.2.2])).symm
  let V:=C.T.image (·+1)
  have sub:C.X.image (·+1)⊆insert (C.m+1+1) (V \ C.S):=by
    rintro _ u
    obtain ⟨i,hi,rfl⟩:=mem_image.mp u;have j:=(mem_filter.mp (a ▸ hi:i∈C.A)).2;rcases (C.other _).resolve_left j with k|k
    . have h:i+1∉C.X:=by
        have f:=hi;simp[X] at f;rw[a];simp[A,f.1]
      apply mem_insert_of_mem;refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i,(C.memT i).mpr k,rfl⟩,?_⟩;intro b;simp[X] at hi;exact h (by simp[X,hi.2,(C.memS _).mp b])
    simp[sub_eq_iff_eq_add.mp k]
  have b: #C.X<=#(V \ C.S)+(if C.f (C.m+1)=some true then 1 else 0):=by
    rw[← card_image_of_injective C.X (add_left_injective (1:ZMod n))];split
    . exact (card_le_card sub).trans (card_insert_le _ _)
    apply card_le_card;intro i hi;rcases mem_insert.mp (sub hi) with rfl|h
    . simp[X] at hi;grind only
    exact h
  have w:=card_sdiff_add_card_inter V C.S;rw[inter_comm] at w;have t:V.card<=C.t:=by rw[C.ht];exact card_image_le
  change #(C.S∩V)+_<=_;omega
private lemma notIso (bad:C.F n<n-5) (g:#C.Y=1) (q:C.qS<C.qT) :#C.X≠C.r1:=by
  intro e
  have:=C.oddCap bad (by omega)
  have:=C.counts
  have:=C.runs
  have:=C.hst
  have z:=C.isolated e;have o:=C.orient;split_ifs at z o<;>omega
private lemma numeric (bad:C.F n<n-5) (p:#C.Y=1/\C.qS<C.qT\/#C.Y=2)
    (d:C.s<C.t+2\/C.s+2*C.qS<3*C.t) :
    #C.Y=2/\C.s=C.t/\C.qS=4/\C.qT=4/\C.r1=2:=by
  obtain ⟨st,x,y,_,_,a⟩:=C.counts;obtain ⟨qs,qt,u,v,w,j,k⟩:=C.runs;have ts:=C.hst;have h:=C.hdeg2_S;have sub:=card_le_card (show C.A⊆C.X from filter_subset _ _);rcases p with ⟨p,q⟩|p
  . have:=C.notIso bad p q
    by_cases h:2+C.r1<=#C.X
    . have b:=C.lower 2 2 (by omega) h;rw[p,if_neg (by omega:¬C.qT<C.qS)] at b;lia
    have b:=C.lower 2 1 (by omega) (by omega);rw[p,if_neg (by omega:¬C.qT<C.qS)] at b;lia
  by_cases q:C.qT<C.qS
  . have b:=C.lower 0 0 (by omega) (by
      have:=card_le_card (show C.A⊆C.X from filter_subset _ _)
      omega)
    rw[p,if_pos q] at b;lia
  by_cases e:2+C.r1<=#C.X
  . have b:=C.lower 2 2 (by omega) e;rw[p,if_neg q] at b;lia
  by_cases h:C.r1<#C.X
  . have b:=C.lower 2 1 (by omega) (by omega);rw[p,if_neg q] at b;lia
  have:=card_le_card (show C.A⊆C.X from filter_subset _ _)
  by_cases j:3<=#C.X
  . have b:=C.lower 3 0 j (by omega);rw[p,if_neg q] at b;lia
  have b:=C.lower 2 0 (by omega) (by omega);rw[p,if_neg q] at b;lia
private lemma six (bad:C.F n<n-5) (h:#C.Y=2/\C.s=C.t/\C.qS=4/\C.qT=4/\C.r1=2):False:=by
  have r:=C.counts;have t:C.t=6:=by omega
  have a:=C.starts;have e:insert 0 (insert 2 C.A)=C.P:=eq_of_subset_of_card_le a.1 (by omega);have k:=C.oddCap bad (by omega);have m:=C.isolated (by omega);have z:C.f (C.m+1)=some true:=by split at m;assumption;omega
  have p:=C.hpair 1;norm_num [C.hdeg1] at p
  have v:∀i∈C.Y,C.d i<=4:=by intro i hi;simp[Y] at hi;have g:=C.h00 i hi.1 hi.2;split at g<;>omega
  have l:∀i∈C.Y,C.d (i-1)<=6:=by
    intro i hi;rcases C.other (i-1) with g|g|g
    . by_cases j:C.f (i-1-1)=some true
      . have:=C.h11 _ j g
        split at this<;>omega
      have b:i-1∈C.P:=by simp[P,g,j]
      rw[← e] at b;have f:=C.hs1;simp[Y] at hi;simp[A,X,hi.1] at b;rcases b with b|b
      . have:i=1:=by linear_combination b
        simp[this,C.hs2,one_add_one_eq_two] at hi
      rw[b];omega
    . exact (v _ (by simp[Y,g,(mem_filter.mp hi).2.1])).trans (by decide)
    rw[sub_eq_iff_eq_add.mp g] at hi;simp[Y,z] at hi
  let V:=C.Y.image (·-1);have w:V.card=2:=by rw[show V=_ from rfl,card_image_of_injective _ sub_left_injective,h.1]
  have sub:V⊆C.Y∪C.W:=by
    rintro _ u
    obtain ⟨i,hi,rfl⟩:=mem_image.mp u;simp[Y] at hi;rcases C.other (i-1) with g|g|g<;>simp[Y,W,hi,g];rw[sub_eq_iff_eq_add.mp g] at hi;grind
  have ax:=C.manyX
  have d:Disjoint C.X (C.Y∪V):=by apply disjoint_of_subset_right (union_subset subset_union_left sub);simp[disjoint_left,X,Y,W];grind
  have u:6<=∑ i∈C.Y∪V,C.D i:=by
    apply le_trans (b:=∑ i∈C.Y∪V,((if i∈C.Y then 1 else 0)+(if i∈V then 2 else 0)))
    . rw[sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
        inter_eq_right.mpr subset_union_left,inter_eq_right.mpr subset_union_right]
      simp[w,h.1]
    apply sum_le_sum;intro i hi
    have j:i∈V->C.d i<=6/\C.d (i+1)<=4:=by
      rintro g
      obtain ⟨i,u,rfl⟩:=mem_image.mp g;exact ⟨l i u,by simpa using v i u⟩
    have b:i∈C.Y->C.d i<=4/\C.d (i+1)<=7:=by
      intro g
      have:=C.hub_f _ (mem_filter.mp g).2.2
      exact ⟨v i g,by omega⟩
    unfold D;split<;>split<;>lia
  have f:=sum_le_sum_of_subset (f:=C.D) (subset_univ (C.X∪(C.Y∪V)));rw[sum_union d] at f;rw[C.full] at bad;unfold loss at bad;rw[h.2.2.2.2,h.2.1,t,h.2.2.2.1] at ax;norm_num [t] at ax;omega
private lemma rest (e:¬((C.s=C.t+1/\C.t=C.qT/\C.t<=C.K+1)\/
      (C.s<=C.t+1/\C.qS=C.qT/\C.t=C.qT+1/\C.t<=C.K+1))):n-5<=C.F n:=by
  obtain ⟨st,x,y,_⟩:=C.counts;have ts:=C.hst;have r:=C.runs;have z:=C.caps;have cap:=C.hpair 1;norm_num [C.hdeg1] at cap;by_cases a:3<=#C.Y
  . exact C.many a
  by_contra! bad;by_cases p:#C.Y=0
  . by_cases d:C.t+2<=C.s
    . rcases C.other 3 with f|f|f
      . exact C.hs3 f
      . exact bad.not_ge (C.sparse d p f)
      exact bad.not_ge (C.large p d f.symm)
    by_cases h:#C.X=0
    . exact bad.not_ge (C.altLoss h p)
    obtain ⟨i,hi⟩:=card_pos.mp (Nat.pos_of_ne_zero h);obtain ⟨l,u⟩:=C.inner hi;simp[X] at hi;have g:=C.h11 (i+1) (by simpa using hi.1) hi.2;have w:C.d (i+1)+C.t<=C.s+2:=by split at g<;>omega
    by_cases o:(i+1).val%2=0
    . have:=C.evenCap l (by omega) o bad;lia
    have:=C.oddLoss _ l (by omega) (by omega) bad
    lia
  by_cases h:C.t+2<=C.s/\3*C.t<=C.s+2*C.qS
  . exact bad.not_ge (C.few (by omega) h.1 (by omega))
  by_cases b:#C.Y=1/\C.qS<C.qT\/#C.Y=2
  . exact C.six bad (C.numeric bad b (by omega))
  have:=C.oddCap bad (by omega)
  obtain ⟨i,hi⟩:=card_pos.mp (Nat.pos_of_ne_zero p);obtain ⟨l,u⟩:=C.inY hi;have k:C.t<C.s->C.K<C.t:=fun d=>C.missY hi (by omega) d;simp[Y] at hi;have g:=C.h00 i hi.1 hi.2;have w:C.d i<=2:=by split at g<;>omega
  by_cases o:i.val%2=0
  . have:=C.evenCap l (by omega) o bad;lia
  have:=C.oddLoss _ l (by omega) (by omega) bad
  by_cases d:C.t<C.s
  . have:=k d;lia
  lia
private lemma unique (k:C.t<=C.K+1) {a b}
    (h:C.f a=some false) (j:C.f (a+3)≠some true)
    (u:C.f b=some false) (v:C.f (b+3)≠some true):a=b:=by
  let V:=C.T.image (·+1);have w:=card_sdiff_add_card_inter V C.S;rw[inter_comm] at w;have t:V.card<=C.t:=by rw[C.ht];exact card_image_le
  change C.t<=#(C.S∩V)+1 at k
  have e (i) (p:C.f i=some false) (q:C.f (i+3)≠some true):i+2∈V \ C.S:=by refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i+1,by simp[memT,p],by ring⟩,?_⟩;simp[memS,show i+2+1=i+3 by ring,q]
  exact add_right_cancel (card_le_one.mp (show #(V \ C.S)<=1 by omega) _ (e a h j) _ (e b u v))
omit [NeZero n] in
private lemma nz {a:ℕ} (u:0<a) (v:a<n):(a:ZMod n)≠0:=by
  intro h
  apply_fun ZMod.val at h
  rw[ZMod.val_natCast_of_lt v,ZMod.val_zero] at h;omega
private lemma pattern (eq:C.qS=C.qT) (y:#C.Y=1) (k:C.t<=C.K+1)
    (nt:∀ j,j∈C.X->j+1∉C.X) {i} (hi:i∈C.Y):
    i+2=C.m/\i+3∈C.X:=by
  have hn:9<=n:=by have:=C.runs;have:=C.counts;have:=C.hst;omega
  have o:=C.orient
  have a (j) (e:j=C.m):C.f (j+1)=some true<->C.f (j-1)=some false:=by subst j;split_ifs at o<;>grind
  have s (j) (u:C.f j=some false) (v:C.f (j+1)=some false):j=i:=
    card_le_one.mp y.le _ (by simp[Y,u,v]) _ hi
  simp[Y] at hi;simp[X] at nt ⊢
  have w:C.f (i+3)=some true/\C.f (i+4)=some true:=by
    by_contra z
    have l (b:ℕ) (u:0<b) (v:b<=7) (h:C.f (i-b)=some false):C.f (i-b+3)=some true:=by
      by_contra p;by_cases q:C.f (i+3)=some true
      . have r:=C.unique k h p hi.2 (by rw[show i+1+3=i+4 by ring];tauto);apply nz (a:=b+1) (by omega) (by omega:b+1<n);push_cast;linear_combination -r
      have r:=C.unique k h p hi.1 q;exact nz u (by omega:b<n) (by linear_combination -r)
    have sy:=s (i-1);have v:=l 2 (by decide) (by decide);have u:=l 3 (by decide) (by decide);have nn:=nt (i-3);have b:=C.other (i-1);have c:=C.other (i-2);have d:=C.other (i-3);have e:=a (i-1);have f:=a (i-2);have g:=a (i-3);have t:=l 4 (by decide) (by decide);have r:(1:ZMod n)≠0:=by simpa using nz (a:=1) (by decide) (by omega:1<n)
    replace sy:C.f (i-1)≠some false:=fun h=>r (by linear_combination -(sy h (by simp[hi.1])))
    have M:i-3=C.m/\C.f (i-4)=some false:=by
      have H:=C.hmstar;have N:=nt (i-4);have D:=C.other (i-4)
      have R:i-4≠i-1:=by intro h;apply nz (a:=3) (by decide) (by omega:3<n);norm_num;linear_combination -h
      ring_nf at v u nn e f g t b c d sy N D R hi ⊢;clear a s l nt o;grind only
    have sx:=s (i-5);have j:=l 6 (by decide) (by decide);have p:=l 7 (by decide) (by decide);have no:=nt (i-7)
    have H (b:ℕ) (u:3<b) (v:b<=7):C.f (i-b)=some true\/C.f (i-b)=some false:=by
      rcases C.other (i-b) with h|h|h
      . exact .inl h
      . exact .inr h
      exfalso;apply nz (a:=b-3) (by omega) (by omega:b-3<n);rw[Nat.cast_sub (by omega),Nat.cast_ofNat];linear_combination M.1-h
    have E:=H 5 (by decide) (by decide);have F:=H 6 (by decide) (by decide);have G:=H 7 (by decide) (by decide)
    have R:i-5≠i:=by intro h;apply nz (a:=5) (by decide) (by omega:5<n);norm_num;linear_combination -h
    ring_nf at E F G sx j p no M R;have hm:=C.hmstar;clear a s l nt o H;grind only
  have:=nt (i+2)
  have:=s (i+1)
  have:=C.other (i+2)
  have R:i+1≠i:=by intro h;apply nz (a:=1) (by decide) (by omega:1<n);norm_num;linear_combination h
  clear a s nt o;ring_nf at *
  grind only
private lemma bill (i):C.D i+C.d i+C.d (i+1)=n-1:=by unfold D;have:=C.hpair i;omega
private lemma five (a b c d e:ZMod n)
    (h:a≠b/\a≠c/\a≠d/\a≠e/\b≠c/\b≠d/\b≠e/\c≠d/\c≠e/\d≠e):
    C.D a+C.D b+C.D c+C.D d+C.D e<=C.F n:=by
  rw[C.full];have z:=sum_le_sum_of_subset (f:=C.D) (subset_univ ({a,b,c,d,e}:Finset _));obtain ⟨_,_,_,_,_,_,_,_,_,_⟩:=h;simpa[loss,add_assoc, *] using z
private lemma mid₀ {i:ZMod n} (hi:C.f i=some false/\C.f (i+1)=some false)
    (h:C.f (i+3)=some true/\C.f (i+3+1)=some true) (I:3<=i.val/\i.val<=n-4)
    (J:3<=(i+3+1).val/\(i+3+1).val<=n-2) (m:i+2=C.m) (f:C.t=4->C.s=C.t):
    C.t=4->C.d (i-1)<=4/\C.d (i+3+1+1)<=4:=by
    have hn:=C.hn;have st:=C.counts;have p:=C.hpair 1;norm_num [C.hdeg1] at p;have K:=C.caps;intro l;have v:=val (i:=i) (by omega)
    have w:=val (i:=i+1) (by have:=C.sj;by_contra! e
                             have g:=ZMod.natCast_zmod_val (i+1);rw[show (i+1).val=n-1 by omega,C.nm1] at g;have u:i=-2:=by linear_combination -g
                             grind)
    have u:=(C.inside (c:=C.m) (by simp[memS,memT,←m,show i+2-1=i+1 by ring,show i+2+1=i+3 by ring,h,hi])).2;rw[←m,show i+2=i+1+1 by ring,w] at u;have g:=val (i:=i+1+1) (by omega);have j:=val (i:=i+1+1+1) (by omega);rw[show i+3=i+1+1+1 by ring,j] at J
    have:=f l
    have e:=ZMod.natCast_zmod_val i;rw[show i.val=3 by omega] at e
    rw[←e,show ((3:ℕ):ZMod n)-1=2 by norm_num,
      show ((3:ℕ):ZMod n)+3+1+1=-1 by rw[←C.nm1,show n-1=8 by omega];norm_num]
    omega
private lemma mid₁ {i:ZMod n} (y:#C.Y=1) (m:i+2=C.m) (hi:i∈C.Y) (h:i+3∈C.X):
    C.f (i-1)=some true/\C.D (i-1)+C.D i+C.D (i+3)+C.D (i+3+1)+C.D 1<=C.F n:=by
  have hn:=C.hn;have H:=C.hs1;have I:=C.inY hi;have L:i≠1:=by intro e;have:Fact (1<n):=⟨by omega⟩;rw[e,ZMod.val_one] at I;omega
  have E:i-1≠i:=by intro e;apply nz (a:=1) (by decide) (by omega:1<n);norm_num;linear_combination -e
  have R:i-1≠i+3:=by intro e;apply nz (a:=4) (by decide) (by omega:4<n);norm_num;linear_combination -e
  have S:i-1≠i+3+1:=by intro e;apply nz (a:=5) (by decide) (by omega:5<n);norm_num;linear_combination -e
  have T:i-1≠C.m:=by intro e;apply nz (a:=3) (by decide) (by omega:3<n);norm_num;linear_combination m-e
  have A:=C.other (i-1)
  have Z:C.f (i-1)=some true:=by
    rcases A with u|u|u
    . exact u
    . exact (E (card_le_one.mp y.le _ (by simp[Y,u,(mem_filter.mp hi).2.1]) _ hi)).elim
    contradiction
  simp[X] at h;simp[Y] at hi
  have b:=C.five (i-1) i (i+3) (i+3+1) 1 (by
    have e:i+3≠i+3+1:=by intro u;apply E;linear_combination u
    grind only)
  exact ⟨Z,b⟩
private lemma iso (nt:∀ j,j∈C.X->j+1∉C.X):#C.X=C.r1:=by rw[←C.counts.2.2.2.2.2];congr 1;ext j;simp only[A,mem_filter];refine ⟨fun u=>⟨u,?_⟩,And.left⟩;intro v;exact nt (j-1) (by simp[X,v,(mem_filter.mp u).2.1]) (by simpa using u)
private lemma mid (eq:C.qS=C.qT) (y:#C.Y=1) (k:C.t<=C.K+1)
    (nt:∀ j,j∈C.X->j+1∉C.X) (d:C.s<=C.t+1):n-5<=C.F n:=by
  obtain ⟨i,hi⟩:=card_pos.mp (show 0<#C.Y by omega);obtain ⟨m,h⟩:=C.pattern eq y k nt hi;have I:=C.inY hi;have J:=C.inner h;have N:=nt _ h;have st:=C.counts;have r:=C.runs;have ts:=C.hst;have a:=C.iso nt;have z:=C.isolated a;have K:=C.caps;obtain ⟨Z,b⟩:=C.mid₁ y m hi h;simp[X] at h N;simp[Y] at hi;have B:=C.h00 i hi.1 hi.2;have D:=C.h11 (i+3+1) (by simpa using h.1) h.2;have G:=C.hub_t _ Z;have U:=C.hub_t _ h.1;have V:=C.hub_f _ hi.2;simp[memT,memS,show i+1+1=i+2 by ring,show i+3-1=i+2 by ring,m,C.hmstar] at U V
  have W:C.f (i+3+1+1)=some false:=by
    rcases C.other (i+3+1+1) with u|u|u
    . grind only
    . exact u
    apply False.elim;apply nz (a:=3) (by decide) (by omega:3<n);norm_num;linear_combination u-m
  have Q:=C.hub_f _ W;have small:=C.mid₀ hi h I J m (by omega);have b3:=C.bill (i-1);have b4:=C.bill i;have b5:=C.bill (i+3);have b6:=C.bill (i+3+1);have b7:=C.bill 1;simp only[sub_add_cancel,one_add_one_eq_two,C.hdeg1] at b3 b7;have b1:C.d i<=3:=by split at B<;>omega
  have b2:C.d (i+3+1)+C.t<=C.s+3:=by split at D<;>omega
  by_cases t:C.t=4
  . have:=small t;lia
  split at z<;>lia
private lemma flat (d:C.s=C.t+1) (k:C.K<C.t) {w:ZMod n}
    (l:3<=w.val) (v:w.val<=n-2) (u:C.d w<=3) (bad:C.F n<n-5):
    (∀ i:ℕ,2<=i->i+2<=w.val->i%2=w.val%2->C.D i=0)/\
    (w.val+3<n->n-1<=C.d (w+1)+C.d (w+2))/\
    (w.val+3=n->C.t<C.d (w+1)):=by
  have hn:=C.hn;have st:=C.counts.1;have z:=C.caps
  have low (i:ℕ) (h:2<=i):C.s<=C.G i:=by have r:=(C.bridge h le_rfl).1;have a:=C.edge 1;have b:=C.edge 2;norm_num [G,C.hdeg1] at a b r ⊢;omega
  have h:=C.edge (n-1);have j:=C.edge (n-2);rw[C.nm1,show n-1+1=n by omega,neg_add_cancel,C.hdeg0] at h;rw[C.nm2,show n-2+1=n-1 by omega,show (-2:ZMod n)+1=-1 by ring] at j;have g:=C.hdegn2_S;rw[C.nm2] at g
  have high (i:ℕ) (h':i<n):C.G i<=C.F n+C.s:=by have r:=(C.bridge le_rfl (show i<=n-1 by omega)).2;simp only[G,C.nm1,show n-1-1=n-2 by omega,C.nm2] at r ⊢;omega
  have a:=low w.val (by omega);have b:=high (w.val+1) (by omega);have e:=C.edge w.val;rw[ZMod.natCast_zmod_val] at e;have r:C.G (w.val+1)=C.F (w.val+1)+C.d (w+1):=by simp[G]
  have s:C.G w.val=C.F w.val+C.d w:=by simp[G]
  refine ⟨?_,fun p=>C.tight (by have:=high (w.val+3) p;omega),?_⟩
  . intro i f t P;have q:=low i f;have m:=C.gain i
    have:=C.stride t (by omega);omega
  intro p
  have q:w+1=-2:=by rw[←C.nm2,show n-2=w.val+1 by omega];simp
  rw[q] at e r ⊢;rw[show w.val+1=n-2 by omega] at e r;omega
private lemma lone (nt:∀ j,j∈C.X->j+1∉C.X) (d:C.s=C.t+1)
    (q:C.t=C.qT) (k:C.t<=C.K+1):n-5<=C.F n:=by
  have st:=C.counts;have o:=C.orient;have hn:=C.hn;have z:=C.isolated (C.iso nt);by_cases e:#C.X=0
  . exact C.altLoss e (by omega)
  have x:#C.X=1:=by split_ifs at o z<;>omega
  obtain ⟨j,J⟩:=card_pos.mp (Nat.pos_of_ne_zero e)
  have X (i) (a:C.f i=some true) (b:C.f (i+1)=some true):i=j:=
    card_le_one.mp x.le _ (by simp[Ctx.X,a,b]) _ J
  have Y (i) (a:C.f i=some false):C.f (i+1)≠some false:=by
    intro b;have u:i∈C.Y:=by simp[Ctx.Y,a,b]
    have:=card_pos.mpr (show C.Y.Nonempty from ⟨i,u⟩);omega
  have N:=nt _ J;obtain ⟨l,v⟩:=C.inner J;simp[Ctx.X] at J N;have g:=C.h11 (j+1) (by simpa using J.1) J.2;have u:C.d (j+1)<=3:=by split at g<;>omega
  have H:=C.hmstar;by_contra! bad;by_cases a:C.f (C.m+1)=some true
  . have b:C.f (C.m-1)=some false:=by split_ifs at o<;>first|assumption|omega
    have M:C.m∈C.S∩C.T:=by simp[memS,memT,a,b]
    obtain ⟨p,r⟩:=C.inside M
    have t:j=C.m+1:=by
      by_contra w
      have A:C.f (j-1)=some false:=by
        rcases C.other (j-1) with h|h|h
        . have e:=X _ h (by simpa using J.1);apply False.elim;apply nz (a:=1) (by decide) (by omega:1<n);norm_num;linear_combination -e
        . exact h
        exact (w (sub_eq_iff_eq_add.mp h)).elim
      have y:=C.unique k A (by rw[show j-1+3=j+1+1 by ring];tauto) b
        (fun h=>w (X _ a (by rwa[show C.m+1+1=C.m-1+3 by ring])).symm)
      have:j=C.m:=by linear_combination y
      grind
    subst j;have F:=C.other (C.m-2);have E:=Y (C.m-2);rw[show C.m-2+1=C.m-1 by ring] at E
    have R:C.f (C.m-2)=some true:=by
      rcases F with h|h|h
      . exact h
      . exact (E h b).elim
      exact (C.distinct.1 (by linear_combination h)).elim
    have B:C.f (C.m-3)=some false:=by
      rcases C.other (C.m-3) with h|h|h
      . have e:=X _ h (by rwa[show C.m-3+1=C.m-2 by ring]);apply False.elim;apply nz (a:=4) (by decide) (by omega:4<n);norm_num;linear_combination -e
      . exact h
      apply False.elim;apply nz (a:=3) (by decide) (by omega:3<n);norm_num;linear_combination -h
    have kk:=C.miss (C.m-2) (by rwa[show C.m-2-1=C.m-3 by ring]) (by simp[H]);have W:=val (i:=C.m) (by omega);have V:=val (i:=C.m+1) (by omega);have L:=(C.flat d kk l v u bad).1 (C.m.val-2) (by omega) (by omega) (by omega);rw[Nat.cast_sub (by omega),ZMod.natCast_zmod_val,Nat.cast_ofNat,D,show C.m-2+1=C.m-1 by ring] at L;have U:=(C.hU _ M).2.2.2;have G:=C.hub_f _ b;simp[memS,H] at G U;omega
  have A:C.f (j-1)=some false:=by
    rcases C.other (j-1) with h|h|h
    . have e:=X _ h (by simpa using J.1);apply False.elim;apply nz (a:=1) (by decide) (by omega:1<n);norm_num;linear_combination -e
    . exact h
    exact (a (by rw[←sub_eq_iff_eq_add.mp h];exact J.1)).elim
  have M:j∈C.S∩C.T:=by simp[memS,memT,A,J]
  obtain ⟨p,r⟩:=C.inside M
  have b:C.f (C.m-1)=some true:=by
    rcases C.other (C.m-1) with h|h|h
    . exact h
    . split_ifs at o;first|contradiction|omega
    apply False.elim;apply nz (a:=1) (by decide) (by omega:1<n);norm_num;linear_combination -h
  have m:j+1+1=C.m:=by
    rcases C.other (C.m-2) with h|h|h
    . have e:=X _ h (by rwa[show C.m-2+1=C.m-1 by ring]);linear_combination -e
    . have e:=C.unique k A (by rw[show j-1+3=j+1+1 by ring];tauto) h
        (by rwa[show C.m-2+3=C.m+1 by ring])
      have f:j+1=C.m:=by linear_combination e
      grind
    exact (C.distinct.1 (by linear_combination h)).elim
  have kk:=C.miss j A (by rw[show j+2=j+1+1 by ring,m,H];simp)
  have h:j-1∈C.L j:=by
    have t:=ZMod.natCast_zmod_val j
    have V:(j-1).val=j.val-1:=by
      conv_lhs=>rw[←t,←Nat.cast_one (R:=ZMod n),←Nat.cast_sub (by omega),ZMod.val_natCast_of_lt (by omega)]
    have B:=Y (j-1-1);simp[L,memS,memT,V,J];simp[A] at B;grind
  have l0:=card_pos.mpr (show (C.L j).Nonempty from ⟨_,h⟩);have U:=(C.hU _ M).2.1;unfold L at l0;simp[memS,memT,show j+2=j+1+1 by ring,m,a,J] at U
  have f:C.f (C.m+1)=some false:=by
    rcases (C.other _).resolve_left a with h|h
    . exact h
    apply False.elim;apply nz (a:=1) (by decide) (by omega:1<n);norm_num;linear_combination h
  have G:=C.hub_f _ f;have F:=(C.flat d kk l v u bad).2;rw[show j+1+2=j+1+1+1 by ring,m] at F
  have:=val (i:=j) (by omega)
  by_cases W:(j+1).val+3<n
  . have:=F.1 W;omega
  have V:=val (i:=j+1) (by omega);rw[m] at V
  have:=C.hm_hi
  have:=F.2 (by omega);omega
private lemma step {i} (h:C.f i=some true):(i+1).val=i.val+1:=by
  apply val;have e:=ZMod.natCast_zmod_val i
  have:=i.val_lt
  by_contra! p;rw[show i.val=n-1 by omega,C.nm1] at e
  have:=C.sj;grind
private lemma star {j i} (a:C.f j=some true/\C.f (j+1)=some true)
    (b:C.f (j+1+1)=some true) (hi:i∈C.Y) (J:4<=j.val) (m:j+1+1+1=C.m) (n0:n<=12) (n1:n≠11):
    i.val=3\/12<=n/\(j.val=4\/j.val=5\/C.K<C.t):=by
  have I:=C.inY hi;have V:=val (i:=i) (by have:=C.hn;omega);simp[Y] at hi;have u:=C.step a.1;have v:=C.step a.2;have w:=C.step b;have m1:=C.hm_hi;rw[←m] at m1
  have sep:i.val+1<j.val\/j.val+3< i.val:=by
    have N (a b:ZMod n) (h:C.f a=some false) (k:C.f b≠some false):a.val≠b.val:=by intro p;exact k ((ZMod.val_injective n p) ▸ h)
    have h0:=C.hmstar;rw[←m] at h0
    have:=N _ _ hi.1 (by simp[a.1]:C.f j≠some false)
    have:=N _ _ hi.2 (by simp[a.1]:C.f j≠some false)
    have:=N _ _ hi.1 (by simp[a.2]:C.f (j+1)≠some false)
    have:=N _ _ hi.1 (by simp[b]:C.f (j+1+1)≠some false)
    have:=N _ _ hi.1 (by simp[h0]:C.f (j+1+1+1)≠some false)
    omega
  by_cases A4:j.val=4\/j.val=5
  . omega
  by_cases i3:i.val=3
  . omega
  have k:C.K<C.t:=by
    by_contra! K
    have S (i) (u:C.f i=some false):C.f (i+3)=some true:=by
      by_contra e
      have:=C.miss (i+1) (by simpa using u) (by rwa[show i+1+2=i+3 by ring])
      omega
    have h4:=S _ C.hs1;norm_num at h4;have t:=ZMod.natCast_zmod_val i
    have i5:i.val=5:=by by_contra! p;rw[show i.val=4 by omega] at t;norm_num at t;grind
    have h3:=C.other 3
    have m3:C.m≠3:=by intro e;have y:=ZMod.natCast_zmod_val (j+1+1+1);rw[show (j+1+1+1).val=10 by omega,m,e] at y;apply nz (a:=7) (by decide) (by omega:7<n);norm_num at y ⊢;linear_combination y
    have h6:=S 3 (by have:=C.hs3;grind);rw[i5] at t;norm_num at t;subst i;norm_num at hi h6;grind
  omega
private lemma triple₁ {j:ZMod n} (a:C.f j=some true/\C.f (j+1)=some true)
    (b:C.f (j+1+1)=some true) (J:4<=j.val) (Y:#C.Y=1) (q:C.qS=C.qT)
    (d:C.s=C.t+1) (H:2*C.t<=C.D (j+1)+6) (B:C.d (j+1+1)<=3)
    (P:j+1+1+1≠C.m->C.d (j+1+1+1)<=C.t+1):n-5<=C.F n:=by
  have st:=C.counts;have r:=C.runs;have u:=C.step a.1;have v:=C.step a.2;have w:=C.step b;have G:=C.bill (j+1+1);have L:j+1≠j+1+1:=by intro z;apply_fun ZMod.val at z;omega
  have hn:=(j+1+1+1).val_lt;obtain ⟨i,hi⟩:=card_pos.mp (show 0<#C.Y by omega);have W:=C.star a b hi J;simp[Ctx.Y] at hi;have D:=C.h00 _ hi.1 hi.2;have E:=C.hub_f _ hi.2;have Q:=C.bill i;have T:=C.bill 1;have U:=C.bill 2;norm_num [C.hdeg1] at T U;have c:=C.caps;have f:=C.hs1;have f2:=C.hs2
  have z:=C.five (j+1) (j+1+1) i 1 2 (by
    have p:i≠1:=by intro p;rw[p] at hi;norm_num at hi;grind
    have h1:j+1≠2:=by intro p;have t:j=1:=(by linear_combination p);grind
    have h2:j+1+1≠2:=by intro p;have t:j+1=1:=(by linear_combination p);grind
    grind only)
  have g1:C.d i<=3:=by split at D<;>omega
  have p5:j.val=4\/j.val=5->C.d 2<=C.t:=by
    intro p;have t:=ZMod.natCast_zmod_val j;have t':=C.hdeg2_S
    rw[if_pos (by
      norm_num [memS];rcases p with p|p<;>rw[p] at t<;>norm_num at t<;>subst j<;>norm_num at a<;>tauto)] at t'
    omega
  have endcap:(j+1+1+1).val=n-1->C.d (j+1+1+1)<=C.t:=by intro t;have o:=ZMod.natCast_zmod_val (j+1+1+1);rw[t,C.nm1] at o;rw[←o];exact c.1
  have i3:i.val=3->C.d 3<=3/\C.K<C.t:=by intro p;have o:=ZMod.natCast_zmod_val i;rw[p] at o;norm_num at o;subst i;exact ⟨g1,C.miss 2 (by norm_num;exact f) (by norm_num at hi ⊢;grind)⟩
  have:=C.hn
  clear D a b hi;by_cases m:j+1+1+1=C.m
  . have:=W m;lia
  have:=P m;lia
private lemma triple {j} (a:j∈C.X) (b:j+1∈C.X)
    (d:C.s<=C.t+1) (y:#C.Y<=1) (q:#C.Y=1->C.qS=C.qT):n-5<=C.F n:=by
  have st:=C.counts;have r:=C.runs;have ts:=C.hst;have hn:=C.hn;have h:=C.inner b;have l:=C.inner a;have e:j≠j+1:=by intro u;have:=C.step (mem_filter.mp a).2.1;apply_fun ZMod.val at u;omega
  have sub:({j,j+1}:Finset _)⊆C.X:=insert_subset_iff.mpr ⟨a,singleton_subset_iff.mpr b⟩;have g:=card_le_card sub;simp[e] at g;have x:#C.X=2:=by by_cases z:#C.Y=1<;>omega
  have X:C.X={j,j+1}:=(eq_of_subset_of_card_le sub (by simp[x,e])).symm;simp[Ctx.X] at a b;have u:=C.step a.1;have v:=C.step a.2
  have J:4<=j.val:=by
    by_contra! p;have H:=ZMod.natCast_zmod_val j
    have:=C.hs3
    rcases (show j.val=2\/j.val=3 by omega) with z|z<;>rw[z] at H<;>norm_num at H<;>subst j<;>norm_num at a<;>grind
  have A:=C.h11 _ (by simpa using a.1:C.f (j+1-1)=some true) a.2;have B:=C.h11 _ (by simpa using a.2:C.f (j+1+1-1)=some true) b.2;rw[show j+1+1-2=j by ring,if_pos a.1] at B;have H:=C.bill (j+1);have G:=C.bill (j+1+1);have F:C.d (j+1)+C.qT<=C.s+2:=by split at A<;>omega
  have R:C.f (j+1+1+1)=some false\/j+1+1+1=C.m:=by
    rcases C.other (j+1+1+1) with m|m|m
    . have p:j+1+1∈C.X:=by simp[Ctx.X,b,m]
      rw[X,mem_insert,mem_singleton] at p;rcases p with p|p<;>apply_fun ZMod.val at p<;>omega
    . exact .inl m
    exact .inr m
  have M:j+1+1+1=C.m->#C.Y=1:=by intro m;have o:=C.orient;rw[←m,add_sub_cancel_right,if_neg (show C.f (j+1+1)≠some false by simp[b])] at o;omega
  have P:j+1+1+1≠C.m->C.d (j+1+1+1)<=C.t+1:=by intro m;have:=C.hub_f _ (R.resolve_right m);omega
  have L:j+1≠j+1+1:=by intro z;apply_fun ZMod.val at z;omega
  by_cases Y:#C.Y=1
  case neg=>
    have z:=sum_le_sum_of_subset (f:=C.D) (subset_univ ({j+1,j+1+1}:Finset _));simp[L] at z;rw[C.full];unfold loss
    have:=P (mt M Y)
    omega
  exact C.triple₁ a b.2 J Y (q Y) (by omega) (by omega) (by omega) P
end Ctx
theorem caseC_Mn1_bound {n:ℕ} [NeZero n] (hn:7<=n)
    (slot:ZMod n->Option Bool) (mstar:ZMod n) (deg:ZMod n->ℕ)
    (hmstar:slot mstar=none)
    (hother:∀ i:ZMod n,i≠mstar->(slot i).isSome)
    (hm_lo:3<=mstar.val) (hm_hi:mstar.val<=n-2)
    (hs0:slot 0=some true) (hs1:slot 1=some false)
    (hs2:slot 2=some true) (hsn1:slot ((n-1:ℕ):ZMod n)=some false)
    (hs3:slot 3≠some true) (hsn2:slot ((n-2:ℕ):ZMod n)≠some false)
    (S T:Finset (ZMod n))
    (hS_def:S=Finset.univ.filter (fun u:ZMod n=>slot (u+1)=some true))
    (hT_def:T=Finset.univ.filter (fun u:ZMod n=>slot (u-1)=some false))
    (s t qS qT r1:ℕ)
    (hs:s=S.card) (ht:t=T.card) (hst:t<=s)
    (hqS:qS=(S.filter (fun u:ZMod n=>u+1∉S)).card)
    (hqT:qT=(T.filter (fun u:ZMod n=>u+1∉T)).card)
    (hr1:r1=(S.filter (fun u:ZMod n=>u-1∉S/\u+1∈S)).card)
    (hB:(S∩T).Nonempty)
    (hpair:∀ i:ZMod n,deg i+deg (i+1)<=n-1)
    (hub_t:∀ i:ZMod n,slot i=some true->deg i+(if i∈T then 0 else 1)<=s+1)
    (hub_f:∀ i:ZMod n,slot i=some false->deg i+(if i∈S then 0 else 1)<=t+1)
    (hdeg0:deg 0=s) (hdeg1:deg 1=t)
    (hdeg2_S:deg 2+(if (4:ZMod n)∈S then 1 else 0)<=t+1)
    (hdegn2_S:deg ((n-2:ℕ):ZMod n)+(if ((n-2:ℕ):ZMod n)∈T then 0 else 1)<=t+1)
    (hdeg2_k:deg 2<=1+(S∩T.image (·+1)).card)
    (hdegn1_k:deg ((n-1:ℕ):ZMod n)<=1+(S∩T.image (·+1)).card)
    (h11:∀ w:ZMod n,slot (w-1)=some true->slot w=some true->
      deg w+qT<=s+1+(if slot (w-2)=some true then 0 else 1))
    (h00:∀ w:ZMod n,slot w=some false->slot (w+1)=some false->
      deg w+qS<=t+1+(if slot (w+2)=some false then 0 else 1))
    (h111_pair:∀ w:ZMod n,slot (w-2)=some true->slot (w-1)=some true->
      slot w=some true->deg (w-1)+deg w+2*qT<=n+2*r1+5)
    (hU:∀ c∈S∩T,
      let L:=((S \ T).filter (fun u:ZMod n=>3<=u.val/\u.val<=c.val)).card;let R:=((T \ S).filter (fun u:ZMod n=>c.val<=u.val/\u.val<=n-2)).card
      deg (c+1)+L+(if 5<=c.val/\((5:ℕ):ZMod n)∉S∪T then 1 else 0)<=s+1/\
      deg (c+2)+L+1+(if c+2∈S then 0 else 1)<=
        s+1+(if c+1∈T then 1 else 0)/\
      deg (c-1)+R+(if c.val<=n-4/\((n-4:ℕ):ZMod n)∉S∪T then 1 else 0)<=t+1/\
      deg (c-2)+R+1+(if c-2∈T then 0 else 1)<=
        t+1+(if c-1∈S then 1 else 0)) :
    ∑ i:ZMod n,(deg i+deg (i+1))<=(n-1) ^ 2+4:=by
  let C:Ctx n:=⟨hn,slot,mstar,deg,hmstar,hother,hm_lo,hm_hi,hs0,hs1,hs2,hsn1,hs3,hsn2,
    S,T,hS_def,hT_def,s,t,qS,qT,r1,hs,ht,hst,hqS,hqT,hr1,hB,hpair,hub_t,hub_f,hdeg0,hdeg1,
    hdeg2_S,hdegn2_S,hdeg2_k,hdegn1_k,h11,h00,h111_pair,hU⟩
  apply C.total
  by_cases e:(C.s=C.t+1/\C.t=C.qT/\C.t<=C.K+1)\/
      (C.s<=C.t+1/\C.qS=C.qT/\C.t=C.qT+1/\C.t<=C.K+1)
  . have:=C.counts
    by_cases h:∀ j,j∈C.X->j+1∉C.X
    . rcases e with ⟨d,q,k⟩|⟨d,q,t,k⟩
      . exact C.lone h d q k
      exact C.mid q (by omega) k h d
    push Not at h;obtain ⟨j,a,b⟩:=h;exact C.triple a b (by omega) (by omega) (by omega)
  exact C.rest e
end Erdos65Sec6
namespace Erdos65Part2Pred
open SimpleGraph Finset
private lemma zv {n:ℕ} [NeZero n] (x:ZMod n):((x.val:ℕ):ZMod n)=x:=ZMod.natCast_zmod_val x
section ZModCycle
private lemma d0 {V:Type*} {G:SimpleGraph V} :
  ∀ {u v x:V} {p:G.Walk u v} {e:Sym2 V},
   e∈p.edges->x∈e->x∈p.support
 | _,_,_,.nil,_,he,_=>by simp at he
 | u,_,x,.cons (v:=w) _ p,e,he,hx=>by
   simp only[Walk.edges_cons,List.mem_cons] at he;rcases he with rfl|he
   .
    simp only[Sym2.mem_iff] at hx;rcases hx with rfl|rfl
    . exact Walk.start_mem_support _
    . exact List.mem_cons_of_mem u (Walk.start_mem_support p)
   . exact List.mem_cons_of_mem u (d0 he hx)
private lemma d201 {V:Type*} (G:SimpleGraph V) :
  ∀ (x:V) (xs:List V),(x :: xs).IsChain G.Adj->
   ∃ p:G.Walk x ((x :: xs).getLast (List.cons_ne_nil _ _)),
    p.support=x :: xs/\p.length=xs.length
 | x,[],_=>⟨.nil,rfl,rfl⟩
 | x,y :: rest,hchain=>by
   have hcc:=List.isChain_cons_cons.mp hchain
   obtain ⟨p,hpsupp,hplen⟩:=d201 G y rest hcc.2;refine ⟨.cons hcc.1 p,?_,?_⟩
   . simpa[Walk.support_cons] using hpsupp
   . simp[Walk.length_cons,hplen]
private lemma d202 {V:Type*} {G:SimpleGraph V} {x z:V}
  (p:G.Walk x z) (hnd:p.support.Nodup) (hlen:2<=p.length) (hzx:G.Adj z x) :
  s(z,x)∉p.edges:=by
 cases p with
 | nil=>simp at hlen
 | cons h1 p1=>
   cases p1 with
   | nil=>simp at hlen
   | cons h2 p2=>
    rename_i y _
    have hnd':(x :: y :: p2.support).Nodup:=by simpa[Walk.support_cons] using hnd
    rw[List.nodup_cons] at hnd';obtain ⟨hx_not,hnd1⟩:=hnd';rw[List.nodup_cons] at hnd1;obtain ⟨hy_not,_⟩:=hnd1;have hz_mem:z∈p2.support:=p2.end_mem_support;have hyz:y≠z:=fun h=>hy_not (h ▸ hz_mem);intro hmem;rw[Walk.edges_cons,List.mem_cons] at hmem;rcases hmem with heq|hmem
    .
     rw[Sym2.eq_iff] at heq;rcases heq with ⟨hxz,_⟩|⟨hzy,_⟩
     . exact hzx.ne hxz
     . exact hyz hzy.symm
    .
     have hx_in:x∈(Walk.cons h2 p2).support:=
      d0 hmem (Sym2.mem_mk_right _ _)
     exact hx_not (by simpa[Walk.support_cons] using hx_in)
private lemma d203 {V:Type*} {G:SimpleGraph V}
  (L:List V) (hlen:3<=L.length) (hnd:L.Nodup) (hchain:L.IsChain G.Adj)
  (hclose:∀ (h:L≠[]),G.Adj (L.getLast h) (L.head h)) :
  L.length∈G.cycleLengths:=by
 cases L with
 | nil=>simp at hlen
 | cons x xs=>
   obtain ⟨p,hpsupp,hplen⟩:=d201 G x xs hchain
   have hp_nd:p.support.Nodup:=by rw[hpsupp];exact hnd
   have hp_path:p.IsPath:=Walk.IsPath.mk' hp_nd;have hlen2:2<=p.length:=by simp only[List.length_cons] at hlen;omega
   have hzx:G.Adj ((x :: xs).getLast (List.cons_ne_nil _ _)) x:=hclose (List.cons_ne_nil _ _)
   have hnot_edge:s((x :: xs).getLast (List.cons_ne_nil _ _),x)∉p.edges:=
    d202 p hp_nd hlen2 hzx
   refine ⟨(x :: xs).getLast (List.cons_ne_nil _ _),.cons hzx p,?_,?_⟩
   . rw[Walk.cons_isCycle_iff];exact ⟨hp_path,hnot_edge⟩
   . simp[hplen]
private lemma d204 {α:Type*} (l:List α) (i:ℕ)
  (h1:i < l.tail.length) (h2:i+1 < l.length) :
  l.tail[i]'h1=l[i+1]'h2:=by
 cases l with
 | nil=>simp at h1
 | cons _ _=>rfl
private lemma d5 {V:Type} [Fintype V] {G:SimpleGraph V} {n:ℕ}
  [NeZero n] (hn:Fintype.card V=n) (hn3:3<=n) (hham:n∈G.cycleLengths) :
  ∃ e:ZMod n ≃ V,∀ i:ZMod n,G.Adj (e i) (e (i+1)):=by
 rcases hham with ⟨v0,c,hc,hlen⟩;let f:ZMod n->V:=fun i=>c.getVert i.val
 have hf_inj:Function.Injective f:=by
  intro i j hij;have hi:i.val < n:=ZMod.val_lt i;have hj:j.val < n:=ZMod.val_lt j;have hnd:c.support.tail.Nodup:=hc.support_nodup;have hsupp_len:c.support.length=n+1:=by rw[Walk.length_support,hlen]
  have htail_len:c.support.tail.length=n:=by rw[List.length_tail,hsupp_len];omega
  have hget:∀ k (hk:k < n),c.getVert k=
    c.support.tail[(k+n-1) % n]'(by rw[htail_len];exact Nat.mod_lt _ (by omega)):=by
   intro k hk;cases hk0:k with
   | zero=>
     have hlast_idx:(0+n-1) % n=n-1:=by rw[zero_add];exact Nat.mod_eq_of_lt (by omega)
     simp only[Walk.getVert_zero,hlast_idx]
     have htail_get:c.support.tail[n-1]'(by rw[htail_len];omega)=
       c.support[n]'(by rw[hsupp_len];omega):=by
      have h1:=d204 c.support (n-1) (by rw[htail_len];omega)
       (by rw[hsupp_len];omega)
      rw[h1];congr 1;omega
     rw[htail_get,← Walk.getVert_eq_support_getElem c (by omega),← hlen,
      Walk.getVert_length]
   | succ k'=>
     have hmod:(k'+1+n-1) % n=k':=by
      have:k'+1+n-1=k'+n:=by omega
      rw[this,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
     simp only[hmod];rw[Walk.getVert_eq_support_getElem c (by omega)]
     exact (d204 c.support k' (by rw[htail_len];omega)
      (by rw[hsupp_len];omega)).symm
  have heq_tail:=(hget i.val hi).symm.trans (hij.trans (hget j.val hj))
  have hmod_eq:(i.val+n-1) % n=(j.val+n-1) % n:=by
   have:=(List.Nodup.getElem_inj_iff hnd).mp heq_tail
   exact this
  have hval_eq:i.val=j.val:=by
   rcases Nat.eq_zero_or_pos i.val with hi0|hip
   .
    rcases Nat.eq_zero_or_pos j.val with hj0|hjp
    . omega
    .
     have h1:(i.val+n-1) % n=n-1:=by
      rw[hi0,zero_add];exact Nat.mod_eq_of_lt (by omega)
     have h2:(j.val+n-1) % n=j.val-1:=by
      have:j.val+n-1=(j.val-1)+n:=by omega
      rw[this,Nat.add_mod_right];exact Nat.mod_eq_of_lt (by omega)
     omega
   .
    rcases Nat.eq_zero_or_pos j.val with hj0|hjp
    .
     have h1:(i.val+n-1) % n=i.val-1:=by
      have:i.val+n-1=(i.val-1)+n:=by omega
      rw[this,Nat.add_mod_right];exact Nat.mod_eq_of_lt (by omega)
     have h2:(j.val+n-1) % n=n-1:=by rw[hj0,zero_add];exact Nat.mod_eq_of_lt (by omega)
     omega
    .
     have h1:(i.val+n-1) % n=i.val-1:=by
      have:i.val+n-1=(i.val-1)+n:=by omega
      rw[this,Nat.add_mod_right];exact Nat.mod_eq_of_lt (by omega)
     have h2:(j.val+n-1) % n=j.val-1:=by
      have:j.val+n-1=(j.val-1)+n:=by omega
      rw[this,Nat.add_mod_right];exact Nat.mod_eq_of_lt (by omega)
     omega
  exact ZMod.val_injective n hval_eq
 have hf_bij:Function.Bijective f:=by rw[Fintype.bijective_iff_injective_and_card];exact ⟨hf_inj,by rw[ZMod.card,hn]⟩
 refine ⟨Equiv.ofBijective f hf_bij,?_⟩;intro i;change G.Adj (c.getVert i.val) (c.getVert (i+1).val);have hi:i.val < n:=ZMod.val_lt i;by_cases hlast:i.val+1=n
 .
  have hval0:(i+1).val=0:=by
   have:(i+1).val=(i.val+(1:ZMod n).val) % n:=ZMod.val_add i 1
   have h1:(1:ZMod n).val=1:=ZMod.val_one'' (by omega);rw[this,h1,hlast,Nat.mod_self]
  rw[hval0,Walk.getVert_zero];have hadj:=c.adj_getVert_succ (i:=i.val) (by omega);have hlen_end:c.getVert n=v0:=hlen ▸ Walk.getVert_length c;rw[hlast] at hadj;rw[hlen_end] at hadj;exact hadj
 .
  have hval_succ:(i+1).val=i.val+1:=by
   have:(i+1).val=(i.val+(1:ZMod n).val) % n:=ZMod.val_add i 1
   have h1:(1:ZMod n).val=1:=ZMod.val_one'' (by omega);rw[this,h1];exact Nat.mod_eq_of_lt (by omega)
  rw[hval_succ];exact c.adj_getVert_succ (by omega)
private def fwd (n a b:ℕ):List (ZMod n):=
 (List.range (b+1-a)).map (fun k=>((a+k:ℕ):ZMod n))
private def bwd (n b a:ℕ):List (ZMod n):=
 (List.range (b+1-a)).map (fun k=>((b-k:ℕ):ZMod n))
private lemma d6 (n a b:ℕ):(fwd n a b).length=b+1-a:=by simp[fwd]
private lemma d7 (n b a:ℕ):(bwd n b a).length=b+1-a:=by simp[bwd]
private lemma d8 {n a b:ℕ} (hab:a<=b):fwd n a b≠[]:=by
 intro h
 have:=congrArg List.length h
 rw[d6] at this;simp at this;omega
private lemma d9 {n a b:ℕ} (hab:a<=b):bwd n b a≠[]:=by
 intro h
 have:=congrArg List.length h
 rw[d7] at this;simp at this;omega
private lemma d10 {n a b:ℕ} (hab:a<=b) :
  (fwd n a b).head (d8 hab)=(a:ZMod n):=by
 have hpos:0 < b+1-a:=by omega
 obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:b+1-a≠0);simp[fwd,hm,List.range_succ_eq_map]
private lemma d11 {n a b:ℕ} (hab:a<=b) :
  (fwd n a b).getLast (d8 hab)=(b:ZMod n):=by
 have hlen:0 < (fwd n a b).length:=by rw[d6];omega
 rw[List.getLast_eq_getElem];simp only[fwd,List.getElem_map,List.getElem_range,List.length_map,List.length_range];congr 1;omega
private lemma d12 {n a b:ℕ} (hab:a<=b) :
  (bwd n b a).head (d9 hab)=(b:ZMod n):=by
 obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:b+1-a≠0);simp[bwd,hm,List.range_succ_eq_map]
private lemma d13 {n a b:ℕ} (hab:a<=b) :
  (bwd n b a).getLast (d9 hab)=(a:ZMod n):=by
 rw[List.getLast_eq_getElem];simp only[bwd,List.getElem_map,List.getElem_range,List.length_map,List.length_range];congr 1;omega
private lemma d14 {n a b:ℕ} (hab:a<=b) (x:ZMod n) :
  x∈fwd n a b<->∃ k,a<=k/\k<=b/\(k:ZMod n)=x:=by
 simp only[fwd,List.mem_map,List.mem_range];constructor
 .
  rintro ⟨k,hk,rfl⟩
  exact ⟨a+k,by omega,by omega,rfl⟩
 .
  rintro ⟨k,hka,hkb,rfl⟩
  exact ⟨k-a,by omega,by congr 1;omega⟩
private lemma d15 {n a b:ℕ} (hab:a<=b) (x:ZMod n) :
  x∈bwd n b a<->∃ k,a<=k/\k<=b/\(k:ZMod n)=x:=by
 simp only[bwd,List.mem_map,List.mem_range];constructor
 .
  rintro ⟨k,hk,rfl⟩
  exact ⟨b-k,by omega,by omega,rfl⟩
 .
  rintro ⟨k,hka,hkb,rfl⟩
  exact ⟨b-k,by omega,by congr 1;omega⟩
private lemma d16 {n j k:ℕ} [NeZero n] (hj:j < n) (hk:k < n)
  (heq:(j:ZMod n)=(k:ZMod n)):j=k:=by
 have h:=congrArg ZMod.val heq;rw[ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] at h;exact h
private lemma d17 {n a b:ℕ} [NeZero n] (hb:b < n):(fwd n a b).Nodup:=by
 refine List.Nodup.map_on ?_ List.nodup_range;intro i hi j hj hij;rw[List.mem_range] at hi hj
 have:=d16 (n:=n) (by omega) (by omega) hij
 omega
private lemma d18 {n a b:ℕ} [NeZero n] (hb:b < n):(bwd n b a).Nodup:=by
 refine List.Nodup.map_on ?_ List.nodup_range;intro i hi j hj hij;rw[List.mem_range] at hi hj
 have:=d16 (n:=n) (by omega) (by omega) hij
 omega
private lemma d19 {α:Type*} {R:α->α->Prop} {L:List α}
  (h:∀ i (hi:i+1 < L.length),R L[i] L[i+1]):L.IsChain R:=by
 rw[List.isChain_iff_getElem];exact h
private lemma d20 {n a b:ℕ} {G:SimpleGraph (ZMod n)}
  (hcyc:∀ i:ZMod n,G.Adj i (i+1)):(fwd n a b).IsChain G.Adj:=by
 apply d19;intro i hi;simp only[fwd,List.length_map,List.length_range] at hi;simp only[fwd,List.getElem_map,List.getElem_range]
 have hcast:((a+(i+1):ℕ):ZMod n)=((a+i:ℕ):ZMod n)+1:=by push_cast;ring
 rw[hcast];exact hcyc _
private lemma d21 {n a b:ℕ} {G:SimpleGraph (ZMod n)}
  (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hab:a<=b):(bwd n b a).IsChain G.Adj:=by
 apply d19;intro i hi;simp only[bwd,List.length_map,List.length_range] at hi;simp only[bwd,List.getElem_map,List.getElem_range]
 have hcast:((b-i:ℕ):ZMod n)=((b-(i+1):ℕ):ZMod n)+1:=by
  have:b-i=(b-(i+1))+1:=by omega
  rw[this];push_cast;ring
 rw[hcast];exact (hcyc _).symm
private lemma d22 {α:Type*} {R:α->α->Prop} {L₁ L₂:List α}
  (h1:L₁.IsChain R) (h2:L₂.IsChain R) (hn1:L₁≠[]) (hn2:L₂≠[])
  (hbridge:R (L₁.getLast hn1) (L₂.head hn2)):(L₁++L₂).IsChain R:=by
 rw[List.isChain_append];refine ⟨h1,h2,?_⟩;intro x hx y hy
 have hx':x=L₁.getLast hn1:=by rw[List.getLast?_eq_some_getLast hn1] at hx;exact Option.some.inj hx.symm
 have hy':y=L₂.head hn2:=by rw[List.head?_eq_some_head hn2] at hy;exact Option.some.inj hy.symm
 rw[hx',hy'];exact hbridge
private lemma d23 {n a₁ b₁ a₂ b₂:ℕ} [NeZero n]
  {L₁ L₂:List (ZMod n)}
  (hb₁:b₁ < n) (hb₂:b₂ < n)
  (hmem₁:∀ x∈L₁,∃ k,a₁<=k/\k<=b₁/\(k:ZMod n)=x)
  (hmem₂:∀ x∈L₂,∃ k,a₂<=k/\k<=b₂/\(k:ZMod n)=x)
  (hdisj:b₁ < a₂\/b₂ < a₁):L₁.Disjoint L₂:=by
 intro x hx1 hx2;rcases hmem₁ x hx1 with ⟨k1,h1a,h1b,rfl⟩;rcases hmem₂ _ hx2 with ⟨k2,h2a,h2b,hk⟩
 have:=d16 (n:=n) (by omega) (by omega) hk
 omega
private lemma d24 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hno:n-1∉G.cycleLengths)
  (L:List (ZMod n)) (hlen:L.length=n-1) (hnd:L.Nodup)
  (hchain:L.IsChain G.Adj)
  (hclose:∀ (h:L≠[]),G.Adj (L.getLast h) (L.head h)):False:=by
 have hmem:=d203 L (by omega) hnd hchain hclose;rw[hlen] at hmem;exact hno hmem
private lemma d25 {n:ℕ} [NeZero n] (hn:1<=n) :
  ((n-1:ℕ):ZMod n)+1=0:=by
 have h:((n-1+1:ℕ):ZMod n)=0:=by rw[Nat.sub_add_cancel hn,ZMod.natCast_self]
 push_cast at h;exact h
private lemma d26 {n:ℕ} [NeZero n] (hn:2<=n) :
  ((n-2:ℕ):ZMod n)+2=0:=by
 have h:((n-2+2:ℕ):ZMod n)=0:=by rw[Nat.sub_add_cancel hn,ZMod.natCast_self]
 push_cast at h;exact h
private lemma d27 {n:ℕ} [NeZero n] (hn:1<=n) :
  ((0:ℕ):ZMod n)=((n-1:ℕ):ZMod n)+1:=by
 rw[Nat.cast_zero,d25 hn]
private lemma d28 {α:Type*} {L₁ L₂:List α} (h:L₁.Disjoint L₂) :
  ∀ a∈L₁,∀ b∈L₂,a≠b:=
 fun _ ha _ hb hab=>h ha (hab ▸ hb)
private lemma d29 {n a₁ b₁ a₂ b₂:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hno:n-1∉G.cycleLengths)
  (L₁ L₂:List (ZMod n))
  (hL₁_len:L₁.length=b₁+1-a₁) (hL₂_len:L₂.length=b₂+1-a₂)
  (_ha₁:a₁<=b₁) (hb₁:b₁ < n) (_ha₂:a₂<=b₂) (hb₂:b₂ < n)
  (hsum:(b₁+1-a₁)+(b₂+1-a₂)=n-1)
  (hd12:b₁ < a₂\/b₂ < a₁)
  (hnd1:L₁.Nodup) (hnd2:L₂.Nodup)
  (hm1:∀ x∈L₁,∃ k,a₁<=k/\k<=b₁/\(k:ZMod n)=x)
  (hm2:∀ x∈L₂,∃ k,a₂<=k/\k<=b₂/\(k:ZMod n)=x)
  (hc1:L₁.IsChain G.Adj) (hc2:L₂.IsChain G.Adj)
  (hn1:L₁≠[]) (hn2:L₂≠[])
  (he12:G.Adj (L₁.getLast hn1) (L₂.head hn2))
  (he21:G.Adj (L₂.getLast hn2) (L₁.head hn1)):False:=by
 have hdisj12:L₁.Disjoint L₂:=d23 hb₁ hb₂ hm1 hm2 hd12;refine d24 hn hno (L₁++L₂) ?_ ?_ ?_ ?_
 . rw[List.length_append,hL₁_len,hL₂_len,hsum]
 . exact List.nodup_append.mpr ⟨hnd1,hnd2,d28 hdisj12⟩
 . exact d22 hc1 hc2 hn1 hn2 he12
 . intro hne;rw[List.getLast_append_of_ne_nil _ hn2,List.head_append_of_ne_nil hn1];exact he21
private lemma d30 {n a₁ b₁ a₂ b₂ a₃ b₃:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hno:n-1∉G.cycleLengths)
  (L₁ L₂ L₃:List (ZMod n))
  (hL₁_len:L₁.length=b₁+1-a₁) (hL₂_len:L₂.length=b₂+1-a₂)
  (hL₃_len:L₃.length=b₃+1-a₃)
  (_ha₁:a₁<=b₁) (hb₁:b₁ < n) (_ha₂:a₂<=b₂) (hb₂:b₂ < n)
  (_ha₃:a₃<=b₃) (hb₃:b₃ < n)
  (hsum:(b₁+1-a₁)+(b₂+1-a₂)+(b₃+1-a₃)=n-1)
  (hd12:b₁ < a₂\/b₂ < a₁) (hd13:b₁ < a₃\/b₃ < a₁) (hd23:b₂ < a₃\/b₃ < a₂)
  (hnd1:L₁.Nodup) (hnd2:L₂.Nodup) (hnd3:L₃.Nodup)
  (hm1:∀ x∈L₁,∃ k,a₁<=k/\k<=b₁/\(k:ZMod n)=x)
  (hm2:∀ x∈L₂,∃ k,a₂<=k/\k<=b₂/\(k:ZMod n)=x)
  (hm3:∀ x∈L₃,∃ k,a₃<=k/\k<=b₃/\(k:ZMod n)=x)
  (hc1:L₁.IsChain G.Adj) (hc2:L₂.IsChain G.Adj) (hc3:L₃.IsChain G.Adj)
  (hn1:L₁≠[]) (hn2:L₂≠[]) (hn3:L₃≠[])
  (he12:G.Adj (L₁.getLast hn1) (L₂.head hn2))
  (he23:G.Adj (L₂.getLast hn2) (L₃.head hn3))
  (he31:G.Adj (L₃.getLast hn3) (L₁.head hn1)):False:=by
 have h12:L₁.Disjoint L₂:=d23 hb₁ hb₂ hm1 hm2 hd12;have h13:L₁.Disjoint L₃:=d23 hb₁ hb₃ hm1 hm3 hd13;have h23:L₂.Disjoint L₃:=d23 hb₂ hb₃ hm2 hm3 hd23;have hn12:L₁++L₂≠[]:=List.append_ne_nil_of_left_ne_nil hn1 _;refine d24 hn hno ((L₁++L₂)++L₃) ?_ ?_ ?_ ?_
 . rw[List.length_append,List.length_append,hL₁_len,hL₂_len,hL₃_len,hsum]
 .
  rw[List.nodup_append,List.nodup_append];refine ⟨⟨hnd1,hnd2,d28 h12⟩,hnd3,?_⟩;intro x hx y hy hxy;rw[List.mem_append] at hx;rcases hx with h|h
  . exact d28 h13 x h y hy hxy
  . exact d28 h23 x h y hy hxy
 . refine d22 (d22 hc1 hc2 hn1 hn2 he12) hc3 hn12 hn3 ?_;rw[List.getLast_append_of_ne_nil _ hn2];exact he23
 .
  intro hne
  rw[List.getLast_append_of_ne_nil _ hn3,List.head_append_of_ne_nil hn12,
   List.head_append_of_ne_nil hn1]
  exact he31
private lemma d31 {n a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄:ℕ} [NeZero n]
  {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hno:n-1∉G.cycleLengths)
  (L₁ L₂ L₃ L₄:List (ZMod n))
  (hL₁_len:L₁.length=b₁+1-a₁) (hL₂_len:L₂.length=b₂+1-a₂)
  (hL₃_len:L₃.length=b₃+1-a₃) (hL₄_len:L₄.length=b₄+1-a₄)
  (_ha₁:a₁<=b₁) (hb₁:b₁ < n) (_ha₂:a₂<=b₂) (hb₂:b₂ < n)
  (_ha₃:a₃<=b₃) (hb₃:b₃ < n) (_ha₄:a₄<=b₄) (hb₄:b₄ < n)
  (hsum:(b₁+1-a₁)+(b₂+1-a₂)+(b₃+1-a₃)+(b₄+1-a₄)=n-1)
  (hd12:b₁ < a₂\/b₂ < a₁) (hd13:b₁ < a₃\/b₃ < a₁) (hd14:b₁ < a₄\/b₄ < a₁)
  (hd23:b₂ < a₃\/b₃ < a₂) (hd24:b₂ < a₄\/b₄ < a₂) (hd34:b₃ < a₄\/b₄ < a₃)
  (hnd1:L₁.Nodup) (hnd2:L₂.Nodup) (hnd3:L₃.Nodup) (hnd4:L₄.Nodup)
  (hm1:∀ x∈L₁,∃ k,a₁<=k/\k<=b₁/\(k:ZMod n)=x)
  (hm2:∀ x∈L₂,∃ k,a₂<=k/\k<=b₂/\(k:ZMod n)=x)
  (hm3:∀ x∈L₃,∃ k,a₃<=k/\k<=b₃/\(k:ZMod n)=x)
  (hm4:∀ x∈L₄,∃ k,a₄<=k/\k<=b₄/\(k:ZMod n)=x)
  (hc1:L₁.IsChain G.Adj) (hc2:L₂.IsChain G.Adj)
  (hc3:L₃.IsChain G.Adj) (hc4:L₄.IsChain G.Adj)
  (hn1:L₁≠[]) (hn2:L₂≠[]) (hn3:L₃≠[]) (hn4:L₄≠[])
  (he12:G.Adj (L₁.getLast hn1) (L₂.head hn2))
  (he23:G.Adj (L₂.getLast hn2) (L₃.head hn3))
  (he34:G.Adj (L₃.getLast hn3) (L₄.head hn4))
  (he41:G.Adj (L₄.getLast hn4) (L₁.head hn1)):False:=by
 have h12:L₁.Disjoint L₂:=d23 hb₁ hb₂ hm1 hm2 hd12;have h13:L₁.Disjoint L₃:=d23 hb₁ hb₃ hm1 hm3 hd13;have h14:L₁.Disjoint L₄:=d23 hb₁ hb₄ hm1 hm4 hd14;have h23:L₂.Disjoint L₃:=d23 hb₂ hb₃ hm2 hm3 hd23;have h24:L₂.Disjoint L₄:=d23 hb₂ hb₄ hm2 hm4 hd24;have h34:L₃.Disjoint L₄:=d23 hb₃ hb₄ hm3 hm4 hd34;have hn12:L₁++L₂≠[]:=List.append_ne_nil_of_left_ne_nil hn1 _;have hn123:(L₁++L₂)++L₃≠[]:=List.append_ne_nil_of_left_ne_nil hn12 _;refine d24 hn hno (((L₁++L₂)++L₃)++L₄) ?_ ?_ ?_ ?_
 .
  rw[List.length_append,List.length_append,List.length_append,
   hL₁_len,hL₂_len,hL₃_len,hL₄_len,hsum]
 .
  rw[List.nodup_append,List.nodup_append,List.nodup_append];refine ⟨⟨⟨hnd1,hnd2,d28 h12⟩,hnd3,?_⟩,hnd4,?_⟩
  .
   intro x hx y hy hxy;rw[List.mem_append] at hx;rcases hx with h|h
   . exact d28 h13 x h y hy hxy
   . exact d28 h23 x h y hy hxy
  .
   intro x hx y hy hxy;simp only[List.mem_append] at hx;rcases hx with (h|h)|h
   . exact d28 h14 x h y hy hxy
   . exact d28 h24 x h y hy hxy
   . exact d28 h34 x h y hy hxy
 .
  refine d22
   (d22 (d22 hc1 hc2 hn1 hn2 he12) hc3 hn12 hn3
    (by rw[List.getLast_append_of_ne_nil _ hn2];exact he23))
   hc4 hn123 hn4 (by rw[List.getLast_append_of_ne_nil _ hn3];exact he34)
 .
  intro hne
  rw[List.getLast_append_of_ne_nil _ hn4,List.head_append_of_ne_nil hn123,
   List.head_append_of_ne_nil hn12,List.head_append_of_ne_nil hn1]
  exact he41
private def arc (n a b:ℕ) (d:Bool):List (ZMod n):=if d then fwd n a b else bwd n b a
private def arcH (n a b:ℕ) (d:Bool):ZMod n:=if d then (a:ZMod n) else (b:ZMod n)
private def arcL (n a b:ℕ) (d:Bool):ZMod n:=if d then (b:ZMod n) else (a:ZMod n)
private lemma d32 (n a b:ℕ) (d:Bool):(arc n a b d).length=b+1-a:=by cases d <;> simp[arc,d6,d7]
private lemma d33 {n a b:ℕ} [NeZero n] {d:Bool} (hb:b < n):(arc n a b d).Nodup:=by cases d <;> [exact d18 hb;exact d17 hb]
private lemma d34 {n a b:ℕ} {d:Bool} (hab:a<=b) :
  ∀ x∈arc n a b d,∃ k,a<=k/\k<=b/\(k:ZMod n)=x:=by
 cases d <;> intro x hx <;> [exact (d15 hab x).mp hx;exact (d14 hab x).mp hx]
private lemma d35 {n a b:ℕ} {G:SimpleGraph (ZMod n)} {d:Bool}
  (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hab:a<=b):(arc n a b d).IsChain G.Adj:=by
 cases d <;> [exact d21 hcyc hab;exact d20 hcyc]
private lemma d36 {n a b:ℕ} {d:Bool} (hab:a<=b):arc n a b d≠[]:=by cases d <;> [exact d9 hab;exact d8 hab]
private lemma d37 {n a b:ℕ} {d:Bool} (hab:a<=b) :
  (arc n a b d).head (d36 hab)=arcH n a b d:=by
 cases d <;> [exact d12 hab;exact d10 hab]
private lemma d38 {n a b:ℕ} {d:Bool} (hab:a<=b) :
  (arc n a b d).getLast (d36 hab)=arcL n a b d:=by
 cases d <;> [exact d13 hab;exact d11 hab]
private lemma arc2 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (a1 b1:ℕ) (d1:Bool) (a2 b2:ℕ) (d2:Bool)
  (hb:a1<=b1/\b1 < n/\a2<=b2/\b2 < n/\
   (b1+1-a1)+(b2+1-a2)=n-1/\(b1 < a2\/b2 < a1))
  (e12:G.Adj (arcL n a1 b1 d1) (arcH n a2 b2 d2))
  (e21:G.Adj (arcL n a2 b2 d2) (arcH n a1 b1 d1)):False:=
 d29 hn hno (arc n a1 b1 d1) (arc n a2 b2 d2)
  (d32 _ _ _ _) (d32 _ _ _ _)
  hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  (d33 hb.2.1) (d33 hb.2.2.2.1)
  (d34 hb.1) (d34 hb.2.2.1)
  (d35 hcyc hb.1) (d35 hcyc hb.2.2.1)
  (d36 hb.1) (d36 hb.2.2.1)
  (by rw[d38 hb.1,d37 hb.2.2.1];exact e12)
  (by rw[d38 hb.2.2.1,d37 hb.1];exact e21)
private lemma arc3 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (a1 b1:ℕ) (d1:Bool) (a2 b2:ℕ) (d2:Bool) (a3 b3:ℕ) (d3:Bool)
  (hb:a1<=b1/\b1 < n/\a2<=b2/\b2 < n/\a3<=b3/\b3 < n/\
   (b1+1-a1)+(b2+1-a2)+(b3+1-a3)=n-1/\
   (b1 < a2\/b2 < a1)/\(b1 < a3\/b3 < a1)/\(b2 < a3\/b3 < a2))
  (e12:G.Adj (arcL n a1 b1 d1) (arcH n a2 b2 d2))
  (e23:G.Adj (arcL n a2 b2 d2) (arcH n a3 b3 d3))
  (e31:G.Adj (arcL n a3 b3 d3) (arcH n a1 b1 d1)):False:=
 d30 hn hno (arc n a1 b1 d1) (arc n a2 b2 d2) (arc n a3 b3 d3)
  (d32 _ _ _ _) (d32 _ _ _ _) (d32 _ _ _ _)
  hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1
  hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2
  (d33 hb.2.1) (d33 hb.2.2.2.1) (d33 hb.2.2.2.2.2.1)
  (d34 hb.1) (d34 hb.2.2.1) (d34 hb.2.2.2.2.1)
  (d35 hcyc hb.1) (d35 hcyc hb.2.2.1) (d35 hcyc hb.2.2.2.2.1)
  (d36 hb.1) (d36 hb.2.2.1) (d36 hb.2.2.2.2.1)
  (by rw[d38 hb.1,d37 hb.2.2.1];exact e12)
  (by rw[d38 hb.2.2.1,d37 hb.2.2.2.2.1];exact e23)
  (by rw[d38 hb.2.2.2.2.1,d37 hb.1];exact e31)
private lemma arc4 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (a1 b1:ℕ) (d1:Bool) (a2 b2:ℕ) (d2:Bool)
  (a3 b3:ℕ) (d3:Bool) (a4 b4:ℕ) (d4:Bool)
  (hb:a1<=b1/\b1 < n/\a2<=b2/\b2 < n/\a3<=b3/\b3 < n/\a4<=b4/\b4 < n/\
   (b1+1-a1)+(b2+1-a2)+(b3+1-a3)+(b4+1-a4)=n-1/\
   (b1 < a2\/b2 < a1)/\(b1 < a3\/b3 < a1)/\(b1 < a4\/b4 < a1)/\
   (b2 < a3\/b3 < a2)/\(b2 < a4\/b4 < a2)/\(b3 < a4\/b4 < a3))
  (e12:G.Adj (arcL n a1 b1 d1) (arcH n a2 b2 d2))
  (e23:G.Adj (arcL n a2 b2 d2) (arcH n a3 b3 d3))
  (e34:G.Adj (arcL n a3 b3 d3) (arcH n a4 b4 d4))
  (e41:G.Adj (arcL n a4 b4 d4) (arcH n a1 b1 d1)):False:=
 d31 hn hno (arc n a1 b1 d1) (arc n a2 b2 d2) (arc n a3 b3 d3) (arc n a4 b4 d4)
  (d32 _ _ _ _) (d32 _ _ _ _) (d32 _ _ _ _) (d32 _ _ _ _)
  hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1
  hb.2.2.2.2.2.2.2.2.1
  hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.1
  hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  (d33 hb.2.1) (d33 hb.2.2.2.1) (d33 hb.2.2.2.2.2.1) (d33 hb.2.2.2.2.2.2.2.1)
  (d34 hb.1) (d34 hb.2.2.1) (d34 hb.2.2.2.2.1) (d34 hb.2.2.2.2.2.2.1)
  (d35 hcyc hb.1) (d35 hcyc hb.2.2.1) (d35 hcyc hb.2.2.2.2.1) (d35 hcyc hb.2.2.2.2.2.2.1)
  (d36 hb.1) (d36 hb.2.2.1) (d36 hb.2.2.2.2.1) (d36 hb.2.2.2.2.2.2.1)
  (by rw[d38 hb.1,d37 hb.2.2.1];exact e12)
  (by rw[d38 hb.2.2.1,d37 hb.2.2.2.2.1];exact e23)
  (by rw[d38 hb.2.2.2.2.1,d37 hb.2.2.2.2.2.2.1];exact e34)
  (by rw[d38 hb.2.2.2.2.2.2.1,d37 hb.1];exact e41)
private def d39 {n:ℕ} (G:SimpleGraph (ZMod n)) (k:ZMod n):SimpleGraph (ZMod n):=
 G.comap (fun i=>k+i)
private def d40 {n:ℕ} (G:SimpleGraph (ZMod n)):SimpleGraph (ZMod n):=
 G.comap (fun i=>1-i)
private def d41 {n:ℕ} (G:SimpleGraph (ZMod n)) (k:ZMod n) :
  d39 G k ≃g G where
 toEquiv:=Equiv.addLeft k
 map_rel_iff':=Iff.rfl
private def d42 {n:ℕ} (G:SimpleGraph (ZMod n)) :
  d40 G ≃g G where
 toEquiv:=⟨fun i=>1-i,fun i=>1-i,fun i=>by ring,fun i=>by ring⟩
 map_rel_iff':=Iff.rfl
private lemma d43 {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
  (e:G ≃g H):G.cycleLengths=H.cycleLengths:=by
 ext m;constructor
 .
  rintro ⟨a,w,hw,rfl⟩
  exact ⟨e a,w.map e.toHom,hw.map e.injective,Walk.length_map _ _⟩
 .
  rintro ⟨a,w,hw,rfl⟩
  exact ⟨e.symm a,w.map e.symm.toHom,hw.map e.symm.injective,Walk.length_map _ _⟩
private lemma d44 {n:ℕ} {G:SimpleGraph (ZMod n)}
  (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (k:ZMod n) :
  ∀ i:ZMod n,(d39 G k).Adj i (i+1):=by
 intro i;change G.Adj (k+i) (k+(i+1));rw[← add_assoc];exact hcyc (k+i)
private lemma d45 {n:ℕ} {G:SimpleGraph (ZMod n)}
  (hcyc:∀ i:ZMod n,G.Adj i (i+1)) :
  ∀ i:ZMod n,(d40 G).Adj i (i+1):=by
 intro i;change G.Adj (1-i) (1-(i+1));have h1:1-i=(1-(i+1))+1:=by ring
 rw[h1];exact (hcyc _).symm
private lemma d46 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths) :
  ¬ G.Adj (0:ZMod n) (2:ZMod n):=by
 intro h02;have ha:(2:ℕ)<=n-1:=by omega
 refine arc2 hn hcyc hno 0 0 true 2 (n-1) true (by omega) ?_ ?_
 . dsimp[arcL,arcH];simpa using h02
 . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
private lemma d47 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (i:ZMod n):¬ G.Adj i (i+2):=by
 have hno':n-1∉(d39 G i).cycleLengths:=by rw[d43 (d41 G i)];exact hno
 have h0:=d46 hn (d44 hcyc i) hno';intro hadj;apply h0;change G.Adj (i+0) (i+2);simpa using hadj
private lemma d48 {n b w:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hb_lo:3<=b) (hb_hi:b<=n-2) (hw_lo:3<=w) (hw_hi:w<=b)
  (h0b:G.Adj (0:ZMod n) (b:ZMod n))
  (h1w:G.Adj (1:ZMod n) (w:ZMod n)) :
  ¬ G.Adj ((b+1:ℕ):ZMod n) ((w-2:ℕ):ZMod n):=by
 intro hcross;have h4:(b+1)<=n-1:=by omega
 refine arc4 hn hcyc hno 0 0 true w b false 1 (w-2) true (b+1) (n-1) true (by omega) ?_ ?_ ?_ ?_
 . dsimp[arcL,arcH];simpa using h0b
 . dsimp[arcL,arcH];simpa using h1w.symm
 . dsimp[arcL,arcH];exact hcross.symm
 . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
private lemma d49 {n b w:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hb_lo:3<=b) (_hb_hi:b<=n-4) (hw_lo:b+2<=w) (hw_hi:w<=n-2)
  (h0b:G.Adj (0:ZMod n) (b:ZMod n))
  (h1w:G.Adj (1:ZMod n) (w:ZMod n)) :
  ¬ G.Adj ((b+1:ℕ):ZMod n) ((w+2:ℕ):ZMod n):=by
 intro hcross;by_cases hwn:w=n-2
 .
  subst hwn;refine arc3 hn hcyc hno 0 0 true 1 b false (b+1) (n-2) false (by omega) ?_ ?_ ?_
  . dsimp[arcL,arcH];simpa using h0b
  . dsimp[arcL,arcH];simpa using h1w
  .
   dsimp[arcL,arcH]
   have h0:((n-2+2:ℕ):ZMod n)=((0:ℕ):ZMod n):=by rw[Nat.sub_add_cancel (by omega),ZMod.natCast_self,Nat.cast_zero]
   rw[h0] at hcross;exact hcross
 ·
  have h4:w+2<=n-1:=by omega
  refine arc4 hn hcyc hno 0 0 true 1 b false (b+1) w false (w+2) (n-1) true (by omega) ?_ ?_ ?_ ?_
  . dsimp[arcL,arcH];simpa using h0b
  . dsimp[arcL,arcH];simpa using h1w
  . dsimp[arcL,arcH];exact hcross
  . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
private lemma d50 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (i w:ZMod n) (h0:G.Adj i w):¬ G.Adj (i+1) (w+2):=by
 have hno':n-1∉(d39 G i).cycleLengths:=by rw[d43 (d41 G i)];exact hno
 have hcyc':=d44 hcyc i;set u:ZMod n:=w-i
 have h0u:(d39 G i).Adj 0 u:=by change G.Adj (i+0) (i+(w-i));simpa[add_sub_cancel] using h0
 intro h1
 have h1u:(d39 G i).Adj 1 (u+2):=by
  change G.Adj (i+1) (i+(w-i+2))
  have:i+(w-i+2)=w+2:=by ring
  rw[this];exact h1
 have hu0:u≠0:=fun h=>(d39 G i).loopless.irrefl 0 (h ▸ h0u)
 have hu1:u≠1:=by intro h;rw[h] at h1u;exact d47 hn hcyc' hno' 1 h1u
 have hu2:u≠2:=by intro h;rw[h] at h0u;exact d46 hn hcyc' hno' h0u
 have hun1:u.val≠n-1:=by
  intro h;have hu_eq:u=((n-1:ℕ):ZMod n):=by rw[← h,zv]
  have hu2_eq:u+2=(1:ZMod n):=by rw[hu_eq];linear_combination d25 (n:=n) (by omega)
  rw[hu2_eq] at h1u;exact (d39 G i).loopless.irrefl 1 h1u
 have hun2:u.val≠n-2:=by
  intro h;have hu_eq:u=((n-2:ℕ):ZMod n):=by rw[← h,zv]
  rw[hu_eq] at h0u
  have h0':(d39 G i).Adj ((n-2:ℕ):ZMod n) (((n-2:ℕ):ZMod n)+2):=by rw[d26 (by omega)];exact h0u.symm
  exact d47 hn hcyc' hno' _ h0'
 have hu_lt:u.val < n:=ZMod.val_lt u
 have hu_lo:3<=u.val:=by
  by_contra hlt;push Not at hlt
  have:u.val=0\/u.val=1\/u.val=2:=by omega
  rcases this with h|h|h
  . exact hu0 (by rw[← zv u,h];simp)
  . exact hu1 (by rw[← zv u,h];simp)
  . exact hu2 (by rw[← zv u,h];simp)
 have hu_hi:u.val<=n-3:=by omega
 refine arc3 hn hcyc' hno' 0 0 true 1 u.val false (u.val+2) (n-1) true (by omega) ?_ ?_ ?_
 . dsimp[arcL,arcH];simpa using h0u
 .
  dsimp[arcL,arcH]
  have hc:((u.val+2:ℕ):ZMod n)=u+2:=by push_cast;rw[zv]
  rw[hc];simpa using h1u
 . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc' _
private lemma d51 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (i:ZMod n):G.degree i+G.degree (i+1)<=n:=by
 set A:=(G.neighborFinset i).image (·+2);set B:=G.neighborFinset (i+1)
 have hdisj:Disjoint A B:=by rw[Finset.disjoint_left];intro x hxA hxB;simp only[A,mem_image,SimpleGraph.mem_neighborFinset] at hxA;rcases hxA with ⟨w,hiw,rfl⟩;have h1:G.Adj (i+1) (w+2):=(G.mem_neighborFinset _ _).mp hxB;exact d50 hn hcyc hno i w hiw h1
 have hcardA:A.card=G.degree i:=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have hcardB:B.card=G.degree (i+1):=G.card_neighborFinset_eq_degree _;have hle:(A∪B).card<=(univ:Finset (ZMod n)).card:=card_le_univ _;rw[card_union_of_disjoint hdisj,hcardA,hcardB,card_univ,ZMod.card] at hle;exact hle
private lemma d52 {n b:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  [DecidableRel G.Adj]
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hb_lo:1<=b) (hb_hi:b<=n-1) (h0b:G.Adj (0:ZMod n) (b:ZMod n)) :
  G.degree (1:ZMod n)+G.degree ((b+1:ℕ):ZMod n)+
   (if G.Adj (1:ZMod n) ((b+1:ℕ):ZMod n) then 0 else 1)<=n:=by
 by_cases hb1:b=1
 .
  subst hb1
  have h12:G.Adj (1:ZMod n) ((1+1:ℕ):ZMod n):=by
   have h:((1+1:ℕ):ZMod n)=1+1:=by norm_num
   rw[h];exact hcyc 1
  simp only[h12,↓reduceIte,add_zero];have h:((1+1:ℕ):ZMod n)=1+1:=by norm_num
  rw[h];exact d51 hn hcyc hno 1
 by_cases hbn1:b=n-1
 .
  subst hbn1
  have hbp1:((n-1+1:ℕ):ZMod n)=0:=by rw[Nat.sub_add_cancel (by omega),ZMod.natCast_self]
  rw[hbp1]
  have h10:G.Adj (1:ZMod n) (0:ZMod n):=by
   have h01:(0:ZMod n)+1=1:=by ring
   exact (h01 ▸ hcyc 0).symm
  simp only[h10,↓reduceIte,add_zero];have h:=d51 hn hcyc hno 0;have h01:(0:ZMod n)+1=1:=by ring
  rw[h01] at h;omega
 have hb_ne2:b≠2:=by intro h;subst h;exact d46 hn hcyc hno h0b
 have hb_nen2:b≠n-2:=by
  intro h;subst h
  have h0':G.Adj ((n-2:ℕ):ZMod n) (((n-2:ℕ):ZMod n)+2):=by rw[d26 (by omega)];exact h0b.symm
  exact d47 hn hcyc hno _ h0'
 have hb3:3<=b:=by omega
 have hbn3:b<=n-3:=by omega
 let φ:ZMod n->ZMod n:=fun w=>
  if w.val=0 then ((b+1:ℕ):ZMod n)
  else if w.val=2 then ((b-1:ℕ):ZMod n)
  else if w.val<=b then ((w.val-2:ℕ):ZMod n)
  else ((w.val+2:ℕ):ZMod n)
 have h1_not_n1:¬ G.Adj (1:ZMod n) ((n-1:ℕ):ZMod n):=by
  intro h
  have h2:((n-1:ℕ):ZMod n)+2=1:=by linear_combination d25 (n:=n) (by omega)
  exact d47 hn hcyc hno ((n-1:ℕ):ZMod n) (by rw[h2];exact h.symm)
 have h1_not_3:¬ G.Adj (1:ZMod n) ((3:ℕ):ZMod n):=by
  have:((3:ℕ):ZMod n)=1+2:=by norm_num
  rw[this];exact d47 hn hcyc hno 1
 have hφ_val:∀ w∈G.neighborFinset (1:ZMod n),
   (w.val=0/\(φ w).val=b+1)\/
   (w.val=2/\(φ w).val=b-1)\/
   (4<=w.val/\w.val<=b/\(φ w).val=w.val-2)\/
   (b+1<=w.val/\w.val<=n-3/\(φ w).val=w.val+2)\/
   (w.val=n-2/\(φ w).val=0):=by
  intro w hw;have hadj:G.Adj (1:ZMod n) w:=(G.mem_neighborFinset _ _).mp hw;have hw_lt:w.val < n:=ZMod.val_lt w
  have hw_ne1:w.val≠1:=by
   intro h
   have:w=1:=by rw[← zv w,h];simp
   exact G.loopless.irrefl 1 (this ▸ hadj)
  have hw_ne3:w.val≠3:=by
   intro h
   have:w=((3:ℕ):ZMod n):=by rw[← zv w,h]
   exact h1_not_3 (this ▸ hadj)
  have hw_nen1:w.val≠n-1:=by
   intro h
   have:w=((n-1:ℕ):ZMod n):=by rw[← zv w,h]
   exact h1_not_n1 (this ▸ hadj)
  by_cases h0:w.val=0
  . left;refine ⟨h0,?_⟩;dsimp only [φ];rw[if_pos h0,ZMod.val_natCast];exact Nat.mod_eq_of_lt (by omega)
  by_cases h2:w.val=2
  . right;left;refine ⟨h2,?_⟩;dsimp only [φ];rw[if_neg h0,if_pos h2,ZMod.val_natCast];exact Nat.mod_eq_of_lt (by omega)
  by_cases hleb:w.val<=b
  . right;right;left;refine ⟨by omega,hleb,?_⟩;dsimp only [φ];rw[if_neg h0,if_neg h2,if_pos hleb,ZMod.val_natCast];exact Nat.mod_eq_of_lt (by omega)
  by_cases hwn2:w.val=n-2
  .
   right;right;right;right;refine ⟨hwn2,?_⟩
   dsimp only [φ];rw[if_neg h0,if_neg h2,if_neg hleb,hwn2,
    Nat.sub_add_cancel (by omega),ZMod.natCast_self,ZMod.val_zero]
  . right;right;right;left;refine ⟨by omega,by omega,?_⟩;dsimp only [φ];rw[if_neg h0,if_neg h2,if_neg hleb,ZMod.val_natCast];exact Nat.mod_eq_of_lt (by omega)
 have hφ_inj:Set.InjOn φ (G.neighborFinset (1:ZMod n):Set (ZMod n)):=by
  intro u hu v hv heq;have hveq:(φ u).val=(φ v).val:=congrArg ZMod.val heq;have hcu:=hφ_val u hu;have hcv:=hφ_val v hv
  have huv:u.val=v.val:=by
   rcases hcu with ⟨_,_⟩|⟨_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_⟩ <;>
   rcases hcv with ⟨_,_⟩|⟨_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_⟩ <;> omega
  exact ZMod.val_injective n huv
 set A:=(G.neighborFinset (1:ZMod n)).image φ;set B:=G.neighborFinset ((b+1:ℕ):ZMod n)
 have h1_not_A:(1:ZMod n)∉A:=by
  intro hmem;simp only[A,mem_image] at hmem;rcases hmem with ⟨w,hw,hfw⟩;have h1v:(φ w).val=1:=by rw[hfw];exact ZMod.val_one'' (by omega)
  rcases hφ_val w hw with ⟨_,_⟩|⟨_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_⟩ <;> omega
 have hdisj:Disjoint A B:=by
  rw[Finset.disjoint_left];intro x hxA hxB;simp only[A,mem_image] at hxA;rcases hxA with ⟨w,hw,rfl⟩;have h1w:G.Adj (1:ZMod n) w:=(G.mem_neighborFinset _ _).mp hw;have hbw:G.Adj ((b+1:ℕ):ZMod n) (φ w):=(G.mem_neighborFinset _ _).mp hxB;rcases hφ_val w hw with ⟨h0,_⟩|⟨h2,_⟩|⟨hlo,hhi,_⟩|⟨hlo,hhi,_⟩|⟨hwn2,_⟩
  .
   have hfeq:φ w=((b+1:ℕ):ZMod n):=by dsimp only [φ];rw[if_pos h0]
   exact G.loopless.irrefl _ (hfeq ▸ hbw)
  .
   have hfeq:φ w=((b-1:ℕ):ZMod n):=by
    dsimp only [φ];rw[if_neg (by omega),if_pos h2]
   rw[hfeq] at hbw
   have hplus2:((b-1:ℕ):ZMod n)+2=((b+1:ℕ):ZMod n):=by
    have h:((b-1+2:ℕ):ZMod n)=((b+1:ℕ):ZMod n):=by congr 1;omega
    push_cast at h ⊢;exact h
   exact d47 hn hcyc hno ((b-1:ℕ):ZMod n) (by rw[hplus2];exact hbw.symm)
  .
   have hfeq:φ w=((w.val-2:ℕ):ZMod n):=by
    dsimp only [φ];rw[if_neg (by omega),if_neg (by omega),if_pos hhi]
   rw[hfeq] at hbw;have h1w':G.Adj (1:ZMod n) (w.val:ZMod n):=by rwa[zv]
   exact d48 hn hcyc hno hb3 (by omega) (by omega) hhi h0b h1w' hbw
  .
   have hfeq:φ w=((w.val+2:ℕ):ZMod n):=by
    dsimp only [φ];rw[if_neg (by omega),if_neg (by omega),if_neg (by omega)]
   rw[hfeq] at hbw;by_cases hwb:w.val=b+1
   .
    rw[hwb] at hbw
    have hplus2:((b+1:ℕ):ZMod n)+2=((b+1+2:ℕ):ZMod n):=by push_cast;ring
    exact d47 hn hcyc hno ((b+1:ℕ):ZMod n) (by rw[hplus2];exact hbw)
   .
    have h1w':G.Adj (1:ZMod n) (w.val:ZMod n):=by rwa[zv]
    exact d49 hn hcyc hno hb3 (by omega) (by omega) (by omega) h0b h1w' hbw
  .
   have hfeq:φ w=((w.val+2:ℕ):ZMod n):=by
    dsimp only [φ];rw[if_neg (by omega),if_neg (by omega),if_neg (by omega)]
   rw[hfeq,hwn2] at hbw;by_cases hbn3':b=n-3
   .
    have hplus2:((b+1:ℕ):ZMod n)+2=((n-2+2:ℕ):ZMod n):=by
     have:b+1+2=n-2+2:=by omega
     rw[← this];push_cast;ring
    exact d47 hn hcyc hno ((b+1:ℕ):ZMod n) (by rw[hplus2];exact hbw)
   .
    have h1w':G.Adj (1:ZMod n) ((n-2:ℕ):ZMod n):=by
     rw[← hwn2,zv];exact h1w
    exact d49 hn hcyc hno hb3 (by omega) (by omega) (by omega) h0b h1w' hbw
 have hcardA:A.card=G.degree (1:ZMod n):=by rw[card_image_of_injOn hφ_inj,G.card_neighborFinset_eq_degree]
 have hcardB:B.card=G.degree ((b+1:ℕ):ZMod n):=G.card_neighborFinset_eq_degree _;split_ifs with hadj1
 . have hle:(A∪B).card<=(univ:Finset (ZMod n)).card:=card_le_univ _;rw[card_union_of_disjoint hdisj,hcardA,hcardB,card_univ,ZMod.card] at hle;omega
 .
  have h1_not_B:(1:ZMod n)∉B:=by
   intro hmem;exact hadj1 ((G.mem_neighborFinset _ _).mp hmem).symm
  have h1_not_AB:(1:ZMod n)∉A∪B:=by rw[mem_union];push Not;exact ⟨h1_not_A,h1_not_B⟩
  have hle:(insert (1:ZMod n) (A∪B)).card<=(univ:Finset (ZMod n)).card:=
   card_le_univ _
  rw[card_insert_of_notMem h1_not_AB,card_union_of_disjoint hdisj,
   hcardA,hcardB,card_univ,ZMod.card] at hle
  omega
private lemma d53 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  [DecidableRel G.Adj]
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (u v:ZMod n) (huv:G.Adj u v) :
  G.degree (u+1)+G.degree (v+1)+(if G.Adj (u+1) (v+1) then 0 else 1)<=n:=by
 let _:DecidableRel (d39 G u).Adj:=
  fun i j=>inferInstanceAs (Decidable (G.Adj (u+i) (u+j)))
 have hno':n-1∉(d39 G u).cycleLengths:=by rw[d43 (d41 G u)];exact hno
 have hcyc':=d44 hcyc u;set b:ZMod n:=v-u
 have hb0:b≠0:=by
  intro h;have:v=u:=by linear_combination h
  exact G.loopless.irrefl u (this ▸ huv)
 have hb_lo:1<=b.val:=by
  by_contra h;push Not at h;have hb0v:b.val=0:=by omega
  exact hb0 (by rw[← zv b,hb0v,Nat.cast_zero])
 have hb_hi:b.val<=n-1:=by have:=ZMod.val_lt b;omega
 have h0b:(d39 G u).Adj 0 (b.val:ZMod n):=by
  rw[zv]
  show G.Adj (u+0) (u+(v-u))
  simpa[add_sub_cancel] using huv
 have hres:=d52 hn hcyc' hno' hb_lo hb_hi h0b
 have hdeg_sh:∀ x:ZMod n,(d39 G u).degree x=G.degree (u+x):=
  fun x=>((d41 G u).degree_eq x).symm
 have hbp1_eq:((b.val+1:ℕ):ZMod n)=b+1:=by push_cast;rw[zv]
 have hdeg1:(d39 G u).degree (1:ZMod n)=G.degree (u+1):=hdeg_sh 1
 have hdeg2:(d39 G u).degree ((b.val+1:ℕ):ZMod n)=G.degree (v+1):=by
  rw[hbp1_eq,hdeg_sh];have h:u+(b+1)=v+1:=by dsimp[b];ring
  rw[h]
 have hadj_iff:(d39 G u).Adj (1:ZMod n) ((b.val+1:ℕ):ZMod n)<->
   G.Adj (u+1) (v+1):=by
  rw[hbp1_eq]
  show G.Adj (u+1) (u+(v-u+1))<->G.Adj (u+1) (v+1)
  have:u+(v-u+1)=v+1:=by ring
  rw[this]
 rw[hdeg1,hdeg2] at hres;by_cases h:G.Adj (u+1) (v+1)
 . simp only[h,↓reduceIte,hadj_iff.mpr h] at hres ⊢;exact hres
 . simp only[h,↓reduceIte,(mt hadj_iff.mp h)] at hres ⊢;exact hres
private lemma d54 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  [DecidableRel G.Adj]
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (u v:ZMod n) (huv:G.Adj u v) :
  G.degree (u-1)+G.degree (v-1)+(if G.Adj (u-1) (v-1) then 0 else 1)<=n:=by
 let _:DecidableRel (d40 G).Adj:=
  fun i j=>inferInstanceAs (Decidable (G.Adj (1-i) (1-j)))
 have hno':n-1∉(d40 G).cycleLengths:=by rw[d43 (d42 G)];exact hno
 have hcyc':=d45 hcyc
 have huv':(d40 G).Adj (1-u) (1-v):=by
  show G.Adj (1-(1-u)) (1-(1-v))
  have h1:1-(1-u)=u:=by ring
  have h2:1-(1-v)=v:=by ring
  rw[h1,h2];exact huv
 have hres:=d53 hn hcyc' hno' (1-u) (1-v) huv'
 have hdeg_rev:∀ x:ZMod n,(d40 G).degree x=G.degree (1-x):=
  fun x=>((d42 G).degree_eq x).symm
 have hdeg1:(d40 G).degree (1-u+1)=G.degree (u-1):=by
  rw[hdeg_rev];have h:(1:ZMod n)-(1-u+1)=u-1:=by ring
  rw[h]
 have hdeg2:(d40 G).degree (1-v+1)=G.degree (v-1):=by
  rw[hdeg_rev];have h:(1:ZMod n)-(1-v+1)=v-1:=by ring
  rw[h]
 have hadj_iff:(d40 G).Adj (1-u+1) (1-v+1)<->G.Adj (u-1) (v-1):=by
  show G.Adj (1-(1-u+1)) (1-(1-v+1))<->G.Adj (u-1) (v-1)
  have h1:1-(1-u+1)=u-1:=by ring
  have h2:1-(1-v+1)=v-1:=by ring
  rw[h1,h2]
 rw[hdeg1,hdeg2] at hres;by_cases h:G.Adj (u-1) (v-1)
 . simp only[h,↓reduceIte,hadj_iff.mpr h] at hres ⊢;exact hres
 . simp only[h,↓reduceIte,(mt hadj_iff.mp h)] at hres ⊢;exact hres
private lemma d55 {n j:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hj_lo:4<=j) (hj_hi:j<=n-1)
  (h0:G.Adj (0:ZMod n) ((j-1:ℕ):ZMod n)) :
  ¬ G.Adj (2:ZMod n) (j:ZMod n):=by
 intro h2j;refine arc3 hn hcyc hno 0 0 true 2 (j-1) false j (n-1) true (by omega) ?_ ?_ ?_
 . dsimp[arcL,arcH];simpa using h0
 . dsimp[arcL,arcH];simpa using h2j
 . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
private lemma d56 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:6<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (h04:G.Adj (0:ZMod n) (4:ZMod n)) :
  ¬ G.Adj (2:ZMod n) ((n-1:ℕ):ZMod n):=by
 intro h2n1;refine arc3 (by omega) hcyc hno 0 0 true 4 (n-1) true 1 2 false (by omega) ?_ ?_ ?_
 . dsimp[arcL,arcH];simpa using h04
 . dsimp[arcL,arcH];simpa using h2n1.symm
 . dsimp[arcL,arcH];simpa using (hcyc 0).symm
private lemma d57 {n j:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hj_lo:1<=j) (hj_hi:j<=n-4)
  (h0:G.Adj (0:ZMod n) ((j+1:ℕ):ZMod n)) :
  ¬ G.Adj ((n-2:ℕ):ZMod n) (j:ZMod n):=by
 intro hn2j;refine arc3 hn hcyc hno 0 0 true (j+1) (n-2) true 1 j false (by omega) ?_ ?_ ?_
 . dsimp[arcL,arcH];simpa using h0
 . dsimp[arcL,arcH];exact hn2j
 . dsimp[arcL,arcH];simpa using (hcyc 0).symm
private lemma d58 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths) :
  G.degree (2:ZMod n)+G.degree (0:ZMod n)+G.degree (1:ZMod n)<=
   n+((G.neighborFinset (0:ZMod n))∩
    ((G.neighborFinset (1:ZMod n)).image (·+1))).card:=by
 set S:=G.neighborFinset (0:ZMod n);set T:=G.neighborFinset (1:ZMod n);set A:=S.image (·+1);set B:=T.image (·+2)
 have hdisj:Disjoint (G.neighborFinset (2:ZMod n)) (A∪B):=by
  rw[Finset.disjoint_left];intro x hx2 hxAB;have h2x:G.Adj (2:ZMod n) x:=(G.mem_neighborFinset _ _).mp hx2;rw[mem_union] at hxAB;rcases hxAB with hxA|hxB
  .
   simp only[A,mem_image,S,SimpleGraph.mem_neighborFinset] at hxA;rcases hxA with ⟨u,h0u,rfl⟩;have hx_lt:(u+1).val < n:=ZMod.val_lt _;have hu_ne0:u≠0:=fun h=>G.loopless.irrefl 0 (h ▸ h0u)
   have hu_ne1:u≠1:=by
    intro h;rw[h] at h2x;have h11:(1:ZMod n)+1=2:=by ring
    rw[h11] at h2x;exact G.loopless.irrefl 2 h2x
   have hu_ne2:u≠2:=fun h=>d46 hn hcyc hno (h ▸ h0u)
   have hu_nen1:u.val≠n-1:=by
    intro h;have hu_eq:u=((n-1:ℕ):ZMod n):=by rw[← h,zv]
    have hu1:u+1=0:=by rw[hu_eq];exact d25 (by omega)
    rw[hu1] at h2x;exact d46 hn hcyc hno h2x.symm
   have hu_lt:u.val < n:=ZMod.val_lt u
   have hu3:3<=u.val:=by
    by_contra h;push Not at h
    have:u.val=0\/u.val=1\/u.val=2:=by omega
    rcases this with h|h|h
    . exact hu_ne0 (by rw[← zv u,h];simp)
    . exact hu_ne1 (by rw[← zv u,h];simp)
    . exact hu_ne2 (by rw[← zv u,h];simp)
   have h0u':G.Adj (0:ZMod n) (((u.val+1)-1:ℕ):ZMod n):=by
    have:u.val+1-1=u.val:=by omega
    rw[this,zv];exact h0u
   have h2u':G.Adj (2:ZMod n) ((u.val+1:ℕ):ZMod n):=by push_cast;rw[zv];exact h2x
   exact d55 hn hcyc hno (by omega) (by omega) h0u' h2u'
  .
   simp only[B,mem_image,T,SimpleGraph.mem_neighborFinset] at hxB;rcases hxB with ⟨v,h1v,rfl⟩;have h11:(1:ZMod n)+1=2:=by ring
   exact d50 hn hcyc hno 1 v h1v (by rw[h11];exact h2x)
 have hcard_un:(A∪B).card+(A∩B).card=A.card+B.card:=card_union_add_card_inter A B
 have hcardA:A.card=G.degree (0:ZMod n):=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have hcardB:B.card=G.degree (1:ZMod n):=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have hcard_inter:(A∩B).card=(S∩(T.image (·+1))).card:=by
  refine card_bij (fun x _=>x-1) ?_ ?_ ?_
  . intro x hx;simp only[mem_inter,A,B,mem_image] at hx ⊢;rcases hx with ⟨⟨u,hu,rfl⟩,⟨v,hv,heq⟩⟩;refine ⟨by simpa using hu,⟨v,hv,by linear_combination heq⟩⟩
  . intro a _ b _ h;linear_combination h
  . intro y hy;simp only[mem_inter,mem_image] at hy;rcases hy with ⟨hyS,⟨v,hv,rfl⟩⟩;refine ⟨v+2,?_,by ring⟩;simp only[mem_inter,A,B,mem_image];exact ⟨⟨v+1,hyS,by ring⟩,⟨v,hv,rfl⟩⟩
 have hle:(G.neighborFinset (2:ZMod n)∪(A∪B)).card<=
   (univ:Finset (ZMod n)).card:=card_le_univ _
 rw[card_union_of_disjoint hdisj,G.card_neighborFinset_eq_degree,
  card_univ,ZMod.card] at hle
 omega
private lemma d59 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:6<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths) :
  G.degree (2:ZMod n)+G.degree (0:ZMod n)+
   (if G.Adj (0:ZMod n) (4:ZMod n) then 1 else 0)<=n:=by
 set S:=G.neighborFinset (0:ZMod n);set A:=S.image (·+1)
 have hdisj:Disjoint (G.neighborFinset (2:ZMod n)) A:=by
  rw[Finset.disjoint_left];intro x hx2 hxA;have h2x:G.Adj (2:ZMod n) x:=(G.mem_neighborFinset _ _).mp hx2;simp only[A,mem_image,S,SimpleGraph.mem_neighborFinset] at hxA;rcases hxA with ⟨u,h0u,rfl⟩;have hu_ne0:u≠0:=fun h=>G.loopless.irrefl 0 (h ▸ h0u)
  have hu_ne1:u≠1:=by
    intro h;rw[h] at h2x;have h11:(1:ZMod n)+1=2:=by ring
    rw[h11] at h2x;exact G.loopless.irrefl 2 h2x
  have hu_ne2:u≠2:=fun h=>d46 (by omega) hcyc hno (h ▸ h0u)
  have hu_nen1:u.val≠n-1:=by
   intro h;have hu_eq:u=((n-1:ℕ):ZMod n):=by rw[← h,zv]
   have hu1:u+1=0:=by rw[hu_eq];exact d25 (by omega)
   rw[hu1] at h2x;exact d46 (by omega) hcyc hno h2x.symm
  have hu_lt:u.val < n:=ZMod.val_lt u
  have hu3:3<=u.val:=by
   by_contra h;push Not at h
   have:u.val=0\/u.val=1\/u.val=2:=by omega
   rcases this with h|h|h
   . exact hu_ne0 (by rw[← zv u,h];simp)
   . exact hu_ne1 (by rw[← zv u,h];simp)
   . exact hu_ne2 (by rw[← zv u,h];simp)
  have h0u':G.Adj (0:ZMod n) (((u.val+1)-1:ℕ):ZMod n):=by
   have:u.val+1-1=u.val:=by omega
   rw[this,zv];exact h0u
  have h2u':G.Adj (2:ZMod n) ((u.val+1:ℕ):ZMod n):=by push_cast;rw[zv];exact h2x
  exact d55 (by omega) hcyc hno (by omega) (by omega) h0u' h2u'
 have hcardA:A.card=G.degree (0:ZMod n):=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 split_ifs with h04
 .
  have hn1_not_N2:((n-1:ℕ):ZMod n)∉G.neighborFinset (2:ZMod n):=by
   intro hmem;exact d56 hn hcyc hno h04 ((G.mem_neighborFinset _ _).mp hmem)
  have hn1_not_A:((n-1:ℕ):ZMod n)∉A:=by
   intro hmem;simp only[A,mem_image,S,SimpleGraph.mem_neighborFinset] at hmem;rcases hmem with ⟨u,h0u,hu⟩
   have hu_eq:u=((n-2:ℕ):ZMod n):=by
    have h1:((n-2:ℕ):ZMod n)+1=((n-1:ℕ):ZMod n):=by
     have h:((n-2+1:ℕ):ZMod n)=((n-1:ℕ):ZMod n):=by congr 1;omega
     push_cast at h ⊢;exact h
    linear_combination hu-h1
   rw[hu_eq] at h0u
   exact d47 (by omega) hcyc hno _
    (by rw[d26 (by omega)];exact h0u.symm)
  have hnot_un:((n-1:ℕ):ZMod n)∉G.neighborFinset (2:ZMod n)∪A:=by rw[mem_union];push Not;exact ⟨hn1_not_N2,hn1_not_A⟩
  have hle:(insert ((n-1:ℕ):ZMod n) (G.neighborFinset (2:ZMod n)∪A)).card<=
    (univ:Finset (ZMod n)).card:=card_le_univ _
  rw[card_insert_of_notMem hnot_un,card_union_of_disjoint hdisj,
   G.card_neighborFinset_eq_degree,hcardA,card_univ,ZMod.card] at hle
  omega
 .
  have hle:(G.neighborFinset (2:ZMod n)∪A).card<=
    (univ:Finset (ZMod n)).card:=card_le_univ _
  rw[card_union_of_disjoint hdisj,G.card_neighborFinset_eq_degree,hcardA,
   card_univ,ZMod.card] at hle
  omega
private lemma d60 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:6<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths) :
  G.degree ((n-2:ℕ):ZMod n)+G.degree (0:ZMod n)+
   (if G.Adj (1:ZMod n) ((n-2:ℕ):ZMod n) then 0 else 1)<=n:=by
 set S:=G.neighborFinset (0:ZMod n);set A:=S.image (· - 1)
 have hdisj:Disjoint (G.neighborFinset ((n-2:ℕ):ZMod n)) A:=by
  rw[Finset.disjoint_left];intro x hxn2 hxA;have hn2x:G.Adj ((n-2:ℕ):ZMod n) x:=(G.mem_neighborFinset _ _).mp hxn2;simp only[A,mem_image,S,SimpleGraph.mem_neighborFinset] at hxA;rcases hxA with ⟨u,h0u,rfl⟩;have hu_ne0:u≠0:=fun h=>G.loopless.irrefl 0 (h ▸ h0u)
  have hu_ne1:u≠1:=by
   intro h;rw[h] at hn2x;simp only[sub_self] at hn2x
   exact d47 (by omega) hcyc hno _
    (by rw[d26 (by omega)];exact hn2x)
  have hu_ne2:u≠2:=fun h=>d46 (by omega) hcyc hno (h ▸ h0u)
  have hu_nen1:u.val≠n-1:=by
   intro h;have hu_eq:u=((n-1:ℕ):ZMod n):=by rw[← h,zv]
   have hu1:u-1=((n-2:ℕ):ZMod n):=by
    rw[hu_eq]
    have h1:((n-2:ℕ):ZMod n)+1=((n-1:ℕ):ZMod n):=by
     have h:((n-2+1:ℕ):ZMod n)=((n-1:ℕ):ZMod n):=by congr 1;omega
     push_cast at h ⊢;exact h
    linear_combination -h1
   rw[hu1] at hn2x;exact G.loopless.irrefl _ hn2x
  have hu_nen2:u.val≠n-2:=by
   intro h;have hu_eq:u=((n-2:ℕ):ZMod n):=by rw[← h,zv]
   rw[hu_eq] at h0u
   exact d47 (by omega) hcyc hno _
    (by rw[d26 (by omega)];exact h0u.symm)
  have hu_lt:u.val < n:=ZMod.val_lt u
  have hu3:3<=u.val:=by
   by_contra h;push Not at h
   have:u.val=0\/u.val=1\/u.val=2:=by omega
   rcases this with h|h|h
   . exact hu_ne0 (by rw[← zv u,h];simp)
   . exact hu_ne1 (by rw[← zv u,h];simp)
   . exact hu_ne2 (by rw[← zv u,h];simp)
  have h0u':G.Adj (0:ZMod n) (((u.val-1)+1:ℕ):ZMod n):=by
   have:u.val-1+1=u.val:=by omega
   rw[this,zv];exact h0u
  have hn2u':G.Adj ((n-2:ℕ):ZMod n) ((u.val-1:ℕ):ZMod n):=by
   have hsub:((u.val-1:ℕ):ZMod n)=u-1:=by
    have h1:((u.val-1:ℕ):ZMod n)+1=(u.val:ZMod n):=by
     have h:((u.val-1+1:ℕ):ZMod n)=(u.val:ZMod n):=by congr 1;omega
     push_cast at h ⊢;exact h
    rw[zv] at h1;linear_combination h1
   rw[hsub];exact hn2x
  exact d57 (by omega) hcyc hno (by omega) (by omega) h0u' hn2u'
 have hcardA:A.card=G.degree (0:ZMod n):=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have h1_not_A:(1:ZMod n)∉A:=by
  intro hmem;simp only[A,mem_image,S,SimpleGraph.mem_neighborFinset] at hmem;rcases hmem with ⟨u,h0u,hu⟩;have hu2:u=2:=by linear_combination hu
  exact d46 (by omega) hcyc hno (hu2 ▸ h0u)
 split_ifs with hadj1
 .
  have hle:(G.neighborFinset ((n-2:ℕ):ZMod n)∪A).card<=
    (univ:Finset (ZMod n)).card:=card_le_univ _
  rw[card_union_of_disjoint hdisj,G.card_neighborFinset_eq_degree,hcardA,
   card_univ,ZMod.card] at hle
  omega
 .
  have h1_not_N:(1:ZMod n)∉G.neighborFinset ((n-2:ℕ):ZMod n):=by
   intro hmem;exact hadj1 ((G.mem_neighborFinset _ _).mp hmem).symm
  have h1_not_un:(1:ZMod n)∉G.neighborFinset ((n-2:ℕ):ZMod n)∪A:=by rw[mem_union];push Not;exact ⟨h1_not_N,h1_not_A⟩
  have hle:(insert (1:ZMod n) (G.neighborFinset ((n-2:ℕ):ZMod n)∪A)).card<=
    (univ:Finset (ZMod n)).card:=card_le_univ _
  rw[card_insert_of_notMem h1_not_un,card_union_of_disjoint hdisj,
   G.card_neighborFinset_eq_degree,hcardA,card_univ,ZMod.card] at hle
  omega
private lemma d61 {n u v:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:6<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hu_lo:3<=u) (hu_hi:u<=n-3) (hv_lo:2<=v) (hv_hi:v<=u)
  (h0u:G.Adj (0:ZMod n) (u:ZMod n))
  (h1v:G.Adj (1:ZMod n) (v:ZMod n)) :
  ¬ G.Adj ((u+2:ℕ):ZMod n) ((v-1:ℕ):ZMod n):=by
 intro hadj;refine arc4 (by omega) hcyc hno 0 0 true v u false 1 (v-1) true (u+2) (n-1) true (by omega) ?_ ?_ ?_ ?_
 . dsimp[arcL,arcH];simpa using h0u
 . dsimp[arcL,arcH];simpa using h1v.symm
 . dsimp[arcL,arcH];exact hadj.symm
 . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
private lemma d62 {n u v:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:6<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hu_lo:3<=u) (_hu_hi:u<=n-5) (hv_lo:u+3<=v) (hv_hi:v<=n-2)
  (h0u:G.Adj (0:ZMod n) (u:ZMod n))
  (h1v:G.Adj (1:ZMod n) (v:ZMod n)) :
  ¬ G.Adj ((u+2:ℕ):ZMod n) ((v+1:ℕ):ZMod n):=by
 intro hadj;refine arc4 (by omega) hcyc hno 0 0 true 1 u false (u+2) v false (v+1) (n-1) true (by omega) ?_ ?_ ?_ ?_
 . dsimp[arcL,arcH];simpa using h0u
 . dsimp[arcL,arcH];simpa using h1v
 . dsimp[arcL,arcH];exact hadj
 . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
private lemma d63 {n c v:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:6<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hc_lo:4<=c) (hc_hi:c<=n-3) (hv_lo:3<=v) (hv_hi:v<=c)
  (h1c:G.Adj (1:ZMod n) (c:ZMod n))
  (h0v:G.Adj (0:ZMod n) (v:ZMod n)) :
  ¬ G.Adj ((c+1:ℕ):ZMod n) ((v-2:ℕ):ZMod n):=by
 intro hadj;by_cases hv3:v=3
 .
  subst hv3;refine arc4 (by omega) hcyc hno 0 0 true (c+1) (n-1) false 1 1 true 3 c false (by omega) ?_ ?_ ?_ ?_
  . dsimp[arcL,arcH];rw[d27 (by omega)];exact (hcyc _).symm
  . dsimp[arcL,arcH];simpa using hadj
  . dsimp[arcL,arcH];simpa using h1c
  . dsimp[arcL,arcH];simpa using h0v.symm
 ·
  refine arc4 (by omega) hcyc hno 0 0 true (c+1) (n-1) false 1 (v-2) false v c false (by omega) ?_ ?_ ?_ ?_
  . dsimp[arcL,arcH];rw[d27 (by omega)];exact (hcyc _).symm
  . dsimp[arcL,arcH];exact hadj
  . dsimp[arcL,arcH];simpa using h1c
  . dsimp[arcL,arcH];simpa using h0v.symm
private lemma d64 {n c:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:6<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hc_lo:4<=c) (hc_hi:c<=n-3)
  (h1c:G.Adj (1:ZMod n) (c:ZMod n)) :
  ¬ G.Adj ((c+1:ℕ):ZMod n) (3:ZMod n):=by
 intro hadj;refine arc4 (by omega) hcyc hno 0 0 true (c+1) (n-1) false 3 c true 1 1 true (by omega) ?_ ?_ ?_ ?_
 . dsimp[arcL,arcH];rw[d27 (by omega)];exact (hcyc _).symm
 . dsimp[arcL,arcH];simpa using hadj
 . dsimp[arcL,arcH];simpa using h1c.symm
 . dsimp[arcL,arcH];simpa using (hcyc 0).symm
private lemma d65 {n c v:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:6<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hc_lo:4<=c) (hc_hi:c<=n-3) (hv_lo:3<=v) (hv_hi:v<=c)
  (h1c:G.Adj (1:ZMod n) (c:ZMod n))
  (h0v:G.Adj (0:ZMod n) (v:ZMod n)) :
  ¬ G.Adj ((c+2:ℕ):ZMod n) ((v-1:ℕ):ZMod n):=by
 intro hadj;refine arc4 (by omega) hcyc hno 0 0 true (c+2) (n-1) false 1 (v-1) false v c false (by omega) ?_ ?_ ?_ ?_
 . dsimp[arcL,arcH];rw[d27 (by omega)];exact (hcyc _).symm
 . dsimp[arcL,arcH];exact hadj
 . dsimp[arcL,arcH];simpa using h1c
 . dsimp[arcL,arcH];simpa using h0v.symm
end ZModCycle
section CardBounds
private lemma d66 {α:Type*} [DecidableEq α] (s:Finset α)
  (p:α->Prop) [DecidablePred p] :
  (s.filter p).card+(s.filter (fun x=>¬ p x)).card=s.card:=by
 rw[← card_union_of_disjoint (disjoint_filter.mpr (fun _ _ h hn=>hn h))];congr 1;ext x;simp only[mem_union,mem_filter];tauto
private lemma d67 {n:ℕ} [NeZero n] (A:Finset (ZMod n)) :
  (A∪A.image (· - 1)).card=A.card+(A.filter (fun x=>x-1∉A)).card:=by
 have heq:A∪A.image (· - 1)=A∪(A.filter (fun x=>x-1∉A)).image (· - 1):=by
  ext y;simp only[mem_union,mem_image,mem_filter];constructor
  .
   rintro (hy|⟨x,hx,rfl⟩)
   . exact Or.inl hy
   .
    by_cases h:x-1∈A
    . exact Or.inl h
    . exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
  .
   rintro (hy|⟨x,⟨hx,_⟩,rfl⟩)
   . exact Or.inl hy
   . exact Or.inr ⟨x,hx,rfl⟩
 rw[heq,card_union_of_disjoint,card_image_of_injective]
 . intro a b h;linear_combination h
 . rw[Finset.disjoint_left];intro y hyA hyI;simp only[mem_image,mem_filter] at hyI;rcases hyI with ⟨x,⟨_,hnot⟩,rfl⟩;exact hnot hyA
private lemma d68 {n:ℕ} [NeZero n] (A:Finset (ZMod n)) :
  (A∪A.image (·+1)).card=A.card+(A.filter (fun x=>x+1∉A)).card:=by
 have heq:A∪A.image (·+1)=A∪(A.filter (fun x=>x+1∉A)).image (·+1):=by
  ext y;simp only[mem_union,mem_image,mem_filter];constructor
  .
   rintro (hy|⟨x,hx,rfl⟩)
   . exact Or.inl hy
   .
    by_cases h:x+1∈A
    . exact Or.inl h
    . exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
  .
   rintro (hy|⟨x,⟨hx,_⟩,rfl⟩)
   . exact Or.inl hy
   . exact Or.inr ⟨x,hx,rfl⟩
 rw[heq,card_union_of_disjoint,card_image_of_injective]
 . intro a b h;linear_combination h
 . rw[Finset.disjoint_left];intro y hyA hyI;simp only[mem_image,mem_filter] at hyI;rcases hyI with ⟨x,⟨_,hnot⟩,rfl⟩;exact hnot hyA
private lemma d69 {n:ℕ} [NeZero n] (A:Finset (ZMod n)) :
  (A.filter (fun x=>x-1∉A)).card=(A.filter (fun x=>x+1∉A)).card:=by
 have h1:=d66 A (fun x=>x-1∈A);have h2:=d66 A (fun x=>x+1∈A)
 have hbij:(A.filter (fun x=>x-1∈A)).card=(A.filter (fun x=>x+1∈A)).card:=by
  refine card_bij (fun x _=>x-1) ?_ ?_ ?_
  . intro x hx;simp only[mem_filter] at hx ⊢;exact ⟨hx.2,by simpa[sub_add_cancel] using hx.1⟩
  . intro a _ b _ h;linear_combination h
  .
   intro y hy;simp only[mem_filter] at hy
   exact ⟨y+1,mem_filter.mpr ⟨hy.2,by simpa[add_sub_cancel_right] using hy.1⟩,
    by ring⟩
 omega
private lemma d70 {n:ℕ} [NeZero n] (hn:2<=n) (x:ZMod n)
  (hx:x.val+1 < n):(x+1).val=x.val+1:=by
 rw[ZMod.val_add,ZMod.val_one'' (by omega),Nat.mod_eq_of_lt hx]
private lemma d71 {n:ℕ} [NeZero n] (_hn:2<=n) (x:ZMod n)
  (hx:0 < x.val):(x-1).val=x.val-1:=by
 have hlt:x.val < n:=ZMod.val_lt x
 have heq:x-1=((x.val-1:ℕ):ZMod n):=by
  have h1:((x.val-1:ℕ):ZMod n)+1=(x.val:ZMod n):=by
   have h:((x.val-1+1:ℕ):ZMod n)=(x.val:ZMod n):=by congr 1;omega
   push_cast at h ⊢;exact h
  rw[zv] at h1;linear_combination -h1
 rw[heq,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
private lemma d72 {n:ℕ} [NeZero n] (_hn:3<=n) (x:ZMod n)
  (hx:x.val+2 < n):(x+2).val=x.val+2:=by
 have heq:x+2=((x.val+2:ℕ):ZMod n):=by push_cast;rw[zv]
 rw[heq,ZMod.val_natCast,Nat.mod_eq_of_lt hx]
private lemma d73 {n:ℕ} [NeZero n] (_hn:3<=n) (x:ZMod n)
  (hx:2<=x.val):(x-2).val=x.val-2:=by
 have hlt:x.val < n:=ZMod.val_lt x
 have heq:x-2=((x.val-2:ℕ):ZMod n):=by
  have h1:((x.val-2:ℕ):ZMod n)+2=(x.val:ZMod n):=by
   have h:((x.val-2+2:ℕ):ZMod n)=(x.val:ZMod n):=by congr 1;omega
   push_cast at h ⊢;exact h
  rw[zv] at h1;linear_combination -h1
 rw[heq,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
private lemma d74 {n u:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hu_lo:3<=u) (hu_hi:u<=n-4)
  (h0u:G.Adj (0:ZMod n) (u:ZMod n))
  (h0u1:G.Adj (0:ZMod n) ((u+1:ℕ):ZMod n)) :
  G.degree ((u+2:ℕ):ZMod n)+G.degree (1:ZMod n)+
   ((G.neighborFinset (1:ZMod n)).filter
    (fun v=>v+1∉G.neighborFinset (1:ZMod n))).card<=
   n+(if G.Adj (0:ZMod n) ((u-1:ℕ):ZMod n) then 0 else 1):=by
 set T:=G.neighborFinset (1:ZMod n);set w:ZMod n:=((u+2:ℕ):ZMod n);set Nw:=G.neighborFinset w;have hw_eq:w=(u:ZMod n)+2:=by dsimp[w];push_cast;ring
 have h1_not_T:(1:ZMod n)∉T:=fun h=>G.loopless.irrefl 1 ((G.mem_neighborFinset _ _).mp h)
 have h0_in_T:(0:ZMod n)∈T:=(G.mem_neighborFinset _ _).mpr (by
  have h01:(0:ZMod n)+1=1:=by ring
  exact (h01 ▸ hcyc 0).symm)
 have h2_in_T:(2:ZMod n)∈T:=(G.mem_neighborFinset _ _).mpr (by
  have h12:(1:ZMod n)+1=2:=by ring
  exact h12 ▸ hcyc 1)
 have h3_not_T:((3:ℕ):ZMod n)∉T:=by
  intro h;have h12:((3:ℕ):ZMod n)=1+2:=by norm_num
  exact d47 (by omega) hcyc hno 1 (h12 ▸ (G.mem_neighborFinset _ _).mp h)
 have hn1_not_T:((n-1:ℕ):ZMod n)∉T:=by
  intro h
  have h2:((n-1:ℕ):ZMod n)+2=1:=by linear_combination d25 (n:=n) (by omega)
  exact d47 (by omega) hcyc hno _ (by rw[h2];exact ((G.mem_neighborFinset _ _).mp h).symm)
 have hu2_not_T:((u+2:ℕ):ZMod n)∉T:=by
  intro h
  exact d50 (by omega) hcyc hno 0 (u:ZMod n) h0u
   (by simpa[hw_eq] using (G.mem_neighborFinset _ _).mp h)
 have hu3_not_T:((u+3:ℕ):ZMod n)∉T:=by
  intro h;have hcast:((u+3:ℕ):ZMod n)=((u+1:ℕ):ZMod n)+2:=by push_cast;ring
  exact d50 (by omega) hcyc hno 0 ((u+1:ℕ):ZMod n) h0u1
   (by simpa[hcast] using (G.mem_neighborFinset _ _).mp h)
 set TL:=T.filter (fun v=>2<=v.val/\v.val<=u);set TR:=T.filter (fun v=>u+4<=v.val/\v.val<=n-2)
 have h2_in_TL:(2:ZMod n)∈TL:=by
  simp only[TL,mem_filter];refine ⟨h2_in_T,?_,?_⟩
  .
   have:(2:ZMod n).val=2:=by
    rw[show (2:ZMod n)=((2:ℕ):ZMod n) by norm_num,ZMod.val_natCast,
     Nat.mod_eq_of_lt (by omega)]
   omega
  .
   have:(2:ZMod n).val=2:=by
    rw[show (2:ZMod n)=((2:ℕ):ZMod n) by norm_num,ZMod.val_natCast,
     Nat.mod_eq_of_lt (by omega)]
   omega
 set FL1:=TL.image (· - 1);set FL2:=(TL.filter (fun v=>3<=v.val)).image (· - 2);set FL:=FL1∪FL2;set FM:Finset (ZMod n):={(u:ZMod n),w,w+2};set FR:=TR.image (·+1)∪TR.image (·+2)
 have hFL_val:∀ x∈FL,1<=x.val/\x.val<=u-1:=by
  intro x hx;simp only[FL,FL1,FL2,mem_union,mem_image,mem_filter,TL] at hx;rcases hx with ⟨v,⟨_,hv1,hv2⟩,rfl⟩|⟨v,⟨⟨_,hv1,hv2⟩,hv3⟩,rfl⟩
  . rw[d71 (by omega) v (by omega)];omega
  . rw[d73 (by omega) v (by omega)];omega
 have hFR_val:∀ x∈FR,(u+5<=x.val/\x.val<=n-1)\/x.val=0:=by
  intro x hx;simp only[FR,mem_union,mem_image,mem_filter,TR] at hx;rcases hx with ⟨v,⟨_,hv1,hv2⟩,rfl⟩|⟨v,⟨_,hv1,hv2⟩,rfl⟩
  . left;rw[d70 (by omega) v (by omega)];omega
  .
   by_cases hvn2:v.val=n-2
   .
    right;have hv_eq:v=((n-2:ℕ):ZMod n):=by rw[← hvn2,zv]
    rw[hv_eq,d26 (by omega),ZMod.val_zero]
   . left;rw[d72 (by omega) v (by omega)];omega
 have hFL_disj_Nw:Disjoint FL Nw:=by
  rw[Finset.disjoint_left];intro x hxFL hxNw;have hwx:G.Adj w x:=(G.mem_neighborFinset _ _).mp hxNw;simp only[FL,FL1,FL2,mem_union,mem_image,mem_filter,TL] at hxFL;rcases hxFL with ⟨v,⟨hvT,hv1,hv2⟩,rfl⟩|⟨v,⟨⟨hvT,hv1,hv2⟩,hv3⟩,rfl⟩
  .
   have h1v:G.Adj (1:ZMod n) (v.val:ZMod n):=by
    rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
   have hwx':G.Adj ((u+2:ℕ):ZMod n) ((v.val-1:ℕ):ZMod n):=by
    have hsub:((v.val-1:ℕ):ZMod n)=v-1:=by
     have h1:((v.val-1+1:ℕ):ZMod n)=(v.val:ZMod n):=by congr 1;omega
     push_cast at h1;rw[zv] at h1;linear_combination h1
    rw[hsub];exact hwx
   exact d61 (by omega) hcyc hno hu_lo (by omega) hv1 hv2 h0u h1v hwx'
  .
   have h1v:G.Adj (1:ZMod n) (v.val:ZMod n):=by
    rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
   have hwx':G.Adj (((u+1)+1:ℕ):ZMod n) ((v.val-2:ℕ):ZMod n):=by
    have hsub:((v.val-2:ℕ):ZMod n)=v-2:=by
     have h1:((v.val-2+2:ℕ):ZMod n)=(v.val:ZMod n):=by congr 1;omega
     push_cast at h1;rw[zv] at h1;linear_combination h1
    rw[hsub];exact hwx
   exact d48 (by omega) hcyc hno (by omega) (by omega) hv3 (by omega) h0u1 h1v hwx'
 have hFM_disj_Nw:Disjoint FM Nw:=by
  rw[Finset.disjoint_left];intro x hxFM hxNw;have hwx:G.Adj w x:=(G.mem_neighborFinset _ _).mp hxNw;simp only[FM,mem_insert,mem_singleton] at hxFM;rcases hxFM with rfl|rfl|rfl
  . exact d47 (by omega) hcyc hno (u:ZMod n) (by rw[← hw_eq];exact hwx.symm)
  . exact G.loopless.irrefl w hwx
  . exact d47 (by omega) hcyc hno w hwx
 have hFR_disj_Nw:Disjoint FR Nw:=by
  rw[Finset.disjoint_left];intro x hxFR hxNw;have hwx:G.Adj w x:=(G.mem_neighborFinset _ _).mp hxNw;simp only[FR,mem_union,mem_image,mem_filter,TR] at hxFR;rcases hxFR with ⟨v,⟨hvT,hv1,hv2⟩,rfl⟩|⟨v,⟨hvT,hv1,hv2⟩,rfl⟩
  .
   have h1v:G.Adj (1:ZMod n) (v.val:ZMod n):=by
    rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
   have hwx':G.Adj ((u+2:ℕ):ZMod n) ((v.val+1:ℕ):ZMod n):=by rw[show ((v.val+1:ℕ):ZMod n)=v+1 by push_cast;rw[zv]];exact hwx
   exact d62 (by omega) hcyc hno hu_lo (by omega) (by omega) hv2 h0u h1v hwx'
  .
   have h1v:G.Adj (1:ZMod n) (v.val:ZMod n):=by
    rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
   have hwx':G.Adj (((u+1)+1:ℕ):ZMod n) ((v.val+2:ℕ):ZMod n):=by rw[show ((v.val+2:ℕ):ZMod n)=v+2 by push_cast;rw[zv]];exact hwx
   exact d49 (by omega) hcyc hno (by omega) (by omega) (by omega) hv2 h0u1 h1v hwx'
 have hu_val:((u:ℕ):ZMod n).val=u:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
 have hw_val:w.val=u+2:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
 have hw2_val:(w+2).val=if u=n-4 then 0 else u+4:=by
  split_ifs with hu4
  .
   have:w+2=((n:ℕ):ZMod n):=by
    dsimp[w];have h:u+2+2=n:=by omega
    rw[← h];push_cast;ring
   rw[this,ZMod.natCast_self,ZMod.val_zero]
  . rw[d72 (by omega) w (by omega),hw_val]
 have hFM_card:FM.card=3:=by
  have h12:(u:ZMod n)≠w:=fun h=>by
   have:=congrArg ZMod.val h;rw[hu_val,hw_val] at this;omega
  have h13:(u:ZMod n)≠w+2:=fun h=>by
   have:=congrArg ZMod.val h;rw[hu_val,hw2_val] at this;split_ifs at this <;> omega
  have h23:w≠w+2:=fun h=>by
   have:=congrArg ZMod.val h;rw[hw_val,hw2_val] at this;split_ifs at this;omega
  rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  . simp[h23]
  . simp[h12,h13]
 have hFL_disj_FM:Disjoint FL FM:=by
  rw[Finset.disjoint_left];intro x hxFL hxFM;have hxv:=hFL_val x hxFL;simp only[FM,mem_insert,mem_singleton] at hxFM;rcases hxFM with rfl|rfl|rfl
  . rw[hu_val] at hxv;omega
  . rw[hw_val] at hxv;omega
  . rw[hw2_val] at hxv;split_ifs at hxv <;> omega
 have hFL_disj_FR:Disjoint FL FR:=by rw[Finset.disjoint_left];intro x hxFL hxFR;have h1:=hFL_val x hxFL;have h2:=hFR_val x hxFR;omega
 have hFM_disj_FR:Disjoint FM FR:=by
  rw[Finset.disjoint_left];intro x hxFM hxFR;have h2:=hFR_val x hxFR
  have hTR_ne:TR.Nonempty:=by simp only[FR,mem_union,mem_image] at hxFR;rcases hxFR with ⟨v,hv,_⟩|⟨v,hv,_⟩ <;> exact ⟨v,hv⟩
  have hun5:u<=n-5:=by rcases hTR_ne with ⟨v,hv⟩;simp only[TR,mem_filter] at hv;omega
  simp only[FM,mem_insert,mem_singleton] at hxFM;rcases hxFM with rfl|rfl|rfl
  . rw[hu_val] at h2;omega
  . rw[hw_val] at h2;omega
  . rw[hw2_val,if_neg (by omega)] at h2;omega
 have hFL_card:FL.card+1>=TL.card+(TL.filter (fun v=>v-1∉TL)).card:=by
  have hsub:(TL.image (· - 1)∪(TL.image (· - 1)).image (· - 1))⊆insert (0:ZMod n) FL:=by
   intro x hx;simp only[mem_union,mem_image] at hx;rcases hx with ⟨v,hv,rfl⟩|⟨_,⟨v,hv,rfl⟩,rfl⟩
   . exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hv))
   .
    have hv_mem:2<=v.val/\v.val<=u:=(mem_filter.mp hv).2;by_cases hv2:v.val=2
    .
     have hv_eq:v=2:=by
      rw[← zv v,hv2];norm_num
     have h0:v-1-1=0:=by rw[hv_eq];ring
     rw[h0];exact mem_insert_self _ _
    . refine mem_insert_of_mem (mem_union_right _ ?_);simp only[FL2,mem_image,mem_filter];exact ⟨v,⟨hv,by omega⟩,by ring⟩
  have hle:=card_le_card hsub;have h1:=d67 (TL.image (· - 1))
  have h2:(TL.image (· - 1)).card=TL.card:=
   card_image_of_injective _ (fun a b h=>by linear_combination h)
  have h3:((TL.image (· - 1)).filter (fun x=>x-1∉TL.image (· - 1))).card=
    (TL.filter (fun v=>v-1∉TL)).card:=by
   refine card_bij (fun x _=>x+1) ?_ ?_ ?_
   . intro x hx;simp only[mem_filter,mem_image] at hx ⊢;rcases hx with ⟨⟨v,hv,rfl⟩,hnot⟩;refine ⟨by simpa[sub_add_cancel] using hv,?_⟩;intro hmem;apply hnot;refine ⟨v-1,?_,by ring⟩;simpa[sub_add_cancel] using hmem
   . intro a _ b _ h;linear_combination h
   .
    intro v hv;simp only[mem_filter] at hv;refine ⟨v-1,?_,by ring⟩;simp only[mem_filter,mem_image];refine ⟨⟨v,hv.1,rfl⟩,?_⟩
    rintro ⟨w,hw,hwv⟩
    have hweq:w=v-1:=by linear_combination hwv
    exact hv.2 (hweq ▸ hw)
  have hins:(insert (0:ZMod n) FL).card<=FL.card+1:=card_insert_le _ _;omega
 have hFR_card:FR.card=TR.card+(TR.filter (fun v=>v+1∉TR)).card:=by
  have heq:FR=TR.image (·+1)∪(TR.image (·+1)).image (·+1):=by
   ext x;simp only[FR,mem_union,mem_image];constructor
   .
    rintro (h|⟨v,hv,rfl⟩)
    . exact Or.inl h
    . exact Or.inr ⟨v+1,⟨v,hv,rfl⟩,by ring⟩
   .
    rintro (h|⟨_,⟨v,hv,rfl⟩,rfl⟩)
    . exact Or.inl h
    . exact Or.inr ⟨v,hv,by ring⟩
  rw[heq,d68]
  have h2:(TR.image (·+1)).card=TR.card:=
   card_image_of_injective _ (fun a b h=>by linear_combination h)
  have h3:((TR.image (·+1)).filter (fun x=>x+1∉TR.image (·+1))).card=
    (TR.filter (fun v=>v+1∉TR)).card:=by
   refine card_bij (fun x _=>x-1) ?_ ?_ ?_
   . intro x hx;simp only[mem_filter,mem_image] at hx ⊢;rcases hx with ⟨⟨v,hv,rfl⟩,hnot⟩;refine ⟨by simpa[add_sub_cancel_right] using hv,?_⟩;intro hmem;apply hnot;refine ⟨v+1,?_,by ring⟩;simpa[add_sub_cancel_right] using hmem
   . intro a _ b _ h;linear_combination h
   .
    intro v hv;simp only[mem_filter] at hv;refine ⟨v+1,?_,by ring⟩;simp only[mem_filter,mem_image];refine ⟨⟨v,hv.1,rfl⟩,?_⟩
    rintro ⟨w,hw,hwv⟩
    have hweq:w=v+1:=by linear_combination hwv
    exact hv.2 (hweq ▸ hw)
  omega
 set qT:=(T.filter (fun v=>v+1∉T)).card
 have hT_eq:T.card=1+TL.card+TR.card+(if ((u+1:ℕ):ZMod n)∈T then 1 else 0):=by
  have hsub:T=insert (0:ZMod n) (TL∪TR∪
    (if ((u+1:ℕ):ZMod n)∈T then {((u+1:ℕ):ZMod n)} else ∅)):=by
   ext v;simp only[mem_insert,mem_union,TL,TR,mem_filter];constructor
   .
    intro hv;have hvlt:v.val < n:=ZMod.val_lt v;by_cases hv0:v.val=0
    . left;rw[← zv v,hv0,Nat.cast_zero]
    by_cases hv1:v.val=1
    . exfalso;exact h1_not_T (by rw[← zv v,hv1,Nat.cast_one] at hv;exact hv)
    by_cases hvle:v.val<=u
    . right;left;left;exact ⟨hv,by omega,hvle⟩
    by_cases hvu1:v.val=u+1
    .
     right;right;have hveq:v=((u+1:ℕ):ZMod n):=by rw[← hvu1,zv]
     rw[hveq] at hv ⊢;rw[if_pos hv,mem_singleton]
    by_cases hvu2:v.val=u+2
    . exfalso;exact hu2_not_T (by rw[← hvu2,zv];exact hv)
    by_cases hvu3:v.val=u+3
    . exfalso;exact hu3_not_T (by rw[← hvu3,zv];exact hv)
    by_cases hvn1:v.val=n-1
    . exfalso;exact hn1_not_T (by rw[← hvn1,zv];exact hv)
    . right;left;right;exact ⟨hv,by omega,by omega⟩
   .
    rintro (rfl|((⟨hv,_⟩|⟨hv,_⟩)|hu1))
    . exact h0_in_T
    . exact hv
    . exact hv
    .
     split_ifs at hu1 with h
     . simp only[mem_singleton] at hu1;rwa[hu1]
     . simp at hu1
  have hdisj_LR:Disjoint TL TR:=by rw[Finset.disjoint_left];intro v h1 h2;simp only[TL,TR,mem_filter] at h1 h2;omega
  have hu1_val:((u+1:ℕ):ZMod n).val=u+1:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have hdisj_u1:Disjoint (TL∪TR)
    (if ((u+1:ℕ):ZMod n)∈T then {((u+1:ℕ):ZMod n)} else ∅):=by
   split_ifs with h
   . rw[disjoint_singleton_right];simp only[mem_union,TL,TR,mem_filter,hu1_val];omega
   . exact disjoint_empty_right _
  have h0_not:(0:ZMod n)∉TL∪TR∪
    (if ((u+1:ℕ):ZMod n)∈T then {((u+1:ℕ):ZMod n)} else ∅):=by
   simp only[mem_union,TL,TR,mem_filter,ZMod.val_zero];push Not;refine ⟨⟨by omega,by omega⟩,?_⟩;split_ifs with h
   . simp only[mem_singleton];intro h0;have:=congrArg ZMod.val h0;rw[ZMod.val_zero,hu1_val] at this;omega
   . simp
  conv_lhs=>rw[hsub]
  rw[card_insert_of_notMem h0_not,card_union_of_disjoint hdisj_u1,
   card_union_of_disjoint hdisj_LR]
  split_ifs <;> simp <;> omega
 have hqTL_eq:(TL.filter (fun v=>v-1∉TL)).card=(TL.filter (fun v=>v+1∉TL)).card:=
  d69 TL
 have hqT_le:qT<=1+(TL.filter (fun v=>v+1∉TL)).card+
   (TR.filter (fun v=>v+1∉TR)).card+
   (if ((u+1:ℕ):ZMod n)∈T/\(u:ZMod n)∉T then 1 else 0):=by
  set R0:Finset (ZMod n):={0};set RL:=TL.filter (fun v=>v+1∉TL);set RR:=TR.filter (fun v=>v+1∉TR)
  set Ru1:Finset (ZMod n):=
   if ((u+1:ℕ):ZMod n)∈T/\(u:ZMod n)∉T then {((u+1:ℕ):ZMod n)} else ∅
  let ψ:ZMod n->ZMod n:=fun v=>
   if v=((u+1:ℕ):ZMod n)/\(u:ZMod n)∈T then (u:ZMod n) else v
  have hψ_inj:Set.InjOn ψ (T.filter (fun v=>v+1∉T):Set (ZMod n)):=by
   intro x hx y hy heq;simp only[Finset.mem_coe,mem_filter] at hx hy;dsimp only [ψ] at heq;by_cases hx1:x=((u+1:ℕ):ZMod n)/\(u:ZMod n)∈T
   .
    by_cases hy1:y=((u+1:ℕ):ZMod n)/\(u:ZMod n)∈T
    . exact hx1.1.trans hy1.1.symm
    .
     rw[if_pos hx1,if_neg hy1] at heq;exfalso;apply hy.2;rw[← heq];have hcast:(u:ZMod n)+1=((u+1:ℕ):ZMod n):=by push_cast;ring
     rw[hcast];exact hx1.1 ▸ hx.1
   .
    by_cases hy1:y=((u+1:ℕ):ZMod n)/\(u:ZMod n)∈T
    .
     rw[if_neg hx1,if_pos hy1] at heq;exfalso;apply hx.2;rw[heq];have hcast:(u:ZMod n)+1=((u+1:ℕ):ZMod n):=by push_cast;ring
     rw[hcast];exact hy1.1 ▸ hy.1
    . rw[if_neg hx1,if_neg hy1] at heq;exact heq
  have hψ_maps:Set.MapsTo ψ (T.filter (fun v=>v+1∉T):Set (ZMod n))
    (R0∪RL∪RR∪Ru1:Finset (ZMod n)):=by
   intro v hv;simp only[Finset.mem_coe,mem_filter] at hv;simp only[Finset.mem_coe,mem_union];by_cases hv_u1:v=((u+1:ℕ):ZMod n)
   .
    by_cases huT:(u:ZMod n)∈T
    .
     left;left;right;have hψv:ψ v=(u:ZMod n):=by dsimp[ψ];rw[if_pos ⟨hv_u1,huT⟩]
     rw[hψv];simp only[RL,TL,mem_filter,hu_val];refine ⟨⟨huT,by omega,by omega⟩,?_⟩;intro h;have:=h.2.2;rw[d70 (by omega) _ (by omega),hu_val] at this;omega
    .
     right;have hψv:ψ v=v:=by dsimp[ψ];rw[if_neg (fun h=>huT h.2)]
     rw[hψv];dsimp only [Ru1];rw[if_pos ⟨hv_u1 ▸ hv.1,huT⟩,mem_singleton];exact hv_u1
   .
    have hψv:ψ v=v:=by dsimp[ψ];rw[if_neg (fun h=>hv_u1 h.1)]
    rw[hψv];have hvlt:v.val < n:=ZMod.val_lt v;have hv_ne_u1:v.val≠u+1:=fun h=>hv_u1 (by rw[← h,zv]);by_cases hv0:v.val=0
    . left;left;left;dsimp only [R0];rw[mem_singleton,← zv v,hv0,Nat.cast_zero]
    by_cases hv1:v.val=1
    . exfalso;exact h1_not_T (by rw[← zv v,hv1,Nat.cast_one] at hv;exact hv.1)
    by_cases hvle:v.val<=u
    . left;left;right;simp only[RL,TL,mem_filter];exact ⟨⟨hv.1,by omega,hvle⟩,fun h=>hv.2 h.1⟩
    by_cases hvu2:v.val=u+2
    . exfalso;exact hu2_not_T (by rw[← hvu2,zv];exact hv.1)
    by_cases hvu3:v.val=u+3
    . exfalso;exact hu3_not_T (by rw[← hvu3,zv];exact hv.1)
    by_cases hvn1:v.val=n-1
    . exfalso;exact hn1_not_T (by rw[← hvn1,zv];exact hv.1)
    . left;right;simp only[RR,TR,mem_filter];exact ⟨⟨hv.1,by omega,by omega⟩,fun h=>hv.2 h.1⟩
  have hcard:=card_le_card_of_injOn ψ hψ_maps hψ_inj
  have hun1:(R0∪RL∪RR∪Ru1).card<=R0.card+RL.card+RR.card+Ru1.card:=by
   calc (R0∪RL∪RR∪Ru1).card
     <=(R0∪RL∪RR).card+Ru1.card:=card_union_le _ _
    _<=(R0∪RL).card+RR.card+Ru1.card:=Nat.add_le_add_right (card_union_le _ _) _
    _<=R0.card+RL.card+RR.card+Ru1.card:=
      Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
  have hR0:R0.card=1:=card_singleton _
  have hRu1:Ru1.card=if ((u+1:ℕ):ZMod n)∈T/\(u:ZMod n)∉T then 1 else 0:=by dsimp[Ru1];split_ifs <;> simp
  omega
 have hF_card:(FL∪FM∪FR).card=FL.card+3+FR.card:=by rw[card_union_of_disjoint,card_union_of_disjoint hFL_disj_FM,hFM_card];exact disjoint_union_left.mpr ⟨hFL_disj_FR,hFM_disj_FR⟩
 have hF_disj_Nw:Disjoint (FL∪FM∪FR) Nw:=
  disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hFL_disj_Nw,hFM_disj_Nw⟩,
   hFR_disj_Nw⟩
 have hdegT:T.card=G.degree (1:ZMod n):=G.card_neighborFinset_eq_degree 1;have hdegw:Nw.card=G.degree w:=G.card_neighborFinset_eq_degree w;by_cases h0um1:G.Adj (0:ZMod n) ((u-1:ℕ):ZMod n)
 .
  have hu1_not_T:((u+1:ℕ):ZMod n)∉T:=by
   intro h
   have hcast:((u+1:ℕ):ZMod n)=((u-1:ℕ):ZMod n)+2:=by
    have:u-1+2=u+1:=by omega
    rw[← this];push_cast;ring
   exact d50 (by omega) hcyc hno 0 ((u-1:ℕ):ZMod n) h0um1
    (by simpa[hcast] using (G.mem_neighborFinset _ _).mp h)
  rw[if_pos h0um1,add_zero];rw[if_neg hu1_not_T,add_zero] at hT_eq;have hnot_and:¬ (((u+1:ℕ):ZMod n)∈T/\(u:ZMod n)∉T):=fun h=>hu1_not_T h.1;rw[if_neg hnot_and,add_zero] at hqT_le
  have hle:((FL∪FM∪FR)∪Nw).card<=(univ:Finset (ZMod n)).card:=
   card_le_univ _
  rw[card_union_of_disjoint hF_disj_Nw,hF_card,hdegw,card_univ,ZMod.card] at hle;omega
 .
  rw[if_neg h0um1];by_cases hcase:((u+1:ℕ):ZMod n)∈T/\(u:ZMod n)∉T
  ·
   set z:ZMod n:=((u-1:ℕ):ZMod n);have hz_val:z.val=u-1:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
   have hz_not_Nw:z∉Nw:=by
    intro hz
    have h1u1:G.Adj (1:ZMod n) ((u+1:ℕ):ZMod n):=
     (G.mem_neighborFinset _ _).mp hcase.1
    have hwz:G.Adj (((u+1)+1:ℕ):ZMod n) (((u+1)-2:ℕ):ZMod n):=by
     have:u+1-2=u-1:=by omega
     rw[this];exact (G.mem_neighborFinset _ _).mp hz
    exact d48 (by omega) hcyc hno (by omega) (by omega) (by omega) (by omega)
     h0u1 h1u1 hwz
   have hz_not_F:z∉FL∪FM∪FR:=by
    simp only[mem_union];push Not;refine ⟨⟨?_,?_⟩,?_⟩
    .
     simp only[FL,FL1,FL2,mem_union,mem_image,mem_filter,TL];push Not;refine ⟨?_,?_⟩
     .
      intro v ⟨hvT,hv1,hv2⟩ hveq
      have hvv:v.val-1=u-1:=by rw[← d71 (by omega) v (by omega),hveq,hz_val]
      have hvu:v=(u:ZMod n):=by rw[← zv v];congr 1;omega
      exact hcase.2 (hvu ▸ hvT)
     .
      intro v ⟨⟨_,_,hv2⟩,hv3⟩ hveq
      have hvv:v.val-2=u-1:=by rw[← d73 (by omega) v (by omega),hveq,hz_val]
      omega
    .
     simp only[FM,mem_insert,mem_singleton];push Not;refine ⟨?_,?_,?_⟩
     . intro h;have:=congrArg ZMod.val h;rw[hz_val,hu_val] at this;omega
     . intro h;have:=congrArg ZMod.val h;rw[hz_val,hw_val] at this;omega
     . intro h;have:=congrArg ZMod.val h;rw[hz_val,hw2_val] at this;split_ifs at this <;> omega
    .
     intro hzFR
     have:=hFR_val z hzFR;rw[hz_val] at this;omega
   have hle:(insert z ((FL∪FM∪FR)∪Nw)).card<=(univ:Finset (ZMod n)).card:=
    card_le_univ _
   have hz_not_un:z∉(FL∪FM∪FR)∪Nw:=by rw[mem_union];push Not;exact ⟨hz_not_F,hz_not_Nw⟩
   rw[card_insert_of_notMem hz_not_un,card_union_of_disjoint hF_disj_Nw,
    hF_card,hdegw,card_univ,ZMod.card] at hle
   rw[if_pos hcase] at hqT_le;rw[if_pos hcase.1] at hT_eq;omega
  .
   rw[if_neg hcase,add_zero] at hqT_le
   have hle:((FL∪FM∪FR)∪Nw).card<=(univ:Finset (ZMod n)).card:=
    card_le_univ _
   rw[card_union_of_disjoint hF_disj_Nw,hF_card,hdegw,card_univ,ZMod.card] at hle;split_ifs at hT_eq <;> omega
private lemma d75 {n u:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:6<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hu_lo:2<=u) (hu_hi:u<=n-4)
  (h0u:G.Adj (0:ZMod n) (u:ZMod n))
  (h0u1:G.Adj (0:ZMod n) ((u+1:ℕ):ZMod n)) :
  ¬ G.Adj (1:ZMod n) ((n-2:ℕ):ZMod n):=by
 intro h1n2;refine arc3 (by omega) hcyc hno 0 0 true 1 u false (u+1) (n-2) false (by omega) ?_ ?_ ?_
 . dsimp[arcL,arcH];simpa using h0u
 . dsimp[arcL,arcH];simpa using h1n2
 . dsimp[arcL,arcH];simpa using h0u1.symm
private lemma d76 {n u:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hu_lo:4<=u) (hu_hi:u<=n-4)
  (h0um1:G.Adj (0:ZMod n) ((u-1:ℕ):ZMod n))
  (h0u:G.Adj (0:ZMod n) (u:ZMod n))
  (h0u1:G.Adj (0:ZMod n) ((u+1:ℕ):ZMod n)) :
  G.degree ((u+1:ℕ):ZMod n)+G.degree ((u+2:ℕ):ZMod n)+
   2*((G.neighborFinset (1:ZMod n)).filter
     (fun v=>v+1∉G.neighborFinset (1:ZMod n)/\
         v+2∈G.neighborFinset (1:ZMod n))).card<=n+3:=by
 set T:=G.neighborFinset (1:ZMod n);set w1:ZMod n:=((u+1:ℕ):ZMod n);set w2:ZMod n:=((u+2:ℕ):ZMod n);set N1:=(G.neighborFinset w1).image (·+2);set N2:=G.neighborFinset w2;have hw2_eq:w2=w1+1:=by dsimp[w1,w2];push_cast;ring
 have hN1_disj_N2:Disjoint N1 N2:=by
  rw[Finset.disjoint_left];intro x hx1 hx2;simp only[N1,mem_image,SimpleGraph.mem_neighborFinset] at hx1;rcases hx1 with ⟨y,hy1,rfl⟩;have hy2:G.Adj (w1+1) (y+2):=by rw[← hw2_eq];exact (G.mem_neighborFinset _ _).mp hx2
  exact d50 (by omega) hcyc hno w1 y hy1 hy2
 have h1_not_T:(1:ZMod n)∉T:=fun h=>G.loopless.irrefl 1 ((G.mem_neighborFinset _ _).mp h)
 have h3_not_T:((3:ℕ):ZMod n)∉T:=by
  intro h;have h12:((3:ℕ):ZMod n)=1+2:=by norm_num
  exact d47 (by omega) hcyc hno 1 (h12 ▸ (G.mem_neighborFinset _ _).mp h)
 have hn2_not_T:((n-2:ℕ):ZMod n)∉T:=fun h=>
  d75 (by omega) hcyc hno (by omega) hu_hi h0u h0u1
   ((G.mem_neighborFinset _ _).mp h)
 have hn1_not_T:((n-1:ℕ):ZMod n)∉T:=by
  intro h
  have h2:((n-1:ℕ):ZMod n)+2=1:=by linear_combination d25 (n:=n) (by omega)
  exact d47 (by omega) hcyc hno _ (by rw[h2];exact ((G.mem_neighborFinset _ _).mp h).symm)
 have hu1_not_T:((u+1:ℕ):ZMod n)∉T:=by
  intro h
  have hcast:((u+1:ℕ):ZMod n)=((u-1:ℕ):ZMod n)+2:=by
   have:u-1+2=u+1:=by omega
   rw[← this];push_cast;ring
  exact d50 (by omega) hcyc hno 0 ((u-1:ℕ):ZMod n) h0um1
   (by simpa[hcast] using (G.mem_neighborFinset _ _).mp h)
 have hu2_not_T:((u+2:ℕ):ZMod n)∉T:=by
  intro h;have hcast:((u+2:ℕ):ZMod n)=(u:ZMod n)+2:=by push_cast;ring
  exact d50 (by omega) hcyc hno 0 (u:ZMod n) h0u
   (by simpa[hcast] using (G.mem_neighborFinset _ _).mp h)
 have hu3_not_T:((u+3:ℕ):ZMod n)∉T:=by
  intro h;have hcast:((u+3:ℕ):ZMod n)=((u+1:ℕ):ZMod n)+2:=by push_cast;ring
  exact d50 (by omega) hcyc hno 0 ((u+1:ℕ):ZMod n) h0u1
   (by simpa[hcast] using (G.mem_neighborFinset _ _).mp h)
 set Good:=T.filter (fun v=>v+1∉T/\v+2∈T);set GoodL:=Good.filter (fun v=>4<=v.val/\v.val<=u-2);set GoodR:=Good.filter (fun v=>u+4<=v.val/\v.val<=n-4);set Good2:Finset (ZMod n):=if (2:ZMod n)∈Good then {(2:ZMod n)} else ∅
 have hGood_sub:Good⊆GoodL∪GoodR∪{(0:ZMod n)}∪Good2:=by
  intro v hv;simp only[mem_union,mem_singleton,GoodL,GoodR,mem_filter];have hvT:v∈T:=(mem_filter.mp hv).1;have hv2T:v+2∈T:=(mem_filter.mp hv).2.2;have hvlt:v.val < n:=ZMod.val_lt v;by_cases hv0:v.val=0
  . left;right;rw[← zv v,hv0,Nat.cast_zero]
  by_cases hv1:v.val=1
  . exfalso;exact h1_not_T (by rw[← zv v,hv1,Nat.cast_one] at hvT;exact hvT)
  by_cases hv2:v.val=2
  .
   right;have hveq:v=(2:ZMod n):=by rw[← zv v,hv2];norm_num
   dsimp only [Good2];rw[if_pos (hveq ▸ hv),mem_singleton];exact hveq
  by_cases hv3:v.val=3
  . exfalso;exact h3_not_T (by rw[← hv3,zv];exact hvT)
  by_cases hvle:v.val<=u-2
  . left;left;left;exact ⟨hv,by omega,hvle⟩
  by_cases hvum1:v.val=u-1
  .
   exfalso;apply hu1_not_T
   have:v+2=((u+1:ℕ):ZMod n):=by
     rw[← zv v,hvum1];have h:u-1+2=u+1:=by omega
     rw[← h];push_cast;ring
   rwa[← this]
  by_cases hvu:v.val=u
  .
   exfalso;apply hu2_not_T
   have:v+2=((u+2:ℕ):ZMod n):=by rw[← zv v,hvu];push_cast;ring
   rwa[← this]
  by_cases hvu1:v.val=u+1
  . exfalso;exact hu1_not_T (by rw[← hvu1,zv];exact hvT)
  by_cases hvu2:v.val=u+2
  . exfalso;exact hu2_not_T (by rw[← hvu2,zv];exact hvT)
  by_cases hvu3:v.val=u+3
  . exfalso;exact hu3_not_T (by rw[← hvu3,zv];exact hvT)
  by_cases hvn3:v.val=n-3
  .
   exfalso;apply hn1_not_T
   have:v+2=((n-1:ℕ):ZMod n):=by
     rw[← zv v,hvn3];have h:n-3+2=n-1:=by omega
     rw[← h];push_cast;ring
   rwa[← this]
  by_cases hvn2:v.val=n-2
  . exfalso;exact hn2_not_T (by rw[← hvn2,zv];exact hvT)
  by_cases hvn1:v.val=n-1
  . exfalso;exact hn1_not_T (by rw[← hvn1,zv];exact hvT)
  . left;left;right;exact ⟨hv,by omega,by omega⟩
 have hGood2_card:Good2.card=if (2:ZMod n)∈Good then 1 else 0:=by dsimp[Good2];split_ifs <;> simp
 have hGood_card:Good.card<=GoodL.card+GoodR.card+1+
   (if (2:ZMod n)∈Good then 1 else 0):=by
  have h1:=card_le_card hGood_sub
  have h2:(GoodL∪GoodR∪{(0:ZMod n)}∪Good2).card<=
     GoodL.card+GoodR.card+({(0:ZMod n)}:Finset (ZMod n)).card+Good2.card:=by
   calc (GoodL∪GoodR∪{(0:ZMod n)}∪Good2).card
       <=(GoodL∪GoodR∪{(0:ZMod n)}).card+Good2.card:=card_union_le _ _
     _<=(GoodL∪GoodR).card+({(0:ZMod n)}:Finset (ZMod n)).card+Good2.card:=
        Nat.add_le_add_right (card_union_le _ _) _
     _<=GoodL.card+GoodR.card+({(0:ZMod n)}:Finset (ZMod n)).card+Good2.card:=
        Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
  simp only[card_singleton] at h2;omega
 set IL0:=GoodL;set IL1:=GoodL.image (·+1);set IR0:=GoodR.image (·+3);set IR1:=GoodR.image (·+4);set I3:Finset (ZMod n):=if (2:ZMod n)∈Good then {(3:ZMod n)} else ∅
 have hIL_disj:Disjoint IL0 IL1:=by
  rw[Finset.disjoint_left];intro x hx0 hx1;simp only[IL0,IL1,mem_image] at hx0 hx1;rcases hx1 with ⟨v,hv,rfl⟩
  exact (mem_filter.mp (mem_filter.mp hv).1).2.1
   (mem_filter.mp (mem_filter.mp hx0).1).1
 have hIR_disj:Disjoint IR0 IR1:=by
  rw[Finset.disjoint_left];intro x hx0 hx1;simp only[IR0,IR1,mem_image] at hx0 hx1;rcases hx0 with ⟨v,hv,rfl⟩;rcases hx1 with ⟨v',hv',heq⟩;have hvv':v=v'+1:=by linear_combination -heq
  exact (mem_filter.mp (mem_filter.mp hv').1).2.1
   (hvv' ▸ (mem_filter.mp (mem_filter.mp hv).1).1)
 have hIL_val:∀ x∈IL0∪IL1,4<=x.val/\x.val<=u-1:=by
  intro x hx;simp only[IL0,IL1,mem_union,mem_image,GoodL,mem_filter] at hx;rcases hx with ⟨_,hv1,hv2⟩|⟨v,⟨_,hv1,hv2⟩,rfl⟩
  . omega
  . rw[d70 (by omega) v (by omega)];omega
 have hIR_val:∀ x∈IR0∪IR1,(u+7<=x.val/\x.val<=n-1)\/x.val=0:=by
  intro x hx;simp only[IR0,IR1,mem_union,mem_image,GoodR,mem_filter] at hx;rcases hx with ⟨v,⟨_,hv1,hv2⟩,rfl⟩|⟨v,⟨_,hv1,hv2⟩,rfl⟩
  .
   left;have heq:v+3=((v.val+3:ℕ):ZMod n):=by push_cast;rw[zv]
   rw[heq,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)];omega
  .
   by_cases hvn4:v.val=n-4
   .
     right
     have heq:v+4=((n:ℕ):ZMod n):=by
       rw[← zv v,hvn4]
       have:n-4+4=n:=by omega
       rw[← this];push_cast;ring
     rw[heq,ZMod.natCast_self,ZMod.val_zero]
   .
     left;have heq:v+4=((v.val+4:ℕ):ZMod n):=by push_cast;rw[zv]
     rw[heq,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)];omega
 have hIL_disj_IR:Disjoint (IL0∪IL1) (IR0∪IR1):=by rw[Finset.disjoint_left];intro x hx1 hx2;have h1:=hIL_val x hx1;have h2:=hIR_val x hx2;omega
 have hI3_disj:Disjoint ((IL0∪IL1)∪(IR0∪IR1)) I3:=by
  rw[Finset.disjoint_right];intro x hx3 hxI;dsimp only [I3] at hx3;split_ifs at hx3 with h2g
  .
   simp only[mem_singleton] at hx3;subst hx3
   have h3v:(3:ZMod n).val=3:=by
     rw[show (3:ZMod n)=((3:ℕ):ZMod n) by norm_num,ZMod.val_natCast,
       Nat.mod_eq_of_lt (by omega)]
   rcases mem_union.mp hxI with hL|hR
   . have:=hIL_val 3 hL;rw[h3v] at this;omega
   . have:=hIR_val 3 hR;rw[h3v] at this;omega
  . simp at hx3
 have hIL_disj_N1:Disjoint (IL0∪IL1) N1:=by
  rw[Finset.disjoint_left];intro x hxI hxN1;simp only[N1,mem_image,SimpleGraph.mem_neighborFinset] at hxN1;rcases hxN1 with ⟨y,hy1,rfl⟩;simp only[IL0,IL1,mem_union,mem_image,GoodL,Good,mem_filter] at hxI;rcases hxI with ⟨⟨hvT,_,_⟩,hv1,hv2⟩|⟨v,⟨⟨hvT,_,_⟩,hv1,hv2⟩,heq⟩
  .
   have h1v:G.Adj (1:ZMod n) ((y+2).val:ZMod n):=by
     rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
   have hwy:G.Adj ((u+1:ℕ):ZMod n) (((y+2).val-2:ℕ):ZMod n):=by
     have hsub:(((y+2).val-2:ℕ):ZMod n)=y:=by
       have h1:(((y+2).val-2+2:ℕ):ZMod n)=((y+2).val:ZMod n):=by congr 1;omega
       push_cast at h1;rw[zv] at h1;linear_combination h1
     rw[hsub];exact hy1
   exact d48 (by omega) hcyc hno (by omega) (by omega) (by omega) (by omega) h0u h1v hwy
  .
   have h1v:G.Adj (1:ZMod n) (v.val:ZMod n):=by
     rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
   have hwy:G.Adj (((u-1)+2:ℕ):ZMod n) ((v.val-1:ℕ):ZMod n):=by
     have hu1':((u-1+2:ℕ):ZMod n)=w1:=by dsimp[w1];congr 1;omega
     have hsub:((v.val-1:ℕ):ZMod n)=y:=by
       have h1:((v.val-1+1:ℕ):ZMod n)=(v.val:ZMod n):=by congr 1;omega
       push_cast at h1;rw[zv] at h1;linear_combination h1+heq
     rw[hu1',hsub];exact hy1
   exact d61 (by omega) hcyc hno (by omega) (by omega) (by omega) (by omega)
     h0um1 h1v hwy
 have hIL_disj_N2:Disjoint (IL0∪IL1) N2:=by
  rw[Finset.disjoint_left];intro x hxI hxN2;have hwx:G.Adj w2 x:=(G.mem_neighborFinset _ _).mp hxN2;simp only[IL0,IL1,mem_union,mem_image,GoodL,Good,mem_filter] at hxI;rcases hxI with ⟨⟨_,_,hv2T⟩,hv1,hv2⟩|⟨v,⟨⟨_,_,hv2T⟩,hv1,hv2⟩,rfl⟩
  .
   have hx2_val:(x+2).val=x.val+2:=d72 (by omega) x (by omega)
   have h1v:G.Adj (1:ZMod n) ((x+2).val:ZMod n):=by rw[zv];exact (G.mem_neighborFinset _ _).mp hv2T
   have hwx':G.Adj (((u+1)+1:ℕ):ZMod n) (((x+2).val-2:ℕ):ZMod n):=by rw[hx2_val,Nat.add_sub_cancel,zv];exact hwx
   exact d48 (by omega) hcyc hno (by omega) (by omega) (by omega) (by omega) h0u1 h1v hwx'
  .
   have hv2_val:(v+2).val=v.val+2:=d72 (by omega) v (by omega)
   have h1v:G.Adj (1:ZMod n) ((v+2).val:ZMod n):=by rw[zv];exact (G.mem_neighborFinset _ _).mp hv2T
   have hwx':G.Adj ((u+2:ℕ):ZMod n) (((v+2).val-1:ℕ):ZMod n):=by
     have hsub:(((v+2).val-1:ℕ):ZMod n)=v+1:=by
       rw[hv2_val];have:v.val+2-1=v.val+1:=by omega
       rw[this];push_cast;rw[zv]
     rw[hsub];exact hwx
   exact d61 (by omega) hcyc hno (by omega) (by omega) (by omega) (by omega)
     h0u h1v hwx'
 have hIR_disj_N1:Disjoint (IR0∪IR1) N1:=by
  rw[Finset.disjoint_left];intro x hxI hxN1;simp only[N1,mem_image,SimpleGraph.mem_neighborFinset] at hxN1;rcases hxN1 with ⟨y,hy1,rfl⟩;simp only[IR0,IR1,mem_union,mem_image,GoodR,Good,mem_filter] at hxI;rcases hxI with ⟨v,⟨⟨hvT,_,_⟩,hv1,hv2⟩,heq⟩|⟨v,⟨⟨hvT,_,_⟩,hv1,hv2⟩,heq⟩
  .
   have h1v:G.Adj (1:ZMod n) (v.val:ZMod n):=by
     rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
   have hwy:G.Adj (((u-1)+2:ℕ):ZMod n) ((v.val+1:ℕ):ZMod n):=by
     have hu1':((u-1+2:ℕ):ZMod n)=w1:=by dsimp[w1];congr 1;omega
     have hvy:((v.val+1:ℕ):ZMod n)=y:=by push_cast;rw[zv];linear_combination heq
     rw[hu1',hvy];exact hy1
   exact d62 (by omega) hcyc hno (by omega) (by omega) (by omega) (by omega)
     h0um1 h1v hwy
  .
   have h1v:G.Adj (1:ZMod n) (v.val:ZMod n):=by
     rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
   have hwy:G.Adj ((u+1:ℕ):ZMod n) ((v.val+2:ℕ):ZMod n):=by
     have hvy:((v.val+2:ℕ):ZMod n)=y:=by push_cast;rw[zv];linear_combination heq
     rw[hvy];exact hy1
   exact d49 (by omega) hcyc hno (by omega) (by omega) (by omega) (by omega) h0u h1v hwy
 have hIR_disj_N2:Disjoint (IR0∪IR1) N2:=by
  rw[Finset.disjoint_left];intro x hxI hxN2;have hwx:G.Adj w2 x:=(G.mem_neighborFinset _ _).mp hxN2;simp only[IR0,IR1,mem_union,mem_image,GoodR,Good,mem_filter] at hxI;rcases hxI with ⟨v,⟨⟨_,_,hv2T⟩,hv1,hv2⟩,rfl⟩|⟨v,⟨⟨_,_,hv2T⟩,hv1,hv2⟩,rfl⟩
  .
   have hv2_val:(v+2).val=v.val+2:=d72 (by omega) v (by omega)
   have h1v:G.Adj (1:ZMod n) ((v+2).val:ZMod n):=by rw[zv];exact (G.mem_neighborFinset _ _).mp hv2T
   have hwx':G.Adj ((u+2:ℕ):ZMod n) (((v+2).val+1:ℕ):ZMod n):=by
     have hsub:(((v+2).val+1:ℕ):ZMod n)=v+3:=by rw[hv2_val];push_cast;rw[zv];ring
     rw[hsub];exact hwx
   exact d62 (by omega) hcyc hno (by omega) (by omega) (by omega) (by omega)
     h0u h1v hwx'
  .
   have hv2_val:(v+2).val=v.val+2:=d72 (by omega) v (by omega)
   have h1v:G.Adj (1:ZMod n) ((v+2).val:ZMod n):=by rw[zv];exact (G.mem_neighborFinset _ _).mp hv2T
   have hwx':G.Adj (((u+1)+1:ℕ):ZMod n) (((v+2).val+2:ℕ):ZMod n):=by
     have hsub:(((v+2).val+2:ℕ):ZMod n)=v+4:=by rw[hv2_val];push_cast;rw[zv];ring
     rw[hsub];exact hwx
   exact d49 (by omega) hcyc hno (by omega) (by omega) (by omega) (by omega)
     h0u1 h1v hwx'
 have hI3_disj_N1:Disjoint I3 N1:=by
  rw[Finset.disjoint_left];intro x hx3 hxN1;dsimp only [I3] at hx3;split_ifs at hx3 with h2g
  .
   simp only[mem_singleton] at hx3;subst hx3;simp only[N1,mem_image,SimpleGraph.mem_neighborFinset] at hxN1;rcases hxN1 with ⟨y,hy1,hy2⟩;have hy_eq:y=1:=by linear_combination hy2
   exact hu1_not_T ((G.mem_neighborFinset _ _).mpr (hy_eq ▸ hy1).symm)
  . simp at hx3
 have hI3_disj_N2:Disjoint I3 N2:=by
  rw[Finset.disjoint_left];intro x hx3 hxN2;dsimp only [I3] at hx3;split_ifs at hx3 with h2g
  .
   simp only[mem_singleton] at hx3;subst hx3
   have h4T:((4:ℕ):ZMod n)∈T:=by
     have h:=(mem_filter.mp h2g).2.2;have h22:(2:ZMod n)+2=((4:ℕ):ZMod n):=by norm_num
     rwa[← h22]
   have h14:G.Adj (1:ZMod n) ((4:ℕ):ZMod n):=(G.mem_neighborFinset _ _).mp h4T
   have hw3:G.Adj ((u+2:ℕ):ZMod n) ((4-1:ℕ):ZMod n):=by
     have h3:((4-1:ℕ):ZMod n)=3:=by norm_num
     rw[h3];exact (G.mem_neighborFinset _ _).mp hxN2
   exact d61 (by omega) hcyc hno (by omega) (by omega) (by omega) hu_lo
     h0u h14 hw3
  . simp at hx3
 set I:=((IL0∪IL1)∪(IR0∪IR1))∪I3
 have hI3_card:I3.card=if (2:ZMod n)∈Good then 1 else 0:=by dsimp[I3];split_ifs <;> simp
 have hI_card:I.card=2*GoodL.card+2*GoodR.card+
   (if (2:ZMod n)∈Good then 1 else 0):=by
  rw[card_union_of_disjoint hI3_disj,card_union_of_disjoint hIL_disj_IR,
   card_union_of_disjoint hIL_disj,card_union_of_disjoint hIR_disj,hI3_card]
  have h0:IL0.card=GoodL.card:=rfl
  have h1:IL1.card=GoodL.card:=
   card_image_of_injective _ (fun a b h=>by linear_combination h)
  have h2:IR0.card=GoodR.card:=
   card_image_of_injective _ (fun a b h=>by linear_combination h)
  have h3:IR1.card=GoodR.card:=
   card_image_of_injective _ (fun a b h=>by linear_combination h)
  omega
 have hI_disj_N:Disjoint I (N1∪N2):=
  disjoint_union_left.mpr
   ⟨disjoint_union_left.mpr
     ⟨disjoint_union_right.mpr ⟨hIL_disj_N1,hIL_disj_N2⟩,
      disjoint_union_right.mpr ⟨hIR_disj_N1,hIR_disj_N2⟩⟩,
    disjoint_union_right.mpr ⟨hI3_disj_N1,hI3_disj_N2⟩⟩
 have hN1_card:N1.card=G.degree w1:=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have hN2_card:N2.card=G.degree w2:=G.card_neighborFinset_eq_degree w2;have hle:(I∪(N1∪N2)).card<=(univ:Finset (ZMod n)).card:=card_le_univ _
 rw[card_union_of_disjoint hI_disj_N,card_union_of_disjoint hN1_disj_N2,
  hI_card,hN1_card,hN2_card,card_univ,ZMod.card] at hle
 have h0:IL0.card=GoodL.card:=rfl;split_ifs at hGood_card hle <;> omega
private lemma d77 {n c:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hc_lo:4<=c) (hc_hi:c<=n-3)
  (h0c:G.Adj (0:ZMod n) (c:ZMod n))
  (h1c:G.Adj (1:ZMod n) (c:ZMod n)) :
  G.degree ((c+1:ℕ):ZMod n)+G.degree (1:ZMod n)+
   ((G.neighborFinset (0:ZMod n) \ G.neighborFinset (1:ZMod n)).filter
     (fun v=>3<=v.val/\v.val<=c)).card+
   (if 5<=c/\(5:ZMod n)∉G.neighborFinset (0:ZMod n)∪G.neighborFinset (1:ZMod n)
    then 1 else 0)+
   (if ((c+1:ℕ):ZMod n)∉G.neighborFinset (0:ZMod n)/\
      ((n-2:ℕ):ZMod n)∉G.neighborFinset (1:ZMod n)
    then 1 else 0)<=n:=by
 set S:=G.neighborFinset (0:ZMod n);set T:=G.neighborFinset (1:ZMod n);set w:ZMod n:=((c+1:ℕ):ZMod n);set Nw:=G.neighborFinset w
 have h0_in_T:(0:ZMod n)∈T:=(G.mem_neighborFinset _ _).mpr (by
  have h01:(0:ZMod n)+1=1:=by ring
  exact (h01 ▸ hcyc 0).symm)
 have h2_in_T:(2:ZMod n)∈T:=(G.mem_neighborFinset _ _).mpr (by
  have h12:(1:ZMod n)+1=2:=by ring
  exact h12 ▸ hcyc 1)
 have h1_not_T:(1:ZMod n)∉T:=fun h=>G.loopless.irrefl 1 ((G.mem_neighborFinset _ _).mp h)
 have hn1_not_T:((n-1:ℕ):ZMod n)∉T:=by
  intro h
  have h2:((n-1:ℕ):ZMod n)+2=1:=by linear_combination d25 (n:=n) (by omega)
  exact d47 (by omega) hcyc hno _ (by rw[h2];exact ((G.mem_neighborFinset _ _).mp h).symm)
 set U:=S∪T;set UL:=U.filter (fun v=>3<=v.val/\v.val<=c);set TR:=T.filter (fun v=>c+1<=v.val/\v.val<=n-2);set P1a:=UL.image (· - 2);set P1b:Finset (ZMod n):=if 5<=c/\(5:ZMod n)∉U then {(3:ZMod n)} else ∅;set P1:=P1a∪P1b;set P2:Finset (ZMod n):={((c-1:ℕ):ZMod n),w};set P3:=TR.image (·+2);set P4:Finset (ZMod n):=if w∉S/\((n-2:ℕ):ZMod n)∉T then {(0:ZMod n)} else ∅
 have hP1_val:∀ x∈P1,1<=x.val/\x.val<=c-2:=by
  intro x hx;simp only[P1,P1a,P1b,mem_union,mem_image,UL,mem_filter] at hx;rcases hx with ⟨v,⟨_,hv1,hv2⟩,rfl⟩|hx3
  . rw[d73 (by omega) v (by omega)];omega
  .
   split_ifs at hx3 with h5
   .
     simp only[mem_singleton] at hx3;rw[hx3]
     have h3v:(3:ZMod n).val=3:=by
      rw[show (3:ZMod n)=((3:ℕ):ZMod n) by norm_num,ZMod.val_natCast,
       Nat.mod_eq_of_lt (by omega)]
     omega
   . simp at hx3
 have hP3_val:∀ x∈P3,(c+3<=x.val/\x.val<=n-1)\/x.val=0:=by
  intro x hx;simp only[P3,mem_image,TR,mem_filter] at hx;rcases hx with ⟨v,⟨_,hv1,hv2⟩,rfl⟩;by_cases hvn2:v.val=n-2
  .
   right;have hv_eq:v=((n-2:ℕ):ZMod n):=by rw[← hvn2,zv]
   rw[hv_eq,d26 (by omega),ZMod.val_zero]
  . left;rw[d72 (by omega) v (by omega)];omega
 have hcm1_val:((c-1:ℕ):ZMod n).val=c-1:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
 have hw_val:w.val=c+1:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
 have hP1a_disj_P1b:Disjoint P1a P1b:=by
  rw[Finset.disjoint_left];intro x hx1 hx2;dsimp only [P1b] at hx2;split_ifs at hx2 with h5
  .
   simp only[mem_singleton] at hx2;simp only[P1a,mem_image,UL,mem_filter] at hx1;rcases hx1 with ⟨v,⟨hvU,_,_⟩,hveq⟩;have hv5:v=5:=by linear_combination hveq+hx2
   exact h5.2 (hv5 ▸ hvU)
  . simp at hx2
 have hP1_disj_P2:Disjoint P1 P2:=by
  rw[Finset.disjoint_left];intro x hx1 hx2;have h1:=hP1_val x hx1;simp only[P2,mem_insert,mem_singleton] at hx2;rcases hx2 with rfl|rfl
  . rw[hcm1_val] at h1;omega
  . rw[hw_val] at h1;omega
 have hP1_disj_P3:Disjoint P1 P3:=by rw[Finset.disjoint_left];intro x hx1 hx3;have h1:=hP1_val x hx1;have h3:=hP3_val x hx3;omega
 have hP2_disj_P3:Disjoint P2 P3:=by
  rw[Finset.disjoint_left];intro x hx2 hx3;have h3:=hP3_val x hx3;simp only[P2,mem_insert,mem_singleton] at hx2;rcases hx2 with rfl|rfl
  . rw[hcm1_val] at h3;omega
  . rw[hw_val] at h3;omega
 have hP4_disj:Disjoint (P1∪P2∪P3) P4:=by
  rw[Finset.disjoint_right];intro x hx4 hx123;dsimp only [P4] at hx4;split_ifs at hx4 with h4
  .
   simp only[mem_singleton] at hx4;subst hx4;simp only[mem_union] at hx123;rcases hx123 with (h1|h2)|h3
   . have:=hP1_val 0 h1;rw[ZMod.val_zero] at this;omega
   .
     simp only[P2,mem_insert,mem_singleton] at h2;rcases h2 with h|h
     . have:=congrArg ZMod.val h;rw[ZMod.val_zero,hcm1_val] at this;omega
     . have:=congrArg ZMod.val h;rw[ZMod.val_zero,hw_val] at this;omega
   .
     simp only[P3,mem_image,TR,mem_filter] at h3;rcases h3 with ⟨v,⟨hvT,_,_⟩,hv0⟩
     have hveq:v=((n-2:ℕ):ZMod n):=by linear_combination hv0-d26 (n:=n) (by omega)
     exact h4.2 (hveq ▸ hvT)
  . simp at hx4
 have hP1_disj_Nw:Disjoint P1 Nw:=by
  rw[Finset.disjoint_left];intro x hx1 hxNw;have hwx:G.Adj w x:=(G.mem_neighborFinset _ _).mp hxNw;simp only[P1,P1a,P1b,mem_union,mem_image,UL,U,mem_filter] at hx1;rcases hx1 with ⟨v,⟨hvU,hv1,hv2⟩,rfl⟩|hx3
  .
   have hwx':G.Adj ((c+1:ℕ):ZMod n) ((v.val-2:ℕ):ZMod n):=by
     have hsub:((v.val-2:ℕ):ZMod n)=v-2:=by
      have h1:((v.val-2+2:ℕ):ZMod n)=(v.val:ZMod n):=by congr 1;omega
      push_cast at h1;rw[zv] at h1;linear_combination h1
     rw[hsub];exact hwx
   rcases hvU with hvS|hvT
   .
     have h0v:G.Adj (0:ZMod n) (v.val:ZMod n):=by
      rw[zv];exact (G.mem_neighborFinset _ _).mp hvS
     exact d63 (by omega) hcyc hno hc_lo hc_hi hv1 hv2 h1c h0v hwx'
   .
     have h1v:G.Adj (1:ZMod n) (v.val:ZMod n):=by
      rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
     exact d48 (by omega) hcyc hno (by omega) (by omega) hv1 hv2 h0c h1v hwx'
  .
   split_ifs at hx3 with h5
   . simp only[mem_singleton] at hx3;rw[hx3] at hwx;exact d64 (by omega) hcyc hno hc_lo hc_hi h1c hwx
   . simp at hx3
 have hP2_disj_Nw:Disjoint P2 Nw:=by
  rw[Finset.disjoint_left];intro x hx2 hxNw;have hwx:G.Adj w x:=(G.mem_neighborFinset _ _).mp hxNw;simp only[P2,mem_insert,mem_singleton] at hx2;rcases hx2 with rfl|rfl
  .
   have hplus2:((c-1:ℕ):ZMod n)+2=w:=by
     dsimp[w];have:c-1+2=c+1:=by omega
     rw[← this];push_cast;ring
   exact d47 (by omega) hcyc hno _ (by rw[hplus2];exact hwx.symm)
  . exact G.loopless.irrefl w hwx
 have hP3_disj_Nw:Disjoint P3 Nw:=by
  rw[Finset.disjoint_left];intro x hx3 hxNw;have hwx:G.Adj w x:=(G.mem_neighborFinset _ _).mp hxNw;simp only[P3,mem_image,TR,mem_filter] at hx3;rcases hx3 with ⟨v,⟨hvT,hv1,hv2⟩,rfl⟩;by_cases hvc1:v.val=c+1
  .
   have hveq:v=w:=by dsimp[w];rw[← hvc1,zv]
   rw[hveq] at hwx;exact d47 (by omega) hcyc hno w hwx
  .
   have h1v:G.Adj (1:ZMod n) (v.val:ZMod n):=by
     rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
   have hwx':G.Adj ((c+1:ℕ):ZMod n) ((v.val+2:ℕ):ZMod n):=by rw[show ((v.val+2:ℕ):ZMod n)=v+2 by push_cast;rw[zv]];exact hwx
   exact d49 (by omega) hcyc hno (by omega) (by omega) (by omega) hv2 h0c h1v hwx'
 have hP4_disj_Nw:Disjoint P4 Nw:=by
  rw[Finset.disjoint_left];intro x hx4 hxNw;dsimp only [P4] at hx4;split_ifs at hx4 with h4
  . simp only[mem_singleton] at hx4;subst hx4;exact h4.1 ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hxNw).symm)
  . simp at hx4
 have hP2_card:P2.card=2:=by rw[card_pair];intro h;have:=congrArg ZMod.val h;rw[hcm1_val,hw_val] at this;omega
 have hP1a_card:P1a.card=UL.card:=
  card_image_of_injective _ (fun a b h=>by linear_combination h)
 have hP3_card:P3.card=TR.card:=
  card_image_of_injective _ (fun a b h=>by linear_combination h)
 have hUL_eq:UL.card=(T.filter (fun v=>3<=v.val/\v.val<=c)).card+
   ((S \ T).filter (fun v=>3<=v.val/\v.val<=c)).card:=by
  have heq:UL=T.filter (fun v=>3<=v.val/\v.val<=c)∪
     (S \ T).filter (fun v=>3<=v.val/\v.val<=c):=by
   ext v;simp only[UL,U,mem_union,mem_filter,mem_sdiff];tauto
  rw[heq,card_union_of_disjoint];rw[Finset.disjoint_left];intro v h1 h2;simp only[mem_filter,mem_sdiff] at h1 h2;exact h2.1.2 h1.1
 have hT_eq:T.card=2+(T.filter (fun v=>3<=v.val/\v.val<=c)).card+TR.card:=by
  have hsub:T={(0:ZMod n),(2:ZMod n)}∪
     (T.filter (fun v=>3<=v.val/\v.val<=c)∪TR):=by
   ext v;simp only[mem_union,mem_insert,mem_singleton,
     mem_filter,TR]
   constructor
   .
     intro hv;have hvlt:v.val < n:=ZMod.val_lt v;by_cases hv0:v.val=0
     . left;left;rw[← zv v,hv0,Nat.cast_zero]
     by_cases hv1:v.val=1
     . exfalso;exact h1_not_T (by rw[← zv v,hv1,Nat.cast_one] at hv;exact hv)
     by_cases hv2:v.val=2
     . left;right;rw[← zv v,hv2];norm_num
     by_cases hvn1:v.val=n-1
     . exfalso;exact hn1_not_T (by rw[← hvn1,zv];exact hv)
     by_cases hvle:v.val<=c
     . right;left;exact ⟨hv,by omega,hvle⟩
     . right;right;exact ⟨hv,by omega,by omega⟩
   .
     rintro ((rfl|rfl)|(⟨hv,_⟩|⟨hv,_⟩))
     . exact h0_in_T
     . exact h2_in_T
     . exact hv
     . exact hv
  have h2v:(2:ZMod n).val=2:=by
   rw[show (2:ZMod n)=((2:ℕ):ZMod n) by norm_num,ZMod.val_natCast,
     Nat.mod_eq_of_lt (by omega)]
  have h02:({(0:ZMod n),(2:ZMod n)}:Finset (ZMod n)).card=2:=by rw[card_pair];intro h;have:=congrArg ZMod.val h;rw[ZMod.val_zero,h2v] at this;omega
  have hd1:Disjoint (T.filter (fun v=>3<=v.val/\v.val<=c)) TR:=by rw[Finset.disjoint_left];intro v h1 h2;simp only[TR,mem_filter] at h1 h2;omega
  have hd2:Disjoint ({(0:ZMod n),(2:ZMod n)}:Finset (ZMod n))
     (T.filter (fun v=>3<=v.val/\v.val<=c)∪TR):=by
   rw[Finset.disjoint_left];intro v h1 h2;simp only[mem_insert,mem_singleton] at h1;simp only[mem_union,TR,mem_filter] at h2;rcases h1 with rfl|rfl
   . rw[ZMod.val_zero] at h2;omega
   . rw[h2v] at h2;omega
  conv_lhs=>rw[hsub]
  rw[card_union_of_disjoint hd2,card_union_of_disjoint hd1,h02];omega
 set F:=P1∪P2∪P3∪P4
 have hF_disj_Nw:Disjoint F Nw:=
  disjoint_union_left.mpr
   ⟨disjoint_union_left.mpr
     ⟨disjoint_union_left.mpr ⟨hP1_disj_Nw,hP2_disj_Nw⟩,hP3_disj_Nw⟩,hP4_disj_Nw⟩
 have hF_card:F.card=P1a.card+P1b.card+2+P3.card+P4.card:=by
  dsimp only [F]
  rw[card_union_of_disjoint hP4_disj,
   card_union_of_disjoint (disjoint_union_left.mpr ⟨hP1_disj_P3,hP2_disj_P3⟩),
   card_union_of_disjoint hP1_disj_P2,
   card_union_of_disjoint hP1a_disj_P1b,hP2_card]
 have hP1b_card:P1b.card=if 5<=c/\(5:ZMod n)∉U then 1 else 0:=by dsimp[P1b];split_ifs <;> simp
 have hP4_card:P4.card=if w∉S/\((n-2:ℕ):ZMod n)∉T then 1 else 0:=by dsimp[P4];split_ifs <;> simp
 have hle:(F∪Nw).card<=(univ:Finset (ZMod n)).card:=card_le_univ _
 rw[card_union_of_disjoint hF_disj_Nw,hF_card,hP1a_card,hP3_card,hP1b_card,hP4_card,
  G.card_neighborFinset_eq_degree,card_univ,ZMod.card] at hle
 have hdegT:T.card=G.degree (1:ZMod n):=G.card_neighborFinset_eq_degree 1;omega
private lemma d78 {n c:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hc_lo:4<=c) (hc_hi:c<=n-3)
  (h0c:G.Adj (0:ZMod n) (c:ZMod n))
  (h1c:G.Adj (1:ZMod n) (c:ZMod n)) :
  G.degree ((c+2:ℕ):ZMod n)+G.degree (1:ZMod n)+
   ((G.neighborFinset (0:ZMod n) \ G.neighborFinset (1:ZMod n)).filter
    (fun v=>3<=v.val/\v.val<=c)).card+1+
   (if ((c+2:ℕ):ZMod n)∈G.neighborFinset (0:ZMod n) then 0 else 1)<=
   n+(if ((c+1:ℕ):ZMod n)∈G.neighborFinset (1:ZMod n) then 1 else 0):=by
 set S:=G.neighborFinset (0:ZMod n);set T:=G.neighborFinset (1:ZMod n);set w:ZMod n:=((c+2:ℕ):ZMod n);set Nw:=G.neighborFinset w;have hw_eq:w=(c:ZMod n)+2:=by dsimp[w];push_cast;ring
 have h0_in_T:(0:ZMod n)∈T:=(G.mem_neighborFinset _ _).mpr (by
  have h01:(0:ZMod n)+1=1:=by ring
  exact (h01 ▸ hcyc 0).symm)
 have h2_in_T:(2:ZMod n)∈T:=(G.mem_neighborFinset _ _).mpr (by
  have h12:(1:ZMod n)+1=2:=by ring
  exact h12 ▸ hcyc 1)
 have h1_not_T:(1:ZMod n)∉T:=fun h=>G.loopless.irrefl 1 ((G.mem_neighborFinset _ _).mp h)
 have hn1_not_T:((n-1:ℕ):ZMod n)∉T:=by
  intro h
  have h2:((n-1:ℕ):ZMod n)+2=1:=by linear_combination d25 (n:=n) (by omega)
  exact d47 (by omega) hcyc hno _ (by rw[h2];exact ((G.mem_neighborFinset _ _).mp h).symm)
 have hc2_not_T:w∉T:=by
  intro h
  exact d50 (by omega) hcyc hno 0 (c:ZMod n) h0c
   (by simpa[hw_eq] using (G.mem_neighborFinset _ _).mp h)
 set U:=S∪T;set UL:=U.filter (fun v=>2<=v.val/\v.val<=c);set TR:=T.filter (fun v=>c+3<=v.val/\v.val<=n-2);set P1:=UL.image (· - 1);set P2:Finset (ZMod n):={(c:ZMod n),w};set P3:=TR.image (·+1);set P4:Finset (ZMod n):=if w∈S then ∅ else {(0:ZMod n)}
 have hP1_val:∀ x∈P1,1<=x.val/\x.val<=c-1:=by intro x hx;simp only[P1,mem_image,UL,mem_filter] at hx;rcases hx with ⟨v,⟨_,hv1,hv2⟩,rfl⟩;rw[d71 (by omega) v (by omega)];omega
 have hP3_val:∀ x∈P3,c+4<=x.val/\x.val<=n-1:=by intro x hx;simp only[P3,mem_image,TR,mem_filter] at hx;rcases hx with ⟨v,⟨_,hv1,hv2⟩,rfl⟩;rw[d70 (by omega) v (by omega)];omega
 have hc_val:(c:ZMod n).val=c:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
 have hw_val:w.val=c+2:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
 have hP2_card:P2.card=2:=by rw[card_pair];intro h;have:=congrArg ZMod.val h;rw[hc_val,hw_val] at this;omega
 have hP1_disj_P2:Disjoint P1 P2:=by
  rw[Finset.disjoint_left];intro x hx1 hx2;have h1:=hP1_val x hx1;simp only[P2,mem_insert,mem_singleton] at hx2;rcases hx2 with rfl|rfl
  . rw[hc_val] at h1;omega
  . rw[hw_val] at h1;omega
 have hP1_disj_P3:Disjoint P1 P3:=by rw[Finset.disjoint_left];intro x hx1 hx3;have h1:=hP1_val x hx1;have h3:=hP3_val x hx3;omega
 have hP2_disj_P3:Disjoint P2 P3:=by
  rw[Finset.disjoint_left];intro x hx2 hx3;have h3:=hP3_val x hx3;simp only[P2,mem_insert,mem_singleton] at hx2;rcases hx2 with rfl|rfl
  . rw[hc_val] at h3;omega
  . rw[hw_val] at h3;omega
 have hP4_disj:Disjoint (P1∪P2∪P3) P4:=by
  rw[Finset.disjoint_right];intro x hx4 hx123;dsimp only [P4] at hx4;split_ifs at hx4 with h4
  . simp at hx4
  .
   simp only[mem_singleton] at hx4;subst hx4;simp only[mem_union] at hx123;rcases hx123 with (h1|h2)|h3
   . have:=hP1_val 0 h1;rw[ZMod.val_zero] at this;omega
   .
    simp only[P2,mem_insert,mem_singleton] at h2;rcases h2 with h|h
    . have:=congrArg ZMod.val h;rw[ZMod.val_zero,hc_val] at this;omega
    . have:=congrArg ZMod.val h;rw[ZMod.val_zero,hw_val] at this;omega
   . have:=hP3_val 0 h3;rw[ZMod.val_zero] at this;omega
 have hP1_disj_Nw:Disjoint P1 Nw:=by
  rw[Finset.disjoint_left];intro x hx1 hxNw;have hwx:G.Adj w x:=(G.mem_neighborFinset _ _).mp hxNw;simp only[P1,mem_image,UL,U,mem_filter] at hx1;rcases hx1 with ⟨v,⟨hvU,hv1,hv2⟩,rfl⟩
  have hwx':G.Adj ((c+2:ℕ):ZMod n) ((v.val-1:ℕ):ZMod n):=by
   have hsub:((v.val-1:ℕ):ZMod n)=v-1:=by
    have h1:((v.val-1+1:ℕ):ZMod n)=(v.val:ZMod n):=by congr 1;omega
    push_cast at h1;rw[zv] at h1;linear_combination h1
   rw[hsub];exact hwx
  rcases mem_union.mp hvU with hvS|hvT
  .
   have hv_ne2:v.val≠2:=by
    intro h;have hv2':v=2:=by rw[← zv v,h];norm_num
    exact d46 (by omega) hcyc hno (hv2' ▸ (G.mem_neighborFinset _ _).mp hvS)
   have h0v:G.Adj (0:ZMod n) (v.val:ZMod n):=by rw[zv];exact (G.mem_neighborFinset _ _).mp hvS
   exact d65 (by omega) hcyc hno hc_lo hc_hi (by omega) hv2 h1c h0v hwx'
  .
   have h1v:G.Adj (1:ZMod n) (v.val:ZMod n):=by
    rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
   exact d61 (by omega) hcyc hno (by omega) hc_hi hv1 hv2 h0c h1v hwx'
 have hP2_disj_Nw:Disjoint P2 Nw:=by
  rw[Finset.disjoint_left];intro x hx2 hxNw;have hwx:G.Adj w x:=(G.mem_neighborFinset _ _).mp hxNw;simp only[P2,mem_insert,mem_singleton] at hx2;rcases hx2 with rfl|rfl
  . exact d47 (by omega) hcyc hno (c:ZMod n) (by rw[← hw_eq];exact hwx.symm)
  . exact G.loopless.irrefl w hwx
 have hP3_disj_Nw:Disjoint P3 Nw:=by
  rw[Finset.disjoint_left];intro x hx3 hxNw;have hwx:G.Adj w x:=(G.mem_neighborFinset _ _).mp hxNw;simp only[P3,mem_image,TR,mem_filter] at hx3;rcases hx3 with ⟨v,⟨hvT,hv1,hv2⟩,rfl⟩
  have h1v:G.Adj (1:ZMod n) (v.val:ZMod n):=by rw[zv];exact (G.mem_neighborFinset _ _).mp hvT
  have hwx':G.Adj ((c+2:ℕ):ZMod n) ((v.val+1:ℕ):ZMod n):=by rw[show ((v.val+1:ℕ):ZMod n)=v+1 by push_cast;rw[zv]];exact hwx
  exact d62 (by omega) hcyc hno (by omega) (by omega) hv1 hv2 h0c h1v hwx'
 have hP4_disj_Nw:Disjoint P4 Nw:=by
  rw[Finset.disjoint_left];intro x hx4 hxNw;dsimp only [P4] at hx4;split_ifs at hx4 with h4
  . simp at hx4
  . simp only[mem_singleton] at hx4;subst hx4;exact h4 ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hxNw).symm)
 have h2v:(2:ZMod n).val=2:=by
  rw[show (2:ZMod n)=((2:ℕ):ZMod n) by norm_num,ZMod.val_natCast,
   Nat.mod_eq_of_lt (by omega)]
 have hUL_eq:UL.card=1+(T.filter (fun v=>3<=v.val/\v.val<=c)).card+
   ((S \ T).filter (fun v=>3<=v.val/\v.val<=c)).card:=by
  have heq:UL=insert (2:ZMod n) (T.filter (fun v=>3<=v.val/\v.val<=c)∪
    (S \ T).filter (fun v=>3<=v.val/\v.val<=c)):=by
   ext v;simp only[UL,U,mem_insert,mem_union,mem_filter,
    mem_sdiff]
   constructor
   .
    intro ⟨hvU,hv1,hv2⟩;by_cases hv2':v.val=2
    . left;rw[← zv v,hv2'];norm_num
    .
      right;rcases hvU with hvS|hvT
      .
       by_cases hT:v∈T
       . left;exact ⟨hT,by omega,hv2⟩
       . right;exact ⟨⟨hvS,hT⟩,by omega,hv2⟩
      . left;exact ⟨hvT,by omega,hv2⟩
   .
    rintro (rfl|(⟨hT,h1,h2⟩|⟨⟨hS,_⟩,h1,h2⟩))
    . exact ⟨Or.inr h2_in_T,by rw[h2v],by rw[h2v];omega⟩
    . exact ⟨Or.inr hT,by omega,h2⟩
    . exact ⟨Or.inl hS,by omega,h2⟩
  have h2_not:(2:ZMod n)∉T.filter (fun v=>3<=v.val/\v.val<=c)∪
    (S \ T).filter (fun v=>3<=v.val/\v.val<=c):=by
   simp only[mem_union,mem_filter,h2v];omega
  have hd:Disjoint (T.filter (fun v=>3<=v.val/\v.val<=c))
    ((S \ T).filter (fun v=>3<=v.val/\v.val<=c)):=by
   rw[Finset.disjoint_left];intro v h1 h2;simp only[mem_filter,mem_sdiff] at h1 h2;exact h2.1.2 h1.1
  rw[heq,card_insert_of_notMem h2_not,card_union_of_disjoint hd];omega
 have hT_eq:T.card=2+(T.filter (fun v=>3<=v.val/\v.val<=c)).card+
   (if ((c+1:ℕ):ZMod n)∈T then 1 else 0)+TR.card:=by
  have hc1_val:((c+1:ℕ):ZMod n).val=c+1:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have hsub:T={(0:ZMod n),(2:ZMod n)}∪
    ((T.filter (fun v=>3<=v.val/\v.val<=c)∪TR)∪
     (if ((c+1:ℕ):ZMod n)∈T then {((c+1:ℕ):ZMod n)} else ∅)):=by
   ext v;simp only[mem_union,mem_insert,mem_singleton,
    mem_filter,TR]
   constructor
   .
    intro hv;have hvlt:v.val < n:=ZMod.val_lt v;by_cases hv0:v.val=0
    . left;left;rw[← zv v,hv0,Nat.cast_zero]
    by_cases hv1:v.val=1
    . exfalso;exact h1_not_T (by rw[← zv v,hv1,Nat.cast_one] at hv;exact hv)
    by_cases hv2:v.val=2
    . left;right;rw[← zv v,hv2];norm_num
    by_cases hvn1:v.val=n-1
    . exfalso;exact hn1_not_T (by rw[← hvn1,zv];exact hv)
    by_cases hvle:v.val<=c
    . right;left;left;exact ⟨hv,by omega,hvle⟩
    by_cases hvc1:v.val=c+1
    .
      right;right;have hveq:v=((c+1:ℕ):ZMod n):=by rw[← hvc1,zv]
      rw[hveq] at hv ⊢;rw[if_pos hv,mem_singleton]
    by_cases hvc2:v.val=c+2
    . exfalso;exact hc2_not_T (by dsimp[w];rw[← hvc2,zv];exact hv)
    . right;left;right;exact ⟨hv,by omega,by omega⟩
   .
    rintro ((rfl|rfl)|((⟨hv,_⟩|⟨hv,_⟩)|hc1))
    . exact h0_in_T
    . exact h2_in_T
    . exact hv
    . exact hv
    .
      split_ifs at hc1 with h
      . simp only[mem_singleton] at hc1;rwa[hc1]
      . simp at hc1
  have h02:({(0:ZMod n),(2:ZMod n)}:Finset (ZMod n)).card=2:=by rw[card_pair];intro h;have:=congrArg ZMod.val h;rw[ZMod.val_zero,h2v] at this;omega
  have hd1:Disjoint (T.filter (fun v=>3<=v.val/\v.val<=c)) TR:=by rw[Finset.disjoint_left];intro v h1 h2;simp only[TR,mem_filter] at h1 h2;omega
  have hd2:Disjoint (T.filter (fun v=>3<=v.val/\v.val<=c)∪TR)
    (if ((c+1:ℕ):ZMod n)∈T then {((c+1:ℕ):ZMod n)} else ∅):=by
   split_ifs with h
   . rw[disjoint_singleton_right];simp only[mem_union,TR,mem_filter,hc1_val];omega
   . exact disjoint_empty_right _
  have hd3:Disjoint ({(0:ZMod n),(2:ZMod n)}:Finset (ZMod n))
    ((T.filter (fun v=>3<=v.val/\v.val<=c)∪TR)∪
     (if ((c+1:ℕ):ZMod n)∈T then {((c+1:ℕ):ZMod n)} else ∅)):=by
   rw[Finset.disjoint_left];intro v h1 h2;simp only[mem_insert,mem_singleton] at h1;simp only[mem_union,TR,mem_filter] at h2;rcases h2 with (h2|h2)|h2
   .
    rcases h1 with rfl|rfl
    . rw[ZMod.val_zero] at h2;omega
    . rw[h2v] at h2;omega
   .
    rcases h1 with rfl|rfl
    . rw[ZMod.val_zero] at h2;omega
    . rw[h2v] at h2;omega
   .
    split_ifs at h2 with h
    .
      simp only[mem_singleton] at h2;rcases h1 with rfl|rfl
      . have:=congrArg ZMod.val h2;rw[ZMod.val_zero,hc1_val] at this;omega
      . have:=congrArg ZMod.val h2;rw[h2v,hc1_val] at this;omega
    . simp at h2
  conv_lhs=>rw[hsub]
  rw[card_union_of_disjoint hd3,card_union_of_disjoint hd2,
   card_union_of_disjoint hd1,h02]
  split_ifs <;> simp <;> omega
 set F:=P1∪P2∪P3∪P4
 have hF_disj_Nw:Disjoint F Nw:=
  disjoint_union_left.mpr
   ⟨disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨hP1_disj_Nw,hP2_disj_Nw⟩,hP3_disj_Nw⟩,hP4_disj_Nw⟩
 have hF_card:F.card=P1.card+2+P3.card+P4.card:=by
  dsimp only [F]
  rw[card_union_of_disjoint hP4_disj,
   card_union_of_disjoint (disjoint_union_left.mpr ⟨hP1_disj_P3,hP2_disj_P3⟩),
   card_union_of_disjoint hP1_disj_P2,hP2_card]
 have hP1_card:P1.card=UL.card:=
  card_image_of_injective _ (fun a b h=>by linear_combination h)
 have hP3_card:P3.card=TR.card:=
  card_image_of_injective _ (fun a b h=>by linear_combination h)
 have hP4_card:P4.card=if w∈S then 0 else 1:=by dsimp[P4];split_ifs <;> simp
 have hle:(F∪Nw).card<=(univ:Finset (ZMod n)).card:=card_le_univ _
 rw[card_union_of_disjoint hF_disj_Nw,hF_card,hP1_card,hP3_card,hP4_card,
  G.card_neighborFinset_eq_degree,card_univ,ZMod.card] at hle
 have hdegT:T.card=G.degree (1:ZMod n):=G.card_neighborFinset_eq_degree 1;omega
private lemma d79 {n a:ℕ} [NeZero n] (_ha_lo:2<=a) (ha_hi:a<=n) :
  (1:ZMod n)-(a:ZMod n)=((n+1-a:ℕ):ZMod n):=by
 have h:((n+1-a+a:ℕ):ZMod n)=((n+1:ℕ):ZMod n):=by congr 1;omega
 push_cast at h;rw[ZMod.natCast_self,zero_add] at h;linear_combination -h
private lemma d80 {n:ℕ} [NeZero n] (x:ZMod n) (hx:2<=x.val) :
  (1-x).val=n+1-x.val:=by
 have hlt:x.val < n:=ZMod.val_lt x
 conv_lhs=>rw[← zv x]
 rw[d79 hx (by omega),ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
private lemma d81 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:5<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths) :
  G.degree ((n-1:ℕ):ZMod n)+G.degree (0:ZMod n)+G.degree (1:ZMod n)<=
   n+((G.neighborFinset (0:ZMod n))∩
    ((G.neighborFinset (1:ZMod n)).image (·+1))).card:=by
 let _:DecidableRel (d40 G).Adj:=
  fun i j=>inferInstanceAs (Decidable (G.Adj (1-i) (1-j)))
 have hno':n-1∉(d40 G).cycleLengths:=by rw[d43 (d42 G)];exact hno
 have hres:=d58 hn (d45 hcyc) hno'
 have hdeg:∀ x:ZMod n,(d40 G).degree x=G.degree (1-x):=
  fun x=>((d42 G).degree_eq x).symm
 rw[hdeg 2,hdeg 0,hdeg 1] at hres
 have h12:(1:ZMod n)-2=((n-1:ℕ):ZMod n):=by simpa using d79 (n:=n) (a:=2) (by omega) (by omega)
 have h10:(1:ZMod n)-0=1:=by ring
 have h11:(1:ZMod n)-1=0:=by ring
 rw[h12,h10,h11] at hres
 have hcard:((d40 G).neighborFinset 0∩((d40 G).neighborFinset 1).image (·+1)).card=
   (G.neighborFinset 0∩(G.neighborFinset 1).image (·+1)).card:=by
  refine card_bij (fun x _=>2-x) ?_ ?_ ?_
  .
   intro x hx;simp only[mem_inter,mem_image,SimpleGraph.mem_neighborFinset] at hx ⊢;rcases hx with ⟨h0x,y,h1y,rfl⟩
   have h0:G.Adj 0 (2-(y+1)):=by
    show G.Adj 0 (2-(y+1))
    have hy:G.Adj (1-1) (1-y):=h1y;have e1:(1:ZMod n)-1=0:=by ring
    have e2:(1:ZMod n)-y=2-(y+1):=by ring
    rwa[e1,e2] at hy
   have h1:G.Adj 1 (1-(y+1)):=by have hx0:G.Adj (1-0) (1-(y+1)):=h0x;rwa[sub_zero] at hx0
   exact ⟨h0,1-(y+1),h1,by ring⟩
  . intro a _ b _ h;linear_combination -h
  .
   intro y hy;simp only[mem_inter,mem_image,SimpleGraph.mem_neighborFinset] at hy ⊢;rcases hy with ⟨h0y,z,h1z,rfl⟩;refine ⟨1-z,⟨?_,-z,?_,by ring⟩,by ring⟩
   . show G.Adj (1-0) (1-(1-z));simpa[sub_zero,sub_sub_cancel] using h1z
   . show G.Adj (1-1) (1-(-z));simpa[sub_self,sub_neg_eq_add,add_comm] using h0y
 omega
private lemma d82 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:6<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths) :
  G.degree ((n-1:ℕ):ZMod n)+G.degree (1:ZMod n)+
   (if G.Adj (1:ZMod n) ((n-3:ℕ):ZMod n) then 1 else 0)<=n:=by
 let _:DecidableRel (d40 G).Adj:=
  fun i j=>inferInstanceAs (Decidable (G.Adj (1-i) (1-j)))
 have hno':n-1∉(d40 G).cycleLengths:=by rw[d43 (d42 G)];exact hno
 have hres:=d59 hn (d45 hcyc) hno'
 have hdeg:∀ x:ZMod n,(d40 G).degree x=G.degree (1-x):=
  fun x=>((d42 G).degree_eq x).symm
 rw[hdeg 2,hdeg 0] at hres
 have h12:(1:ZMod n)-2=((n-1:ℕ):ZMod n):=by simpa using d79 (n:=n) (a:=2) (by omega) (by omega)
 have h14:(1:ZMod n)-4=((n-3:ℕ):ZMod n):=by simpa using d79 (n:=n) (a:=4) (by omega) (by omega)
 have hadj:(d40 G).Adj (0:ZMod n) (4:ZMod n)<->
   G.Adj (1:ZMod n) ((n-3:ℕ):ZMod n):=by
  show G.Adj (1-0) (1-4)<->_;rw[sub_zero,h14]
 rw[h12,sub_zero] at hres;by_cases h:G.Adj (1:ZMod n) ((n-3:ℕ):ZMod n)
 . simp only[h,↓reduceIte,hadj.mpr h] at hres ⊢;exact hres
 . simp only[h,↓reduceIte,mt hadj.mp h] at hres ⊢;exact hres
private lemma d83 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:6<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths) :
  G.degree (3:ZMod n)+G.degree (1:ZMod n)+
   (if G.Adj (0:ZMod n) (3:ZMod n) then 0 else 1)<=n:=by
 let _:DecidableRel (d40 G).Adj:=
  fun i j=>inferInstanceAs (Decidable (G.Adj (1-i) (1-j)))
 have hno':n-1∉(d40 G).cycleLengths:=by rw[d43 (d42 G)];exact hno
 have hres:=d60 hn (d45 hcyc) hno'
 have hdeg:∀ x:ZMod n,(d40 G).degree x=G.degree (1-x):=
  fun x=>((d42 G).degree_eq x).symm
 rw[hdeg ((n-2:ℕ):ZMod n),hdeg 0] at hres
 have h1n2:(1:ZMod n)-((n-2:ℕ):ZMod n)=3:=by
  have h:=d79 (n:=n) (a:=n-2) (by omega) (by omega);have h3:n+1-(n-2)=3:=by omega
  rw[h3] at h;simpa using h
 have hadj:(d40 G).Adj (1:ZMod n) ((n-2:ℕ):ZMod n)<->
   G.Adj (0:ZMod n) (3:ZMod n):=by
  show G.Adj (1-1) (1-((n-2:ℕ):ZMod n))<->_;rw[sub_self,h1n2]
 rw[h1n2,sub_zero] at hres;by_cases h:G.Adj (0:ZMod n) (3:ZMod n)
 . simp only[h,↓reduceIte,hadj.mpr h] at hres ⊢;exact hres
 . simp only[h,↓reduceIte,mt hadj.mp h] at hres ⊢;exact hres
private lemma d84 {n v:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hv_lo:4<=v) (hv_hi:v<=n-3)
  (h1v:G.Adj (1:ZMod n) (v:ZMod n))
  (h1v1:G.Adj (1:ZMod n) ((v+1:ℕ):ZMod n)) :
  G.degree ((v-1:ℕ):ZMod n)+G.degree (0:ZMod n)+
   ((G.neighborFinset (0:ZMod n)).filter
    (fun x=>x+1∉G.neighborFinset (0:ZMod n))).card<=
   n+(if G.Adj (1:ZMod n) ((v+2:ℕ):ZMod n) then 0 else 1):=by
 let _:DecidableRel (d40 G).Adj:=
  fun i j=>inferInstanceAs (Decidable (G.Adj (1-i) (1-j)))
 have hno':n-1∉(d40 G).cycleLengths:=by rw[d43 (d42 G)];exact hno
 set u:=n-v
 have h1u:(1:ZMod n)-(u:ZMod n)=((v+1:ℕ):ZMod n):=by
  have h:=d79 (n:=n) (a:=u) (by omega) (by omega);have he:n+1-u=v+1:=by omega
  rwa[he] at h
 have h1u1:(1:ZMod n)-((u+1:ℕ):ZMod n)=(v:ZMod n):=by
  have h:=d79 (n:=n) (a:=u+1) (by omega) (by omega);have he:n+1-(u+1)=v:=by omega
  rwa[he] at h
 have h1u2:(1:ZMod n)-((u+2:ℕ):ZMod n)=((v-1:ℕ):ZMod n):=by
  have h:=d79 (n:=n) (a:=u+2) (by omega) (by omega);have he:n+1-(u+2)=v-1:=by omega
  rwa[he] at h
 have h1um1:(1:ZMod n)-((u-1:ℕ):ZMod n)=((v+2:ℕ):ZMod n):=by
  have h:=d79 (n:=n) (a:=u-1) (by omega) (by omega);have he:n+1-(u-1)=v+2:=by omega
  rwa[he] at h
 have h0u':(d40 G).Adj (0:ZMod n) (u:ZMod n):=by
  show G.Adj (1-0) (1-(u:ZMod n));rw[sub_zero,h1u];exact h1v1
 have h0u1':(d40 G).Adj (0:ZMod n) ((u+1:ℕ):ZMod n):=by
  show G.Adj (1-0) (1-((u+1:ℕ):ZMod n));rw[sub_zero,h1u1];exact h1v
 have hres:=d74 hn (d45 hcyc) hno' (u:=u) (by omega) (by omega) h0u' h0u1'
 have hdeg:∀ x:ZMod n,(d40 G).degree x=G.degree (1-x):=
  fun x=>((d42 G).degree_eq x).symm
 rw[hdeg ((u+2:ℕ):ZMod n),hdeg 1,h1u2,sub_self] at hres
 have hq_eq:(((d40 G).neighborFinset 1).filter
   (fun x=>x+1∉(d40 G).neighborFinset 1)).card=
   ((G.neighborFinset 0).filter (fun x=>x+1∉G.neighborFinset 0)).card:=by
  rw[← d69 (G.neighborFinset 0)];refine card_bij (fun x _=>1-x) ?_ ?_ ?_
  .
   intro x hx;simp only[mem_filter,SimpleGraph.mem_neighborFinset] at hx ⊢;refine ⟨?_,?_⟩
   . have h:G.Adj (1-1) (1-x):=hx.1;rwa[sub_self] at h
   .
    intro h;apply hx.2;show G.Adj (1-1) (1-(x+1));have e:(1:ZMod n)-(x+1)=(1-x)-1:=by ring
    rw[sub_self,e];exact h
  . intro a _ b _ h;linear_combination -h
  .
   intro y hy;simp only[mem_filter,SimpleGraph.mem_neighborFinset] at hy ⊢;refine ⟨1-y,⟨?_,?_⟩,by ring⟩
   . show G.Adj (1-1) (1-(1-y));simpa[sub_self,sub_sub_cancel] using hy.1
   .
    intro h;apply hy.2;have h':G.Adj (1-1) (1-(1-y+1)):=h;have e:(1:ZMod n)-(1-y+1)=y-1:=by ring
    rwa[sub_self,e] at h'
 have hadj:(d40 G).Adj (0:ZMod n) ((u-1:ℕ):ZMod n)<->
   G.Adj (1:ZMod n) ((v+2:ℕ):ZMod n):=by
  show G.Adj (1-0) (1-((u-1:ℕ):ZMod n))<->_;rw[sub_zero,h1um1]
 rw[hq_eq] at hres;by_cases h:G.Adj (1:ZMod n) ((v+2:ℕ):ZMod n)
 . simp only[h,↓reduceIte,hadj.mpr h] at hres ⊢;exact hres
 . simp only[h,↓reduceIte,mt hadj.mp h] at hres ⊢;exact hres
private lemma d85 {n v:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hv_lo:4<=v) (hv_hi:v<=n-4)
  (h1v:G.Adj (1:ZMod n) (v:ZMod n))
  (h1v1:G.Adj (1:ZMod n) ((v+1:ℕ):ZMod n))
  (h1v2:G.Adj (1:ZMod n) ((v+2:ℕ):ZMod n)) :
  G.degree ((v-1:ℕ):ZMod n)+G.degree (v:ZMod n)+
   2*((G.neighborFinset (0:ZMod n)).filter
    (fun x=>x-1∉G.neighborFinset (0:ZMod n)/\
     x-2∈G.neighborFinset (0:ZMod n))).card<=n+3:=by
 let _:DecidableRel (d40 G).Adj:=
  fun i j=>inferInstanceAs (Decidable (G.Adj (1-i) (1-j)))
 have hno':n-1∉(d40 G).cycleLengths:=by rw[d43 (d42 G)];exact hno
 set u:=n-v
 have h1um1:(1:ZMod n)-((u-1:ℕ):ZMod n)=((v+2:ℕ):ZMod n):=by
  have h:=d79 (n:=n) (a:=u-1) (by omega) (by omega);have he:n+1-(u-1)=v+2:=by omega
  rwa[he] at h
 have h1u:(1:ZMod n)-(u:ZMod n)=((v+1:ℕ):ZMod n):=by
  have h:=d79 (n:=n) (a:=u) (by omega) (by omega);have he:n+1-u=v+1:=by omega
  rwa[he] at h
 have h1u1:(1:ZMod n)-((u+1:ℕ):ZMod n)=(v:ZMod n):=by
  have h:=d79 (n:=n) (a:=u+1) (by omega) (by omega);have he:n+1-(u+1)=v:=by omega
  rwa[he] at h
 have h1u2:(1:ZMod n)-((u+2:ℕ):ZMod n)=((v-1:ℕ):ZMod n):=by
  have h:=d79 (n:=n) (a:=u+2) (by omega) (by omega);have he:n+1-(u+2)=v-1:=by omega
  rwa[he] at h
 have h0um1':(d40 G).Adj 0 ((u-1:ℕ):ZMod n):=by
  show G.Adj (1-0) (1-((u-1:ℕ):ZMod n));rw[sub_zero,h1um1];exact h1v2
 have h0u':(d40 G).Adj 0 (u:ZMod n):=by
  show G.Adj (1-0) (1-(u:ZMod n));rw[sub_zero,h1u];exact h1v1
 have h0u1':(d40 G).Adj 0 ((u+1:ℕ):ZMod n):=by
  show G.Adj (1-0) (1-((u+1:ℕ):ZMod n));rw[sub_zero,h1u1];exact h1v
 have hres:=d76 hn (d45 hcyc) hno' (u:=u)
  (by omega) (by omega) h0um1' h0u' h0u1'
 have hdeg:∀ x:ZMod n,(d40 G).degree x=G.degree (1-x):=
  fun x=>((d42 G).degree_eq x).symm
 rw[hdeg ((u+1:ℕ):ZMod n),hdeg ((u+2:ℕ):ZMod n),h1u1,h1u2] at hres
 have hgood:(((d40 G).neighborFinset 1).filter
   (fun x=>x+1∉(d40 G).neighborFinset 1/\x+2∈(d40 G).neighborFinset 1)).card=
   ((G.neighborFinset 0).filter
    (fun x=>x-1∉G.neighborFinset 0/\x-2∈G.neighborFinset 0)).card:=by
  refine card_bij (fun x _=>1-x) ?_ ?_ ?_
  .
   intro x hx;simp only[mem_filter,SimpleGraph.mem_neighborFinset] at hx ⊢;refine ⟨?_,?_,?_⟩
   . have h:G.Adj (1-1) (1-x):=hx.1;rwa[sub_self] at h
   .
    intro h;apply hx.2.1;show G.Adj (1-1) (1-(x+1));have e:(1:ZMod n)-(x+1)=(1-x)-1:=by ring
    rw[sub_self,e];exact h
   .
    have h:G.Adj (1-1) (1-(x+2)):=hx.2.2;have e:(1:ZMod n)-(x+2)=(1-x)-2:=by ring
    rwa[sub_self,e] at h
  . intro a _ b _ h;linear_combination -h
  .
   intro y hy;simp only[mem_filter,SimpleGraph.mem_neighborFinset] at hy ⊢;refine ⟨1-y,⟨?_,?_,?_⟩,by ring⟩
   . show G.Adj (1-1) (1-(1-y));simpa[sub_self,sub_sub_cancel] using hy.1
   .
    intro h;apply hy.2.1;have h':G.Adj (1-1) (1-(1-y+1)):=h;have e:(1:ZMod n)-(1-y+1)=y-1:=by ring
    rwa[sub_self,e] at h'
   .
    show G.Adj (1-1) (1-(1-y+2))
    have e:(1:ZMod n)-(1-y+2)=y-2:=by ring
    rw[sub_self,e];exact hy.2.2
 omega
private lemma d86 {n c:ℕ} [NeZero n] (G:SimpleGraph (ZMod n))
  [DecidableRel G.Adj] [DecidableRel (d40 G).Adj]
  (hn:7<=n) (hc_lo:4<=c) (_hc_hi:c<=n-3) :
  (((d40 G).neighborFinset 0 \ (d40 G).neighborFinset 1).filter
   (fun v=>3<=v.val/\v.val<=n+1-c)).card=
   ((G.neighborFinset 1 \ G.neighborFinset 0).filter
    (fun v=>c<=v.val/\v.val<=n-2)).card:=by
 refine card_bij (fun x _=>1-x) ?_ ?_ ?_
 .
  intro x hx;simp only[mem_filter,mem_sdiff,SimpleGraph.mem_neighborFinset] at hx ⊢;have hval:=d80 x (by omega);have h0:G.Adj (1-0) (1-x):=hx.1.1;rw[sub_zero] at h0
  refine ⟨⟨h0,fun h=>hx.1.2 (by show G.Adj (1-1) (1-x);rwa[sub_self])⟩,
   by omega,by omega⟩
 . intro a _ b _ h;linear_combination -h
 .
  intro y hy;simp only[mem_filter,mem_sdiff,SimpleGraph.mem_neighborFinset] at hy ⊢;have hval:=d80 y (by omega);refine ⟨1-y,⟨⟨?_,?_⟩,by omega,by omega⟩,by ring⟩
  . show G.Adj (1-0) (1-(1-y));simpa[sub_zero,sub_sub_cancel] using hy.1.1
  . intro h;apply hy.1.2;have h':G.Adj (1-1) (1-(1-y)):=h;simpa[sub_self,sub_sub_cancel] using h'
private lemma d87 {n c:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hc_lo:4<=c) (hc_hi:c<=n-3)
  (h0c:G.Adj (0:ZMod n) (c:ZMod n)) (h1c:G.Adj (1:ZMod n) (c:ZMod n)) :
  G.degree ((c-1:ℕ):ZMod n)+G.degree (0:ZMod n)+
   ((G.neighborFinset (1:ZMod n) \ G.neighborFinset (0:ZMod n)).filter
    (fun v=>c<=v.val/\v.val<=n-2)).card+
   (if c<=n-4/\((n-4:ℕ):ZMod n)∉
     G.neighborFinset (0:ZMod n)∪G.neighborFinset (1:ZMod n) then 1 else 0)+
   (if ¬ G.Adj (1:ZMod n) ((c-1:ℕ):ZMod n)/\
     ¬ G.Adj (0:ZMod n) (3:ZMod n) then 1 else 0)<=n:=by
 let _:DecidableRel (d40 G).Adj:=
  fun i j=>inferInstanceAs (Decidable (G.Adj (1-i) (1-j)))
 have hno':n-1∉(d40 G).cycleLengths:=by rw[d43 (d42 G)];exact hno
 set c':=n+1-c
 have h1c':(1:ZMod n)-(c':ZMod n)=(c:ZMod n):=by
  have h:=d79 (n:=n) (a:=c') (by omega) (by omega);have he:n+1-c'=c:=by omega
  rwa[he] at h
 have h1c1':(1:ZMod n)-((c'+1:ℕ):ZMod n)=((c-1:ℕ):ZMod n):=by
  have h:=d79 (n:=n) (a:=c'+1) (by omega) (by omega);have he:n+1-(c'+1)=c-1:=by omega
  rwa[he] at h
 have h0c':(d40 G).Adj 0 (c':ZMod n):=by
  show G.Adj (1-0) (1-(c':ZMod n));rw[sub_zero,h1c'];exact h1c
 have h1c_r:(d40 G).Adj 1 (c':ZMod n):=by
  show G.Adj (1-1) (1-(c':ZMod n));rw[sub_self,h1c'];exact h0c
 have hres:=d77 hn (d45 hcyc) hno' (c:=c')
  (by omega) (by omega) h0c' h1c_r
 have hdeg:∀ x:ZMod n,(d40 G).degree x=G.degree (1-x):=
  fun x=>((d42 G).degree_eq x).symm
 rw[hdeg ((c'+1:ℕ):ZMod n),hdeg 1,h1c1',sub_self] at hres
 have hsdiff:(((d40 G).neighborFinset 0 \ (d40 G).neighborFinset 1).filter
   (fun v=>3<=v.val/\v.val<=c')).card=
   ((G.neighborFinset 1 \ G.neighborFinset 0).filter
    (fun v=>c<=v.val/\v.val<=n-2)).card:=d86 G hn hc_lo hc_hi
 rw[hsdiff] at hres
 have h15:(1:ZMod n)-(5:ZMod n)=((n-4:ℕ):ZMod n):=by
  have h:=d79 (n:=n) (a:=5) (by omega) (by omega);have he:n+1-5=n-4:=by omega
  rw[he] at h;simpa using h
 have h1n2:(1:ZMod n)-((n-2:ℕ):ZMod n)=3:=by
  have h:=d79 (n:=n) (a:=n-2) (by omega) (by omega);have he:n+1-(n-2)=3:=by omega
  rw[he] at h;simpa using h
 have hiff1:(5<=c'/\(5:ZMod n)∉
   (d40 G).neighborFinset 0∪(d40 G).neighborFinset 1)<->
   (c<=n-4/\((n-4:ℕ):ZMod n)∉G.neighborFinset 0∪G.neighborFinset 1):=by
  constructor
  .
   rintro ⟨h5,hnot⟩
   refine ⟨by omega,fun hmem=>hnot ?_⟩;simp only[mem_union,SimpleGraph.mem_neighborFinset] at hmem ⊢;rcases hmem with h0|h1
   . right;show G.Adj (1-1) (1-(5:ZMod n));rw[sub_self,h15];exact h0
   . left;show G.Adj (1-0) (1-(5:ZMod n));rw[sub_zero,h15];exact h1
  .
   rintro ⟨hc4,hnot⟩
   refine ⟨by omega,fun hmem=>hnot ?_⟩;simp only[mem_union,SimpleGraph.mem_neighborFinset] at hmem ⊢;rcases hmem with h0|h1
   . right;have h:G.Adj (1-0) (1-(5:ZMod n)):=h0;rwa[sub_zero,h15] at h
   . left;have h:G.Adj (1-1) (1-(5:ZMod n)):=h1;rwa[sub_self,h15] at h
 have hiff2:(((c'+1:ℕ):ZMod n)∉(d40 G).neighborFinset 0/\
   ((n-2:ℕ):ZMod n)∉(d40 G).neighborFinset 1)<->
   (¬ G.Adj 1 ((c-1:ℕ):ZMod n)/\¬ G.Adj 0 (3:ZMod n)):=by
  simp only[SimpleGraph.mem_neighborFinset]
  have e1:(d40 G).Adj 0 ((c'+1:ℕ):ZMod n)<->G.Adj 1 ((c-1:ℕ):ZMod n):=by
   show G.Adj (1-0) (1-((c'+1:ℕ):ZMod n))<->_;rw[sub_zero,h1c1']
  have e2:(d40 G).Adj 1 ((n-2:ℕ):ZMod n)<->G.Adj 0 (3:ZMod n):=by
   show G.Adj (1-1) (1-((n-2:ℕ):ZMod n))<->_;rw[sub_self,h1n2]
  exact ⟨fun ⟨a,b⟩=>⟨mt e1.mpr a,mt e2.mpr b⟩,fun ⟨a,b⟩=>⟨mt e1.mp a,mt e2.mp b⟩⟩
 by_cases h1:c<=n-4/\((n-4:ℕ):ZMod n)∉G.neighborFinset 0∪G.neighborFinset 1 <;>
  by_cases h2:¬ G.Adj 1 ((c-1:ℕ):ZMod n)/\¬ G.Adj 0 (3:ZMod n)
 . rw[if_pos (hiff1.mpr h1),if_pos (hiff2.mpr h2)] at hres;rw[if_pos h1,if_pos h2];exact hres
 . rw[if_pos (hiff1.mpr h1),if_neg (mt hiff2.mp h2)] at hres;rw[if_pos h1,if_neg h2];exact hres
 . rw[if_neg (mt hiff1.mp h1),if_pos (hiff2.mpr h2)] at hres;rw[if_neg h1,if_pos h2];exact hres
 . rw[if_neg (mt hiff1.mp h1),if_neg (mt hiff2.mp h2)] at hres;rw[if_neg h1,if_neg h2];exact hres
private lemma d88 {n c:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hc_lo:4<=c) (hc_hi:c<=n-3)
  (h0c:G.Adj (0:ZMod n) (c:ZMod n)) (h1c:G.Adj (1:ZMod n) (c:ZMod n)) :
  G.degree ((c-2:ℕ):ZMod n)+G.degree (0:ZMod n)+
   ((G.neighborFinset (1:ZMod n) \ G.neighborFinset (0:ZMod n)).filter
    (fun v=>c<=v.val/\v.val<=n-2)).card+1+
   (if G.Adj (1:ZMod n) ((c-2:ℕ):ZMod n) then 0 else 1)<=
   n+(if G.Adj (0:ZMod n) ((c-1:ℕ):ZMod n) then 1 else 0):=by
 let _:DecidableRel (d40 G).Adj:=
  fun i j=>inferInstanceAs (Decidable (G.Adj (1-i) (1-j)))
 have hno':n-1∉(d40 G).cycleLengths:=by rw[d43 (d42 G)];exact hno
 set c':=n+1-c
 have h1c':(1:ZMod n)-(c':ZMod n)=(c:ZMod n):=by
  have h:=d79 (n:=n) (a:=c') (by omega) (by omega);have he:n+1-c'=c:=by omega
  rwa[he] at h
 have h1c1':(1:ZMod n)-((c'+1:ℕ):ZMod n)=((c-1:ℕ):ZMod n):=by
  have h:=d79 (n:=n) (a:=c'+1) (by omega) (by omega);have he:n+1-(c'+1)=c-1:=by omega
  rwa[he] at h
 have h1c2':(1:ZMod n)-((c'+2:ℕ):ZMod n)=((c-2:ℕ):ZMod n):=by
  have h:=d79 (n:=n) (a:=c'+2) (by omega) (by omega);have he:n+1-(c'+2)=c-2:=by omega
  rwa[he] at h
 have h0c':(d40 G).Adj 0 (c':ZMod n):=by
  show G.Adj (1-0) (1-(c':ZMod n));rw[sub_zero,h1c'];exact h1c
 have h1c_r:(d40 G).Adj 1 (c':ZMod n):=by
  show G.Adj (1-1) (1-(c':ZMod n));rw[sub_self,h1c'];exact h0c
 have hres:=d78 hn (d45 hcyc) hno' (c:=c')
  (by omega) (by omega) h0c' h1c_r
 have hdeg:∀ x:ZMod n,(d40 G).degree x=G.degree (1-x):=
  fun x=>((d42 G).degree_eq x).symm
 rw[hdeg ((c'+2:ℕ):ZMod n),hdeg 1,h1c2',sub_self] at hres
 have hsdiff:(((d40 G).neighborFinset 0 \ (d40 G).neighborFinset 1).filter
   (fun v=>3<=v.val/\v.val<=c')).card=
   ((G.neighborFinset 1 \ G.neighborFinset 0).filter
    (fun v=>c<=v.val/\v.val<=n-2)).card:=d86 G hn hc_lo hc_hi
 rw[hsdiff] at hres
 have e1:((c'+2:ℕ):ZMod n)∈(d40 G).neighborFinset 0<->
   G.Adj 1 ((c-2:ℕ):ZMod n):=by
  rw[SimpleGraph.mem_neighborFinset]
  show G.Adj (1-0) (1-((c'+2:ℕ):ZMod n))<->_;rw[sub_zero,h1c2']
 have e2:((c'+1:ℕ):ZMod n)∈(d40 G).neighborFinset 1<->
   G.Adj 0 ((c-1:ℕ):ZMod n):=by
  rw[SimpleGraph.mem_neighborFinset]
  show G.Adj (1-1) (1-((c'+1:ℕ):ZMod n))<->_;rw[sub_self,h1c1']
 by_cases h1:G.Adj 1 ((c-2:ℕ):ZMod n) <;> by_cases h2:G.Adj 0 ((c-1:ℕ):ZMod n)
 . simp only[h1,h2,e1.mpr h1,e2.mpr h2,↓reduceIte] at hres ⊢;exact hres
 . simp only[h1,h2,e1.mpr h1,mt e2.mp h2,↓reduceIte] at hres ⊢;exact hres
 . simp only[h1,h2,mt e1.mp h1,e2.mpr h2,↓reduceIte] at hres ⊢;exact hres
 . simp only[h1,h2,mt e1.mp h1,mt e2.mp h2,↓reduceIte] at hres ⊢;exact hres
end CardBounds
section BaseAndEmptyB
private lemma d89 {V:Type*} {G:SimpleGraph V}
  (h3:3∈G.cycleLengths) :
  ∃ a b c:V,G.Adj a b/\G.Adj b c/\G.Adj c a:=by
 rcases h3 with ⟨u,p,_,hlen⟩;match p,hlen with
 | .cons h1 (.cons h2 (.cons h3 .nil)),_=>exact ⟨_,_,_,h1,h2,h3⟩
private lemma d90 {n:ℕ} [NeZero n] (G:SimpleGraph (ZMod n)) [DecidableRel G.Adj] :
  ∑ i:ZMod n,(G.degree i+G.degree (i+1))=4*G.edgeSet.ncard:=by
 rw[sum_add_distrib]
 have hshift:∑ i:ZMod n,G.degree (i+1)=∑ i:ZMod n,G.degree i:=
  Fintype.sum_equiv (Equiv.addRight (1:ZMod n)) _ _ (fun _=>rfl)
 rw[hshift,← two_mul,G.sum_degrees_eq_twice_card_edges]
 have hnc:G.edgeSet.ncard=G.edgeFinset.card:=by rw[← Set.ncard_coe_finset G.edgeFinset,SimpleGraph.coe_edgeFinset]
 omega
private lemma d91 {n M:ℕ} [NeZero n] (deg:ZMod n->ℕ)
  (hmax:∀ i:ZMod n,deg i+deg (i+1)<=M)
  (E:Finset (ZMod n)) (f:ZMod n->ℕ)
  (hf:∀ i∈E,deg i+deg (i+1)+f i<=M) :
  ∑ i:ZMod n,(deg i+deg (i+1))+∑ i∈E,f i<=n*M:=by
 have h1:∀ i:ZMod n,deg i+deg (i+1)+(if i∈E then f i else 0)<=M:=by
  intro i;split_ifs with hi
  . exact hf i hi
  . simpa using hmax i
 have h2:=sum_le_sum (s:=(univ:Finset (ZMod n))) (fun i _=>h1 i)
 rw[sum_add_distrib,sum_ite_mem,univ_inter,sum_const,
  card_univ,ZMod.card,smul_eq_mul] at h2
 exact h2
private lemma d92 {G:SimpleGraph (ZMod 5)} [DecidableRel G.Adj]
  (hcyc:∀ i:ZMod 5,G.Adj i (i+1)) (hno:4∉G.cycleLengths) :
  ∑ i:ZMod 5,(G.degree i+G.degree (i+1))<=20:=by
 have hall:∀ v:ZMod 5,G.degree v<=2:=by
  intro v
  have hsub:G.neighborFinset v⊆{v+1,v-1}:=by
   intro x hx;have hvx:G.Adj v x:=(G.mem_neighborFinset _ _).mp hx;have hlt:(x-v).val < 5:=ZMod.val_lt _
   have hne0:(x-v).val≠0:=by
    intro h;have hxv:x-v=0:=by rw[← zv (x-v),h,Nat.cast_zero]
    exact G.loopless.irrefl v ((show x=v by linear_combination hxv) ▸ hvx)
   have hne2:(x-v).val≠2:=by
    intro h;have hxv:x-v=2:=by rw[← zv (x-v),h];norm_num
    exact d47 (n:=5) (by omega) hcyc hno v
     ((show x=v+2 by linear_combination hxv) ▸ hvx)
   have hne3:(x-v).val≠3:=by
    intro h;have hxv:x-v=3:=by rw[← zv (x-v),h];norm_num
    have h5:(5:ZMod 5)=0:=by decide
    have hvx':G.Adj x (x+2):=by
     have:x+2=v:=by linear_combination hxv+h5
     rw[this];exact hvx.symm
    exact d47 (n:=5) (by omega) hcyc hno x hvx'
   have h14:(x-v).val=1\/(x-v).val=4:=by omega
   simp only[mem_insert,mem_singleton];rcases h14 with h|h
   .
    left;have hxv:x-v=1:=by rw[← zv (x-v),h];norm_num
    linear_combination hxv
   .
    right;have hxv:x-v=4:=by rw[← zv (x-v),h];norm_num
    have h5:(5:ZMod 5)=0:=by decide
    linear_combination hxv+h5
  rw[← G.card_neighborFinset_eq_degree];exact (card_le_card hsub).trans (card_le_two)
 have hsum:∑ i:ZMod 5,(G.degree i+G.degree (i+1))<=∑ _:ZMod 5,4:=
  sum_le_sum (fun i _=>by have:=hall i;have:=hall (i+1);omega)
 simpa using hsum
private lemma d93 {G:SimpleGraph (ZMod 6)}
  (hcyc:∀ i:ZMod 6,G.Adj i (i+1)) (hno:5∉G.cycleLengths)
  (h3:3∈G.cycleLengths):False:=by
 rcases d89 h3 with ⟨a,b,c,hab,hbc,hca⟩
 have no_same_par:∀ x y:ZMod 6,G.Adj x y->x.val % 2=y.val % 2->False:=by
  intro x y hxy hpar
  have hne:x.val≠y.val:=fun h=>G.loopless.irrefl x
   ((by rw[← zv x,← zv y,h]:x=y) ▸ hxy)
  have hxlt:x.val < 6:=ZMod.val_lt x;have hylt:y.val < 6:=ZMod.val_lt y;have h6:(6:ZMod 6)=0:=by decide
  have hcases:y.val=x.val+2\/x.val=y.val+2\/
    (x.val=0/\y.val=4)\/(x.val=4/\y.val=0)\/
    (x.val=1/\y.val=5)\/(x.val=5/\y.val=1):=by omega
  rcases hcases with h|h|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  .
   have hyx:y=x+2:=by
    rw[← zv x,← zv y,h];push_cast;ring
   exact d47 (n:=6) (by omega) hcyc hno x (hyx ▸ hxy)
  .
   have hxy':x=y+2:=by
    rw[← zv x,← zv y,h];push_cast;ring
   exact d47 (n:=6) (by omega) hcyc hno y (hxy' ▸ hxy.symm)
  .
   have hxy':x=y+2:=by
    rw[← zv x,← zv y,h1,h2];norm_num;linear_combination -h6
   exact d47 (n:=6) (by omega) hcyc hno y (hxy' ▸ hxy.symm)
  .
   have hyx:y=x+2:=by
    rw[← zv x,← zv y,h1,h2];norm_num;linear_combination -h6
   exact d47 (n:=6) (by omega) hcyc hno x (hyx ▸ hxy)
  .
   have hxy':x=y+2:=by
    rw[← zv x,← zv y,h1,h2];norm_num;linear_combination -h6
   exact d47 (n:=6) (by omega) hcyc hno y (hxy' ▸ hxy.symm)
  .
   have hyx:y=x+2:=by
    rw[← zv x,← zv y,h1,h2];norm_num;linear_combination -h6
   exact d47 (n:=6) (by omega) hcyc hno x (hyx ▸ hxy)
 by_cases h1:a.val % 2=b.val % 2
 . exact no_same_par a b hab h1
 .
  by_cases h2:b.val % 2=c.val % 2
  . exact no_same_par b c hbc h2
  . exact no_same_par c a hca (by omega)
private lemma d94 {n:ℕ} [NeZero n] (hn:7<=n) (deg:ZMod n->ℕ)
  (hmax:∀ i:ZMod n,deg i+deg (i+1)<=n-2) :
  ∑ i:ZMod n,(deg i+deg (i+1))<=(n-1) ^ 2+4:=by
 have h1:∑ i:ZMod n,(deg i+deg (i+1))<=n*(n-2):=by
  calc ∑ i:ZMod n,(deg i+deg (i+1))
    <=∑ _:ZMod n,(n-2):=sum_le_sum (fun i _=>hmax i)
   _=n*(n-2):=by rw[sum_const,card_univ,ZMod.card,smul_eq_mul]
 have h2:n*(n-2)<=(n-1) ^ 2+4:=by zify [show 1<=n by omega,show 2<=n by omega];nlinarith
 omega
private lemma d95 {n a b:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hS:∀ k < n,k % 2=1->G.Adj (0:ZMod n) (k:ZMod n))
  (hT:∀ k < n,k % 2=0->G.Adj (1:ZMod n) (k:ZMod n))
  (ha_lo:2<=a) (hab:a+4<=b) (hb_hi:b<=n-2)
  (ha_ev:a % 2=0) (hb_ev:b % 2=0)
  (hadj:G.Adj (a:ZMod n) (b:ZMod n)):False:=by
 refine arc4 (by omega) hcyc hno 0 0 true (a+2) (b-1) false 1 a true b (n-1) true (by omega) ?_ ?_ ?_ ?_
 . dsimp[arcL,arcH];simpa using hS (b-1) (by omega) (by omega)
 . dsimp[arcL,arcH];simpa using (hT (a+2) (by omega) (by omega)).symm
 . dsimp[arcL,arcH];exact hadj
 . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
private lemma d96 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (h3:3∈G.cycleLengths)
  (hM:G.degree (0:ZMod n)+G.degree (1:ZMod n)=n)
  (hB:G.neighborFinset (0:ZMod n)∩G.neighborFinset (1:ZMod n)=∅):False:=by
 set S:=G.neighborFinset (0:ZMod n);set T:=G.neighborFinset (1:ZMod n);set A:=S.image (·+1);set C:=T.image (· - 1)
 have hdisj:Disjoint A C:=by
  rw[Finset.disjoint_left];intro x hxA hxC;simp only[A,C,S,T,mem_image,SimpleGraph.mem_neighborFinset] at hxA hxC;rcases hxA with ⟨u,h0u,rfl⟩;rcases hxC with ⟨v,h1v,huv⟩;have hv:v=u+2:=by linear_combination huv
  exact d50 (by omega) hcyc hno 0 u h0u (by simpa[← hv] using h1v)
 have hA_card:A.card=G.degree 0:=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have hC_card:C.card=G.degree 1:=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have huniv:A∪C=univ:=eq_univ_of_card _ (by
  rw[card_union_of_disjoint hdisj,hA_card,hC_card,ZMod.card];omega)
 have hstep0:∀ x:ZMod n,x∈C->x+2∈C:=by
  intro x hx
  have hx1T:x+1∈T:=by
   simp only[C,mem_image] at hx;rcases hx with ⟨v,hv,heq⟩
   have:x+1=v:=by linear_combination -heq
   rwa[this]
  have hx1_notS:x+1∉S:=fun hS=>by
   have:x+1∈S∩T:=mem_inter.mpr ⟨hS,hx1T⟩
   rw[hB] at this;exact notMem_empty _ this
  have hx2_notA:x+2∉A:=by
   simp only[A,mem_image];rintro ⟨u,hu,heq⟩
   have:u=x+1:=by linear_combination heq
   exact hx1_notS (this ▸ hu)
  have hmem:x+2∈A∪C:=by rw[huniv];exact mem_univ _
  exact (mem_union.mp hmem).resolve_left hx2_notA
 have hstep1:∀ x:ZMod n,x∈A->x-2∈A:=by
  intro x hx
  have hx1S:x-1∈S:=by
   simp only[A,mem_image] at hx;rcases hx with ⟨u,hu,heq⟩
   have:x-1=u:=by linear_combination -heq
   rwa[this]
  have hx1_notT:x-1∉T:=fun hT=>by
   have:x-1∈S∩T:=mem_inter.mpr ⟨hx1S,hT⟩
   rw[hB] at this;exact notMem_empty _ this
  have hx2_notC:x-2∉C:=by
   simp only[C,mem_image];rintro ⟨v,hv,heq⟩
   have:v=x-1:=by linear_combination heq
   exact hx1_notT (this ▸ hv)
  have hmem:x-2∈A∪C:=by rw[huniv];exact mem_univ _
  exact (mem_union.mp hmem).resolve_right hx2_notC
 have h1C:(1:ZMod n)∈C:=by simp only[C,T,mem_image,SimpleGraph.mem_neighborFinset];exact ⟨2,by simpa[show (1:ZMod n)+1=2 by ring] using hcyc 1,by ring⟩
 have h0A:(0:ZMod n)∈A:=by simp only[A,S,mem_image,SimpleGraph.mem_neighborFinset];refine ⟨((n-1:ℕ):ZMod n),?_,d25 (by omega)⟩;have h:=hcyc ((n-1:ℕ):ZMod n);rw[d25 (by omega)] at h;exact h.symm
 have hoddC:∀ k:ℕ,k % 2=1->(k:ZMod n)∈C:=by
  intro k hk;obtain ⟨m,rfl⟩:∃ m,k=2*m+1:=⟨k / 2,by omega⟩;clear hk;induction m with
  | zero=>simpa using h1C
  | succ m ih=>
   have:((2*(m+1)+1:ℕ):ZMod n)=((2*m+1:ℕ):ZMod n)+2:=by push_cast;ring
   rw[this];exact hstep0 _ ih
 have hn_even:n % 2=0:=by by_contra hodd;have hnC:(n:ZMod n)∈C:=hoddC n (by omega);rw[ZMod.natCast_self] at hnC;exact Finset.disjoint_left.mp hdisj h0A hnC
 have hevenA:∀ k < n,k % 2=0->(k:ZMod n)∈A:=by
  intro k hk hke;by_contra hnotA
  have hkC:(k:ZMod n)∈C:=
   (mem_union.mp (by rw[huniv];exact mem_univ _)).resolve_left hnotA
  have hall:∀ m:ℕ,((k+2*m:ℕ):ZMod n)∈C:=by
   intro m;induction m with
   | zero=>simpa using hkC
   | succ m ih=>
    have:((k+2*(m+1):ℕ):ZMod n)=((k+2*m:ℕ):ZMod n)+2:=by push_cast;ring
    rw[this];exact hstep0 _ ih
  have h0C:(0:ZMod n)∈C:=by
   have h:=hall ((n-k) / 2);have heq:k+2*((n-k) / 2)=n:=by omega
   rw[heq,ZMod.natCast_self] at h;exact h
  exact Finset.disjoint_left.mp hdisj h0A h0C
 have hS_odd:∀ k < n,k % 2=1->G.Adj (0:ZMod n) (k:ZMod n):=by
  intro k hk hko
  have hA:((k+1:ℕ):ZMod n)∈A:=by
   by_cases hkn:k+1=n
   . rw[hkn,ZMod.natCast_self];exact h0A
   . exact hevenA (k+1) (by omega) (by omega)
  simp only[A,S,mem_image,SimpleGraph.mem_neighborFinset] at hA;rcases hA with ⟨u,h0u,heq⟩
  have:u=(k:ZMod n):=by push_cast at heq;linear_combination heq
  exact this ▸ h0u
 have hT_even:∀ k < n,k % 2=0->G.Adj (1:ZMod n) (k:ZMod n):=by
  intro k hk hke
  have hC:((if k=0 then n-1 else k-1:ℕ):ZMod n)∈C:=by
   split_ifs with hk0
   . exact hoddC (n-1) (by omega)
   . exact hoddC (k-1) (by omega)
  simp only[C,T,mem_image,SimpleGraph.mem_neighborFinset] at hC;rcases hC with ⟨v,h1v,heq⟩
  have hv:v=(k:ZMod n):=by
   split_ifs at heq with hk0
   . subst hk0;simp only[Nat.cast_zero];linear_combination heq+d25 (n:=n) (by omega)
   .
    have h1:((k-1+1:ℕ):ZMod n)=(k:ZMod n):=by congr 1;omega
    push_cast at h1;linear_combination heq+h1
  exact hv ▸ h1v
 have no_same_par:∀ x y:ZMod n,G.Adj x y->x.val % 2=y.val % 2->False:=by
  intro x y hxy hpar
  have hne:x.val≠y.val:=fun h=>G.loopless.irrefl x
   ((by rw[← zv x,← zv y,h]:x=y) ▸ hxy)
  have no_ev:∀ {G':SimpleGraph (ZMod n)},
    (∀ i:ZMod n,G'.Adj i (i+1))->n-1∉G'.cycleLengths->
    (∀ k < n,k % 2=1->G'.Adj 0 (k:ZMod n))->
    (∀ k < n,k % 2=0->G'.Adj 1 (k:ZMod n))->
    (∀ k < n,k % 2=0->¬ G'.Adj 0 (k:ZMod n))->
    ∀ u v:ZMod n,G'.Adj u v->u.val % 2=0->v.val % 2=0->u.val < v.val->False:=by
   intro G' hcyc' hno' hS' hT' hnotS' u v huv hu0 hv0 hlt;have hvlt:v.val < n:=ZMod.val_lt v
   have hu_ne0:u.val≠0:=by
    intro h;have hu':u=0:=by rw[← zv u,h,Nat.cast_zero]
    exact hnotS' v.val hvlt hv0 (by rw[zv];exact hu' ▸ huv)
   have hne2:v.val≠u.val+2:=by
    intro h
    have hv':v=u+2:=by rw[← zv u,← zv v,h];push_cast;ring
    exact d47 (by omega) hcyc' hno' u (hv' ▸ huv)
   have huv':G'.Adj (u.val:ZMod n) (v.val:ZMod n):=by rw[zv,zv];exact huv
   exact d95 hn hcyc' hno' hS' hT' (by omega) (by omega) (by omega) hu0 hv0 huv'
  have hnotS:∀ k < n,k % 2=0->¬ G.Adj 0 (k:ZMod n):=by
   intro k hk hke h0k
   have hA:((k+1:ℕ):ZMod n)∈A:=by simp only[A,S,mem_image,SimpleGraph.mem_neighborFinset];exact ⟨(k:ZMod n),h0k,by push_cast;ring⟩
   have hC:((k+1:ℕ):ZMod n)∈C:=hoddC (k+1) (by omega);exact Finset.disjoint_left.mp hdisj hA hC
  by_cases hev:x.val % 2=0
  .
   rcases Nat.lt_or_gt_of_ne hne with hlt|hgt
   . exact no_ev hcyc hno hS_odd hT_even hnotS x y hxy hev (by omega) hlt
   . exact no_ev hcyc hno hS_odd hT_even hnotS y x hxy.symm (by omega) hev hgt
  ·
   have hno':n-1∉(d40 G).cycleLengths:=by rw[d43 (d42 G)];exact hno
   have hS':∀ k < n,k % 2=1->(d40 G).Adj 0 (k:ZMod n):=by
    intro k hk hko
    show G.Adj (1-0) (1-(k:ZMod n));rw[sub_zero]
    by_cases hk1:k=1
    . subst hk1;simpa[sub_self] using hT_even 0 (by omega) (by omega)
    . rw[d79 (by omega) (by omega)];exact hT_even (n+1-k) (by omega) (by omega)
   have hT':∀ k < n,k % 2=0->(d40 G).Adj 1 (k:ZMod n):=by
    intro k hk hke
    show G.Adj (1-1) (1-(k:ZMod n));rw[sub_self]
    by_cases hk0:k=0
    . subst hk0;simpa[sub_zero] using hS_odd 1 (by omega) (by omega)
    . rw[d79 (by omega) (by omega)];exact hS_odd (n+1-k) (by omega) (by omega)
   have hnotS':∀ k < n,k % 2=0->¬ (d40 G).Adj 0 (k:ZMod n):=by
    intro k hk hke h
    have h':G.Adj 1 (1-(k:ZMod n)):=by
     have:G.Adj (1-0) (1-(k:ZMod n)):=h;rwa[sub_zero] at this
    by_cases hk0:k=0
    . subst hk0;simp only[Nat.cast_zero,sub_zero] at h';exact G.loopless.irrefl 1 h'
    .
     rw[d79 (by omega) (by omega)] at h'
     have hmem:((n+1-k:ℕ):ZMod n)∈S∩T:=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hS_odd (n+1-k) (by omega) (by omega)),
       (G.mem_neighborFinset _ _).mpr h'⟩
     rw[hB] at hmem;exact notMem_empty _ hmem
   have hrev_ev:∀ z:ZMod n,z.val % 2=1->(1-z).val % 2=0:=by
    intro z hz;by_cases hz1:z.val=1
    .
     have:z=1:=by rw[← zv z,hz1,Nat.cast_one]
     rw[this,sub_self,ZMod.val_zero]
    . rw[d80 z (by omega)];have:=ZMod.val_lt z;omega
   have hxy':(d40 G).Adj (1-x) (1-y):=by
    show G.Adj (1-(1-x)) (1-(1-y));simpa[sub_sub_cancel] using hxy
   have hne':(1-x).val≠(1-y).val:=fun h=>
    (d40 G).loopless.irrefl (1-x)
     ((by rw[← zv (1-x),← zv (1-y),h] :
      1-x=1-y) ▸ hxy')
   rcases Nat.lt_or_gt_of_ne hne' with hlt|hgt
   .
    exact no_ev (d45 hcyc) hno' hS' hT' hnotS' (1-x) (1-y) hxy'
     (hrev_ev x (by omega)) (hrev_ev y (by omega)) hlt
   .
    exact no_ev (d45 hcyc) hno' hS' hT' hnotS' (1-y) (1-x) hxy'.symm
     (hrev_ev y (by omega)) (hrev_ev x (by omega)) hgt
 rcases d89 h3 with ⟨a,b,c,hab,hbc,hca⟩;by_cases h1:a.val % 2=b.val % 2
 . exact no_same_par a b hab h1
 .
  by_cases h2:b.val % 2=c.val % 2
  . exact no_same_par b c hbc h2
  . exact no_same_par c a hca (by omega)
private lemma d97 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hM:G.degree (0:ZMod n)+G.degree (1:ZMod n)=n-1)
  (hst:G.degree (1:ZMod n)<=G.degree (0:ZMod n))
  (hB:G.neighborFinset (0:ZMod n)∩G.neighborFinset (1:ZMod n)=∅) :
  let A:=(G.neighborFinset (0:ZMod n)).image (·+1);let C:=(G.neighborFinset (1:ZMod n)).image (· - 1);let r:=G.degree (0:ZMod n)-G.degree (1:ZMod n)
  ∃ m:ℕ,3<=m/\m % 2=1/\m+r<=n-2/\
   (∀ k < n,((k:ℕ):ZMod n)∈A<->
    (k < m/\k % 2=0)\/(m < k/\k<=m+r)\/
    (m+r < k/\(k-(m+r)) % 2=0))/\
   (∀ k < n,((k:ℕ):ZMod n)∈C<->
    (k < m/\k % 2=1)\/(m+r < k/\(k-(m+r)) % 2=1)):=by
 set S:=G.neighborFinset (0:ZMod n);set T:=G.neighborFinset (1:ZMod n);set A:=S.image (·+1);set C:=T.image (· - 1);set r:=G.degree (0:ZMod n)-G.degree (1:ZMod n)
 have hdisj:Disjoint A C:=by
  rw[Finset.disjoint_left];intro x hxA hxC;simp only[A,C,S,T,mem_image,SimpleGraph.mem_neighborFinset] at hxA hxC;rcases hxA with ⟨u,h0u,rfl⟩;rcases hxC with ⟨v,h1v,huv⟩;have hv:v=u+2:=by linear_combination huv
  exact d50 (by omega) hcyc hno 0 u h0u (by simpa[← hv] using h1v)
 have hA_card:A.card=G.degree 0:=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have hC_card:C.card=G.degree 1:=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have hcompl_card:(univ \ (A∪C)).card=1:=by
  rw[card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hdisj,
   card_univ,ZMod.card,hA_card,hC_card];omega
 obtain ⟨mstar,hmstar_eq⟩:=card_eq_one.mp hcompl_card
 have hm_not:mstar∉A∪C:=by
  have:mstar∈univ \ (A∪C):=by rw[hmstar_eq];exact mem_singleton_self _
  exact (mem_sdiff.mp this).2
 have hother:∀ x:ZMod n,x≠mstar->x∈A\/x∈C:=by
  intro x hne;by_contra h;push Not at h
  have:x∈univ \ (A∪C):=mem_sdiff.mpr ⟨mem_univ _,by
   rw[mem_union];push Not;exact h⟩
  rw[hmstar_eq,mem_singleton] at this;exact hne this
 have h0A:(0:ZMod n)∈A:=by simp only[A,S,mem_image,SimpleGraph.mem_neighborFinset];refine ⟨((n-1:ℕ):ZMod n),?_,d25 (by omega)⟩;have h:=hcyc ((n-1:ℕ):ZMod n);rw[d25 (by omega)] at h;exact h.symm
 have h1C:(1:ZMod n)∈C:=by simp only[C,T,mem_image,SimpleGraph.mem_neighborFinset];exact ⟨2,by simpa[show (1:ZMod n)+1=2 by ring] using hcyc 1,by ring⟩
 have h2A:(2:ZMod n)∈A:=by simp only[A,S,mem_image,SimpleGraph.mem_neighborFinset];exact ⟨1,by simpa[show (0:ZMod n)+1=1 by ring] using hcyc 0,by ring⟩
 have hn1C:((n-1:ℕ):ZMod n)∈C:=by
  simp only[C,T,mem_image,SimpleGraph.mem_neighborFinset];have h01:G.Adj (0:ZMod n) 1:=by simpa[show (0:ZMod n)+1=1 by ring] using hcyc 0
  refine ⟨0,h01.symm,?_⟩;linear_combination -d25 (n:=n) (by omega)
 have hm_lt:mstar.val < n:=ZMod.val_lt mstar
 have hm_lo:3<=mstar.val:=by
  by_contra h;push Not at h
  have:mstar.val=0\/mstar.val=1\/mstar.val=2:=by omega
  rcases this with h0|h1|h2
  .
   exact hm_not (mem_union_left _
    (by rw[← zv mstar,h0,Nat.cast_zero];exact h0A))
  .
   exact hm_not (mem_union_right _
    (by rw[← zv mstar,h1,Nat.cast_one];exact h1C))
  .
   exact hm_not (mem_union_left _
    (by rw[← zv mstar,h2];simpa using h2A))
 have hm_hi:mstar.val<=n-2:=by
  by_contra h;push Not at h;have h1:mstar.val=n-1:=by omega
  exact hm_not (mem_union_right _ (by rw[← zv mstar,h1];exact hn1C))
 have hstep0:∀ x:ZMod n,x∈C->x+2∉A:=by
  intro x hx hx2A;simp only[C,mem_image] at hx;rcases hx with ⟨v,hv,heq1⟩;simp only[A,mem_image] at hx2A;rcases hx2A with ⟨u,hu,heq2⟩;have huv:u=v:=by linear_combination heq2-heq1
  have:v∈S∩T:=mem_inter.mpr ⟨huv ▸ hu,hv⟩
  rw[hB] at this;exact notMem_empty _ this
 have hstep1:∀ x:ZMod n,x∈A->x-2∉C:=by intro x hx hx2C;exact hstep0 (x-2) hx2C (by simpa using hx)
 set m:=mstar.val
 have hcast_ne_m:∀ k < n,k≠m->(k:ZMod n)≠mstar:=fun k hk hne h=>
  hne (by have:=congrArg ZMod.val h;rw[ZMod.val_natCast,Nat.mod_eq_of_lt hk] at this;exact this)
 have hstep0_nat:∀ k < n,(k:ZMod n)∈C->k+2 < n->k+2≠m->((k+2:ℕ):ZMod n)∈C:=by
  intro k _ hk hlt hne
  have hnotA:((k+2:ℕ):ZMod n)∉A:=by
   have:((k+2:ℕ):ZMod n)=(k:ZMod n)+2:=by push_cast;ring
   rw[this];exact hstep0 _ hk
  exact (hother _ (hcast_ne_m _ hlt hne)).resolve_left hnotA
 have hstep1_nat:∀ k < n,2<=k->(k:ZMod n)∈A->k-2≠m->((k-2:ℕ):ZMod n)∈A:=by
  intro k _ hk2 hk hne
  have hnotC:((k-2:ℕ):ZMod n)∉C:=by
   have:((k-2:ℕ):ZMod n)=(k:ZMod n)-2:=by
    have h1:((k-2+2:ℕ):ZMod n)=(k:ZMod n):=by congr 1;omega
    push_cast at h1;linear_combination h1
   rw[this];exact hstep1 _ hk
  exact (hother _ (hcast_ne_m _ (by omega) hne)).resolve_right hnotC
 have hm_odd:m % 2=1:=by
  by_contra hm_ev
  have hall_odd:∀ k < n,k % 2=1->(k:ZMod n)∈C:=by
   intro k hk hko;obtain ⟨j,rfl⟩:∃ j,k=2*j+1:=⟨k / 2,by omega⟩;induction j with
   | zero=>simpa using h1C
   | succ j ih=>
    exact hstep0_nat (2*j+1) (by omega) (ih (by omega) (by omega)) (by omega) (by omega)
  by_cases hne:n % 2=0
  ·
   have hsub:(range (n / 2)).image (fun j=>((2*j+1:ℕ):ZMod n))⊆C:=by intro x hx;simp only[mem_image,mem_range] at hx;rcases hx with ⟨j,hj,rfl⟩;exact hall_odd (2*j+1) (by omega) (by omega)
   have hinj:Set.InjOn (fun j:ℕ=>((2*j+1:ℕ):ZMod n)) (range (n / 2)):=by
    intro a ha b hb heq;simp only[Finset.mem_coe,mem_range] at ha hb
    have:=congrArg ZMod.val heq
    rw[ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),
     Nat.mod_eq_of_lt (by omega)] at this
    omega
   have hle:=card_le_card hsub;rw[card_image_of_injOn hinj,card_range,hC_card] at hle;omega
  ·
   have hn2C:((n-2:ℕ):ZMod n)∈C:=hall_odd (n-2) (by omega) (by omega);have h0notA:=hstep0 _ hn2C;rw[d26 (by omega)] at h0notA;exact h0notA h0A
 have hodd_lt_m:∀ k < m,k % 2=1->(k:ZMod n)∈C:=by
  intro k hk hko;obtain ⟨j,rfl⟩:∃ j,k=2*j+1:=⟨k / 2,by omega⟩;induction j with
  | zero=>simpa using h1C
  | succ j ih=>
   exact hstep0_nat (2*j+1) (by omega) (ih (by omega) (by omega)) (by omega) (by omega)
 have card_stride2:∀ (S0:Finset (ZMod n)) (p:ℕ->Prop) [DecidablePred p],
   (∀ k < n,(k:ZMod n)∈S0<->p k)->
   S0.card=((range n).filter p).card:=by
  intro S0 p _ hp;refine card_bij (fun x _=>x.val) ?_ ?_ ?_
  . intro x hx;rw[mem_filter,mem_range];refine ⟨ZMod.val_lt x,(hp x.val (ZMod.val_lt x)).mp ?_⟩;rwa[zv]
  . intro a _ b _ h;rw[← zv a,← zv b,h]
  . intro k hk;rw[mem_filter,mem_range] at hk;exact ⟨(k:ZMod n),(hp k hk.1).mpr hk.2,by rw[ZMod.val_natCast,Nat.mod_eq_of_lt hk.1]⟩
 have card_par_interval:∀ (a b par:ℕ),a<=b->par < 2->
   ((range b).filter (fun k=>a<=k/\k % 2=par)).card=
    (b+(1-par)) / 2-(a+(1-par)) / 2:=by
  intro a b par hab hpar;induction b with
  | zero=>
   have ha:a=0:=by omega
   subst ha;simp
  | succ b ih=>
   by_cases hle:a<=b
   .
    rw[range_add_one,filter_insert];split_ifs with h
    . rw[card_insert_of_notMem (by simp),ih hle];omega
    . rw[ih hle];omega
   .
    have hab':a=b+1:=by omega
    subst hab'
    have hempty:(range (b+1)).filter (fun k=>b+1<=k/\k % 2=par)=∅:=by ext k;simp only[mem_filter,mem_range,notMem_empty,iff_false];omega
    rw[hempty,card_empty];omega
 have finish_from_k0:∀ (k0:ℕ),m < k0->k0 < n->(n-1-k0) % 2=0->
   (∀ k < n,(k:ZMod n)∈C<->(k < m/\k % 2=1)\/(k0<=k/\(k-k0) % 2=0))->
   ∃ m':ℕ,3<=m'/\m' % 2=1/\m'+r<=n-2/\
    (∀ k < n,((k:ℕ):ZMod n)∈A<->
     (k < m'/\k % 2=0)\/(m' < k/\k<=m'+r)\/
     (m'+r < k/\(k-(m'+r)) % 2=0))/\
    (∀ k < n,((k:ℕ):ZMod n)∈C<->
     (k < m'/\k % 2=1)\/(m'+r < k/\(k-(m'+r)) % 2=1)):=by
  intro k0 hmk0 hk0n hpar hC_eq
  have hC_cnt:C.card=(m-1) / 2+(n+1-k0) / 2:=by
   rw[card_stride2 C (fun k=>(k < m/\k % 2=1)\/(k0<=k/\(k-k0) % 2=0)) hC_eq]
   have hsplit:(range n).filter (fun k=>(k < m/\k % 2=1)\/
     (k0<=k/\(k-k0) % 2=0))=
     (range m).filter (fun k=>0<=k/\k % 2=1)∪
     (range n).filter (fun k=>k0<=k/\k % 2=k0 % 2):=by
    ext k;simp only[mem_union,mem_filter,mem_range];omega
   have hd:Disjoint ((range m).filter (fun k=>0<=k/\k % 2=1))
     ((range n).filter (fun k=>k0<=k/\k % 2=k0 % 2)):=by
    rw[Finset.disjoint_left];intro k h1 h2;simp only[mem_filter,mem_range] at h1 h2;omega
   rw[hsplit,card_union_of_disjoint hd,
    card_par_interval 0 m 1 (by omega) (by omega),
    card_par_interval k0 n (k0 % 2) (by omega) (by omega)]
   omega
  have hk0_eq:k0=m+r+1:=by omega
  refine ⟨m,hm_lo,hm_odd,by omega,?_,?_⟩
  .
   intro k hk;constructor
   .
    intro hkA;have hnotC:(k:ZMod n)∉C:=Finset.disjoint_left.mp hdisj hkA
    have hne_m:k≠m:=fun h=>hm_not (mem_union_left _ (by
     have:mstar=(k:ZMod n):=by rw[← zv mstar,show mstar.val=k from h.symm]
     rwa[this]))
    have:=(hC_eq k hk).not.mp hnotC;omega
   .
    intro hcond
    have hnotC:(k:ZMod n)∉C:=fun h=>by
     have:=(hC_eq k hk).mp h;omega
    exact (hother _ (hcast_ne_m k hk (by omega))).resolve_right hnotC
  . intro k hk;rw[hC_eq k hk];omega
 by_cases hn_ev:n % 2=0
 ·
  have hn2_A:((n-2:ℕ):ZMod n)∈A:=by
   have hnotC:=hstep1 0 h0A
   have heq:(0:ZMod n)-2=((n-2:ℕ):ZMod n):=by linear_combination -d26 (n:=n) (by omega)
   rw[heq] at hnotC;exact (hother _ (hcast_ne_m (n-2) (by omega) (by omega))).resolve_right hnotC
  have hall_ev_A:∀ k < n,k % 2=0->(k:ZMod n)∈A:=by
   intro k hk hke;obtain ⟨j,hj⟩:∃ j,k+2*j=n-2:=⟨(n-2-k) / 2,by omega⟩;induction j generalizing k with
   | zero=>
    have:k=n-2:=by omega
    subst this;exact hn2_A
   | succ j ih=>
    have hnext:((k+2:ℕ):ZMod n)∈A:=ih (k+2) (by omega) (by omega) (by omega)
    have:=hstep1_nat (k+2) (by omega) (by omega) hnext (by omega)
    simpa[Nat.add_sub_cancel] using this
  set Sodd:=(range n).filter (fun k=>m < k/\k % 2=1/\(k:ZMod n)∈C)
  have hSodd_ne:Sodd.Nonempty:=⟨n-1,by
   simp only[Sodd,mem_filter,mem_range];exact ⟨by omega,by omega,by omega,hn1C⟩⟩
  set k0:=Sodd.min' hSodd_ne;have hk0_mem:=mem_filter.mp (min'_mem Sodd hSodd_ne);rw[mem_range] at hk0_mem
  have hodd_ge_k0:∀ k < n,k0<=k->k % 2=1->(k:ZMod n)∈C:=by
   intro k hk hge hko;obtain ⟨j,hj⟩:∃ j,k=k0+2*j:=⟨(k-k0) / 2,by omega⟩;induction j generalizing k with
   | zero=>
    have:k=k0:=by omega
    subst this;exact hk0_mem.2.2.2
   | succ j ih=>
    have hprev:=ih (k0+2*j) (by omega) (by omega) (by omega) rfl
    have:=hstep0_nat (k0+2*j) (by omega) hprev (by omega) (by omega)
    have he:k0+2*j+2=k:=by omega
    rwa[he] at this
  refine finish_from_k0 k0 hk0_mem.2.1 hk0_mem.1 (by omega) ?_;intro k hk;constructor
  .
   intro hkC
   have hko:k % 2=1:=by by_contra he;exact Finset.disjoint_left.mp hdisj (hall_ev_A k hk (by omega)) hkC
   by_cases hlt:k < m
   . exact Or.inl ⟨hlt,hko⟩
   .
    have hne:k≠m:=fun h=>hm_not (mem_union_right _ (by
     have:mstar=(k:ZMod n):=by rw[← zv mstar,show mstar.val=k from h.symm]
     rwa[this]))
    have hge:k0<=k:=min'_le Sodd k (by
     simp only[Sodd,mem_filter,mem_range];exact ⟨hk,by omega,hko,hkC⟩)
    exact Or.inr ⟨hge,by omega⟩
  .
   rintro (⟨hlt,hko⟩|⟨hge,hpar⟩)
   . exact hodd_lt_m k hlt hko
   . exact hodd_ge_k0 k hk hge (by omega)
 ·
  have hall_odd_gt_m_A:∀ k < n,m < k->k % 2=1->(k:ZMod n)∈A:=by
   intro k hk hgt hko
   have hn2_A:((n-2:ℕ):ZMod n)∈A:=by
    have hnotC:=hstep1 0 h0A
    have heq:(0:ZMod n)-2=((n-2:ℕ):ZMod n):=by linear_combination -d26 (n:=n) (by omega)
    rw[heq] at hnotC;exact (hother _ (hcast_ne_m (n-2) (by omega) (by omega))).resolve_right hnotC
   obtain ⟨j,hj⟩:∃ j,k+2*j=n-2:=⟨(n-2-k) / 2,by omega⟩;induction j generalizing k with
   | zero=>
    have:k=n-2:=by omega
    subst this;exact hn2_A
   | succ j ih=>
    have hnext:((k+2:ℕ):ZMod n)∈A:=ih (k+2) (by omega) (by omega) (by omega) (by omega)
    have:=hstep1_nat (k+2) (by omega) (by omega) hnext (by omega)
    simpa[Nat.add_sub_cancel] using this
  set Sev:=(range n).filter (fun k:ℕ=>k % 2=0/\(k:ZMod n)∈C)
  have hSev_ne:Sev.Nonempty:=⟨n-1,by
   simp only[Sev,mem_filter,mem_range];exact ⟨by omega,by omega,hn1C⟩⟩
  set k0:=Sev.min' hSev_ne;have hk0_mem:=mem_filter.mp (min'_mem Sev hSev_ne);rw[mem_range] at hk0_mem
  have hev_ge_k0:∀ k < n,k0<=k->k % 2=0->(k:ZMod n)∈C:=by
   intro k hk hge hke;obtain ⟨j,hj⟩:∃ j,k=k0+2*j:=⟨(k-k0) / 2,by omega⟩;induction j generalizing k with
   | zero=>
    have:k=k0:=by omega
    subst this;exact hk0_mem.2.2
   | succ j ih=>
    have hprev:=ih (k0+2*j) (by omega) (by omega) (by omega) rfl
    have:=hstep0_nat (k0+2*j) (by omega) hprev (by omega) (by omega)
    have he:k0+2*j+2=k:=by omega
    rwa[he] at this
  have hC_char:∀ k < n,(k:ZMod n)∈C<->(k < m/\k % 2=1)\/(k0<=k/\k % 2=0):=by
   intro k hk;constructor
   .
    intro hkC;by_cases hke:k % 2=0
    . right;refine ⟨min'_le Sev k ?_,hke⟩;simp only[Sev,mem_filter,mem_range];exact ⟨hk,hke,hkC⟩
    .
     left;refine ⟨?_,by omega⟩;by_contra hge
     have hne:k≠m:=fun h=>hm_not (mem_union_right _ (by
      have:mstar=(k:ZMod n):=by rw[← zv mstar,show mstar.val=k from h.symm]
      rwa[this]))
     exact Finset.disjoint_left.mp hdisj (hall_odd_gt_m_A k hk (by omega) (by omega)) hkC
   .
    rintro (⟨hlt,hko⟩|⟨hge,hke⟩)
    . exact hodd_lt_m k hlt hko
    . exact hev_ge_k0 k hk hge hke
  have hC_cnt:C.card=(m-1) / 2+(n+1-k0) / 2:=by
   rw[card_stride2 C (fun k=>(k < m/\k % 2=1)\/(k0<=k/\k % 2=0)) hC_char]
   have hsplit:(range n).filter (fun k=>(k < m/\k % 2=1)\/(k0<=k/\k % 2=0))=
     (range m).filter (fun k=>0<=k/\k % 2=1)∪
     (range n).filter (fun k=>k0<=k/\k % 2=0):=by
    ext k;simp only[mem_union,mem_filter,mem_range];omega
   have hd:Disjoint ((range m).filter (fun k=>0<=k/\k % 2=1))
     ((range n).filter (fun k=>k0<=k/\k % 2=0)):=by
    rw[Finset.disjoint_left];intro k h1 h2;simp only[mem_filter,mem_range] at h1 h2;omega
   rw[hsplit,card_union_of_disjoint hd,
    card_par_interval 0 m 1 (by omega) (by omega),
    card_par_interval k0 n 0 (by omega) (by omega)]
   omega
  have hmk0:m < k0:=by omega
  refine finish_from_k0 k0 hmk0 hk0_mem.1 (by omega) ?_;intro k hk;rw[hC_char k hk];omega
private lemma d98 {n m j:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)}
  (hn:7<=n) (hn_odd:n % 2=1) (hcyc:∀ i:ZMod n,G.Adj i (i+1))
  (hno:n-1∉G.cycleLengths)
  (hm_lo:3<=m) (hm_hi:m<=n-2) (hm_odd:m % 2=1)
  (hS:∀ k < n,((k < m/\k % 2=1)\/(m < k/\k<=n-3/\k % 2=0))->
   G.Adj (0:ZMod n) (k:ZMod n))
  (hT:∀ k < n,((2<=k/\k < m/\k % 2=0)\/(m+2<=k/\k<=n-2/\k % 2=1))->
   G.Adj (1:ZMod n) (k:ZMod n))
  (hj_lo:2<=j) (hj_hi:j<=m-2) :
  ¬ G.Adj (m:ZMod n) (j:ZMod n):=by
 intro hmj;by_cases hjo:j % 2=1
 .
  by_cases hj3:j=3
  ·
   subst hj3;refine arc3 (by omega) hcyc hno 0 1 true 3 (m-1) false m (n-1) true (by omega) ?_ ?_ ?_
   . dsimp[arcL,arcH];simpa using hT (m-1) (by omega) (Or.inl ⟨by omega,by omega,by omega⟩)
   . dsimp[arcL,arcH];exact hmj.symm
   . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
  ·
   refine arc4 (by omega) hcyc hno 0 0 true 1 (j-2) false j (m-1) false m (n-1) true (by omega) ?_ ?_ ?_ ?_
   . dsimp[arcL,arcH];simpa using hS (j-2) (by omega) (Or.inl ⟨by omega,by omega⟩)
   . dsimp[arcL,arcH];simpa using hT (m-1) (by omega) (Or.inl ⟨by omega,by omega,by omega⟩)
   . dsimp[arcL,arcH];exact hmj.symm
   . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
 ·
  by_cases hmn2:m=n-2
  ·
   refine arc2 (by omega) hcyc hno 0 j true (j+1) m false (by omega) ?_ ?_
   . dsimp[arcL,arcH];exact hmj.symm
   . dsimp[arcL,arcH];simpa using (hS (j+1) (by omega) (Or.inl ⟨by omega,by omega⟩)).symm
  ·
   refine arc4 (by omega) hcyc hno 0 0 true (m+2) (n-1) false 1 j true (j+1) m false (by omega) ?_ ?_ ?_ ?_
   .
    dsimp[arcL,arcH]
    have h0:((0:ℕ):ZMod n)=((n-1:ℕ):ZMod n)+1:=
     d27 (n:=n) (by omega)
    rw[h0];exact (hcyc _).symm
   . dsimp[arcL,arcH];simpa using (hT (m+2) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)).symm
   . dsimp[arcL,arcH];exact hmj.symm
   . dsimp[arcL,arcH];simpa using (hS (j+1) (by omega) (Or.inl ⟨by omega,by omega⟩)).symm
private lemma d99 {n m:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hn_odd:n % 2=1) (hcyc:∀ i:ZMod n,G.Adj i (i+1))
  (hno:n-1∉G.cycleLengths)
  (hm_lo:3<=m) (hm_hi:m<=n-2) (hm_odd:m % 2=1)
  (hS:∀ k < n,((k < m/\k % 2=1)\/(m < k/\k<=n-3/\k % 2=0))->
   G.Adj (0:ZMod n) (k:ZMod n))
  (hT:∀ k < n,((2<=k/\k < m/\k % 2=0)\/(m+2<=k/\k<=n-2/\k % 2=1))->
   G.Adj (1:ZMod n) (k:ZMod n)) :
  G.degree (2:ZMod n)<=(m-1) / 2+(if m=3 then 1 else 0):=by
 set Allowed:=(range m).filter (fun k=>k % 2=1)
 have hAllowed_card:Allowed.card=(m-1) / 2:=by
  have h1:Allowed=(range (m-1)).filter (fun k=>k % 2=1):=by ext k;simp only[Allowed,mem_filter,mem_range];omega
  rw[h1]
  have hcnt:∀ b:ℕ,((range b).filter (fun k=>k % 2=1)).card=b / 2:=by
   intro b;induction b with
   | zero=>simp
   | succ b ih=>
    rw[range_add_one,filter_insert];split_ifs with h
    . rw[card_insert_of_notMem (by simp),ih];omega
    . rw[ih];omega
  exact hcnt (m-1)
 set Target:Finset (ZMod n):=
  Allowed.image (fun k:ℕ=>(k:ZMod n))∪(if m=3 then {(3:ZMod n)} else ∅)
 have hsub:G.neighborFinset (2:ZMod n)⊆Target:=by
  intro x hx;have h2x:G.Adj (2:ZMod n) x:=(G.mem_neighborFinset _ _).mp hx;have hxlt:x.val < n:=ZMod.val_lt x;by_cases hx0:x.val=0
  .
   exfalso
   have:x=0:=by rw[← zv x,hx0,Nat.cast_zero]
   exact d46 (by omega) hcyc hno (this ▸ h2x).symm
  by_cases hx2:x.val=2
  .
   exfalso
   have:x=2:=by rw[← zv x,hx2];norm_num
   exact G.loopless.irrefl 2 (this ▸ h2x)
  by_cases hxltm:x.val < m
  .
   by_cases hxo:x.val % 2=1
   .
    apply mem_union_left
    exact mem_image.mpr ⟨x.val,mem_filter.mpr ⟨mem_range.mpr hxltm,hxo⟩,
     zv x⟩
   ·
    exfalso
    exact d55 (by omega) hcyc hno (by omega) (by omega)
     (hS (x.val-1) (by omega) (Or.inl ⟨by omega,by omega⟩))
     (by rw[zv];exact h2x)
  by_cases hxm:x.val=m
  .
   by_cases hm3:m=3
   . apply mem_union_right;rw[if_pos hm3,mem_singleton];rw[← zv x,hxm,hm3];norm_num
   .
    exfalso
    have hmx:G.Adj (m:ZMod n) ((2:ℕ):ZMod n):=by rw[← hxm,zv];simpa using h2x.symm
    exact d98 (j:=2) hn hn_odd hcyc hno hm_lo hm_hi hm_odd hS hT
     (by omega) (by omega) hmx
  by_cases hxm1:x.val=m+1
  ·
   exfalso;have h1m1:=hT (m-1) (by omega) (Or.inl ⟨by omega,by omega,by omega⟩)
   have hx_eq:x=((m-1:ℕ):ZMod n)+2:=by
    rw[← zv x,hxm1]
    have:m-1+2=m+1:=by omega
    rw[← this];push_cast;ring
   exact d50 (by omega) hcyc hno 1 ((m-1:ℕ):ZMod n) h1m1
    (by simpa[show (1:ZMod n)+1=2 by ring,← hx_eq] using h2x)
  by_cases hxo:x.val % 2=1
  ·
   exfalso
   exact d55 (by omega) hcyc hno (by omega) (by omega)
    (hS (x.val-1) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩))
    (by rw[zv];exact h2x)
  ·
   exfalso;by_cases hxn1:x.val=n-1
   ·
    have h2n1:G.Adj (2:ZMod n) ((n-1:ℕ):ZMod n):=by rw[← hxn1,zv];exact h2x
    by_cases hmn2:m=n-2
    .
     refine arc3 (by omega) hcyc hno 0 1 true 2 (m-1) false (n-1) (n-1) true (by omega) ?_ ?_ ?_
     . dsimp[arcL,arcH];simpa using hT (m-1) (by omega) (Or.inl ⟨by omega,by omega,by omega⟩)
     . dsimp[arcL,arcH];simpa using h2n1
     . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
    .
     refine arc3 (by omega) hcyc hno 0 1 true 2 (m-1) false (m+1) (n-1) false (by omega) ?_ ?_ ?_
     . dsimp[arcL,arcH];simpa using hT (m-1) (by omega) (Or.inl ⟨by omega,by omega,by omega⟩)
     . dsimp[arcL,arcH];simpa using h2n1
     . dsimp[arcL,arcH];simpa using (hS (m+1) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)).symm
   ·
    set j:=x.val
    have hno1:n-1∉(d39 G 1).cycleLengths:=by rw[d43 (d41 G 1)];exact hno
    have hcyc1:=d44 hcyc (1:ZMod n);refine arc4 (by omega) hcyc1 hno1 0 0 true 1 (m-2) false (j-1) (n-1) true m (j-2) true (by omega) ?_ ?_ ?_ ?_
    .
     dsimp[arcL,arcH]
     show G.Adj (1+((0:ℕ):ZMod n)) (1+((m-2:ℕ):ZMod n))
     have hm1:(1:ZMod n)+((m-2:ℕ):ZMod n)=((m-1:ℕ):ZMod n):=by
      have:1+(m-2)=m-1:=by omega
      rw[← this];push_cast;ring
     rw[Nat.cast_zero,add_zero,hm1];exact hT (m-1) (by omega) (Or.inl ⟨by omega,by omega,by omega⟩)
    .
     dsimp[arcL,arcH]
     show G.Adj (1+((1:ℕ):ZMod n)) (1+((j-1:ℕ):ZMod n))
     have h11:(1:ZMod n)+((1:ℕ):ZMod n)=2:=by norm_num
     have hj1:(1:ZMod n)+((j-1:ℕ):ZMod n)=x:=by
      have:1+(j-1)=x.val:=by omega
      rw[← zv x,← this];push_cast;ring
     rw[h11,hj1];exact h2x
    .
     dsimp[arcL,arcH]
     show G.Adj (1+((n-1:ℕ):ZMod n)) (1+(m:ZMod n))
     have h0':(1:ZMod n)+((n-1:ℕ):ZMod n)=0:=by rw[add_comm];exact d25 (by omega)
     have hm':(1:ZMod n)+(m:ZMod n)=((m+1:ℕ):ZMod n):=by push_cast;ring
     rw[h0',hm'];exact hS (m+1) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)
    .
     dsimp[arcL,arcH]
     show G.Adj (1+((j-2:ℕ):ZMod n)) (1+((0:ℕ):ZMod n))
     have hj2:(1:ZMod n)+((j-2:ℕ):ZMod n)=((j-1:ℕ):ZMod n):=by
      have:1+(j-2)=j-1:=by omega
      rw[← this];push_cast;ring
     rw[hj2,Nat.cast_zero,add_zero];exact (hT (j-1) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)).symm
 rw[← G.card_neighborFinset_eq_degree]
 calc (G.neighborFinset (2:ZMod n)).card<=Target.card:=card_le_card hsub
  _<=(Allowed.image (fun k:ℕ=>(k:ZMod n))).card+
    (if m=3 then ({(3:ZMod n)}:Finset (ZMod n)) else ∅).card:=by
    dsimp only [Target];exact card_union_le _ _
  _<=Allowed.card+(if m=3 then 1 else 0):=by
    have h1:=card_image_le (f:=fun k:ℕ=>(k:ZMod n)) (s:=Allowed)
    have h2:(if m=3 then ({(3:ZMod n)}:Finset (ZMod n)) else ∅).card=
      if m=3 then 1 else 0:=by split_ifs <;> simp
    omega
  _=(m-1) / 2+(if m=3 then 1 else 0):=by rw[hAllowed_card]
private lemma d100 {n m:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hmax:∀ i:ZMod n,G.degree i+G.degree (i+1)<=n-1)
  (hM:G.degree (0:ZMod n)+G.degree (1:ZMod n)=n-1)
  (heq_st:G.degree (0:ZMod n)=G.degree (1:ZMod n))
  (hm_lo:3<=m) (hm_odd:m % 2=1) (hm_hi:m<=n-2)
  (hA:∀ k < n,((k:ℕ):ZMod n)∈(G.neighborFinset 0).image (·+1)<->
   (k < m/\k % 2=0)\/(m < k/\(k-m) % 2=0))
  (hC:∀ k < n,((k:ℕ):ZMod n)∈(G.neighborFinset 1).image (· - 1)<->
   (k < m/\k % 2=1)\/(m < k/\(k-m) % 2=1)) :
  ∑ i:ZMod n,(G.degree i+G.degree (i+1))<=(n-1) ^ 2+4:=by
 set t:=G.degree (1:ZMod n);have hn_odd:n % 2=1:=by omega
 have hS:∀ k < n,((k < m/\k % 2=1)\/(m < k/\k<=n-3/\k % 2=0))->
   G.Adj (0:ZMod n) (k:ZMod n):=by
  intro k hk hcond
  have hmem:((k+1:ℕ):ZMod n)∈(G.neighborFinset 0).image (·+1):=
   (hA (k+1) (by omega)).mpr (by rcases hcond with ⟨h1,h2⟩|⟨h1,h2,h3⟩ <;> omega)
  simp only[mem_image,SimpleGraph.mem_neighborFinset] at hmem;rcases hmem with ⟨u,h0u,heq⟩
  have:u=(k:ZMod n):=by push_cast at heq;linear_combination heq
  exact this ▸ h0u
 have hT:∀ k < n,((2<=k/\k < m/\k % 2=0)\/(m+2<=k/\k<=n-2/\k % 2=1))->
   G.Adj (1:ZMod n) (k:ZMod n):=by
  intro k hk hcond
  have hmem:((k-1:ℕ):ZMod n)∈(G.neighborFinset 1).image (· - 1):=
   (hC (k-1) (by omega)).mpr (by rcases hcond with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> omega)
  simp only[mem_image,SimpleGraph.mem_neighborFinset] at hmem;rcases hmem with ⟨v,h1v,heq⟩;have h1:((k-1+1:ℕ):ZMod n)=(k:ZMod n):=by congr 1;omega
  push_cast at h1
  have:v=(k:ZMod n):=by linear_combination heq+h1
  exact this ▸ h1v
 let _:DecidableRel (d40 G).Adj:=
  fun i j=>inferInstanceAs (Decidable (G.Adj (1-i) (1-j)))
 have hno':n-1∉(d40 G).cycleLengths:=by rw[d43 (d42 G)];exact hno
 set m':=n+1-m
 have hS':∀ k < n,((k < m'/\k % 2=1)\/(m' < k/\k<=n-3/\k % 2=0))->
   (d40 G).Adj (0:ZMod n) (k:ZMod n):=by
  intro k hk hcond
  show G.Adj (1-0) (1-(k:ZMod n));rw[sub_zero]
  by_cases hk1:k=1
  .
   subst hk1;simp only[Nat.cast_one,sub_self];have h01:(0:ZMod n)+1=1:=by ring
   exact (h01 ▸ hcyc 0).symm
  . rw[d79 (by omega) (by omega)];exact hT (n+1-k) (by omega) (by rcases hcond with ⟨h1,h2⟩|⟨h1,h2,h3⟩ <;> omega)
 have hT':∀ k < n,((2<=k/\k < m'/\k % 2=0)\/(m'+2<=k/\k<=n-2/\k % 2=1))->
   (d40 G).Adj (1:ZMod n) (k:ZMod n):=by
  intro k hk hcond
  show G.Adj (1-1) (1-(k:ZMod n));rw[sub_self]
  rw[d79 (by omega) (by omega)];by_cases hk2:k=2
  .
   subst hk2;have h1:n+1-2=n-1:=by omega
   rw[h1];have h:=hcyc ((n-1:ℕ):ZMod n);rw[d25 (by omega)] at h;exact h.symm
  . exact hS (n+1-k) (by omega) (by rcases hcond with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> omega)
 have hdeg_m:G.degree (m:ZMod n)<=2:=by
  have hsub:G.neighborFinset (m:ZMod n)⊆{((m-1:ℕ):ZMod n),((m+1:ℕ):ZMod n)}:=by
   intro x hx;have hmx:G.Adj (m:ZMod n) x:=(G.mem_neighborFinset _ _).mp hx;have hxlt:x.val < n:=ZMod.val_lt x;by_cases hx0:x.val=0
   .
    exfalso
    have:x=0:=by rw[← zv x,hx0,Nat.cast_zero]
    have hmem:((m+1:ℕ):ZMod n)∈(G.neighborFinset 0).image (·+1):=by simp only[mem_image,SimpleGraph.mem_neighborFinset];exact ⟨(m:ZMod n),(this ▸ hmx).symm,by push_cast;ring⟩
    have:=(hA (m+1) (by omega)).mp hmem;omega
   by_cases hx1:x.val=1
   .
    exfalso
    have:x=1:=by rw[← zv x,hx1,Nat.cast_one]
    have hmem:((m-1:ℕ):ZMod n)∈(G.neighborFinset 1).image (· - 1):=by
     simp only[mem_image,SimpleGraph.mem_neighborFinset];refine ⟨(m:ZMod n),(this ▸ hmx).symm,?_⟩;have h1:((m-1+1:ℕ):ZMod n)=(m:ZMod n):=by congr 1;omega
     push_cast at h1;linear_combination -h1
    have:=(hC (m-1) (by omega)).mp hmem;omega
   by_cases hxm1:x.val=m-1
   . apply mem_insert.mpr;left;rw[← hxm1,zv]
   by_cases hxm:x.val=m
   .
    exfalso;exact G.loopless.irrefl (m:ZMod n)
     ((by rw[← hxm,zv]:x=(m:ZMod n)) ▸ hmx)
   by_cases hxmp1:x.val=m+1
   . apply mem_insert.mpr;right;rw[mem_singleton,← hxmp1,zv]
   .
    exfalso;by_cases hlt:x.val<=m-2
    .
     exact d98 hn hn_odd hcyc hno hm_lo hm_hi hm_odd hS hT
      (by omega) hlt (by rw[zv];exact hmx)
    ·
     have hmx':(d40 G).Adj (m':ZMod n) ((n+1-x.val:ℕ):ZMod n):=by
      show G.Adj (1-(m':ZMod n)) (1-((n+1-x.val:ℕ):ZMod n))
      rw[d79 (by omega) (by omega),d79 (by omega) (by omega)];have e1:n+1-m'=m:=by omega
      have e2:n+1-(n+1-x.val)=x.val:=by omega
      rw[e1,e2,zv];exact hmx
     exact d98 hn hn_odd (d45 hcyc) hno'
      (by omega) (by omega) (by omega) hS' hT' (by omega) (by omega) hmx'
  rw[← G.card_neighborFinset_eq_degree];exact (card_le_card hsub).trans card_le_two
 have hdeg2:G.degree (2:ZMod n)<=(m-1) / 2+(if m=3 then 1 else 0):=
  d99 hn hn_odd hcyc hno hm_lo hm_hi hm_odd hS hT
 have hdegn1:G.degree ((n-1:ℕ):ZMod n)<=(n-m) / 2+(if m=n-2 then 1 else 0):=by
  have h:=d99 (G:=d40 G) hn hn_odd (d45 hcyc) hno'
   (by omega) (by omega) (by omega) hS' hT'
  have hdeg_rev:(d40 G).degree (2:ZMod n)=G.degree ((n-1:ℕ):ZMod n):=by
   rw[((d42 G).degree_eq 2).symm]
   have h12:(1:ZMod n)-2=((n-1:ℕ):ZMod n):=by simpa using d79 (n:=n) (a:=2) (by omega) (by omega)
   change G.degree (1-2)=_;rw[h12]
  rw[hdeg_rev] at h;have hiff:(m'=3)<->(m=n-2):=by omega
  have hdiv:(m' - 1) / 2=(n-m) / 2:=by omega
  rw[hdiv] at h;by_cases hmn2:m=n-2
  . rw[if_pos (hiff.mpr hmn2)] at h;rw[if_pos hmn2];exact h
  . rw[if_neg (mt hiff.mp hmn2)] at h;rw[if_neg hmn2];exact h
 have hdeg_mm1:G.degree ((m-1:ℕ):ZMod n)<=t+1:=by
  have h:=d53 (by omega) hcyc hno (0:ZMod n) ((m-2:ℕ):ZMod n)
   (hS (m-2) (by omega) (Or.inl ⟨by omega,by omega⟩))
  have e1:(0:ZMod n)+1=1:=by ring
  have e2:((m-2:ℕ):ZMod n)+1=((m-1:ℕ):ZMod n):=by
   have:m-2+1=m-1:=by omega
   rw[← this];push_cast;ring
  rw[e1,e2] at h;omega
 have hdeg_mp1:G.degree ((m+1:ℕ):ZMod n)<=t+1:=by
  have h1:G.Adj (1:ZMod n) ((m+2:ℕ):ZMod n):=by
   by_cases hmn2:m=n-2
   .
    have h0:((m+2:ℕ):ZMod n)=0:=by
     have:m+2=n:=by omega
     rw[this,ZMod.natCast_self]
    rw[h0];have h01:G.Adj (0:ZMod n) 1:=by simpa[show (0:ZMod n)+1=1 by ring] using hcyc 0
    exact h01.symm
   . exact hT (m+2) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)
  have h:=d54 (by omega) hcyc hno (1:ZMod n) ((m+2:ℕ):ZMod n) h1;have e1:(1:ZMod n)-1=0:=by ring
  have e2:((m+2:ℕ):ZMod n)-1=((m+1:ℕ):ZMod n):=by push_cast;ring
  rw[e1,e2] at h;omega
 set E:Finset (ZMod n):=
  {(1:ZMod n),((n-1:ℕ):ZMod n),((m-1:ℕ):ZMod n),(m:ZMod n)}
 let f:ZMod n->ℕ:=fun i=>
  if i=1 then n-1-t-((m-1) / 2+(if m=3 then 1 else 0))
  else if i=((n-1:ℕ):ZMod n) then n-1-t-((n-m) / 2+(if m=n-2 then 1 else 0))
  else t-3
 have h1v:(1:ZMod n).val=1:=ZMod.val_one'' (by omega)
 have hn1v:((n-1:ℕ):ZMod n).val=n-1:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
 have hmm1v:((m-1:ℕ):ZMod n).val=m-1:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
 have hmv:(m:ZMod n).val=m:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
 have hne12:(1:ZMod n)≠((n-1:ℕ):ZMod n):=fun h=>by
  have:=congrArg ZMod.val h;rw[h1v,hn1v] at this;omega
 have hne13:(1:ZMod n)≠((m-1:ℕ):ZMod n):=fun h=>by
  have:=congrArg ZMod.val h;rw[h1v,hmm1v] at this;omega
 have hne14:(1:ZMod n)≠(m:ZMod n):=fun h=>by
  have:=congrArg ZMod.val h;rw[h1v,hmv] at this;omega
 have hne23:((n-1:ℕ):ZMod n)≠((m-1:ℕ):ZMod n):=fun h=>by
  have:=congrArg ZMod.val h;rw[hn1v,hmm1v] at this;omega
 have hne24:((n-1:ℕ):ZMod n)≠(m:ZMod n):=fun h=>by
  have:=congrArg ZMod.val h;rw[hn1v,hmv] at this;omega
 have hne34:((m-1:ℕ):ZMod n)≠(m:ZMod n):=fun h=>by
  have:=congrArg ZMod.val h;rw[hmm1v,hmv] at this;omega
 have hf:∀ i∈E,G.degree i+G.degree (i+1)+f i<=n-1:=by
  intro i hi;simp only[E,mem_insert,mem_singleton] at hi;rcases hi with rfl|rfl|rfl|rfl
  .
   dsimp only [f];rw[if_pos rfl];have h12:(1:ZMod n)+1=2:=by ring
   have:=hmax 1;rw[h12] at this ⊢;split_ifs at hdeg2 ⊢ <;> omega
  .
   dsimp only [f];rw[if_neg hne12.symm,if_pos rfl,d25 (by omega)]
   have:=hmax ((n-1:ℕ):ZMod n);rw[d25 (by omega)] at this
   split_ifs at hdegn1 ⊢ <;> omega
  .
   dsimp only [f];rw[if_neg hne13.symm,if_neg hne23.symm]
   have hmp:((m-1:ℕ):ZMod n)+1=(m:ZMod n):=by
    have:m-1+1=m:=by omega
    rw[← this];push_cast;ring
   have:=hmax ((m-1:ℕ):ZMod n);rw[hmp] at this ⊢;omega
  .
   dsimp only [f];rw[if_neg hne14.symm,if_neg hne24.symm];have hmp:(m:ZMod n)+1=((m+1:ℕ):ZMod n):=by push_cast;ring
   have:=hmax (m:ZMod n);rw[hmp] at this ⊢;omega
 have hsum:=d91 (fun i=>G.degree i) hmax E f hf
 have h1_not:(1:ZMod n)∉({((n-1:ℕ):ZMod n),((m-1:ℕ):ZMod n),(m:ZMod n)} :
   Finset (ZMod n)):=by
  simp only[mem_insert,mem_singleton];push Not;exact ⟨hne12,hne13,hne14⟩
 have h2_not:((n-1:ℕ):ZMod n)∉({((m-1:ℕ):ZMod n),(m:ZMod n)} :
   Finset (ZMod n)):=by
  simp only[mem_insert,mem_singleton];push Not;exact ⟨hne23,hne24⟩
 have h3_not:((m-1:ℕ):ZMod n)∉({(m:ZMod n)}:Finset (ZMod n)):=by rw[mem_singleton];exact hne34
 have hfsum:∑ i∈E,f i=f 1+f ((n-1:ℕ):ZMod n)+
   f ((m-1:ℕ):ZMod n)+f (m:ZMod n):=by
  dsimp only [E]
  rw[sum_insert h1_not,sum_insert h2_not,sum_insert h3_not,
   sum_singleton]
  ring
 rw[hfsum] at hsum
 have hval_sum:f 1+f ((n-1:ℕ):ZMod n)+
   f ((m-1:ℕ):ZMod n)+f (m:ZMod n)>=n-5:=by
  dsimp only [f]
  rw[if_pos rfl,if_neg hne12.symm,if_pos rfl,
   if_neg hne13.symm,if_neg hne23.symm,if_neg hne14.symm,if_neg hne24.symm]
  by_cases hm3:m=3
  . rw[if_pos hm3,if_neg (by omega)];omega
  .
   by_cases hmn2:m=n-2
   . rw[if_neg hm3,if_pos hmn2];omega
   . rw[if_neg hm3,if_neg hmn2];omega
 have halg:(n-1) ^ 2+4+(n-5)=n*(n-1):=by zify [show 1<=n by omega,show 5<=n by omega];ring
 omega
private lemma d101 {n m:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (h3:3∈G.cycleLengths)
  (hM:G.degree (0:ZMod n)+G.degree (1:ZMod n)=n-1)
  (hr1:G.degree (0:ZMod n)-G.degree (1:ZMod n)=1)
  (hm_lo:3<=m) (hm_odd:m % 2=1) (hm_hi:m+1<=n-2)
  (hA:∀ k < n,((k:ℕ):ZMod n)∈(G.neighborFinset 0).image (·+1)<->
   (k < m/\k % 2=0)\/(m < k/\k<=m+1)\/(m+1 < k/\(k-(m+1)) % 2=0))
  (hC:∀ k < n,((k:ℕ):ZMod n)∈(G.neighborFinset 1).image (· - 1)<->
   (k < m/\k % 2=1)\/(m+1 < k/\(k-(m+1)) % 2=1)):False:=by
 have hn_ev:n % 2=0:=by omega
 have hS:∀ k < n,k % 2=1->G.Adj (0:ZMod n) (k:ZMod n):=by
  intro k hk hko;by_cases hkn1:k=n-1
  . subst hkn1;have h:=hcyc ((n-1:ℕ):ZMod n);rw[d25 (by omega)] at h;exact h.symm
  .
   have hmem:((k+1:ℕ):ZMod n)∈(G.neighborFinset 0).image (·+1):=
    (hA (k+1) (by omega)).mpr (by omega)
   simp only[mem_image,SimpleGraph.mem_neighborFinset] at hmem;rcases hmem with ⟨u,h0u,heq⟩
   have:u=(k:ZMod n):=by push_cast at heq;linear_combination heq
   exact this ▸ h0u
 have hT:∀ k < n,k % 2=0->k≠m+1->G.Adj (1:ZMod n) (k:ZMod n):=by
  intro k hk hke hne;by_cases hk0:k=0
  .
   subst hk0;have h01:G.Adj (0:ZMod n) 1:=by simpa[show (0:ZMod n)+1=1 by ring] using hcyc 0
   simpa using h01.symm
  .
   have hmem:((k-1:ℕ):ZMod n)∈(G.neighborFinset 1).image (· - 1):=
    (hC (k-1) (by omega)).mpr (by omega)
   simp only[mem_image,SimpleGraph.mem_neighborFinset] at hmem;rcases hmem with ⟨v,h1v,heq⟩;have h1:((k-1+1:ℕ):ZMod n)=(k:ZMod n):=by congr 1;omega
   push_cast at h1
   have:v=(k:ZMod n):=by linear_combination heq+h1
   exact this ▸ h1v
 have hnotS:∀ k < n,k % 2=0->¬ G.Adj (0:ZMod n) (k:ZMod n):=by
  intro k hk hke h0k
  have hmem:((k+1:ℕ):ZMod n)∈(G.neighborFinset 0).image (·+1):=by simp only[mem_image,SimpleGraph.mem_neighborFinset];exact ⟨(k:ZMod n),h0k,by push_cast;ring⟩
  have:=(hA (k+1) (by omega)).mp hmem;omega
 have hnotT:∀ k < n,k % 2=1->¬ G.Adj (1:ZMod n) (k:ZMod n):=by
  intro k hk hko h1k
  have hmem:((k-1:ℕ):ZMod n)∈(G.neighborFinset 1).image (· - 1):=by
   simp only[mem_image,SimpleGraph.mem_neighborFinset];refine ⟨(k:ZMod n),h1k,?_⟩;have h1:((k-1+1:ℕ):ZMod n)=(k:ZMod n):=by congr 1;omega
   push_cast at h1;linear_combination -h1
  have:=(hC (k-1) (by omega)).mp hmem;omega
 have no_same_par:∀ a b:ℕ,a < b->b < n->a % 2=b % 2->
   ¬ G.Adj (a:ZMod n) (b:ZMod n):=by
  intro a b hab hbn hpar hadj
  have hne2:b≠a+2:=by intro h;subst h;exact d47 (by omega) hcyc hno (a:ZMod n) (by simpa[Nat.cast_add] using hadj)
  by_cases ha_ev:a % 2=0
  .
   have ha_ne0:a≠0:=fun h=>hnotS b hbn (by omega) (by simpa[h] using hadj);by_cases ham1:a+2≠m+1
   ·
    refine arc4 (by omega) hcyc hno 0 0 true (a+2) (b-1) false 1 a true b (n-1) true (by omega) ?_ ?_ ?_ ?_
    . dsimp[arcL,arcH];simpa using hS (b-1) (by omega) (by omega)
    . dsimp[arcL,arcH];simpa using (hT (a+2) (by omega) (by omega) ham1).symm
    . dsimp[arcL,arcH];exact hadj
    . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
   ·
    by_cases hbm5:m+5<=b
    ·
     refine arc4 (by omega) hcyc hno 0 0 true (a+1) (b-2) true 1 a true b (n-1) true (by omega) ?_ ?_ ?_ ?_
     . dsimp[arcL,arcH];simpa using hS (a+1) (by omega) (by omega)
     . dsimp[arcL,arcH];simpa using (hT (b-2) (by omega) (by omega) (by omega)).symm
     . dsimp[arcL,arcH];exact hadj
     . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
    ·
     by_cases hbn2:b=n-2
     ·
      refine arc2 (by omega) hcyc hno 0 a true (a+1) b false (by omega) ?_ ?_
      . dsimp[arcL,arcH];exact hadj
      . dsimp[arcL,arcH];simpa using (hS (a+1) (by omega) (by omega)).symm
     ·
      refine arc4 (by omega) hcyc hno 0 0 true (a+1) b true 1 a false (b+2) (n-1) true (by omega) ?_ ?_ ?_ ?_
      . dsimp[arcL,arcH];simpa using hS (a+1) (by omega) (by omega)
      . dsimp[arcL,arcH];exact hadj.symm
      . dsimp[arcL,arcH];simpa using hT (b+2) (by omega) (by omega) (by omega)
      . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
  ·
   have ha_ne1:a≠1:=fun h=>hnotT b hbn (by omega) (by simpa[h] using hadj);by_cases ham:a≠m
   ·
    refine arc4 (by omega) hcyc hno 0 0 true (a+1) (b-2) false 1 a true b (n-1) true (by omega) ?_ ?_ ?_ ?_
    . dsimp[arcL,arcH];simpa using hS (b-2) (by omega) (by omega)
    . dsimp[arcL,arcH];simpa using (hT (a+1) (by omega) (by omega) (by omega)).symm
    . dsimp[arcL,arcH];exact hadj
    . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
   ·
    refine arc4 (by omega) hcyc hno 0 0 true (a+2) (b-1) true 1 a true b (n-1) true (by omega) ?_ ?_ ?_ ?_
    . dsimp[arcL,arcH];simpa using hS (a+2) (by omega) (by omega)
    . dsimp[arcL,arcH];simpa using (hT (b-1) (by omega) (by omega) (by omega)).symm
    . dsimp[arcL,arcH];exact hadj
    . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
 have no_par_zmod:∀ x y:ZMod n,G.Adj x y->x.val % 2=y.val % 2->False:=by
  intro x y hxy hpar
  have hne:x.val≠y.val:=fun h=>G.loopless.irrefl x
   ((by rw[← zv x,← zv y,h]:x=y) ▸ hxy)
  rcases Nat.lt_or_gt_of_ne hne with hlt|hgt
  .
   exact no_same_par x.val y.val hlt (ZMod.val_lt y) hpar
    (by rw[zv,zv];exact hxy)
  .
   exact no_same_par y.val x.val hgt (ZMod.val_lt x) hpar.symm
    (by rw[zv,zv];exact hxy.symm)
 rcases d89 h3 with ⟨a,b,c,hab,hbc,hca⟩;by_cases h1:a.val % 2=b.val % 2
 . exact no_par_zmod a b hab h1
 .
  by_cases h2:b.val % 2=c.val % 2
  . exact no_par_zmod b c hbc h2
  . exact no_par_zmod c a hca (by omega)
private lemma d102 {n m:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hmax:∀ i:ZMod n,G.degree i+G.degree (i+1)<=n-1)
  (hM:G.degree (0:ZMod n)+G.degree (1:ZMod n)=n-1)
  (hr2:G.degree (0:ZMod n)-G.degree (1:ZMod n)=2)
  (hm_lo:3<=m) (hm_odd:m % 2=1) (hm_hi:m+2<=n-2)
  (hA:∀ k < n,((k:ℕ):ZMod n)∈(G.neighborFinset 0).image (·+1)<->
   (k < m/\k % 2=0)\/(m < k/\k<=m+2)\/(m+2 < k/\(k-(m+2)) % 2=0))
  (hC:∀ k < n,((k:ℕ):ZMod n)∈(G.neighborFinset 1).image (· - 1)<->
   (k < m/\k % 2=1)\/(m+2 < k/\(k-(m+2)) % 2=1)) :
  ∑ i:ZMod n,(G.degree i+G.degree (i+1))<=(n-1) ^ 2+4:=by
 set t:=G.degree (1:ZMod n)
 have hS_m:G.Adj (0:ZMod n) (m:ZMod n):=by have hmem:=(hA (m+1) (by omega)).mpr (Or.inr (Or.inl ⟨by omega,by omega⟩));simp only[mem_image,SimpleGraph.mem_neighborFinset] at hmem;rcases hmem with ⟨u,h0u,heq⟩;exact (show u=(m:ZMod n) by push_cast at heq;linear_combination heq) ▸ h0u
 have hS_m1:G.Adj (0:ZMod n) ((m+1:ℕ):ZMod n):=by have hmem:=(hA (m+2) (by omega)).mpr (Or.inr (Or.inl ⟨by omega,by omega⟩));simp only[mem_image,SimpleGraph.mem_neighborFinset] at hmem;rcases hmem with ⟨u,h0u,heq⟩;exact (show u=((m+1:ℕ):ZMod n) by push_cast at heq ⊢;linear_combination heq) ▸ h0u
 have hT_ev:∀ k < n,((2<=k/\k < m/\k % 2=0)\/(m+4<=k/\k<=n-2/\k % 2=1))->
   G.Adj (1:ZMod n) (k:ZMod n):=by
  intro k hk hcond;have hmem:=(hC (k-1) (by omega)).mpr (by rcases hcond with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> omega);simp only[mem_image,SimpleGraph.mem_neighborFinset] at hmem;rcases hmem with ⟨v,h1v,heq⟩;have h1:((k-1+1:ℕ):ZMod n)=(k:ZMod n):=by congr 1;omega
  push_cast at h1;exact (show v=(k:ZMod n) by linear_combination heq+h1) ▸ h1v
 have hdeg_m2:G.degree ((m+2:ℕ):ZMod n)<=2:=by
  have hsub:G.neighborFinset ((m+2:ℕ):ZMod n)⊆
    {((m+1:ℕ):ZMod n),((m+3:ℕ):ZMod n)}:=by
   intro x hx;have hwx:G.Adj ((m+2:ℕ):ZMod n) x:=(G.mem_neighborFinset _ _).mp hx;have hxlt:x.val < n:=ZMod.val_lt x;by_cases hx0:x.val=0
   .
    exfalso;have hx':x=0:=by rw[← zv x,hx0,Nat.cast_zero]
    have hmem:((m+3:ℕ):ZMod n)∈(G.neighborFinset 0).image (·+1):=by simp only[mem_image,SimpleGraph.mem_neighborFinset];exact ⟨((m+2:ℕ):ZMod n),(hx' ▸ hwx).symm,by push_cast;ring⟩
    have:=(hA (m+3) (by omega)).mp hmem;omega
   by_cases hx_lt:x.val<=m-2
   .
    exfalso;by_cases hxo:x.val % 2=1
    .
     have h1v:=hT_ev (x.val+1) (by omega) (Or.inl ⟨by omega,by omega,by omega⟩)
     exact d61 (by omega) hcyc hno hm_lo (by omega) (by omega) (by omega)
      hS_m h1v (by simpa[Nat.add_sub_cancel,zv] using hwx)
    .
     have h1v:=hT_ev (x.val+2) (by omega) (Or.inl ⟨by omega,by omega,by omega⟩)
     have hwx':G.Adj (((m+1)+1:ℕ):ZMod n) (((x.val+2)-2:ℕ):ZMod n):=by rw[Nat.add_sub_cancel,zv];exact hwx
     exact d48 (by omega) hcyc hno (by omega) (by omega) (by omega) (by omega)
      hS_m1 h1v hwx'
   by_cases hxm1:x.val=m-1
   ·
    exfalso
    have hadj:G.Adj ((m+2:ℕ):ZMod n) ((m-1:ℕ):ZMod n):=by rw[← hxm1,zv];exact hwx
    by_cases hmn4:m=n-4
    ·
     refine arc2 (by omega) hcyc hno 0 (m-1) true m (m+2) false (by omega) ?_ ?_
     . dsimp[arcL,arcH];exact hadj.symm
     . dsimp[arcL,arcH];simpa using hS_m.symm
    ·
     refine arc4 (by omega) hcyc hno 0 0 true m (m+2) true 1 (m-1) false (m+4) (n-1) true (by omega) ?_ ?_ ?_ ?_
     . dsimp[arcL,arcH];simpa using hS_m
     . dsimp[arcL,arcH];exact hadj
     . dsimp[arcL,arcH];simpa using hT_ev (m+4) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)
     . dsimp[arcL,arcH];rw[d27 (by omega)];exact hcyc _
   by_cases hxm:x.val=m
   .
    exfalso;have h1:((m+2:ℕ):ZMod n)=(m:ZMod n)+2:=by push_cast;ring
    have hx':x=(m:ZMod n):=by rw[← hxm,zv]
    exact d47 (by omega) hcyc hno (m:ZMod n) (by rw[← h1,← hx'];exact hwx.symm)
   by_cases hxmp1:x.val=m+1
   . apply mem_insert.mpr;left;rw[← hxmp1,zv]
   by_cases hxmp2:x.val=m+2
   .
    exfalso;exact G.loopless.irrefl _
     ((by rw[← hxmp2,zv]:x=((m+2:ℕ):ZMod n)) ▸ hwx)
   by_cases hxmp3:x.val=m+3
   . apply mem_insert.mpr;right;rw[mem_singleton,← hxmp3,zv]
   by_cases hxmp4:x.val=m+4
   .
    exfalso
    have hx':x=((m+2:ℕ):ZMod n)+2:=by rw[← zv x,hxmp4];push_cast;ring
    exact d47 (by omega) hcyc hno _ (hx' ▸ hwx)
   ·
    exfalso;by_cases hxe:x.val % 2=0
    .
     have h1v:=hT_ev (x.val-1) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)
     have hwx':G.Adj ((m+2:ℕ):ZMod n) (((x.val-1)+1:ℕ):ZMod n):=by
      have:x.val-1+1=x.val:=by omega
      rw[this,zv];exact hwx
     exact d62 (by omega) hcyc hno hm_lo (by omega) (by omega) (by omega)
      hS_m h1v hwx'
    .
     have h1v:=hT_ev (x.val-2) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)
     have hwx':G.Adj (((m+1)+1:ℕ):ZMod n) (((x.val-2)+2:ℕ):ZMod n):=by
      have:x.val-2+2=x.val:=by omega
      rw[this,zv];exact hwx
     exact d49 (by omega) hcyc hno (by omega) (by omega) (by omega) (by omega)
      hS_m1 h1v hwx'
  rw[← G.card_neighborFinset_eq_degree];exact (card_le_card hsub).trans card_le_two
 have hdeg2:G.degree (2:ZMod n)<=t+1:=by have h:=d59 (by omega) hcyc hno;split_ifs at h <;> omega
 have hdeg_m1:G.degree ((m+1:ℕ):ZMod n)<=t+2:=by
  have h:=d53 (by omega) hcyc hno 0 (m:ZMod n) hS_m;have e1:(0:ZMod n)+1=1:=by ring
  have e2:(m:ZMod n)+1=((m+1:ℕ):ZMod n):=by push_cast;ring
  have hnot1:¬ G.Adj (1:ZMod n) ((m+1:ℕ):ZMod n):=by
   intro hadj
   have hmem:(m:ZMod n)∈(G.neighborFinset 1).image (· - 1):=by simp only[mem_image,SimpleGraph.mem_neighborFinset];exact ⟨((m+1:ℕ):ZMod n),hadj,by push_cast;ring⟩
   have:=(hC m (by omega)).mp hmem;omega
  rw[e1,e2,if_neg hnot1] at h;omega
 have hdeg_m3:G.degree ((m+3:ℕ):ZMod n)<=t+1:=by
  have h1m4:G.Adj (1:ZMod n) ((m+4:ℕ):ZMod n):=by
   by_cases hmn4:m=n-4
   .
    have h0:((m+4:ℕ):ZMod n)=0:=by
     have:m+4=n:=by omega
     rw[this,ZMod.natCast_self]
    rw[h0];have h01:G.Adj (0:ZMod n) 1:=by simpa[show (0:ZMod n)+1=1 by ring] using hcyc 0
    exact h01.symm
   . exact hT_ev (m+4) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)
  have h:=d54 (by omega) hcyc hno 1 ((m+4:ℕ):ZMod n) h1m4;have e1:(1:ZMod n)-1=0:=by ring
  have e2:((m+4:ℕ):ZMod n)-1=((m+3:ℕ):ZMod n):=by push_cast;ring
  rw[e1,e2] at h;omega
 set E:Finset (ZMod n):={(1:ZMod n),((m+1:ℕ):ZMod n),((m+2:ℕ):ZMod n)}
 let f:ZMod n->ℕ:=fun i=>
  if i=1 then 1 else if i=((m+1:ℕ):ZMod n) then t-2 else t-1
 have h1v:(1:ZMod n).val=1:=ZMod.val_one'' (by omega)
 have hm1v:((m+1:ℕ):ZMod n).val=m+1:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
 have hm2v:((m+2:ℕ):ZMod n).val=m+2:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
 have hne12:(1:ZMod n)≠((m+1:ℕ):ZMod n):=fun h=>by
  have:=congrArg ZMod.val h;rw[h1v,hm1v] at this;omega
 have hne13:(1:ZMod n)≠((m+2:ℕ):ZMod n):=fun h=>by
  have:=congrArg ZMod.val h;rw[h1v,hm2v] at this;omega
 have hne23:((m+1:ℕ):ZMod n)≠((m+2:ℕ):ZMod n):=fun h=>by
  have:=congrArg ZMod.val h;rw[hm1v,hm2v] at this;omega
 have hf:∀ i∈E,G.degree i+G.degree (i+1)+f i<=n-1:=by
  intro i hi;simp only[E,mem_insert,mem_singleton] at hi;rcases hi with rfl|rfl|rfl
  . dsimp only [f];rw[if_pos rfl,show (1:ZMod n)+1=2 by ring];omega
  .
   dsimp only [f];rw[if_neg hne12.symm,if_pos rfl,
    show ((m+1:ℕ):ZMod n)+1=((m+2:ℕ):ZMod n) by push_cast;ring];omega
  .
   dsimp only [f];rw[if_neg hne13.symm,if_neg hne23.symm,
    show ((m+2:ℕ):ZMod n)+1=((m+3:ℕ):ZMod n) by push_cast;ring];omega
 have hsum:=d91 (fun i=>G.degree i) hmax E f hf
 have h1_not:(1:ZMod n)∉({((m+1:ℕ):ZMod n),((m+2:ℕ):ZMod n)} :
   Finset (ZMod n)):=by
  simp only[mem_insert,mem_singleton];push Not;exact ⟨hne12,hne13⟩
 have h2_not:((m+1:ℕ):ZMod n)∉({((m+2:ℕ):ZMod n)}:Finset (ZMod n)):=by rw[mem_singleton];exact hne23
 have hfsum:∑ i∈E,f i=f 1+f ((m+1:ℕ):ZMod n)+f ((m+2:ℕ):ZMod n):=by dsimp only [E];rw[sum_insert h1_not,sum_insert h2_not,sum_singleton];ring
 rw[hfsum] at hsum
 have hval:f 1+f ((m+1:ℕ):ZMod n)+f ((m+2:ℕ):ZMod n)>=n-5:=by dsimp only [f];rw[if_pos rfl,if_neg hne12.symm,if_pos rfl,if_neg hne13.symm,if_neg hne23.symm];omega
 have halg:(n-1) ^ 2+4+(n-5)=n*(n-1):=by zify [show 1<=n by omega,show 5<=n by omega];ring
 omega
private lemma d103 {n m r t:ℕ}
  (hn:7<=n) (hr3:3<=r) (hm_lo:3<=m) (hm_hi:m+r<=n-2)
  (ht2:2<=t) (hnt:2*t+r=n-1) :
  (r-1+(if m=3 then 1 else 0))+(if m > 3 then r-2 else 0)+
   (if m+r < n-2 then r-2 else 0)+
   ((t-r-2)+(r-3)*(2*t-6)+
    (if m+r=n-2 then max (2*t-6) (t-(if r=3 then 2 else 1)) else 2*t-6)+
    (if m+r < n-2 then t-2 else max (t-2) (r-1)))>=n-5:=by
 have hprod:(r-3)*(2*t-6)>=0:=Nat.zero_le _
 have hprod2:4<=t->(r-3)*(2*t-6)>=2*(r-3):=fun ht4=>by
  calc (r-3)*(2*t-6)>=(r-3)*2:=Nat.mul_le_mul_left _ (by omega)
   _=2*(r-3):=Nat.mul_comm _ _
 by_cases hm3:m=3
 .
  rw[if_pos hm3,if_neg (by omega)];by_cases hmid:m+r < n-2
  .
   rw[if_pos hmid,if_pos hmid,if_neg (show ¬ (m+r=n-2) by omega)];by_cases ht4:4<=t
   . have:=hprod2 ht4;omega
   . omega
  .
   rw[if_neg hmid,if_neg hmid,if_pos (show m+r=n-2 by omega)];by_cases hr3':r=3
   .
    rw[if_pos hr3'];by_cases ht4:4<=t
    . have:=hprod2 ht4;omega
    . omega
   .
    rw[if_neg hr3'];by_cases ht4:4<=t
    . have:=hprod2 ht4;omega
    . omega
 .
  rw[if_neg hm3,if_pos (by omega)];by_cases hmid:m+r < n-2
  .
   rw[if_pos hmid,if_pos hmid,if_neg (show ¬ (m+r=n-2) by omega)];by_cases ht4:4<=t
   . have:=hprod2 ht4;omega
   . omega
  .
   rw[if_neg hmid,if_neg hmid,if_pos (show m+r=n-2 by omega)];by_cases hr3':r=3
   .
    rw[if_pos hr3'];by_cases ht4:4<=t
    . have:=hprod2 ht4;omega
    . omega
   .
    rw[if_neg hr3'];by_cases ht4:4<=t
    . have:=hprod2 ht4;omega
    . omega
private lemma d104 {n m r:ℕ} [NeZero n] (hr3:3<=r) (hm_hi:m+r<=n-2)
  (f:ZMod n->ℕ) (a b c d:ℕ)
  (h0:f ((m+1:ℕ):ZMod n)=a)
  (hr1:f ((m+r:ℕ):ZMod n)=b)
  (hr2:f ((m+r-1:ℕ):ZMod n)=c)
  (hmid:∀ j:ℕ,1<=j->j < r-2->f ((m+1+j:ℕ):ZMod n)=d) :
  ∑ i∈(range r).image (fun j:ℕ=>((m+1+j:ℕ):ZMod n)),f i=
   a+(r-3)*d+c+b:=by
 have hinj:Set.InjOn (fun j:ℕ=>((m+1+j:ℕ):ZMod n)) (range r):=by
  intro x hx y hy heq;simp only[Finset.mem_coe,mem_range] at hx hy
  have:=congrArg ZMod.val heq
  rw[ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),
   Nat.mod_eq_of_lt (by omega)] at this;omega
 rw[sum_image hinj]
 have hsplit:range r=
   insert 0 (insert (r-1) (insert (r-2) ((range (r-2)).erase 0))):=by
  ext j;simp only[mem_insert,mem_erase,mem_range];omega
 have h0_not:(0:ℕ)∉insert (r-1) (insert (r-2) ((range (r-2)).erase 0)):=by simp only[mem_insert,mem_erase,mem_range];omega
 have hr1_not:r-1∉insert (r-2) ((range (r-2)).erase 0):=by simp only[mem_insert,mem_erase,mem_range];omega
 have hr2_not:r-2∉(range (r-2)).erase 0:=by simp only[mem_erase,mem_range];omega
 rw[hsplit,sum_insert h0_not,sum_insert hr1_not,sum_insert hr2_not]
 have hmid_eq:∀ j∈(range (r-2)).erase 0,f ((m+1+j:ℕ):ZMod n)=d:=by intro j hj;simp only[mem_erase,mem_range] at hj;exact hmid j (by omega) hj.2
 rw[sum_congr rfl hmid_eq,sum_const,
  card_erase_of_mem (mem_range.mpr (by omega)),card_range,smul_eq_mul]
 have h0':f ((m+1+0:ℕ):ZMod n)=a:=by simpa using h0
 have hr1':f ((m+1+(r-1):ℕ):ZMod n)=b:=by rw[show m+1+(r-1)=m+r by omega];exact hr1
 have hr2':f ((m+1+(r-2):ℕ):ZMod n)=c:=by rw[show m+1+(r-2)=m+r-1 by omega];exact hr2
 rw[h0',hr1',hr2',show r-2-1=r-3 by omega];ring
private lemma d105 {n m r t:ℕ} [NeZero n]
  (hn:7<=n) (hr3:3<=r) (hm_lo:3<=m) (hm_hi:m+r<=n-2)
  (ht2:2<=t) (hnt:2*t+r=n-1) :
  let E1:Finset (ZMod n):=
   {(1:ZMod n)}∪(if m > 3 then {(2:ZMod n)} else ∅)∪
   (if m+r < n-2 then {((n-2:ℕ):ZMod n)} else ∅)
  let E2:Finset (ZMod n):=(range r).image (fun j:ℕ=>((m+1+j:ℕ):ZMod n))
  let f:ZMod n->ℕ:=fun i=>
   if i.val=1 then r-1+(if m=3 then 1 else 0)
   else if i.val=2 then r-2
   else if i.val=n-2/\m+r < n-2 then r-2
   else if i.val=m+1 then t-r-2
   else if i.val=m+r then
    if m+r < n-2 then t-2 else max (t-2) (r-1)
   else if i.val=m+r-1/\m+r=n-2 then
    max (2*t-6) (t-(if r=3 then 2 else 1))
   else 2*t-6
  n-5<=∑ i∈E1∪E2,f i:=by
 intro E1 E2 f
 have hE1_disj_E2:Disjoint E1 E2:=by
  rw[Finset.disjoint_left];intro x hx1 hx2;simp only[E1,E2,mem_union,mem_singleton,mem_image,mem_range] at hx1 hx2;rcases hx2 with ⟨j,hj,rfl⟩
  have hv:((m+1+j:ℕ):ZMod n).val=m+1+j:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  rcases hx1 with (h1|h2)|hn2
  . have:=congrArg ZMod.val h1;rw[hv,ZMod.val_one'' (by omega)] at this;omega
  .
   split_ifs at h2 with hm3
   .
    simp only[mem_singleton] at h2
    have:=congrArg ZMod.val h2
    rw[hv,show (2:ZMod n).val=2 by
     rw[show (2:ZMod n)=((2:ℕ):ZMod n) by norm_num,ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]] at this;omega
   . simp at h2
  .
   split_ifs at hn2 with hmid
   .
    simp only[mem_singleton] at hn2
    have:=congrArg ZMod.val hn2
    rw[hv,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)] at this;omega
   . simp at hn2
 have hE1_sum:∑ i∈E1,f i=
   (r-1+(if m=3 then 1 else 0))+(if m > 3 then r-2 else 0)+
   (if m+r < n-2 then r-2 else 0):=by
  have h1v:(1:ZMod n).val=1:=ZMod.val_one'' (by omega)
  have h2v:(2:ZMod n).val=2:=by
   rw[show (2:ZMod n)=((2:ℕ):ZMod n) by norm_num,ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega)]
  have hn2v:((n-2:ℕ):ZMod n).val=n-2:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have h12:(1:ZMod n)≠2:=fun h=>by
   have:=congrArg ZMod.val h;rw[h1v,h2v] at this;omega
  have h1n2:(1:ZMod n)≠((n-2:ℕ):ZMod n):=fun h=>by
   have:=congrArg ZMod.val h;rw[h1v,hn2v] at this;omega
  have h2n2:(2:ZMod n)≠((n-2:ℕ):ZMod n):=fun h=>by
   have:=congrArg ZMod.val h;rw[h2v,hn2v] at this;omega
  have hdisj_12_n2:Disjoint
    (({(1:ZMod n)}:Finset (ZMod n))∪(if m > 3 then {(2:ZMod n)} else ∅))
    (if m+r < n-2 then {((n-2:ℕ):ZMod n)} else (∅:Finset (ZMod n))):=by
   by_cases hmid:m+r < n-2
   .
    rw[if_pos hmid,disjoint_singleton_right,mem_union,mem_singleton];push Not;refine ⟨h1n2.symm,?_⟩;by_cases hm3:m > 3
    . rw[if_pos hm3,mem_singleton];exact h2n2.symm
    . rw[if_neg hm3];exact notMem_empty _
   . rw[if_neg hmid];exact disjoint_empty_right _
  dsimp only [E1];rw[sum_union hdisj_12_n2]
  have hA1:∑ i∈(({(1:ZMod n)}:Finset (ZMod n))∪(if m > 3 then {(2:ZMod n)} else ∅)),
    f i=(r-1+(if m=3 then 1 else 0))+(if m > 3 then r-2 else 0):=by
   by_cases hm3:m > 3
   .
    rw[if_pos hm3,if_neg (by omega),if_pos hm3,
     sum_union (disjoint_singleton.mpr h12),
     sum_singleton,sum_singleton]
    dsimp only [f];rw[if_pos h1v,if_neg (by omega),if_pos h2v,if_neg (by omega)]
   . rw[if_neg hm3,if_pos (by omega),if_neg hm3,union_empty,sum_singleton];dsimp only [f];rw[if_pos h1v,if_pos (by omega)]
  have hA2:∑ i∈(if m+r < n-2 then {((n-2:ℕ):ZMod n)} else (∅:Finset (ZMod n))),
    f i=if m+r < n-2 then r-2 else 0:=by
   by_cases hmid:m+r < n-2
   . rw[if_pos hmid,if_pos hmid,sum_singleton];dsimp only [f];rw[hn2v,if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,hmid⟩]
   . rw[if_neg hmid,if_neg hmid,sum_empty]
  rw[hA1,hA2]
 have hE2_sum:∑ i∈E2,f i=
   (t-r-2)+(r-3)*(2*t-6)+
   (if m+r=n-2 then max (2*t-6) (t-(if r=3 then 2 else 1)) else 2*t-6)+
   (if m+r < n-2 then t-2 else max (t-2) (r-1)):=by
  refine d104 hr3 hm_hi f _ _ _ _ ?_ ?_ ?_ ?_
  .
   have hv:((m+1:ℕ):ZMod n).val=m+1:=by
    rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
   dsimp only [f];rw[hv,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  .
   have hv:((m+r:ℕ):ZMod n).val=m+r:=by
    rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
   dsimp only [f];rw[hv,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  .
   have hv:((m+r-1:ℕ):ZMod n).val=m+r-1:=by
    rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
   dsimp only [f]
   rw[hv,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega)]
   by_cases hend:m+r=n-2
   . rw[if_pos ⟨rfl,hend⟩,if_pos hend]
   . rw[if_neg (fun h=>hend h.2),if_neg hend]
  .
   intro j hj1 hj2
   have hv:((m+1+j:ℕ):ZMod n).val=m+1+j:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
   dsimp only [f]
   rw[hv,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)]
 rw[sum_union hE1_disj_E2,hE1_sum,hE2_sum];exact d103 hn hr3 hm_lo hm_hi ht2 hnt
private lemma d106 {n m r:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hmax:∀ i:ZMod n,G.degree i+G.degree (i+1)<=n-1)
  (hM:G.degree (0:ZMod n)+G.degree (1:ZMod n)=n-1)
  (hr_eq:G.degree (0:ZMod n)-G.degree (1:ZMod n)=r)
  (hr3:3<=r) (hm_lo:3<=m) (hm_odd:m % 2=1) (hm_hi:m+r<=n-2)
  (hA:∀ k < n,((k:ℕ):ZMod n)∈(G.neighborFinset 0).image (·+1)<->
   (k < m/\k % 2=0)\/(m < k/\k<=m+r)\/(m+r < k/\(k-(m+r)) % 2=0))
  (hC:∀ k < n,((k:ℕ):ZMod n)∈(G.neighborFinset 1).image (· - 1)<->
   (k < m/\k % 2=1)\/(m+r < k/\(k-(m+r)) % 2=1)) :
  ∑ i:ZMod n,(G.degree i+G.degree (i+1))<=(n-1) ^ 2+4:=by
 set t:=G.degree (1:ZMod n);set S:=G.neighborFinset (0:ZMod n);set T:=G.neighborFinset (1:ZMod n)
 have ht2:2<=t:=by
  have h0:(0:ZMod n)∈T:=(G.mem_neighborFinset _ _).mpr
   (by simpa[show (0:ZMod n)+1=1 by ring] using (hcyc 0).symm)
  have h2:(2:ZMod n)∈T:=(G.mem_neighborFinset _ _).mpr
   (by simpa[show (1:ZMod n)+1=2 by ring] using hcyc 1)
  have h02:(0:ZMod n)≠2:=fun h=>by
   have:=congrArg ZMod.val h
   rw[ZMod.val_zero,show (2:ZMod n).val=2 by
    rw[show (2:ZMod n)=((2:ℕ):ZMod n) by norm_num,ZMod.val_natCast,
     Nat.mod_eq_of_lt (by omega)]] at this;omega
  have hle:({(0:ZMod n),(2:ZMod n)}:Finset (ZMod n)).card<=T.card:=
   card_le_card (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> assumption)
  rw[card_pair h02,G.card_neighborFinset_eq_degree] at hle;exact hle
 have hS_block:∀ u,m<=u->u<=m+r-1->G.Adj (0:ZMod n) (u:ZMod n):=by
  intro u h1 h2;have hmem:=(hA (u+1) (by omega)).mpr (Or.inr (Or.inl ⟨by omega,by omega⟩));simp only[mem_image] at hmem;rcases hmem with ⟨x,h0x,heq⟩
  exact (show x=(u:ZMod n) by push_cast at heq;linear_combination heq) ▸
   (G.mem_neighborFinset _ _).mp h0x
 have hT_iso:∀ v∈T,v+1∉T:=by
  intro v hv hv1;have h1:v-1∈T.image (· - 1):=mem_image.mpr ⟨v,hv,rfl⟩;have h2:v∈T.image (· - 1):=mem_image.mpr ⟨v+1,hv1,by ring⟩;have hvlt:v.val < n:=ZMod.val_lt v;have h2c:=(hC v.val hvlt).mp (by rw[zv];exact h2);by_cases hv0:v.val=0
  . omega
  .
   have h1c:=(hC (v.val-1) (by omega)).mp (by
    have heq:((v.val-1:ℕ):ZMod n)=v-1:=by
     have ha:((v.val-1+1:ℕ):ZMod n)=(v.val:ZMod n):=by congr 1;omega
     push_cast at ha;rw[zv] at ha;linear_combination ha
    rw[heq];exact h1)
   omega
 have hqT:(T.filter (fun v=>v+1∉T)).card=t:=by
  have:T.filter (fun v=>v+1∉T)=T:=filter_true_of_mem hT_iso
  rw[this,G.card_neighborFinset_eq_degree]
 have hGoodT:t-1<=(T.filter (fun v=>v+1∉T/\v+2∈T)).card:=by
  have hsub:T \ {((m-1:ℕ):ZMod n)}⊆T.filter (fun v=>v+1∉T/\v+2∈T):=by
   intro v hv;rw[mem_sdiff,mem_singleton] at hv;refine mem_filter.mpr ⟨hv.1,hT_iso v hv.1,?_⟩;have h1:v-1∈T.image (· - 1):=mem_image.mpr ⟨v,hv.1,rfl⟩;have hvlt:v.val < n:=ZMod.val_lt v;have hne_m1:v.val≠m-1:=fun h=>hv.2 (by rw[← h,zv]);by_cases hv0:v.val=0
   .
    have hv_eq:v=0:=by rw[← zv v,hv0,Nat.cast_zero]
    rw[hv_eq,zero_add];exact (G.mem_neighborFinset _ _).mpr (by simpa[show (1:ZMod n)+1=2 by ring] using hcyc 1)
   .
    have h1c:=(hC (v.val-1) (by omega)).mp (by
     have heq:((v.val-1:ℕ):ZMod n)=v-1:=by
      have ha:((v.val-1+1:ℕ):ZMod n)=(v.val:ZMod n):=by congr 1;omega
      push_cast at ha;rw[zv] at ha;linear_combination ha
     rw[heq];exact h1)
    by_cases hvn2:v.val=n-2
    .
     have hv_eq:v+2=0:=by
      rw[← zv v,hvn2];exact d26 (by omega)
     rw[hv_eq]
     exact (G.mem_neighborFinset _ _).mpr
      (by simpa[show (0:ZMod n)+1=1 by ring] using (hcyc 0).symm)
    .
     have hmem:((v.val+1:ℕ):ZMod n)∈T.image (· - 1):=
      (hC (v.val+1) (by omega)).mpr (by omega)
     simp only[mem_image] at hmem;rcases hmem with ⟨w,hw,heq⟩
     have hwv:w=v+2:=by push_cast at heq;rw[zv] at heq;linear_combination heq
     exact hwv ▸ hw
  have hle:=card_le_card hsub;have hsdiff:=le_card_sdiff {((m-1:ℕ):ZMod n)} T;rw[card_singleton,G.card_neighborFinset_eq_degree] at hsdiff;omega
 have hdeg2:G.degree (2:ZMod n)+(if m=3 then 1 else 0)<=t+1:=by
  have h:=d59 (by omega) hcyc hno;split_ifs with hm3
  .
   have h04:G.Adj (0:ZMod n) (4:ZMod n):=by
    simpa[hm3] using hS_block 4 (by omega) (by omega)
   rw[if_pos h04] at h;omega
  . split_ifs at h <;> omega
 have hdeg3:m > 3->G.degree (3:ZMod n)<=t+1:=by
  intro hm3;have hmem:=(hC 3 (by omega)).mpr (Or.inl ⟨hm3,by omega⟩);simp only[mem_image] at hmem;rcases hmem with ⟨v,h1v,heq⟩;have hv4:v=4:=by linear_combination heq
  have h:=d54 (by omega) hcyc hno 1 4
   (hv4 ▸ (G.mem_neighborFinset _ _).mp h1v)
  have e1:(1:ZMod n)-1=0:=by ring
  have e2:(4:ZMod n)-1=3:=by ring
  rw[e1,e2] at h;omega
 have hdeg_m1:G.degree ((m+1:ℕ):ZMod n)<=t+r:=by
  have h:=d53 (by omega) hcyc hno 0 (m:ZMod n) (hS_block m (by omega) (by omega));have e1:(0:ZMod n)+1=1:=by ring
  have e2:(m:ZMod n)+1=((m+1:ℕ):ZMod n):=by push_cast;ring
  have hnot1:¬ G.Adj (1:ZMod n) ((m+1:ℕ):ZMod n):=by
   intro hadj
   have hmem:(m:ZMod n)∈T.image (· - 1):=
    mem_image.mpr ⟨((m+1:ℕ):ZMod n),(G.mem_neighborFinset _ _).mpr hadj,by push_cast;ring⟩
   have:=(hC m (by omega)).mp hmem;omega
  rw[e1,e2,if_neg hnot1] at h;omega
 have hdeg_m2:G.degree ((m+2:ℕ):ZMod n)<=r+2:=by
  have h:=d74 hn hcyc hno (u:=m) hm_lo (by omega)
   (hS_block m (by omega) (by omega)) (hS_block (m+1) (by omega) (by omega))
  rw[hqT] at h;split_ifs at h <;> omega
 have hdeg_high:∀ k,m+3<=k->k<=m+r->G.degree (k:ZMod n)<=r+1:=by
  intro k hk1 hk2
  have h1:G.Adj (0:ZMod n) ((k-2+1:ℕ):ZMod n):=by
   have:k-2+1=k-1:=by omega
   rw[this];exact hS_block (k-1) (by omega) (by omega)
  have h:=d74 hn hcyc hno (u:=k-2) (by omega) (by omega)
   (hS_block (k-2) (by omega) (by omega)) h1
  have hk_eq:k-2+2=k:=by omega
  have hm_eq:k-2-1=k-3:=by omega
  rw[hk_eq,hm_eq,hqT,if_pos (hS_block (k-3) (by omega) (by omega))] at h;omega
 have hpair_111:∀ k,m+2<=k->k<=m+r-1->
   G.degree (k:ZMod n)+G.degree ((k+1:ℕ):ZMod n)<=r+6:=by
  intro k hk1 hk2
  have h1:G.Adj (0:ZMod n) ((k-1-1:ℕ):ZMod n):=by
   have:k-1-1=k-2:=by omega
   rw[this];exact hS_block (k-2) (by omega) (by omega)
  have h2:G.Adj (0:ZMod n) ((k-1+1:ℕ):ZMod n):=by
   have:k-1+1=k:=by omega
   rw[this];exact hS_block k (by omega) (by omega)
  have h:=d76 hn hcyc hno (u:=k-1) (by omega) (by omega)
   h1 (hS_block (k-1) (by omega) (by omega)) h2
  have e1:k-1+1=k:=by omega
  have e2:k-1+2=k+1:=by omega
  rw[e1,e2] at h;dsimp only [T] at hGoodT;omega
 have hdeg_n2_all:G.degree ((n-2:ℕ):ZMod n)<=t+1:=by have h:=d60 (by omega) hcyc hno;split_ifs at h <;> omega
 have hdeg_n2:m+r=n-2->G.degree ((n-2:ℕ):ZMod n)<=t:=by
  intro hend;have h:=d60 (by omega) hcyc hno
  have hnot:¬ G.Adj (1:ZMod n) ((n-2:ℕ):ZMod n):=by
   intro hadj
   have hmem:((n-3:ℕ):ZMod n)∈T.image (· - 1):=by
    refine mem_image.mpr ⟨((n-2:ℕ):ZMod n),(G.mem_neighborFinset _ _).mpr hadj,?_⟩;have h1:((n-3+1:ℕ):ZMod n)=((n-2:ℕ):ZMod n):=by congr 1;omega
    push_cast at h1;linear_combination -h1
   have:=(hC (n-3) (by omega)).mp hmem;omega
  rw[if_neg hnot] at h;omega
 have hdeg_n1:G.degree ((n-1:ℕ):ZMod n)<=t+1:=by
  have h:=d81 (by omega) hcyc hno
  have hk:(S∩T.image (·+1)).card<=t:=by
   calc (S∩T.image (·+1)).card<=(T.image (·+1)).card:=card_le_card inter_subset_right
    _<=T.card:=card_image_le
    _=t:=G.card_neighborFinset_eq_degree 1
  dsimp only [S,T] at hk;dsimp only [t] at hM ⊢;omega
 have hdeg_exit_mid:m+r < n-2->G.degree ((m+r+1:ℕ):ZMod n)<=t+1:=by
  intro hmid;have hmem:=(hC (m+r+1) (by omega)).mpr (Or.inr ⟨by omega,by omega⟩);simp only[mem_image] at hmem;rcases hmem with ⟨v,h1v,heq⟩;have hv:v=((m+r+2:ℕ):ZMod n):=by push_cast at heq ⊢;linear_combination heq
  have h:=d54 (by omega) hcyc hno 1 ((m+r+2:ℕ):ZMod n)
   (hv ▸ (G.mem_neighborFinset _ _).mp h1v)
  have e1:(1:ZMod n)-1=0:=by ring
  have e2:((m+r+2:ℕ):ZMod n)-1=((m+r+1:ℕ):ZMod n):=by push_cast;ring
  rw[e1,e2] at h;split_ifs at h <;> omega
 set E1:Finset (ZMod n):={(1:ZMod n)}∪(if m > 3 then {(2:ZMod n)} else ∅)∪
  (if m+r < n-2 then {((n-2:ℕ):ZMod n)} else ∅)
 set E2:Finset (ZMod n):=((range r).image (fun j=>((m+1+j:ℕ):ZMod n)))
 let f:ZMod n->ℕ:=fun i=>
  if i.val=1 then r-1+(if m=3 then 1 else 0)
  else if i.val=2 then r-2
  else if i.val=n-2/\m+r < n-2 then r-2
  else if i.val=m+1 then t-r-2
  else if i.val=m+r then
   if m+r < n-2 then t-2 else max (t-2) (r-1)
  else if i.val=m+r-1/\m+r=n-2 then
   max (2*t-6) (t-(if r=3 then 2 else 1))
  else 2*t-6
 have hf:∀ i∈E1∪E2,G.degree i+G.degree (i+1)+f i<=n-1:=by
  intro i hi;simp only[mem_union,E1,E2,mem_singleton,mem_image,mem_range] at hi;rcases hi with ((rfl|h2)|hn2)|⟨j,hj,rfl⟩
  . have h1v:(1:ZMod n).val=1:=ZMod.val_one'' (by omega);dsimp only [f];rw[if_pos h1v,show (1:ZMod n)+1=2 by ring];omega
  .
   split_ifs at h2 with hm3
   .
    simp only[mem_singleton] at h2;subst h2
    have h2v:(2:ZMod n).val=2:=by
     rw[show (2:ZMod n)=((2:ℕ):ZMod n) by norm_num,ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
    dsimp only [f];rw[if_neg (by omega),if_pos h2v,show (2:ZMod n)+1=3 by ring]
    have:=hdeg3 hm3;omega
   . simp at h2
  .
   split_ifs at hn2 with hmid
   .
    simp only[mem_singleton] at hn2;subst hn2
    have hn2v:((n-2:ℕ):ZMod n).val=n-2:=by rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    dsimp only [f];rw[hn2v,if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,hmid⟩]
    have hsucc:((n-2:ℕ):ZMod n)+1=((n-1:ℕ):ZMod n):=by
     have:n-2+1=n-1:=by omega
     rw[← this];push_cast;ring
    rw[hsucc];omega
   . simp at hn2
  .
   have hv:((m+1+j:ℕ):ZMod n).val=m+1+j:=by
    rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
   have hsucc:((m+1+j:ℕ):ZMod n)+1=((m+1+j+1:ℕ):ZMod n):=by push_cast;ring
   have hmx:=hmax ((m+1+j:ℕ):ZMod n);rw[hsucc] at hmx ⊢;dsimp only [f];rw[hv,if_neg (by omega),if_neg (by omega),if_neg (by omega)];by_cases hj0:j=0
   .
    subst hj0;rw[if_pos (by omega)];have he1:m+1+0=m+1:=by omega
    have he2:m+1+0+1=m+2:=by omega
    rw[he1,he2] at hmx ⊢;omega
   rw[if_neg (by omega)];by_cases hjlast:j=r-1
   .
    rw[if_pos (by omega)];have he1:m+1+j=m+r:=by omega
    rw[he1] at hmx ⊢;have hd_mr:=hdeg_high (m+r) (by omega) (by omega);split_ifs with hmid
    . have:=hdeg_exit_mid hmid;omega
    .
     have hend:m+r=n-2:=by omega
     have hd_n2:G.degree ((m+r:ℕ):ZMod n)<=t:=by rw[hend];exact hdeg_n2 hend
     have hd_n1:G.degree ((m+r+1:ℕ):ZMod n)<=t+1:=by
      have:m+r+1=n-1:=by omega
      rw[this];exact hdeg_n1
     omega
   rw[if_neg (by omega)];have hp:=hpair_111 (m+1+j) (by omega) (by omega);by_cases hsp:m+1+j=m+r-1/\m+r=n-2
   .
    rw[if_pos hsp];have hend:m+r=n-2:=hsp.2
    have hd_n2:G.degree ((m+1+j+1:ℕ):ZMod n)<=t:=by
     have:m+1+j+1=n-2:=by omega
     rw[this];exact hdeg_n2 hend
    by_cases hr_is3:r=3
    .
     have he1:m+1+j=m+2:=by omega
     rw[if_pos hr_is3];rw[he1] at hd_n2 hmx hp ⊢;omega
    .
     have:=hdeg_high (m+1+j) (by omega) (by omega)
     rw[if_neg hr_is3];omega
   . rw[if_neg hsp];omega
 have hsum:=d91 (fun i=>G.degree i) hmax (E1∪E2) f hf;have hge:n-5<=∑ i∈E1∪E2,f i:=d105 hn hr3 hm_lo hm_hi ht2 (by omega)
 have halg:(n-1) ^ 2+4+(n-5)=n*(n-1):=by zify [show 1<=n by omega,show 5<=n by omega];ring
 omega
private lemma d107 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (h3:3∈G.cycleLengths)
  (hmax:∀ i:ZMod n,G.degree i+G.degree (i+1)<=n-1)
  (hM:G.degree (0:ZMod n)+G.degree (1:ZMod n)=n-1)
  (hst:G.degree (1:ZMod n)<=G.degree (0:ZMod n))
  (hB:G.neighborFinset (0:ZMod n)∩G.neighborFinset (1:ZMod n)=∅) :
  ∑ i:ZMod n,(G.degree i+G.degree (i+1))<=(n-1) ^ 2+4:=by
 obtain ⟨m,hm_lo,hm_odd,hm_hi,hA,hC⟩:=d97 hn hcyc hno hM hst hB;set r:=G.degree (0:ZMod n)-G.degree (1:ZMod n);by_cases hr0:r=0
 .
  exact d100 hn hcyc hno hmax hM (by omega) hm_lo hm_odd (by omega)
   (fun k hk=>by rw[hA k hk];omega) (fun k hk=>by rw[hC k hk];omega)
 by_cases hr1:r=1
 .
  exact absurd (d101 hn hcyc hno h3 hM hr1 hm_lo hm_odd (by omega)
   (by simpa[hr1] using hA) (by simpa[hr1] using hC)) id
 by_cases hr2:r=2
 .
  exact d102 hn hcyc hno hmax hM hr2 hm_lo hm_odd (by omega)
   (by simpa[hr2] using hA) (by simpa[hr2] using hC)
 . exact d106 hn hcyc hno hmax hM rfl (by omega) hm_lo hm_odd hm_hi hA hC
end BaseAndEmptyB
section FinalGlue
private lemma d108 {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
  (e:G ≃g H):G.edgeSet.ncard=H.edgeSet.ncard:=by
 have hbij:Set.BijOn (Sym2.map e) G.edgeSet H.edgeSet:=by
  refine ⟨?_,?_,?_⟩
  .
   intro x hx;induction x using Sym2.ind with
   | _ u v=>
    simp only[SimpleGraph.mem_edgeSet,Sym2.map_mk] at hx ⊢;exact e.map_rel_iff.mpr hx
  . intro x _ y _ hxy;have hinj:Function.Injective (Sym2.map e):=Sym2.map.injective e.injective;exact hinj hxy
  .
   intro y hy;induction y using Sym2.ind with
   | _ u v=>
    refine ⟨s(e.symm u,e.symm v),?_,?_⟩
    . simp only[SimpleGraph.mem_edgeSet] at hy ⊢;exact e.symm.map_rel_iff.mpr hy
    . simp
 exact Set.ncard_congr (fun x _=>Sym2.map e x)
  (fun x hx=>hbij.1 hx) (fun x y hx hy h=>hbij.2.1 hx hy h)
  (fun y hy=>by rcases hbij.2.2 hy with ⟨x,hx,rfl⟩;exact ⟨x,hx,rfl⟩)
private lemma d109 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (c:ZMod n) (hc:c∈G.neighborFinset 0∩G.neighborFinset 1) :
  4<=c.val/\c.val<=n-3:=by
 rw[mem_inter,SimpleGraph.mem_neighborFinset,SimpleGraph.mem_neighborFinset] at hc;have hlt:c.val < n:=ZMod.val_lt c
 have hne0:c.val≠0:=fun h=>G.loopless.irrefl 0
  ((by rw[← zv c,h,Nat.cast_zero]:c=0) ▸ hc.1)
 have hne1:c.val≠1:=fun h=>G.loopless.irrefl 1
  ((by rw[← zv c,h,Nat.cast_one]:c=1) ▸ hc.2)
 have hne2:c.val≠2:=fun h=>d46 (by omega) hcyc hno
  ((by rw[← zv c,h];norm_num:c=2) ▸ hc.1)
 have hne3:c.val≠3:=fun h=>d47 (by omega) hcyc hno 1
  ((by rw[← zv c,h];norm_num:c=1+2) ▸ hc.2)
 have hnen2:c.val≠n-2:=fun h=>d47 (by omega) hcyc hno ((n-2:ℕ):ZMod n)
  (by
   have hc':c=((n-2:ℕ):ZMod n):=by rw[← h,zv]
   rw[d26 (by omega)];exact (hc' ▸ hc.1).symm)
 have hnen1:c.val≠n-1:=fun h=>d47 (by omega) hcyc hno ((n-1:ℕ):ZMod n)
  (by
   have hc':c=((n-1:ℕ):ZMod n):=by rw[← h,zv]
   have h2:((n-1:ℕ):ZMod n)+2=1:=by linear_combination d25 (n:=n) (by omega)
   rw[h2];exact (hc' ▸ hc.2).symm)
 omega
private lemma d110 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hmax:∀ i:ZMod n,G.degree i+G.degree (i+1)<=n)
  (hM:G.degree (0:ZMod n)+G.degree (1:ZMod n)=n)
  (hst:G.degree (1:ZMod n)<=G.degree (0:ZMod n))
  (hB:(G.neighborFinset (0:ZMod n)∩G.neighborFinset (1:ZMod n)).Nonempty)
  (hMn:∀ {m:ℕ} [NeZero m],7<=m->
   ∀ (slot:ZMod m->Bool) (deg:ZMod m->ℕ),
    slot 0=true->slot 1=false->slot 2=true->slot 3=false->
    slot ((m-2:ℕ):ZMod m)=true->slot ((m-1:ℕ):ZMod m)=false->
    ∀ (S T:Finset (ZMod m)),
     S=univ.filter (fun u:ZMod m=>slot (u+1)=true)->
     T=univ.filter (fun u:ZMod m=>slot (u-1)=false)->
     ∀ (s t qS qT r1 r0:ℕ),
      s=S.card->t=T.card->t<=s->
      qS=(S.filter (fun u:ZMod m=>u+1∉S)).card->
      qT=(T.filter (fun u:ZMod m=>u+1∉T)).card->
      r1=(S.filter (fun u:ZMod m=>u-1∉S/\u+1∈S)).card->
      r0=(T.filter (fun u:ZMod m=>u-1∉T/\u+1∈T)).card->
      (S∩T).Nonempty->
      (∀ i:ZMod m,deg i+deg (i+1)<=m)->
      (∀ i:ZMod m,slot i=true->deg i+(if i∈T then 0 else 1)<=s)->
      (∀ i:ZMod m,slot i=false->deg i+(if i∈S then 0 else 1)<=t)->
      deg 0=s->deg 1=t->
      deg 2+(if (4:ZMod m)∈S then 1 else 0)<=t->
      deg ((m-2:ℕ):ZMod m)+(if ((m-2:ℕ):ZMod m)∈T then 0 else 1)<=t->
      deg ((m-1:ℕ):ZMod m)+(if ((m-3:ℕ):ZMod m)∈T then 1 else 0)<=s->
      deg 3+(if (3:ZMod m)∈S then 0 else 1)<=s->
      deg 2<=(S∩T.image (·+1)).card->
      deg ((m-1:ℕ):ZMod m)<=(S∩T.image (·+1)).card->
      (∀ w:ZMod m,slot (w-1)=true->slot w=true->
       deg w+qT<=s+(if slot (w-2)=true then 0 else 1))->
      (∀ w:ZMod m,slot w=false->slot (w+1)=false->
       deg w+qS<=t+(if slot (w+2)=false then 0 else 1))->
      (∀ w:ZMod m,slot (w-2)=true->slot (w-1)=true->slot w=true->
       deg (w-1)+deg w+2*qT<=m+2*r1+3)->
      (∀ w:ZMod m,slot w=false->slot (w+1)=false->slot (w+2)=false->
       deg w+deg (w+1)+2*qS<=m+2*r0+3)->
      (∀ c∈S∩T,
       let L:=((S \ T).filter (fun u:ZMod m=>3<=u.val/\u.val<=c.val)).card;let R:=((T \ S).filter (fun u:ZMod m=>c.val<=u.val/\u.val<=m-2)).card
       deg (c+1)+L<=s/\
       deg (c+2)+L+1+(if c+2∈S then 0 else 1)<=
        s+(if c+1∈T then 1 else 0)/\
       deg (c-1)+R<=t/\
       deg (c-2)+R+1+(if c-2∈T then 0 else 1)<=
        t+(if c-1∈S then 1 else 0))->
      ∑ i:ZMod m,(deg i+deg (i+1))<=(m-1) ^ 2+4) :
  ∑ i:ZMod n,(G.degree i+G.degree (i+1))<=(n-1) ^ 2+4:=by
 set S:=G.neighborFinset (0:ZMod n);set T:=G.neighborFinset (1:ZMod n);set s:=G.degree (0:ZMod n);set t:=G.degree (1:ZMod n);set A:=S.image (·+1);set C:=T.image (· - 1)
 have hdisj:Disjoint A C:=by
  rw[Finset.disjoint_left];intro x hxA hxC;simp only[A,C,S,T,mem_image,SimpleGraph.mem_neighborFinset] at hxA hxC;rcases hxA with ⟨u,h0u,rfl⟩;rcases hxC with ⟨v,h1v,huv⟩;have hv:v=u+2:=by linear_combination huv
  exact d50 (by omega) hcyc hno 0 u h0u (by simpa[← hv] using h1v)
 have hA_card:A.card=s:=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have hC_card:C.card=t:=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have huniv:A∪C=univ:=eq_univ_of_card _ (by
  rw[card_union_of_disjoint hdisj,hA_card,hC_card,ZMod.card];omega)
 let slot:ZMod n->Bool:=fun i=>decide (i-1∈S);have hslot_t:∀ i:ZMod n,slot i=true<->i-1∈S:=fun i=>by simp[slot]
 have hslot_f:∀ i:ZMod n,slot i=false<->i+1∈T:=by
  intro i;simp only[slot,decide_eq_false_iff_not]
  have hiA:i∈A<->i-1∈S:=by
   simp only[A,mem_image]
   exact ⟨fun ⟨u,hu,heq⟩=>(show i-1=u by linear_combination -heq) ▸ hu,
    fun h=>⟨i-1,h,by ring⟩⟩
  have hiC:i∈C<->i+1∈T:=by
   simp only[C,mem_image]
   exact ⟨fun ⟨v,hv,heq⟩=>(show i+1=v by linear_combination -heq) ▸ hv,
    fun h=>⟨i+1,h,by ring⟩⟩
  rw[← hiA,← hiC];constructor
  . intro hnotA;exact (mem_union.mp (by rw[huniv];exact mem_univ i)).resolve_left hnotA
  . intro hiC' hiA';exact Finset.disjoint_left.mp hdisj hiA' hiC'
 have hs0:slot 0=true:=(hslot_t 0).mpr (by
  rw[SimpleGraph.mem_neighborFinset]
  have h0:(0:ZMod n)-1=((n-1:ℕ):ZMod n):=by linear_combination -d25 (n:=n) (by omega)
  rw[h0];have h:=hcyc ((n-1:ℕ):ZMod n);rw[d25 (by omega)] at h;exact h.symm)
 have hs1:slot 1=false:=(hslot_f 1).mpr (by
  rw[SimpleGraph.mem_neighborFinset];exact hcyc 1)
 have hs2:slot 2=true:=(hslot_t 2).mpr (by
  rw[SimpleGraph.mem_neighborFinset];simpa[show (2:ZMod n)-1=1 by ring] using hcyc 0)
 have hs3:slot 3=false:=by
  by_contra h;simp only[Bool.not_eq_false] at h
  have h02:G.Adj (0:ZMod n) 2:=by
   have:=(G.mem_neighborFinset _ _).mp ((hslot_t 3).mp h)
   simpa[show (3:ZMod n)-1=2 by ring] using this
  exact d46 (by omega) hcyc hno h02
 have hsn2:slot ((n-2:ℕ):ZMod n)=true:=by
  by_contra h;simp only[Bool.not_eq_true] at h
  have h1n1:G.Adj (1:ZMod n) ((n-1:ℕ):ZMod n):=by
   have:=(G.mem_neighborFinset _ _).mp ((hslot_f _).mp h)
   have he:((n-2:ℕ):ZMod n)+1=((n-1:ℕ):ZMod n):=by
    have:n-2+1=n-1:=by omega
    rw[← this];push_cast;ring
   rwa[he] at this
  have h2:((n-1:ℕ):ZMod n)+2=1:=by linear_combination d25 (n:=n) (by omega)
  exact d47 (by omega) hcyc hno _ (by rw[h2];exact h1n1.symm)
 have hsn1:slot ((n-1:ℕ):ZMod n)=false:=(hslot_f _).mpr (by
  rw[SimpleGraph.mem_neighborFinset,d25 (by omega)];exact (by simpa[show (0:ZMod n)+1=1 by ring] using hcyc 0:G.Adj 0 1).symm)
 have hS_def:S=univ.filter (fun u:ZMod n=>slot (u+1)=true):=by ext u;simp[hslot_t]
 have hT_def:T=univ.filter (fun u:ZMod n=>slot (u-1)=false):=by ext u;simp[hslot_f]
 set qS:=(S.filter (fun u:ZMod n=>u+1∉S)).card;set qT:=(T.filter (fun u:ZMod n=>u+1∉T)).card;set r1:=(S.filter (fun u:ZMod n=>u-1∉S/\u+1∈S)).card;set r0:=(T.filter (fun u:ZMod n=>u-1∉T/\u+1∈T)).card
 have hqT_good:qT<=(T.filter (fun v=>v+1∉T/\v+2∈T)).card+r1:=by
  have hsplit:qT=(T.filter (fun v=>v+1∉T/\v+2∈T)).card+
    (T.filter (fun v=>v+1∉T/\v+2∉T)).card:=by
   have h:=d66 (T.filter (fun v=>v+1∉T)) (fun v=>v+2∈T);simp only[filter_filter] at h;exact h.symm
  have hle:(T.filter (fun v=>v+1∉T/\v+2∉T)).card<=r1:=by
   refine card_le_card_of_injOn (fun v=>v-1) ?_ (fun a _ b _ h=>by linear_combination h);intro v hv;simp only[Finset.mem_coe,mem_filter] at hv ⊢;have hv0:slot (v-1)=false:=(hslot_f (v-1)).mpr (by simpa using hv.1)
   have hv1:slot v=true:=by
    cases h:slot v with
    | true=>rfl
    | false=>exact absurd ((hslot_f v).mp h) hv.2.1
   have hv2:slot (v+1)=true:=by
    cases h:slot (v+1) with
    | true=>rfl
    | false=>exact absurd ((hslot_f (v+1)).mp h) (by simpa[add_assoc,one_add_one_eq_two] using hv.2.2)
   refine ⟨(hslot_t v).mp hv1,?_,?_⟩
   . intro h;have:=(hslot_t (v-1)).mpr (by simpa[sub_sub] using h);rw[hv0] at this;cases this
   . exact (by simpa using (hslot_t (v+1)).mp hv2)
  omega
 have hqS_good:qS<=(S.filter (fun x=>x-1∉S/\x-2∈S)).card+r0:=by
  have hqS_eq:qS=(S.filter (fun x=>x-1∉S)).card:=(d69 S).symm
  have hsplit:qS=(S.filter (fun x=>x-1∉S/\x-2∈S)).card+
    (S.filter (fun x=>x-1∉S/\x-2∉S)).card:=by
   rw[hqS_eq];have h:=d66 (S.filter (fun x=>x-1∉S)) (fun x=>x-2∈S);simp only[filter_filter] at h;exact h.symm
  set T2:=T.filter (fun y=>y+1∈T)
  have hr0_eq:r0=(T2.filter (fun y=>y+1∉T2)).card:=by
   rw[← d69 T2];dsimp only [r0];congr 1;ext y;simp only[T2,mem_filter];constructor
   . rintro ⟨hy,h1,h2⟩;exact ⟨⟨hy,h2⟩,fun h=>h1 h.1⟩
   . rintro ⟨⟨hy,h2⟩,h1⟩;exact ⟨hy,fun h=>h1 ⟨h,by simpa using hy⟩,h2⟩
  have hle:(S.filter (fun x=>x-1∉S/\x-2∉S)).card<=
    (T2.filter (fun y=>y+1∉T2)).card:=by
   refine card_le_card_of_injOn (fun x=>x) ?_ (fun a _ b _ h=>h);intro x hx;simp only[Finset.mem_coe,mem_filter,T2] at hx ⊢;have hx1:slot (x+1)=true:=(hslot_t (x+1)).mpr (by simpa using hx.1)
   have hx0:slot x=false:=by
    cases h:slot x with
    | false=>rfl
    | true=>exact absurd ((hslot_t x).mp h) hx.2.1
   have hxm1:slot (x-1)=false:=by
    cases h:slot (x-1) with
    | false=>rfl
    | true=>
     have:=(hslot_t (x-1)).mp h
     have he:x-1-1=x-2:=by ring
     exact absurd (he ▸ this) hx.2.2
   refine ⟨⟨(hslot_f (x-1)).mp hxm1 |> fun h=>by simpa using h,(hslot_f x).mp hx0⟩,?_⟩;intro h;have hxt:slot (x+1)=false:=(hslot_f (x+1)).mpr (by simpa[add_assoc,one_add_one_eq_two] using h.2);rw[hx1] at hxt;cases hxt
  omega
 refine hMn hn slot (fun i=>G.degree i) hs0 hs1 hs2 hs3 hsn2 hsn1 S T hS_def hT_def
  s t qS qT r1 r0 (G.card_neighborFinset_eq_degree 0).symm (G.card_neighborFinset_eq_degree 1).symm
  hst rfl rfl rfl rfl hB hmax ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .
  intro i hi;have h0:G.Adj 0 (i-1):=(G.mem_neighborFinset _ _).mp ((hslot_t i).mp hi);have h:=d53 (by omega) hcyc hno 0 (i-1) h0;have e1:(0:ZMod n)+1=1:=by ring
  have e2:i-1+1=i:=by ring
  rw[e1,e2] at h;by_cases hiT:i∈T
  . rw[if_pos hiT];rw[if_pos ((G.mem_neighborFinset _ _).mp hiT)] at h;omega
  . rw[if_neg hiT];rw[if_neg (fun ha=>hiT ((G.mem_neighborFinset _ _).mpr ha))] at h;omega
 .
  intro i hi;have h1:G.Adj 1 (i+1):=(G.mem_neighborFinset _ _).mp ((hslot_f i).mp hi);have h:=d54 (by omega) hcyc hno 1 (i+1) h1;have e1:(1:ZMod n)-1=0:=by ring
  have e2:i+1-1=i:=by ring
  rw[e1,e2] at h;by_cases hiS:i∈S
  . rw[if_pos hiS];rw[if_pos ((G.mem_neighborFinset _ _).mp hiS)] at h;omega
  . rw[if_neg hiS];rw[if_neg (fun ha=>hiS ((G.mem_neighborFinset _ _).mpr ha))] at h;omega
 .
  have h:=d59 (by omega) hcyc hno;by_cases h4:(4:ZMod n)∈S
  . rw[if_pos h4];rw[if_pos ((G.mem_neighborFinset _ _).mp h4)] at h;omega
  . rw[if_neg h4];rw[if_neg (fun ha=>h4 ((G.mem_neighborFinset _ _).mpr ha))] at h;omega
 .
  have h:=d60 (by omega) hcyc hno;by_cases hn2:((n-2:ℕ):ZMod n)∈T
  . rw[if_pos hn2];rw[if_pos ((G.mem_neighborFinset _ _).mp hn2)] at h;omega
  . rw[if_neg hn2];rw[if_neg (fun ha=>hn2 ((G.mem_neighborFinset _ _).mpr ha))] at h;omega
 .
  have h:=d82 (by omega) hcyc hno;by_cases hn3:((n-3:ℕ):ZMod n)∈T
  . rw[if_pos hn3];rw[if_pos ((G.mem_neighborFinset _ _).mp hn3)] at h;omega
  . rw[if_neg hn3];rw[if_neg (fun ha=>hn3 ((G.mem_neighborFinset _ _).mpr ha))] at h;omega
 .
  have h:=d83 (by omega) hcyc hno;by_cases h3:(3:ZMod n)∈S
  . rw[if_pos h3];rw[if_pos ((G.mem_neighborFinset _ _).mp h3)] at h;omega
  . rw[if_neg h3];rw[if_neg (fun ha=>h3 ((G.mem_neighborFinset _ _).mpr ha))] at h;omega
 . have h:=d58 (by omega) hcyc hno;dsimp only [S,T,s,t] at*;omega
 . have h:=d81 (by omega) hcyc hno;dsimp only [S,T,s,t] at*;omega
 .
  intro w hw1 hw2;have hlt:w.val < n:=ZMod.val_lt w
  have hne0:w.val≠0:=fun h=>by
   have hw:w=0:=by rw[← zv w,h,Nat.cast_zero]
   have h1:w-1=((n-1:ℕ):ZMod n):=by rw[hw];linear_combination -d25 (n:=n) (by omega)
   rw[h1,hsn1] at hw1;cases hw1
  have hne1:w.val≠1:=fun h=>by
   have hw:w=1:=by rw[← zv w,h,Nat.cast_one]
   rw[hw,hs1] at hw2;cases hw2
  have hne2:w.val≠2:=fun h=>by
   have hw:w=2:=by rw[← zv w,h];norm_num
   have h1:w-1=1:=by rw[hw];ring
   rw[h1,hs1] at hw1;cases hw1
  have hne3:w.val≠3:=fun h=>by
   have hw:w=3:=by rw[← zv w,h];norm_num
   rw[hw,hs3] at hw2;cases hw2
  have hne4:w.val≠4:=fun h=>by
   have hw:w=4:=by rw[← zv w,h];norm_num
   have h1:w-1=3:=by rw[hw];ring
   rw[h1,hs3] at hw1;cases hw1
  have hnen1:w.val≠n-1:=fun h=>by
   have hw:w=((n-1:ℕ):ZMod n):=by rw[← h,zv]
   rw[hw,hsn1] at hw2;cases hw2
  set u:=w.val-2
  have hu_eq:(u:ZMod n)=w-2:=by
   have h1:((u+2:ℕ):ZMod n)=(w.val:ZMod n):=by congr 1;omega
   push_cast at h1;rw[zv] at h1;linear_combination h1
  have hu1_eq:((u+1:ℕ):ZMod n)=w-1:=by push_cast;linear_combination hu_eq
  have hu2_eq:((u+2:ℕ):ZMod n)=w:=by push_cast;linear_combination hu_eq
  have hum1_eq:((u-1:ℕ):ZMod n)=w-3:=by
   have h1:((u-1+1:ℕ):ZMod n)=(u:ZMod n):=by congr 1;omega
   push_cast at h1;linear_combination h1+hu_eq
  have h0u:G.Adj 0 (u:ZMod n):=by rw[hu_eq,show w-2=w-1-1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hw1)
  have h0u1:G.Adj 0 ((u+1:ℕ):ZMod n):=by rw[hu1_eq];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hw2)
  have h:=d74 hn hcyc hno (u:=u) (by omega) (by omega) h0u h0u1;rw[hu2_eq,hum1_eq] at h;by_cases hwm2:slot (w-2)=true
  .
   rw[if_pos hwm2]
   have h0um1:G.Adj 0 (w-3):=by rw[show w-3=w-2-1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hwm2)
   rw[if_pos h0um1] at h;dsimp only [qT,T,s,t] at*;omega
  . rw[if_neg hwm2];split_ifs at h <;> dsimp only [qT,T,s,t] at*<;> omega
 .
  intro w hw0 hw1;have hlt:w.val < n:=ZMod.val_lt w
  have hne0:w.val≠0:=fun h=>by
   have hw:w=0:=by rw[← zv w,h,Nat.cast_zero]
   rw[hw,hs0] at hw0;cases hw0
  have hne1:w.val≠1:=fun h=>by
   have hw:w=1:=by rw[← zv w,h,Nat.cast_one]
   have h1:w+1=2:=by rw[hw];ring
   rw[h1,hs2] at hw1;cases hw1
  have hne2:w.val≠2:=fun h=>by
   have hw:w=2:=by rw[← zv w,h];norm_num
   rw[hw,hs2] at hw0;cases hw0
  have hnen3:w.val≠n-3:=fun h=>by
   have hw:w=((n-3:ℕ):ZMod n):=by rw[← h,zv]
   have h1:w+1=((n-2:ℕ):ZMod n):=by
    rw[hw];have he:n-3+1=n-2:=by omega
    rw[← he];push_cast;ring
   rw[h1,hsn2] at hw1;cases hw1
  have hnen2:w.val≠n-2:=fun h=>by
   have hw:w=((n-2:ℕ):ZMod n):=by rw[← h,zv]
   rw[hw,hsn2] at hw0;cases hw0
  have hnen1:w.val≠n-1:=fun h=>by
   have hw:w=((n-1:ℕ):ZMod n):=by rw[← h,zv]
   rw[hw,d25 (by omega),hs0] at hw1;cases hw1
  set v:=w.val+1;have hv_eq:(v:ZMod n)=w+1:=by dsimp only [v];push_cast;rw[zv]
  have hv1_eq:((v+1:ℕ):ZMod n)=w+2:=by push_cast;linear_combination hv_eq
  have hv2_eq:((v+2:ℕ):ZMod n)=w+3:=by push_cast;linear_combination hv_eq
  have hvm1_eq:((v-1:ℕ):ZMod n)=w:=by rw[show v-1=w.val by omega,zv]
  have h1v:G.Adj 1 (v:ZMod n):=by rw[hv_eq];exact (G.mem_neighborFinset _ _).mp ((hslot_f _).mp hw0)
  have h1v1:G.Adj 1 ((v+1:ℕ):ZMod n):=by rw[hv1_eq,show w+2=w+1+1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_f _).mp hw1)
  have h:=d84 hn hcyc hno (v:=v) (by omega) (by omega) h1v h1v1;rw[hvm1_eq,hv2_eq] at h;by_cases hw2:slot (w+2)=false
  .
   rw[if_pos hw2]
   have h1v2:G.Adj 1 (w+3):=by rw[show w+3=w+2+1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_f _).mp hw2)
   rw[if_pos h1v2] at h;dsimp only [qS,S,s,t] at*;omega
  . rw[if_neg hw2];split_ifs at h <;> dsimp only [qS,S,s,t] at*<;> omega
 .
  intro w hw2 hw1 hw0;have hlt:w.val < n:=ZMod.val_lt w
  have hne0:w.val≠0:=fun h=>by
   have hw:w=0:=by rw[← zv w,h,Nat.cast_zero]
   have h1:w-1=((n-1:ℕ):ZMod n):=by rw[hw];linear_combination -d25 (n:=n) (by omega)
   rw[h1,hsn1] at hw1;cases hw1
  have hne1:w.val≠1:=fun h=>by
   have hw:w=1:=by rw[← zv w,h,Nat.cast_one]
   rw[hw,hs1] at hw0;cases hw0
  have hne2:w.val≠2:=fun h=>by
   have hw:w=2:=by rw[← zv w,h];norm_num
   have h1:w-1=1:=by rw[hw];ring
   rw[h1,hs1] at hw1;cases hw1
  have hne3:w.val≠3:=fun h=>by
   have hw:w=3:=by rw[← zv w,h];norm_num
   rw[hw,hs3] at hw0;cases hw0
  have hne4:w.val≠4:=fun h=>by
   have hw:w=4:=by rw[← zv w,h];norm_num
   have h1:w-1=3:=by rw[hw];ring
   rw[h1,hs3] at hw1;cases hw1
  have hne5:w.val≠5:=fun h=>by
   have hw:w=5:=by rw[← zv w,h];norm_num
   have h1:w-2=3:=by rw[hw];ring
   rw[h1,hs3] at hw2;cases hw2
  have hnen1:w.val≠n-1:=fun h=>by
   have hw:w=((n-1:ℕ):ZMod n):=by rw[← h,zv]
   rw[hw,hsn1] at hw0;cases hw0
  set u:=w.val-2
  have hu_eq:(u:ZMod n)=w-2:=by
   have h1:((u+2:ℕ):ZMod n)=(w.val:ZMod n):=by congr 1;omega
   push_cast at h1;rw[zv] at h1;linear_combination h1
  have hum1_eq:((u-1:ℕ):ZMod n)=w-3:=by
   have h1:((u-1+1:ℕ):ZMod n)=(u:ZMod n):=by congr 1;omega
   push_cast at h1;linear_combination h1+hu_eq
  have hu1_eq:((u+1:ℕ):ZMod n)=w-1:=by push_cast;linear_combination hu_eq
  have hu2_eq:((u+2:ℕ):ZMod n)=w:=by push_cast;linear_combination hu_eq
  have h0um1:G.Adj 0 ((u-1:ℕ):ZMod n):=by rw[hum1_eq,show w-3=w-2-1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hw2)
  have h0u:G.Adj 0 (u:ZMod n):=by rw[hu_eq,show w-2=w-1-1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hw1)
  have h0u1:G.Adj 0 ((u+1:ℕ):ZMod n):=by rw[hu1_eq];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hw0)
  have h:=d76 hn hcyc hno (u:=u) (by omega) (by omega) h0um1 h0u h0u1;rw[hu1_eq,hu2_eq] at h;dsimp only [T] at hqT_good;omega
 .
  intro w hw0 hw1 hw2;have hlt:w.val < n:=ZMod.val_lt w
  have hne0:w.val≠0:=fun h=>by
   have hw:w=0:=by rw[← zv w,h,Nat.cast_zero]
   rw[hw,hs0] at hw0;cases hw0
  have hne1:w.val≠1:=fun h=>by
   have hw:w=1:=by rw[← zv w,h,Nat.cast_one]
   have h1:w+1=2:=by rw[hw];ring
   rw[h1,hs2] at hw1;cases hw1
  have hne2:w.val≠2:=fun h=>by
   have hw:w=2:=by rw[← zv w,h];norm_num
   rw[hw,hs2] at hw0;cases hw0
  have hnen4:w.val≠n-4:=fun h=>by
   have hw:w=((n-4:ℕ):ZMod n):=by rw[← h,zv]
   have h1:w+2=((n-2:ℕ):ZMod n):=by
    rw[hw];have he:n-4+2=n-2:=by omega
    rw[← he];push_cast;ring
   rw[h1,hsn2] at hw2;cases hw2
  have hnen3:w.val≠n-3:=fun h=>by
   have hw:w=((n-3:ℕ):ZMod n):=by rw[← h,zv]
   have h1:w+1=((n-2:ℕ):ZMod n):=by
    rw[hw];have he:n-3+1=n-2:=by omega
    rw[← he];push_cast;ring
   rw[h1,hsn2] at hw1;cases hw1
  have hnen2:w.val≠n-2:=fun h=>by
   have hw:w=((n-2:ℕ):ZMod n):=by rw[← h,zv]
   rw[hw,hsn2] at hw0;cases hw0
  have hnen1:w.val≠n-1:=fun h=>by
   have hw:w=((n-1:ℕ):ZMod n):=by rw[← h,zv]
   rw[hw,d25 (by omega),hs0] at hw1;cases hw1
  set v:=w.val+1;have hv_eq:(v:ZMod n)=w+1:=by dsimp only [v];push_cast;rw[zv]
  have hv1_eq:((v+1:ℕ):ZMod n)=w+2:=by push_cast;linear_combination hv_eq
  have hv2_eq:((v+2:ℕ):ZMod n)=w+3:=by push_cast;linear_combination hv_eq
  have hvm1_eq:((v-1:ℕ):ZMod n)=w:=by rw[show v-1=w.val by omega,zv]
  have h1v:G.Adj 1 (v:ZMod n):=by rw[hv_eq];exact (G.mem_neighborFinset _ _).mp ((hslot_f _).mp hw0)
  have h1v1:G.Adj 1 ((v+1:ℕ):ZMod n):=by rw[hv1_eq,show w+2=w+1+1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_f _).mp hw1)
  have h1v2:G.Adj 1 ((v+2:ℕ):ZMod n):=by rw[hv2_eq,show w+3=w+2+1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_f _).mp hw2)
  have h:=d85 hn hcyc hno (v:=v) (by omega) (by omega) h1v h1v1 h1v2;rw[hvm1_eq,hv_eq] at h;dsimp only [S] at hqS_good;omega
 .
  intro c hc;have ⟨hc_lo,hc_hi⟩:=d109 hn hcyc hno c hc
  have h0c:G.Adj 0 (c.val:ZMod n):=by rw[zv];exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hc).1
  have h1c:G.Adj 1 (c.val:ZMod n):=by rw[zv];exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hc).2
  have hcp1:=d77 hn hcyc hno hc_lo hc_hi h0c h1c;have hcp2:=d78 hn hcyc hno hc_lo hc_hi h0c h1c;have hcm1:=d87 hn hcyc hno hc_lo hc_hi h0c h1c;have hcm2:=d88 hn hcyc hno hc_lo hc_hi h0c h1c;have e_p1:((c.val+1:ℕ):ZMod n)=c+1:=by push_cast;rw[zv]
  have e_p2:((c.val+2:ℕ):ZMod n)=c+2:=by push_cast;rw[zv]
  have e_m1:((c.val-1:ℕ):ZMod n)=c-1:=by
   have h1:((c.val-1+1:ℕ):ZMod n)=(c.val:ZMod n):=by congr 1;omega
   push_cast at h1;rw[zv] at h1;linear_combination h1
  have e_m2:((c.val-2:ℕ):ZMod n)=c-2:=by
   have h1:((c.val-2+2:ℕ):ZMod n)=(c.val:ZMod n):=by congr 1;omega
   push_cast at h1;rw[zv] at h1;linear_combination h1
  rw[e_p1] at hcp1;rw[e_p2,e_p1] at hcp2;rw[e_m1] at hcm1;rw[e_m2,e_m1] at hcm2;dsimp only [S,T,s,t] at *
  refine ⟨by omega,?_,by omega,?_⟩
  .
   by_cases h1:c+2∈G.neighborFinset 0 <;> by_cases h2:c+1∈G.neighborFinset 1
   . rw[if_pos h1,if_pos h2] at hcp2 ⊢;omega
   . rw[if_pos h1,if_neg h2] at hcp2 ⊢;omega
   . rw[if_neg h1,if_pos h2] at hcp2 ⊢;omega
   . rw[if_neg h1,if_neg h2] at hcp2 ⊢;omega
  .
   by_cases h1:c-2∈G.neighborFinset 1 <;> by_cases h2:c-1∈G.neighborFinset 0
   . rw[if_pos h1,if_pos h2];rw[if_pos ((G.mem_neighborFinset _ _).mp h1),if_pos ((G.mem_neighborFinset _ _).mp h2)] at hcm2;omega
   .
    rw[if_pos h1,if_neg h2]
    rw[if_pos ((G.mem_neighborFinset _ _).mp h1),
     if_neg (fun ha=>h2 ((G.mem_neighborFinset _ _).mpr ha))] at hcm2
    omega
   .
    rw[if_neg h1,if_pos h2]
    rw[if_neg (fun ha=>h1 ((G.mem_neighborFinset _ _).mpr ha)),
     if_pos ((G.mem_neighborFinset _ _).mp h2)] at hcm2
    omega
   .
    rw[if_neg h1,if_neg h2]
    rw[if_neg (fun ha=>h1 ((G.mem_neighborFinset _ _).mpr ha)),
     if_neg (fun ha=>h2 ((G.mem_neighborFinset _ _).mpr ha))] at hcm2
    omega
private lemma d111 {n:ℕ} [NeZero n] {G:SimpleGraph (ZMod n)} [DecidableRel G.Adj]
  (hn:7<=n) (hcyc:∀ i:ZMod n,G.Adj i (i+1)) (hno:n-1∉G.cycleLengths)
  (hmax:∀ i:ZMod n,G.degree i+G.degree (i+1)<=n-1)
  (hM:G.degree (0:ZMod n)+G.degree (1:ZMod n)=n-1)
  (hst:G.degree (1:ZMod n)<=G.degree (0:ZMod n))
  (hB:(G.neighborFinset (0:ZMod n)∩G.neighborFinset (1:ZMod n)).Nonempty)
  (hMn1:∀ {m:ℕ} [NeZero m],7<=m->
   ∀ (slot:ZMod m->Option Bool) (mstar:ZMod m) (deg:ZMod m->ℕ),
    slot mstar=none->(∀ i:ZMod m,i≠mstar->(slot i).isSome)->
    3<=mstar.val->mstar.val<=m-2->
    slot 0=some true->slot 1=some false->slot 2=some true->
    slot ((m-1:ℕ):ZMod m)=some false->
    slot 3≠some true->slot ((m-2:ℕ):ZMod m)≠some false->
    ∀ (S T:Finset (ZMod m)),
     S=univ.filter (fun u:ZMod m=>slot (u+1)=some true)->
     T=univ.filter (fun u:ZMod m=>slot (u-1)=some false)->
     ∀ (s t qS qT r1:ℕ),
      s=S.card->t=T.card->t<=s->
      qS=(S.filter (fun u:ZMod m=>u+1∉S)).card->
      qT=(T.filter (fun u:ZMod m=>u+1∉T)).card->
      r1=(S.filter (fun u:ZMod m=>u-1∉S/\u+1∈S)).card->
      (S∩T).Nonempty->
      (∀ i:ZMod m,deg i+deg (i+1)<=m-1)->
      (∀ i:ZMod m,slot i=some true->deg i+(if i∈T then 0 else 1)<=s+1)->
      (∀ i:ZMod m,slot i=some false->deg i+(if i∈S then 0 else 1)<=t+1)->
      deg 0=s->deg 1=t->
      deg 2+(if (4:ZMod m)∈S then 1 else 0)<=t+1->
      deg ((m-2:ℕ):ZMod m)+(if ((m-2:ℕ):ZMod m)∈T then 0 else 1)<=t+1->
      deg 2<=1+(S∩T.image (·+1)).card->
      deg ((m-1:ℕ):ZMod m)<=1+(S∩T.image (·+1)).card->
      (∀ w:ZMod m,slot (w-1)=some true->slot w=some true->
       deg w+qT<=s+1+(if slot (w-2)=some true then 0 else 1))->
      (∀ w:ZMod m,slot w=some false->slot (w+1)=some false->
       deg w+qS<=t+1+(if slot (w+2)=some false then 0 else 1))->
      (∀ w:ZMod m,slot (w-2)=some true->slot (w-1)=some true->
       slot w=some true->deg (w-1)+deg w+2*qT<=m+2*r1+5)->
      (∀ c∈S∩T,
       let L:=((S \ T).filter (fun u:ZMod m=>3<=u.val/\u.val<=c.val)).card;let R:=((T \ S).filter (fun u:ZMod m=>c.val<=u.val/\u.val<=m-2)).card
       deg (c+1)+L+(if 5<=c.val/\((5:ℕ):ZMod m)∉S∪T then 1 else 0)<=s+1/\
       deg (c+2)+L+1+(if c+2∈S then 0 else 1)<=
        s+1+(if c+1∈T then 1 else 0)/\
       deg (c-1)+R+(if c.val<=m-4/\((m-4:ℕ):ZMod m)∉S∪T then 1 else 0)<=t+1/\
       deg (c-2)+R+1+(if c-2∈T then 0 else 1)<=
        t+1+(if c-1∈S then 1 else 0))->
      ∑ i:ZMod m,(deg i+deg (i+1))<=(m-1) ^ 2+4) :
  ∑ i:ZMod n,(G.degree i+G.degree (i+1))<=(n-1) ^ 2+4:=by
 set S:=G.neighborFinset (0:ZMod n);set T:=G.neighborFinset (1:ZMod n);set s:=G.degree (0:ZMod n);set t:=G.degree (1:ZMod n);set A:=S.image (·+1);set C:=T.image (· - 1)
 have hdisj:Disjoint A C:=by
  rw[Finset.disjoint_left];intro x hxA hxC;simp only[A,C,S,T,mem_image,SimpleGraph.mem_neighborFinset] at hxA hxC;rcases hxA with ⟨u,h0u,rfl⟩;rcases hxC with ⟨v,h1v,huv⟩;have hv:v=u+2:=by linear_combination huv
  exact d50 (by omega) hcyc hno 0 u h0u (by simpa[← hv] using h1v)
 have hA_card:A.card=s:=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have hC_card:C.card=t:=by
  rw[card_image_of_injective _ (fun a b h=>by linear_combination h),
   G.card_neighborFinset_eq_degree]
 have hcompl_card:(univ \ (A∪C)).card=1:=by
  rw[card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hdisj,
   card_univ,ZMod.card,hA_card,hC_card];omega
 obtain ⟨mstar,hmstar_eq⟩:=card_eq_one.mp hcompl_card
 have hm_not:mstar∉A∪C:=
  (mem_sdiff.mp (by rw[hmstar_eq];exact mem_singleton_self _)).2
 have hother_AC:∀ i:ZMod n,i≠mstar->i∈A\/i∈C:=by
  intro i hne;by_contra h;push Not at h
  have:i∈univ \ (A∪C):=
   mem_sdiff.mpr ⟨mem_univ _,by rw[mem_union];push Not;exact h⟩
  rw[hmstar_eq,mem_singleton] at this;exact hne this
 let slot:ZMod n->Option Bool:=fun i=>
  if i-1∈S then some true else if i+1∈T then some false else none
 have hiA:∀ i:ZMod n,i∈A<->i-1∈S:=fun i=>by
  simp only[A,mem_image]
  exact ⟨fun ⟨u,hu,heq⟩=>(show i-1=u by linear_combination -heq) ▸ hu,
   fun h=>⟨i-1,h,by ring⟩⟩
 have hiC:∀ i:ZMod n,i∈C<->i+1∈T:=fun i=>by
  simp only[C,mem_image]
  exact ⟨fun ⟨v,hv,heq⟩=>(show i+1=v by linear_combination -heq) ▸ hv,
   fun h=>⟨i+1,h,by ring⟩⟩
 have hslot_t:∀ i:ZMod n,slot i=some true<->i-1∈S:=by intro i;dsimp only [slot];split_ifs with h1 h2 <;> simp[h1]
 have hslot_f:∀ i:ZMod n,slot i=some false<->i+1∈T:=by
  intro i;dsimp only [slot];split_ifs with h1 h2
  .
   constructor
   . intro h;cases h
   . intro h2';exact absurd ((hiC i).mpr h2') (Finset.disjoint_left.mp hdisj ((hiA i).mpr h1))
  . simp[h2]
  . simp[h2]
 have hmstar:slot mstar=none:=by dsimp only [slot];have h1:mstar-1∉S:=fun h=>hm_not (mem_union_left _ ((hiA _).mpr h));have h2:mstar+1∉T:=fun h=>hm_not (mem_union_right _ ((hiC _).mpr h));rw[if_neg h1,if_neg h2]
 have hother:∀ i:ZMod n,i≠mstar->(slot i).isSome:=by
  intro i hne;rcases hother_AC i hne with hA'|hC'
  . rw[(hslot_t i).mpr ((hiA i).mp hA')];rfl
  . rw[(hslot_f i).mpr ((hiC i).mp hC')];rfl
 have hs0:slot 0=some true:=(hslot_t 0).mpr (by
  rw[SimpleGraph.mem_neighborFinset]
  have h0:(0:ZMod n)-1=((n-1:ℕ):ZMod n):=by linear_combination -d25 (n:=n) (by omega)
  rw[h0];have h:=hcyc ((n-1:ℕ):ZMod n);rw[d25 (by omega)] at h;exact h.symm)
 have hs1:slot 1=some false:=(hslot_f 1).mpr (by
  rw[SimpleGraph.mem_neighborFinset];exact hcyc 1)
 have hs2:slot 2=some true:=(hslot_t 2).mpr (by
  rw[SimpleGraph.mem_neighborFinset];simpa[show (2:ZMod n)-1=1 by ring] using hcyc 0)
 have hsn1:slot ((n-1:ℕ):ZMod n)=some false:=(hslot_f _).mpr (by
  rw[SimpleGraph.mem_neighborFinset,d25 (by omega)];exact (by simpa[show (0:ZMod n)+1=1 by ring] using hcyc 0:G.Adj 0 1).symm)
 have hs3:slot 3≠some true:=fun h=>by
  have h02:G.Adj (0:ZMod n) 2:=by
   have:=(G.mem_neighborFinset _ _).mp ((hslot_t 3).mp h)
   simpa[show (3:ZMod n)-1=2 by ring] using this
  exact d46 (by omega) hcyc hno h02
 have hsn2:slot ((n-2:ℕ):ZMod n)≠some false:=fun h=>by
  have h1n1:G.Adj (1:ZMod n) ((n-1:ℕ):ZMod n):=by
   have:=(G.mem_neighborFinset _ _).mp ((hslot_f _).mp h)
   have he:((n-2:ℕ):ZMod n)+1=((n-1:ℕ):ZMod n):=by
    have:n-2+1=n-1:=by omega
    rw[← this];push_cast;ring
   rwa[he] at this
  have h2:((n-1:ℕ):ZMod n)+2=1:=by linear_combination d25 (n:=n) (by omega)
  exact d47 (by omega) hcyc hno _ (by rw[h2];exact h1n1.symm)
 have hm_lt:mstar.val < n:=ZMod.val_lt mstar
 have hm_lo:3<=mstar.val:=by
  by_contra h;push Not at h
  have:mstar.val=0\/mstar.val=1\/mstar.val=2:=by omega
  rcases this with h0|h1|h2
  .
   have:mstar=0:=by rw[← zv mstar,h0,Nat.cast_zero]
   rw[this,hs0] at hmstar;cases hmstar
  .
   have:mstar=1:=by rw[← zv mstar,h1,Nat.cast_one]
   rw[this,hs1] at hmstar;cases hmstar
  .
   have:mstar=2:=by rw[← zv mstar,h2];norm_num
   rw[this,hs2] at hmstar;cases hmstar
 have hm_hi:mstar.val<=n-2:=by
  by_contra h;push Not at h
  have:mstar=((n-1:ℕ):ZMod n):=by rw[← zv mstar,show mstar.val=n-1 by omega]
  rw[this,hsn1] at hmstar;cases hmstar
 have hS_def:S=univ.filter (fun u:ZMod n=>slot (u+1)=some true):=by ext u;simp[hslot_t]
 have hT_def:T=univ.filter (fun u:ZMod n=>slot (u-1)=some false):=by ext u;simp[hslot_f]
 set qS:=(S.filter (fun u:ZMod n=>u+1∉S)).card;set qT:=(T.filter (fun u:ZMod n=>u+1∉T)).card;set r1:=(S.filter (fun u:ZMod n=>u-1∉S/\u+1∈S)).card
 have hqT_good:qT<=(T.filter (fun v=>v+1∉T/\v+2∈T)).card+r1+1:=by
  have hsplit:qT=(T.filter (fun v=>v+1∉T/\v+2∈T)).card+
    (T.filter (fun v=>v+1∉T/\v+2∉T)).card:=by
   have h:=d66 (T.filter (fun v=>v+1∉T)) (fun v=>v+2∈T);simp only[filter_filter] at h;exact h.symm
  set Bad:=T.filter (fun v=>v+1∉T/\v+2∉T);set BadM:=Bad.filter (fun v=>v=mstar\/v+1=mstar);set BadR:=Bad.filter (fun v=>¬ (v=mstar\/v+1=mstar))
  have hBad_split:Bad.card=BadM.card+BadR.card:=
   (d66 Bad (fun v=>v=mstar\/v+1=mstar)).symm
  have hBadM_le:BadM.card<=1:=by
   refine card_le_one.mpr ?_;intro a ha b hb;simp only[BadM,Bad,mem_filter] at ha hb;rcases ha.2 with rfl|ha1 <;> rcases hb.2 with rfl|hb1
   . rfl
   . exfalso;exact hb.1.2.1 (hb1.symm ▸ ha.1.1)
   . exfalso;exact ha.1.2.1 (ha1.symm ▸ hb.1.1)
   . linear_combination ha1-hb1
  have hBadR_le:BadR.card<=r1:=by
   refine card_le_card_of_injOn (fun v=>v-1) ?_ (fun a _ b _ h=>by linear_combination h);intro v hv;simp only[BadR,Bad,Finset.mem_coe,mem_filter] at hv ⊢;push Not at hv;have hv0:slot (v-1)=some false:=(hslot_f (v-1)).mpr (by simpa using hv.1.1)
   have hv1:slot v=some true:=by
    have hs:=hother v hv.2.1;cases h:slot v with
    | none=>rw[h] at hs;simp at hs
    | some b=>
     cases b with
     | true=>rfl
     | false=>exact absurd ((hslot_f v).mp h) hv.1.2.1
   have hv2:slot (v+1)=some true:=by
    have hs:=hother (v+1) hv.2.2;cases h:slot (v+1) with
    | none=>rw[h] at hs;simp at hs
    | some b=>
     cases b with
     | true=>rfl
     | false=>
      exact absurd ((hslot_f (v+1)).mp h) (by simpa[add_assoc,one_add_one_eq_two] using hv.1.2.2)
   refine ⟨(hslot_t v).mp hv1,?_,?_⟩
   . intro h;have:=(hslot_t (v-1)).mpr (by simpa[sub_sub] using h);rw[hv0] at this;cases this
   . exact (by simpa using (hslot_t (v+1)).mp hv2)
  omega
 refine hMn1 hn slot mstar (fun i=>G.degree i) hmstar hother hm_lo hm_hi hs0 hs1 hs2 hsn1 hs3 hsn2
  S T hS_def hT_def s t qS qT r1
  (G.card_neighborFinset_eq_degree 0).symm (G.card_neighborFinset_eq_degree 1).symm
  hst rfl rfl rfl hB hmax ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .
  intro i hi;have h0:G.Adj 0 (i-1):=(G.mem_neighborFinset _ _).mp ((hslot_t i).mp hi);have h:=d53 (by omega) hcyc hno 0 (i-1) h0;have e1:(0:ZMod n)+1=1:=by ring
  have e2:i-1+1=i:=by ring
  rw[e1,e2] at h;by_cases hiT:i∈T
  . rw[if_pos hiT];rw[if_pos ((G.mem_neighborFinset _ _).mp hiT)] at h;omega
  . rw[if_neg hiT];rw[if_neg (fun ha=>hiT ((G.mem_neighborFinset _ _).mpr ha))] at h;omega
 .
  intro i hi;have h1:G.Adj 1 (i+1):=(G.mem_neighborFinset _ _).mp ((hslot_f i).mp hi);have h:=d54 (by omega) hcyc hno 1 (i+1) h1;have e1:(1:ZMod n)-1=0:=by ring
  have e2:i+1-1=i:=by ring
  rw[e1,e2] at h;by_cases hiS:i∈S
  . rw[if_pos hiS];rw[if_pos ((G.mem_neighborFinset _ _).mp hiS)] at h;omega
  . rw[if_neg hiS];rw[if_neg (fun ha=>hiS ((G.mem_neighborFinset _ _).mpr ha))] at h;omega
 .
  have h:=d59 (by omega) hcyc hno;by_cases h4:(4:ZMod n)∈S
  . rw[if_pos h4];rw[if_pos ((G.mem_neighborFinset _ _).mp h4)] at h;omega
  . rw[if_neg h4];rw[if_neg (fun ha=>h4 ((G.mem_neighborFinset _ _).mpr ha))] at h;omega
 .
  have h:=d60 (by omega) hcyc hno;by_cases hn2:((n-2:ℕ):ZMod n)∈T
  . rw[if_pos hn2];rw[if_pos ((G.mem_neighborFinset _ _).mp hn2)] at h;omega
  . rw[if_neg hn2];rw[if_neg (fun ha=>hn2 ((G.mem_neighborFinset _ _).mpr ha))] at h;omega
 . have h:=d58 (by omega) hcyc hno;dsimp only [S,T,s,t] at*;omega
 . have h:=d81 (by omega) hcyc hno;dsimp only [S,T,s,t] at*;omega
 .
  intro w hw1 hw2;have hlt:w.val < n:=ZMod.val_lt w
  have hne0:w.val≠0:=fun h=>by
   have hw:w=0:=by rw[← zv w,h,Nat.cast_zero]
   have h1:w-1=((n-1:ℕ):ZMod n):=by rw[hw];linear_combination -d25 (n:=n) (by omega)
   rw[h1,hsn1] at hw1;cases hw1
  have hne1:w.val≠1:=fun h=>by
   have hw:w=1:=by rw[← zv w,h,Nat.cast_one]
   rw[hw,hs1] at hw2;cases hw2
  have hne2:w.val≠2:=fun h=>by
   have hw:w=2:=by rw[← zv w,h];norm_num
   have h1:w-1=1:=by rw[hw];ring
   rw[h1,hs1] at hw1;cases hw1
  have hne3:w.val≠3:=fun h=>by
   have hw:w=3:=by rw[← zv w,h];norm_num
   exact hs3 (hw ▸ hw2)
  have hne4:w.val≠4:=fun h=>by
   have hw:w=4:=by rw[← zv w,h];norm_num
   have h1:w-1=3:=by rw[hw];ring
   exact hs3 (h1 ▸ hw1)
  have hnen1:w.val≠n-1:=fun h=>by
   have hw:w=((n-1:ℕ):ZMod n):=by rw[← h,zv]
   rw[hw,hsn1] at hw2;cases hw2
  set u:=w.val-2
  have hu_eq:(u:ZMod n)=w-2:=by
   have h1:((u+2:ℕ):ZMod n)=(w.val:ZMod n):=by congr 1;omega
   push_cast at h1;rw[zv] at h1;linear_combination h1
  have hu1_eq:((u+1:ℕ):ZMod n)=w-1:=by push_cast;linear_combination hu_eq
  have hu2_eq:((u+2:ℕ):ZMod n)=w:=by push_cast;linear_combination hu_eq
  have hum1_eq:((u-1:ℕ):ZMod n)=w-3:=by
   have h1:((u-1+1:ℕ):ZMod n)=(u:ZMod n):=by congr 1;omega
   push_cast at h1;linear_combination h1+hu_eq
  have h0u:G.Adj 0 (u:ZMod n):=by rw[hu_eq,show w-2=w-1-1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hw1)
  have h0u1:G.Adj 0 ((u+1:ℕ):ZMod n):=by rw[hu1_eq];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hw2)
  have h:=d74 hn hcyc hno (u:=u) (by omega) (by omega) h0u h0u1;rw[hu2_eq,hum1_eq] at h;by_cases hwm2:slot (w-2)=some true
  .
   rw[if_pos hwm2]
   have h0um1:G.Adj 0 (w-3):=by rw[show w-3=w-2-1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hwm2)
   rw[if_pos h0um1] at h;dsimp only [qT,T,s,t] at*;omega
  . rw[if_neg hwm2];split_ifs at h <;> dsimp only [qT,T,s,t] at*<;> omega
 .
  intro w hw0 hw1;have hlt:w.val < n:=ZMod.val_lt w
  have hne0:w.val≠0:=fun h=>by
   have hw:w=0:=by rw[← zv w,h,Nat.cast_zero]
   rw[hw,hs0] at hw0;cases hw0
  have hne1:w.val≠1:=fun h=>by
   have hw:w=1:=by rw[← zv w,h,Nat.cast_one]
   have h1:w+1=2:=by rw[hw];ring
   rw[h1,hs2] at hw1;cases hw1
  have hne2:w.val≠2:=fun h=>by
   have hw:w=2:=by rw[← zv w,h];norm_num
   rw[hw,hs2] at hw0;cases hw0
  have hnen3:w.val≠n-3:=fun h=>by
   have hw:w=((n-3:ℕ):ZMod n):=by rw[← h,zv]
   have h1:w+1=((n-2:ℕ):ZMod n):=by
    rw[hw];have he:n-3+1=n-2:=by omega
    rw[← he];push_cast;ring
   exact hsn2 (h1 ▸ hw1)
  have hnen2:w.val≠n-2:=fun h=>by
   have hw:w=((n-2:ℕ):ZMod n):=by rw[← h,zv]
   exact hsn2 (hw ▸ hw0)
  have hnen1:w.val≠n-1:=fun h=>by
   have hw:w=((n-1:ℕ):ZMod n):=by rw[← h,zv]
   rw[hw,d25 (by omega),hs0] at hw1;cases hw1
  set v:=w.val+1;have hv_eq:(v:ZMod n)=w+1:=by dsimp only [v];push_cast;rw[zv]
  have hv1_eq:((v+1:ℕ):ZMod n)=w+2:=by push_cast;linear_combination hv_eq
  have hv2_eq:((v+2:ℕ):ZMod n)=w+3:=by push_cast;linear_combination hv_eq
  have hvm1_eq:((v-1:ℕ):ZMod n)=w:=by rw[show v-1=w.val by omega,zv]
  have h1v:G.Adj 1 (v:ZMod n):=by rw[hv_eq];exact (G.mem_neighborFinset _ _).mp ((hslot_f _).mp hw0)
  have h1v1:G.Adj 1 ((v+1:ℕ):ZMod n):=by rw[hv1_eq,show w+2=w+1+1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_f _).mp hw1)
  have h:=d84 hn hcyc hno (v:=v) (by omega) (by omega) h1v h1v1;rw[hvm1_eq,hv2_eq] at h;by_cases hw2:slot (w+2)=some false
  .
   rw[if_pos hw2]
   have h1v2:G.Adj 1 (w+3):=by rw[show w+3=w+2+1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_f _).mp hw2)
   rw[if_pos h1v2] at h;dsimp only [qS,S,s,t] at*;omega
  . rw[if_neg hw2];split_ifs at h <;> dsimp only [qS,S,s,t] at*<;> omega
 .
  intro w hw2 hw1 hw0;have hlt:w.val < n:=ZMod.val_lt w
  have hne0:w.val≠0:=fun h=>by
   have hw:w=0:=by rw[← zv w,h,Nat.cast_zero]
   have h1:w-1=((n-1:ℕ):ZMod n):=by rw[hw];linear_combination -d25 (n:=n) (by omega)
   rw[h1,hsn1] at hw1;cases hw1
  have hne1:w.val≠1:=fun h=>by
   have hw:w=1:=by rw[← zv w,h,Nat.cast_one]
   rw[hw,hs1] at hw0;cases hw0
  have hne2:w.val≠2:=fun h=>by
   have hw:w=2:=by rw[← zv w,h];norm_num
   have h1:w-1=1:=by rw[hw];ring
   rw[h1,hs1] at hw1;cases hw1
  have hne3:w.val≠3:=fun h=>by
   have hw:w=3:=by rw[← zv w,h];norm_num
   exact hs3 (hw ▸ hw0)
  have hne4:w.val≠4:=fun h=>by
   have hw:w=4:=by rw[← zv w,h];norm_num
   have h1:w-1=3:=by rw[hw];ring
   exact hs3 (h1 ▸ hw1)
  have hne5:w.val≠5:=fun h=>by
   have hw:w=5:=by rw[← zv w,h];norm_num
   have h1:w-2=3:=by rw[hw];ring
   exact hs3 (h1 ▸ hw2)
  have hnen1:w.val≠n-1:=fun h=>by
   have hw:w=((n-1:ℕ):ZMod n):=by rw[← h,zv]
   rw[hw,hsn1] at hw0;cases hw0
  set u:=w.val-2
  have hu_eq:(u:ZMod n)=w-2:=by
   have h1:((u+2:ℕ):ZMod n)=(w.val:ZMod n):=by congr 1;omega
   push_cast at h1;rw[zv] at h1;linear_combination h1
  have hum1_eq:((u-1:ℕ):ZMod n)=w-3:=by
   have h1:((u-1+1:ℕ):ZMod n)=(u:ZMod n):=by congr 1;omega
   push_cast at h1;linear_combination h1+hu_eq
  have hu1_eq:((u+1:ℕ):ZMod n)=w-1:=by push_cast;linear_combination hu_eq
  have hu2_eq:((u+2:ℕ):ZMod n)=w:=by push_cast;linear_combination hu_eq
  have h0um1:G.Adj 0 ((u-1:ℕ):ZMod n):=by rw[hum1_eq,show w-3=w-2-1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hw2)
  have h0u:G.Adj 0 (u:ZMod n):=by rw[hu_eq,show w-2=w-1-1 by ring];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hw1)
  have h0u1:G.Adj 0 ((u+1:ℕ):ZMod n):=by rw[hu1_eq];exact (G.mem_neighborFinset _ _).mp ((hslot_t _).mp hw0)
  have h:=d76 hn hcyc hno (u:=u) (by omega) (by omega) h0um1 h0u h0u1;rw[hu1_eq,hu2_eq] at h;dsimp only [T] at hqT_good;omega
 .
  intro c hc;have ⟨hc_lo,hc_hi⟩:=d109 hn hcyc hno c hc
  have h0c:G.Adj 0 (c.val:ZMod n):=by rw[zv];exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hc).1
  have h1c:G.Adj 1 (c.val:ZMod n):=by rw[zv];exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hc).2
  have hcp1:=d77 hn hcyc hno hc_lo hc_hi h0c h1c;have hcp2:=d78 hn hcyc hno hc_lo hc_hi h0c h1c;have hcm1:=d87 hn hcyc hno hc_lo hc_hi h0c h1c;have hcm2:=d88 hn hcyc hno hc_lo hc_hi h0c h1c;have e_p1:((c.val+1:ℕ):ZMod n)=c+1:=by push_cast;rw[zv]
  have e_p2:((c.val+2:ℕ):ZMod n)=c+2:=by push_cast;rw[zv]
  have e_m1:((c.val-1:ℕ):ZMod n)=c-1:=by
   have h1:((c.val-1+1:ℕ):ZMod n)=(c.val:ZMod n):=by congr 1;omega
   push_cast at h1;rw[zv] at h1;linear_combination h1
  have e_m2:((c.val-2:ℕ):ZMod n)=c-2:=by
   have h1:((c.val-2+2:ℕ):ZMod n)=(c.val:ZMod n):=by congr 1;omega
   push_cast at h1;rw[zv] at h1;linear_combination h1
  rw[e_p1] at hcp1;rw[e_p2,e_p1] at hcp2;rw[e_m1] at hcm1;rw[e_m2,e_m1] at hcm2;dsimp only [S,T,s,t] at *
  refine ⟨?_,?_,?_,?_⟩
  .
   have h5:((5:ℕ):ZMod n)=(5:ZMod n):=by norm_num
   rw[h5];omega
  .
   by_cases h1:c+2∈G.neighborFinset 0 <;> by_cases h2:c+1∈G.neighborFinset 1
   . rw[if_pos h1,if_pos h2] at hcp2 ⊢;omega
   . rw[if_pos h1,if_neg h2] at hcp2 ⊢;omega
   . rw[if_neg h1,if_pos h2] at hcp2 ⊢;omega
   . rw[if_neg h1,if_neg h2] at hcp2 ⊢;omega
  . omega
  .
   by_cases h1:c-2∈G.neighborFinset 1 <;> by_cases h2:c-1∈G.neighborFinset 0
   . rw[if_pos h1,if_pos h2];rw[if_pos ((G.mem_neighborFinset _ _).mp h1),if_pos ((G.mem_neighborFinset _ _).mp h2)] at hcm2;omega
   .
    rw[if_pos h1,if_neg h2]
    rw[if_pos ((G.mem_neighborFinset _ _).mp h1),
     if_neg (fun ha=>h2 ((G.mem_neighborFinset _ _).mpr ha))] at hcm2
    omega
   .
    rw[if_neg h1,if_pos h2]
    rw[if_neg (fun ha=>h1 ((G.mem_neighborFinset _ _).mpr ha)),
     if_pos ((G.mem_neighborFinset _ _).mp h2)] at hcm2
    omega
   .
    rw[if_neg h1,if_neg h2]
    rw[if_neg (fun ha=>h1 ((G.mem_neighborFinset _ _).mpr ha)),
     if_neg (fun ha=>h2 ((G.mem_neighborFinset _ _).mpr ha))] at hcm2
    omega
theorem has_pred_cycle_of_caseC
  (hMn:∀ {m:ℕ} [NeZero m],7<=m->
   ∀ (slot:ZMod m->Bool) (deg:ZMod m->ℕ),
    slot 0=true->slot 1=false->slot 2=true->slot 3=false->
    slot ((m-2:ℕ):ZMod m)=true->slot ((m-1:ℕ):ZMod m)=false->
    ∀ (S T:Finset (ZMod m)),
     S=univ.filter (fun u:ZMod m=>slot (u+1)=true)->
     T=univ.filter (fun u:ZMod m=>slot (u-1)=false)->
     ∀ (s t qS qT r1 r0:ℕ),
      s=S.card->t=T.card->t<=s->
      qS=(S.filter (fun u:ZMod m=>u+1∉S)).card->
      qT=(T.filter (fun u:ZMod m=>u+1∉T)).card->
      r1=(S.filter (fun u:ZMod m=>u-1∉S/\u+1∈S)).card->
      r0=(T.filter (fun u:ZMod m=>u-1∉T/\u+1∈T)).card->
      (S∩T).Nonempty->
      (∀ i:ZMod m,deg i+deg (i+1)<=m)->
      (∀ i:ZMod m,slot i=true->deg i+(if i∈T then 0 else 1)<=s)->
      (∀ i:ZMod m,slot i=false->deg i+(if i∈S then 0 else 1)<=t)->
      deg 0=s->deg 1=t->
      deg 2+(if (4:ZMod m)∈S then 1 else 0)<=t->
      deg ((m-2:ℕ):ZMod m)+(if ((m-2:ℕ):ZMod m)∈T then 0 else 1)<=t->
      deg ((m-1:ℕ):ZMod m)+(if ((m-3:ℕ):ZMod m)∈T then 1 else 0)<=s->
      deg 3+(if (3:ZMod m)∈S then 0 else 1)<=s->
      deg 2<=(S∩T.image (·+1)).card->
      deg ((m-1:ℕ):ZMod m)<=(S∩T.image (·+1)).card->
      (∀ w:ZMod m,slot (w-1)=true->slot w=true->
       deg w+qT<=s+(if slot (w-2)=true then 0 else 1))->
      (∀ w:ZMod m,slot w=false->slot (w+1)=false->
       deg w+qS<=t+(if slot (w+2)=false then 0 else 1))->
      (∀ w:ZMod m,slot (w-2)=true->slot (w-1)=true->slot w=true->
       deg (w-1)+deg w+2*qT<=m+2*r1+3)->
      (∀ w:ZMod m,slot w=false->slot (w+1)=false->slot (w+2)=false->
       deg w+deg (w+1)+2*qS<=m+2*r0+3)->
      (∀ c∈S∩T,
       let L:=((S \ T).filter (fun u:ZMod m=>3<=u.val/\u.val<=c.val)).card;let R:=((T \ S).filter (fun u:ZMod m=>c.val<=u.val/\u.val<=m-2)).card
       deg (c+1)+L<=s/\
       deg (c+2)+L+1+(if c+2∈S then 0 else 1)<=
        s+(if c+1∈T then 1 else 0)/\
       deg (c-1)+R<=t/\
       deg (c-2)+R+1+(if c-2∈T then 0 else 1)<=
        t+(if c-1∈S then 1 else 0))->
      ∑ i:ZMod m,(deg i+deg (i+1))<=(m-1) ^ 2+4)
  (hMn1:∀ {m:ℕ} [NeZero m],7<=m->
   ∀ (slot:ZMod m->Option Bool) (mstar:ZMod m) (deg:ZMod m->ℕ),
    slot mstar=none->(∀ i:ZMod m,i≠mstar->(slot i).isSome)->
    3<=mstar.val->mstar.val<=m-2->
    slot 0=some true->slot 1=some false->slot 2=some true->
    slot ((m-1:ℕ):ZMod m)=some false->
    slot 3≠some true->slot ((m-2:ℕ):ZMod m)≠some false->
    ∀ (S T:Finset (ZMod m)),
     S=univ.filter (fun u:ZMod m=>slot (u+1)=some true)->
     T=univ.filter (fun u:ZMod m=>slot (u-1)=some false)->
     ∀ (s t qS qT r1:ℕ),
      s=S.card->t=T.card->t<=s->
      qS=(S.filter (fun u:ZMod m=>u+1∉S)).card->
      qT=(T.filter (fun u:ZMod m=>u+1∉T)).card->
      r1=(S.filter (fun u:ZMod m=>u-1∉S/\u+1∈S)).card->
      (S∩T).Nonempty->
      (∀ i:ZMod m,deg i+deg (i+1)<=m-1)->
      (∀ i:ZMod m,slot i=some true->deg i+(if i∈T then 0 else 1)<=s+1)->
      (∀ i:ZMod m,slot i=some false->deg i+(if i∈S then 0 else 1)<=t+1)->
      deg 0=s->deg 1=t->
      deg 2+(if (4:ZMod m)∈S then 1 else 0)<=t+1->
      deg ((m-2:ℕ):ZMod m)+(if ((m-2:ℕ):ZMod m)∈T then 0 else 1)<=t+1->
      deg 2<=1+(S∩T.image (·+1)).card->
      deg ((m-1:ℕ):ZMod m)<=1+(S∩T.image (·+1)).card->
      (∀ w:ZMod m,slot (w-1)=some true->slot w=some true->
       deg w+qT<=s+1+(if slot (w-2)=some true then 0 else 1))->
      (∀ w:ZMod m,slot w=some false->slot (w+1)=some false->
       deg w+qS<=t+1+(if slot (w+2)=some false then 0 else 1))->
      (∀ w:ZMod m,slot (w-2)=some true->slot (w-1)=some true->
       slot w=some true->deg (w-1)+deg w+2*qT<=m+2*r1+5)->
      (∀ c∈S∩T,
       let L:=((S \ T).filter (fun u:ZMod m=>3<=u.val/\u.val<=c.val)).card;let R:=((T \ S).filter (fun u:ZMod m=>c.val<=u.val/\u.val<=m-2)).card
       deg (c+1)+L+(if 5<=c.val/\((5:ℕ):ZMod m)∉S∪T then 1 else 0)<=s+1/\
       deg (c+2)+L+1+(if c+2∈S then 0 else 1)<=
        s+1+(if c+1∈T then 1 else 0)/\
       deg (c-1)+R+(if c.val<=m-4/\((m-4:ℕ):ZMod m)∉S∪T then 1 else 0)<=t+1/\
       deg (c-2)+R+1+(if c-2∈T then 0 else 1)<=
        t+1+(if c-1∈S then 1 else 0))->
      ∑ i:ZMod m,(deg i+deg (i+1))<=(m-1) ^ 2+4) :
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V),
   5<=Fintype.card V->
   (Fintype.card V-1) ^ 2+4 < 4*G.edgeSet.ncard->
   3∈G.cycleLengths->Fintype.card V∈G.cycleLengths->
   Fintype.card V-1∈G.cycleLengths:=by
 intro V _ G hn5 hedge h3 hham
 classical
 by_contra hno;generalize hn_def:Fintype.card V=n at hn5 hedge hham hno
 have:NeZero n:=⟨by omega⟩
 obtain ⟨e,hcyc_e⟩:=d5 (G:=G) (n:=n) hn_def (by omega) hham;set G0:SimpleGraph (ZMod n):=SimpleGraph.comap e G;have hcyc0:∀ i:ZMod n,G0.Adj i (i+1):=hcyc_e;let e0:G0 ≃g G:={ toEquiv:=e,map_rel_iff':=Iff.rfl }
 have hno0:n-1∉G0.cycleLengths:=by rw[d43 e0];exact hno
 have h30:3∈G0.cycleLengths:=by rw[d43 e0];exact h3
 have hedge0:(n-1) ^ 2+4 < ∑ i:ZMod n,(G0.degree i+G0.degree (i+1)):=by rw[d90 G0,d108 e0];exact hedge
 by_cases hn_eq5:n=5
 . subst hn_eq5;have hle:=d92 hcyc0 hno0;omega
 by_cases hn_eq6:n=6
 . subst hn_eq6;exact d93 hcyc0 hno0 h30
 have hn7:7<=n:=by omega
 obtain ⟨i0,_,hi0_max⟩:=
  exists_max_image (univ:Finset (ZMod n))
   (fun i=>G0.degree i+G0.degree (i+1)) univ_nonempty
 set G1:=d39 G0 i0;have hcyc1:=d44 hcyc0 i0
 have hno1:n-1∉G1.cycleLengths:=by rw[d43 (d41 G0 i0)];exact hno0
 have h31:3∈G1.cycleLengths:=by rw[d43 (d41 G0 i0)];exact h30
 have hedge1:(n-1) ^ 2+4 < ∑ i:ZMod n,(G1.degree i+G1.degree (i+1)):=by rw[d90 G1,d108 (d41 G0 i0),← d90 G0];exact hedge0
 have hdeg1:∀ x:ZMod n,G1.degree x=G0.degree (i0+x):=
  fun x=>((d41 G0 i0).degree_eq x).symm
 have hmax1:∀ i:ZMod n,G1.degree i+G1.degree (i+1)<=G1.degree 0+G1.degree 1:=by
  intro i;rw[hdeg1 i,hdeg1 (i+1),hdeg1 0,hdeg1 1,add_zero];have h1:i0+(i+1)=(i0+i)+1:=by ring
  rw[h1];exact hi0_max (i0+i) (mem_univ _)
 have finish_norm:∀ (H:SimpleGraph (ZMod n)) [DecidableRel H.Adj],
   (∀ i:ZMod n,H.Adj i (i+1))->n-1∉H.cycleLengths->3∈H.cycleLengths->
   (n-1) ^ 2+4 < ∑ i:ZMod n,(H.degree i+H.degree (i+1))->
   (∀ i:ZMod n,H.degree i+H.degree (i+1)<=H.degree 0+H.degree 1)->
   H.degree 1<=H.degree 0->False:=by
  intro H _ hcycH hnoH h3H hedgeH hmaxH hstH
  have hMle:H.degree (0:ZMod n)+H.degree (1:ZMod n)<=n:=by have h:=d51 (by omega) hcycH hnoH 0;rwa[zero_add] at h
  by_cases hM_le2:H.degree 0+H.degree 1<=n-2
  . have hle:=d94 hn7 (fun i=>H.degree i) (fun i=>(hmaxH i).trans hM_le2);omega
  by_cases hM_eq:H.degree 0+H.degree 1=n
  .
   by_cases hB:H.neighborFinset 0∩H.neighborFinset 1=∅
   . exact d96 hn7 hcycH hnoH h3H hM_eq hB
   .
    have hle:=d110 hn7 hcycH hnoH (fun i=>(hmaxH i).trans_eq hM_eq) hM_eq hstH
     (nonempty_iff_ne_empty.mpr hB) hMn
    omega
  .
   have hM_n1:H.degree 0+H.degree 1=n-1:=by omega
   by_cases hB:H.neighborFinset 0∩H.neighborFinset 1=∅
   . have hle:=d107 hn7 hcycH hnoH h3H (fun i=>(hmaxH i).trans_eq hM_n1) hM_n1 hstH hB;omega
   .
    have hle:=d111 hn7 hcycH hnoH (fun i=>(hmaxH i).trans_eq hM_n1) hM_n1 hstH
     (nonempty_iff_ne_empty.mpr hB) hMn1
    omega
 by_cases hst1:G1.degree 1<=G1.degree 0
 . exact finish_norm G1 hcyc1 hno1 h31 hedge1 hmax1 hst1
 .
  set G2:=d40 G1;have hcyc2:=d45 hcyc1
  have hno2:n-1∉G2.cycleLengths:=by rw[d43 (d42 G1)];exact hno1
  have h32:3∈G2.cycleLengths:=by rw[d43 (d42 G1)];exact h31
  have hedge2:(n-1) ^ 2+4 < ∑ i:ZMod n,(G2.degree i+G2.degree (i+1)):=by rw[d90 G2,d108 (d42 G1),← d90 G1];exact hedge1
  have hdeg2:∀ x:ZMod n,G2.degree x=G1.degree (1-x):=
   fun x=>((d42 G1).degree_eq x).symm
  have hmax2:∀ i:ZMod n,G2.degree i+G2.degree (i+1)<=G2.degree 0+G2.degree 1:=by
   intro i;rw[hdeg2 i,hdeg2 (i+1),hdeg2 0,hdeg2 1,sub_zero,sub_self,add_comm (G1.degree 1)];have h1:(1:ZMod n)-i=(1-(i+1))+1:=by ring
   rw[h1,add_comm];exact hmax1 (1-(i+1))
  have hst2:G2.degree 1<=G2.degree 0:=by rw[hdeg2 1,hdeg2 0,sub_self,sub_zero];omega
  exact finish_norm G2 hcyc2 hno2 h32 hedge2 hmax2 hst2
end FinalGlue
end Erdos65Part2Pred
namespace Erdos65Part2
open SimpleGraph Finset
private lemma b200 (c:Fin 2):c=0\/c=1:=by fin_cases c <;> simp
private lemma b1 {α:Type*} [DecidableEq α] (s:Finset α)
  (p:α->Prop) [DecidablePred p] :
  (s.filter p).card+(s.filter (fun x=>¬ p x)).card=s.card:=by
 rw[← card_union_of_disjoint (disjoint_filter.mpr (fun _ _ h hn=>hn h))];congr 1;ext x;simp only[mem_union,mem_filter];tauto
private lemma b2 {V:Type*} {G:SimpleGraph V}
  {u v:V} (p:G.Walk u v) (hp:p.IsPath) (hlen:2<=p.length) (huv:G.Adj v u) :
  s(v,u)∉p.edges:=by
 intro hmem;cases p with
 | nil=>simp at hlen
 | @cons _ w _ huw p1=>
  rw[Walk.edges_cons,List.mem_cons] at hmem;rcases hmem with heq|hmem1
  .
   rw[Sym2.eq_iff] at heq;rcases heq with ⟨h1,_⟩|⟨h1,_⟩
   . exact huv.ne h1
   .
    rw[Walk.cons_isPath_iff] at hp;cases p1 with
    | nil=>simp at hlen
    | cons _ _=>
     have hnd:=hp.1.support_nodup;simp only[Walk.support_cons,List.nodup_cons] at hnd;exact hnd.1 (h1 ▸ Walk.end_mem_support _)
  . rw[Walk.cons_isPath_iff] at hp;exact hp.2 (Walk.fst_mem_support_of_mem_edges p1 (Sym2.eq_swap ▸ hmem1))
lemma edgeSet_ncard_eq_card_edgeFinset {V:Type*} [Fintype V] (G:SimpleGraph V)
  [DecidableRel G.Adj]:G.edgeSet.ncard=G.edgeFinset.card:=by
 exact (G.edgeFinset_card.trans (Set.fintypeCard_eq_ncard _)).symm
lemma card_compl_singleton {V:Type*} [Fintype V] [DecidableEq V] (x:V) :
  Fintype.card ({x}ᶜ:Set V)=Fintype.card V-1:=by
 rw[Fintype.card_compl_set,Set.fintypeCard_eq_ncard,Set.ncard_singleton]
lemma card_edgeFinset_induce_compl_add_degree {V:Type*} [Fintype V] [DecidableEq V]
  (G:SimpleGraph V) [DecidableRel G.Adj] (x:V) :
  (G.induce ({x}ᶜ:Set V)).edgeFinset.card+G.degree x=G.edgeFinset.card:=by
 rw[SimpleGraph.card_edgeFinset_induce_compl_singleton,
  SimpleGraph.card_edgeFinset_deleteIncidenceSet]
 have hle:G.degree x<=G.edgeFinset.card:=by
  rw[← G.card_incidenceFinset_eq_degree x]
  exact card_le_card (fun e he=>by
   simp only[SimpleGraph.mem_incidenceFinset,SimpleGraph.mem_edgeFinset] at he ⊢;exact he.1)
 omega
lemma induce_cycleLengths_subset {V:Type*} (G:SimpleGraph V) (S:Set V) :
  (G.induce S).cycleLengths⊆G.cycleLengths:=by
 rintro m ⟨a,w,hw,rfl⟩
 let emb:=SimpleGraph.Embedding.induce (G:=G) S;exact ⟨emb.toHom a,w.map emb.toHom,hw.map emb.injective,Walk.length_map _ _⟩
lemma adj_of_three_mem_cycleLengths {V:Type*} {G:SimpleGraph V}
  (h3:3∈G.cycleLengths) :
  ∃ a b c:V,G.Adj a b/\G.Adj b c/\G.Adj c a:=by
 rcases h3 with ⟨a,w,hw,hlen⟩;cases w with
 | nil=>simp at hlen
 | cons hab w1=>
  cases w1 with
  | nil=>simp at hlen
  | cons hbc w2=>
   cases w2 with
   | nil=>simp at hlen
   | cons hca w3=>
    cases w3 with
    | nil=>exact ⟨_,_,_,hab,hbc,hca⟩
    | cons _ _=>simp at hlen
lemma three_mem_cycleLengths_of_triangle {V:Type*} {G:SimpleGraph V}
  {a b c:V} (hab:G.Adj a b) (hbc:G.Adj b c) (hca:G.Adj c a) :
  3∈G.cycleLengths:=by
 refine ⟨a,.cons hab (.cons hbc (.cons hca .nil)),?_,rfl⟩;rw[Walk.cons_isCycle_iff];refine ⟨?_,?_⟩
 .
  rw[Walk.cons_isPath_iff,Walk.cons_isPath_iff];refine ⟨⟨Walk.IsPath.nil,?_⟩,?_⟩
  . simp[hca.ne]
  . simp[hbc.ne,hab.ne.symm]
 . simp[hab.ne,hbc.ne,hca.ne.symm]
lemma walk_color_parity {V:Type*} {G:SimpleGraph V} (C:G.Coloring (Fin 2)) :
  ∀ {u v:V} (w:G.Walk u v),(C u=C v<->Even w.length)
 | _,_,.nil=>by simp
 | u,v,.cons hab w=>by
  have ih:=walk_color_parity C w;have hne:C u≠C _:=C.valid hab;have h01:∀ x y z:Fin 2,x≠y->(x=z<->y≠z):=by decide
  simp only[Walk.length_cons,Nat.even_add_one];rw[h01 _ _ _ hne,not_iff_not];exact ih
lemma even_of_mem_cycleLengths_of_colorable {V:Type*} {G:SimpleGraph V}
  (C:G.Coloring (Fin 2)) {m:ℕ} (hm:m∈G.cycleLengths):Even m:=by
 rcases hm with ⟨a,w,_,rfl⟩;exact (walk_color_parity C w).mp rfl
lemma not_three_mem_cycleLengths_of_isBipartite {V:Type*} {G:SimpleGraph V}
  (hbip:G.IsBipartite):3∉G.cycleLengths:=by
 intro h3;obtain ⟨C⟩:=hbip;have hev:=even_of_mem_cycleLengths_of_colorable C h3;rcases hev with ⟨k,hk⟩;omega
lemma bipartite_cycle_le_two_mul_min {V:Type*} [Fintype V] {G:SimpleGraph V}
  (C:G.Coloring (Fin 2)) {m:ℕ} (hm:m∈G.cycleLengths) :
  m<=2*min (univ.filter (fun v=>C v=0)).card
   (univ.filter (fun v=>C v=1)).card:=by
 classical
 rcases hm with ⟨a,w,hw,rfl⟩;set A:=univ.filter (fun v=>C v=0);set B:=univ.filter (fun v=>C v=1)
 have hlen_tail:w.support.tail.length=w.length:=by
  have h:=w.length_support;cases hsup:w.support with
  | nil=>simp[Walk.support_ne_nil] at hsup
  | cons x xs=>
   simp only[hsup,List.length_cons,List.tail_cons] at h ⊢;omega
 have hnodup:w.support.tail.Nodup:=hw.support_nodup
 have halt:∀ {u v:V} (p:G.Walk u v) (c:Fin 2),
   2*(p.support.tail.countP (fun x=>decide (C x=c)))<=
    p.length+if C u=c then 0 else 1:=by
  intro u v p;induction p with
  | nil=>
   intro c;simp
  | @cons u1 u2 v1 h12 p1 ih=>
   intro c;have hne:C u1≠C u2:=C.valid h12;have hstep:=ih c
   have hsup:(Walk.cons h12 p1).support.tail=u2 :: p1.support.tail:=by
    cases h:p1.support with
    | nil=>exact (p1.support_ne_nil h).elim
    | cons x xs=>
     have hx:x=u2:=by simpa[h] using p1.head_support
     subst hx;simp[Walk.support_cons,h]
   rw[hsup,List.countP_cons,Walk.length_cons];by_cases hc1:C u1=c
   .
    have hc2:C u2≠c:=by rw[← hc1];exact hne.symm
    simp only[hc1,hc2,decide_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hstep ⊢;omega
   .
    have hc2:C u2=c:=by
     have htri:∀ x y z:Fin 2,x≠y->x≠z->y=z:=by decide
     exact htri (C u1) (C u2) c hne hc1
    simp only[hc1,hc2,decide_true,↓reduceIte] at hstep ⊢;omega
 have hbound:∀ c:Fin 2,w.length<=2*(univ.filter (fun v=>C v=c)).card:=by
  intro c;have hc1:=halt w c;have hc2:=halt w (1-c)
  have hsplit:w.support.tail.countP (fun x=>decide (C x=c))+
    w.support.tail.countP (fun x=>decide (C x=1-c))=w.support.tail.length:=by
   have:∀ l:List V,l.countP (fun x=>decide (C x=c))+
     l.countP (fun x=>decide (C x=1-c))=l.length:=by
    intro l;induction l with
    | nil=>simp
    | cons y ys ihy=>
     simp only[List.countP_cons,List.length_cons]
     have hyc:(if decide (C y=c)=true then 1 else 0)+
       (if decide (C y=1-c)=true then 1 else 0)=1:=by
      rcases b200 (C y) with hy|hy <;> rcases b200 c with rfl|rfl <;> simp[hy]
     omega
   exact this w.support.tail
  rw[hlen_tail] at hsplit;have hev:Even w.length:=(walk_color_parity C w).mp rfl;rcases hev with ⟨r,hr⟩
  have hle_card:w.support.tail.countP (fun x=>decide (C x=c))<=
    (univ.filter (fun v=>C v=c)).card:=by
   have hsub:(w.support.tail.filter (fun x=>decide (C x=c))).toFinset⊆
     univ.filter (fun v=>C v=c):=by
    intro x hx
    simp only[List.mem_toFinset,List.mem_filter,decide_eq_true_eq,
     mem_filter,mem_univ,true_and] at hx ⊢
    exact hx.2
   calc w.support.tail.countP (fun x=>decide (C x=c))
     =(w.support.tail.filter (fun x=>decide (C x=c))).length:=
      List.countP_eq_length_filter ..
    _=(w.support.tail.filter (fun x=>decide (C x=c))).toFinset.card:=
      (List.toFinset_card_of_nodup (hnodup.filter _)).symm
    _<=(univ.filter (fun v=>C v=c)).card:=card_le_card hsub
  have hca:(if C a=c then 0 else 1)+(if C a=1-c then 0 else 1)=1:=by rcases b200 (C a) with hCa|hCa <;> rcases b200 c with rfl|rfl <;> simp[hCa]
  omega
 exact le_min (hbound 0) (hbound 1) |> fun h=>by rw[mul_min_of_nonneg _ _ (Nat.zero_le 2)];exact h
lemma arith_del_low_deg {n eG d eH:ℕ} (hn:2<=n)
  (he:(n-1) ^ 2+4 < 4*eG) (hd:2*d < n) (hsum:eH+d=eG) :
  (n-2) ^ 2+7<=4*eH:=by
 rcases Nat.even_or_odd (n-1) with ⟨k,hk⟩|⟨k,hk⟩
 ·
  have hk1:1<=k:=by omega
  have hsq1:(n-1) ^ 2=4*k ^ 2:=by rw[hk];ring
  have heG:k ^ 2+2<=eG:=by omega
  have hdk:d<=k:=by omega
  have hsq2:(n-2) ^ 2+4*k=4*k ^ 2+1:=by
   have h2k:1<=2*k:=by omega
   rw[show n-2=2*k-1 by omega];zify [h2k];ring
  omega
 ·
  have hsq1:(n-1) ^ 2=4*k ^ 2+4*k+1:=by rw[hk];ring
  have heG:k ^ 2+k+2<=eG:=by omega
  have hdk:d<=k:=by omega
  have hsq2:(n-2) ^ 2=4*k ^ 2:=by rw[show n-2=2*k by omega];ring
  omega
lemma bipartite_missing_le_min_sub_two {p q eH M:ℕ}
  (he:(p+q-1) ^ 2+7<=4*eH) (hM:eH+M=p*q) :
  M+2<=min p q:=by
 have hpq:1<=p+q:=by
  by_contra h;push Not at h
  have:p=0/\q=0:=by omega
  rcases this with ⟨rfl,rfl⟩;omega
 have h1:4*M+7<=4*p:=by zify [hpq] at he hM ⊢;nlinarith [sq_nonneg ((q:ℤ)-(p:ℤ)-1)]
 have h2:4*M+7<=4*q:=by zify [hpq] at he hM ⊢;nlinarith [sq_nonneg ((p:ℤ)-(q:ℤ)-1)]
 omega
def missStar {W:Type*} [DecidableEq W] (H:SimpleGraph W) [DecidableRel H.Adj]
  (A B:Finset W) (u v:W):Finset (W × W):=
 (A ×ˢ B).filter (fun p=>p≠(u,v)/\¬ H.Adj p.1 p.2)
lemma card_missStar_symm {W:Type*} [DecidableEq W] (H:SimpleGraph W) [DecidableRel H.Adj]
  (A B:Finset W) (u v:W) :
  (missStar H B A v u).card=(missStar H A B u v).card:=by
 refine card_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_
 . intro p hp;simp only[missStar,mem_filter,mem_product] at hp ⊢;refine ⟨⟨hp.1.2,hp.1.1⟩,?_,fun hadj=>hp.2.2 hadj.symm⟩;intro heq;apply hp.2.1;cases p;simp only[Prod.mk.injEq] at heq ⊢;exact ⟨heq.2,heq.1⟩
 . intro p1 _ p2 _ h;cases p1;cases p2;simp only[Prod.mk.injEq] at h ⊢;exact ⟨h.2,h.1⟩
 . intro p hp;refine ⟨(p.2,p.1),?_,by cases p;rfl⟩;simp only[missStar,mem_filter,mem_product] at hp ⊢;refine ⟨⟨hp.1.2,hp.1.1⟩,?_,fun hadj=>hp.2.2 hadj.symm⟩;intro heq;apply hp.2.1;cases p;simp only[Prod.mk.injEq] at heq ⊢;exact ⟨heq.2,heq.1⟩
lemma bipartite_path_base {W:Type*} [DecidableEq W] (H:SimpleGraph W) [DecidableRel H.Adj]
  (A B:Finset W) (hdisj:Disjoint A B) (hA:2<=A.card) (hB:2<=B.card)
  (u:W) (hu:u∈A) (v:W) (hv:v∈B)
  (hM:(missStar H A B u v).card+2<=min A.card B.card) :
  ∃ p:H.Walk u v,p.IsPath/\p.length=3/\∀ w∈p.support,w∈A∪B:=by
 set A':=A.erase u;set B':=B.erase v;have hA':A'.card=A.card-1:=card_erase_of_mem hu;have hB':B'.card=B.card-1:=card_erase_of_mem hv;set Nu:=B'.filter (fun b=>H.Adj u b);set Du:=B'.filter (fun b=>¬ H.Adj u b);set Nv:=A'.filter (fun a=>H.Adj a v);set Dv:=A'.filter (fun a=>¬ H.Adj a v);set Din:=(A' ×ˢ B').filter (fun p=>¬ H.Adj p.1 p.2);have hNuDu:Nu.card+Du.card=B'.card:=b1 B' (fun b=>H.Adj u b);have hNvDv:Nv.card+Dv.card=A'.card:=b1 A' (fun a=>H.Adj a v);set S1:Finset (W × W):=({u}:Finset W) ×ˢ Du;set S2:Finset (W × W):=Dv ×ˢ ({v}:Finset W)
 have hS1_sub:S1⊆missStar H A B u v:=by
  intro p hp
  simp only[S1,Du,B',missStar,mem_product,mem_singleton,mem_filter,
   mem_erase] at hp ⊢
  refine ⟨⟨hp.1 ▸ hu,hp.2.1.2⟩,?_,hp.1 ▸ hp.2.2⟩;intro heq;exact hp.2.1.1 (congrArg Prod.snd heq)
 have hS2_sub:S2⊆missStar H A B u v:=by
  intro p hp
  simp only[S2,Dv,A',missStar,mem_product,mem_singleton,mem_filter,
   mem_erase] at hp ⊢
  refine ⟨⟨hp.1.1.2,hp.2 ▸ hv⟩,?_,hp.2 ▸ hp.1.2⟩;intro heq;exact hp.1.1.1 (congrArg Prod.fst heq)
 have hDin_sub:Din⊆missStar H A B u v:=by
  intro p hp
  simp only[Din,A',B',missStar,mem_filter,mem_product,
   mem_erase] at hp ⊢
  refine ⟨⟨hp.1.1.2,hp.1.2.2⟩,?_,hp.2⟩;intro heq;exact hp.1.1.1 (congrArg Prod.fst heq)
 have h12:Disjoint S1 S2:=by
  rw[Finset.disjoint_left];intro p hp1 hp2
  simp only[S1,S2,Dv,A',mem_product,mem_singleton,mem_filter,
   mem_erase] at hp1 hp2
  exact hp2.1.1.1 hp1.1
 have h13:Disjoint S1 Din:=by
  rw[Finset.disjoint_left];intro p hp1 hp3
  simp only[S1,Din,A',mem_product,mem_singleton,mem_filter,
   mem_erase] at hp1 hp3
  exact hp3.1.1.1 hp1.1
 have h23:Disjoint S2 Din:=by
  rw[Finset.disjoint_left];intro p hp2 hp3
  simp only[S2,Din,B',mem_product,mem_singleton,mem_filter,
   mem_erase] at hp2 hp3
  exact hp3.1.2.1 hp2.2
 have hsum_le:Du.card+Dv.card+Din.card<=(missStar H A B u v).card:=by
  have hunion:(S1∪S2∪Din).card<=(missStar H A B u v).card:=
   card_le_card (union_subset (union_subset hS1_sub hS2_sub) hDin_sub)
  rw[card_union_of_disjoint (disjoint_union_left.mpr ⟨h13,h23⟩),
   card_union_of_disjoint h12] at hunion
  have hS1c:S1.card=Du.card:=by simp[S1]
  have hS2c:S2.card=Dv.card:=by simp[S2]
  omega
 have hNu_pos:1<=Nu.card:=by omega
 have hNv_pos:1<=Nv.card:=by omega
 have hprod_gt:Din.card < (Nv ×ˢ Nu).card:=by
  rw[card_product]
  have hmul:Nv.card+Nu.card<=Nv.card*Nu.card+1:=by nlinarith
  omega
 have hnot_sub:¬ (Nv ×ˢ Nu⊆Din):=by
  intro hsub
  have:=card_le_card hsub
  omega
 rw[not_subset] at hnot_sub;rcases hnot_sub with ⟨⟨a,b⟩,hab_in,hab_not⟩;simp only[mem_product,Nv,Nu,A',B',mem_filter,mem_erase] at hab_in
 rcases hab_in with ⟨⟨⟨hau,haA⟩,hav⟩,⟨⟨hbv,hbB⟩,hub⟩⟩
 have hab:H.Adj a b:=by by_contra hna;apply hab_not;simp only[Din,A',B',mem_filter,mem_product,mem_erase];exact ⟨⟨⟨hau,haA⟩,⟨hbv,hbB⟩⟩,hna⟩
 have hu_ne_b:u≠b:=fun h=>Finset.disjoint_left.mp hdisj hu (h ▸ hbB);have hu_ne_v:u≠v:=fun h=>Finset.disjoint_left.mp hdisj hu (h ▸ hv);have hb_ne_a:b≠a:=fun h=>Finset.disjoint_left.mp hdisj haA (h ▸ hbB);have ha_ne_v:a≠v:=fun h=>Finset.disjoint_left.mp hdisj haA (h ▸ hv);refine ⟨.cons hub (.cons hab.symm (.cons hav .nil)),?_,rfl,?_⟩
 .
  rw[Walk.cons_isPath_iff,Walk.cons_isPath_iff,Walk.cons_isPath_iff];refine ⟨⟨⟨Walk.IsPath.nil,?_⟩,?_⟩,?_⟩
  . simp[ha_ne_v]
  . simp[hb_ne_a,hbv]
  . simp[hu_ne_b,hau.symm,hu_ne_v]
 .
  intro w hw;simp only[Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hw;rcases hw with rfl|rfl|rfl|rfl
  . exact mem_union_left _ hu
  . exact mem_union_right _ hbB
  . exact mem_union_left _ haA
  . exact mem_union_right _ hv
lemma bipartite_path_of_missing_le {W:Type*} [DecidableEq W] (H:SimpleGraph W)
  [DecidableRel H.Adj] :
  ∀ k,2<=k->
  ∀ (A B:Finset W),Disjoint A B->k<=A.card->k<=B.card->
  ∀ u∈A,∀ v∈B,
   (missStar H A B u v).card+2<=min A.card B.card->
   ∃ p:H.Walk u v,p.IsPath/\p.length=2*k-1/\
    ∀ w∈p.support,w∈A∪B:=by
 intro k hk;induction k with
 | zero=>omega
 | succ k ih=>
  by_cases hk2:k+1=2
  . rw[hk2];intro A B hdisj hA hB u hu v hv hM;exact bipartite_path_base H A B hdisj hA hB u hu v hv hM
  .
   have hk_ge:2<=k:=by omega
   intro A B hdisj hA hB u hu v hv hM;have hmin3:3<=min A.card B.card:=by omega
   have lift_left:∀ (b:W),b∈B.erase v->H.Adj u b->
     ∀ (a:W),a∈A.erase u->H.Adj a b->
     (missStar H (A.erase u) (B.erase b) a v).card+2<=
      min (A.erase u).card (B.erase b).card->
     ∃ p:H.Walk u v,p.IsPath/\p.length=2*(k+1)-1/\
      ∀ w∈p.support,w∈A∪B:=by
    intro b hb hub a ha hab hM';have hbB:b∈B:=mem_of_mem_erase hb;have hbv:b≠v:=ne_of_mem_erase hb;have haA:a∈A:=mem_of_mem_erase ha;have hv':v∈B.erase b:=mem_erase.mpr ⟨hbv.symm,hv⟩
    have hdisj':Disjoint (A.erase u) (B.erase b):=
     hdisj.mono (erase_subset _ _) (erase_subset _ _)
    have hA':k<=(A.erase u).card:=by rw[card_erase_of_mem hu];omega
    have hB':k<=(B.erase b).card:=by rw[card_erase_of_mem hbB];omega
    obtain ⟨q,hq_path,hq_len,hq_sup⟩:=ih hk_ge (A.erase u) (B.erase b) hdisj' hA' hB' a ha v hv' hM'
    have hu_notin:u∉q.support:=by
     intro hmem
     have:=hq_sup u hmem
     simp only[mem_union,mem_erase] at this;rcases this with ⟨hne,_⟩|⟨_,huB⟩
     . exact hne rfl
     . exact Finset.disjoint_left.mp hdisj hu huB
    have hb_notin:b∉q.support:=by
     intro hmem
     have:=hq_sup b hmem
     simp only[mem_union,mem_erase] at this;rcases this with ⟨_,hbA⟩|⟨hne,_⟩
     . exact Finset.disjoint_left.mp hdisj hbA hbB
     . exact hne rfl
    have hu_ne_b:u≠b:=fun h=>Finset.disjoint_left.mp hdisj hu (h ▸ hbB);refine ⟨.cons hub (.cons hab.symm q),?_,?_,?_⟩
    . rw[Walk.cons_isPath_iff,Walk.cons_isPath_iff];refine ⟨⟨hq_path,hb_notin⟩,?_⟩;simp[Walk.support_cons,hu_ne_b,hu_notin]
    . simp[hq_len];omega
    .
     intro w hw;simp only[Walk.support_cons,List.mem_cons] at hw;rcases hw with rfl|rfl|hwq
     . exact mem_union_left _ hu
     . exact mem_union_right _ hbB
     .
      exact union_subset_union (erase_subset _ _) (erase_subset _ _)
       (hq_sup w hwq)
   have sub_left:∀ (b a:W),
     missStar H (A.erase u) (B.erase b) a v⊆missStar H A B u v:=by
    intro b a p hp;simp only[missStar,mem_filter,mem_product,mem_erase] at hp ⊢;refine ⟨⟨hp.1.1.2,hp.1.2.2⟩,?_,hp.2.2⟩;intro heq;exact hp.1.1.1 (congrArg Prod.fst heq)
   by_cases hslack:(missStar H A B u v).card+3<=min A.card B.card
   ·
    have hex_b:((B.erase v).filter (fun b=>H.Adj u b)).Nonempty:=by
     have hadd:=b1 (B.erase v) (fun b=>H.Adj u b)
     have hneg:((B.erase v).filter (fun b=>¬ H.Adj u b)).card<=(missStar H A B u v).card:=by
      calc ((B.erase v).filter (fun b=>¬ H.Adj u b)).card
        =(({u}:Finset W) ×ˢ ((B.erase v).filter (fun b=>¬ H.Adj u b))).card:=by simp
       _<=(missStar H A B u v).card:=card_le_card (fun p hp=>by
         simp only[missStar,mem_product,mem_singleton,mem_filter,
          mem_erase] at hp ⊢
         exact ⟨⟨hp.1 ▸ hu,hp.2.1.2⟩,fun h=>hp.2.1.1 (congrArg Prod.snd h),hp.1 ▸ hp.2.2⟩)
     rw[card_erase_of_mem hv] at hadd;exact card_pos.mp (by omega)
    rcases hex_b with ⟨b,hb_mem⟩;simp only[mem_filter] at hb_mem;rcases hb_mem with ⟨hb_er,hub⟩
    have hex_a:((A.erase u).filter (fun a=>H.Adj a b)).Nonempty:=by
     have hadd:=b1 (A.erase u) (fun a=>H.Adj a b)
     have hneg:((A.erase u).filter (fun a=>¬ H.Adj a b)).card<=(missStar H A B u v).card:=by
      calc ((A.erase u).filter (fun a=>¬ H.Adj a b)).card
        =(((A.erase u).filter (fun a=>¬ H.Adj a b)) ×ˢ ({b}:Finset W)).card:=by simp
       _<=(missStar H A B u v).card:=card_le_card (fun p hp=>by
         simp only[missStar,mem_product,mem_singleton,mem_filter,
          mem_erase] at hp ⊢
         exact ⟨⟨hp.1.1.2,hp.2 ▸ mem_of_mem_erase hb_er⟩,
          fun h=>hp.1.1.1 (congrArg Prod.fst h),hp.2 ▸ hp.1.2⟩)
     rw[card_erase_of_mem hu] at hadd;exact card_pos.mp (by omega)
    rcases hex_a with ⟨a,ha_mem⟩;simp only[mem_filter] at ha_mem;rcases ha_mem with ⟨ha_er,hab⟩;apply lift_left b hb_er hub a ha_er hab;have hle:=card_le_card (sub_left b a);rw[card_erase_of_mem hu,card_erase_of_mem (mem_of_mem_erase hb_er)];omega
   ·
    have htight:(missStar H A B u v).card+2=min A.card B.card:=by omega
    by_cases hdu:∃ b0∈B.erase v,¬ H.Adj u b0
    ·
     rcases hdu with ⟨b0,hb0_er,hnb0⟩
     have hb0_miss:(u,b0)∈missStar H A B u v:=by
      simp only[missStar,mem_filter,mem_product]
      exact ⟨⟨hu,mem_of_mem_erase hb0_er⟩,
       fun h=>ne_of_mem_erase hb0_er (congrArg Prod.snd h),hnb0⟩
     have hex_b:((B.erase v).filter (fun b=>H.Adj u b)).Nonempty:=by
      have hadd:=b1 (B.erase v) (fun b=>H.Adj u b)
      have hneg:((B.erase v).filter (fun b=>¬ H.Adj u b)).card<=(missStar H A B u v).card:=by
       calc ((B.erase v).filter (fun b=>¬ H.Adj u b)).card
         =(({u}:Finset W) ×ˢ ((B.erase v).filter (fun b=>¬ H.Adj u b))).card:=by simp
        _<=(missStar H A B u v).card:=card_le_card (fun p hp=>by
          simp only[missStar,mem_product,mem_singleton,mem_filter,
           mem_erase] at hp ⊢
          exact ⟨⟨hp.1 ▸ hu,hp.2.1.2⟩,fun h=>hp.2.1.1 (congrArg Prod.snd h),hp.1 ▸ hp.2.2⟩)
      rw[card_erase_of_mem hv] at hadd;exact card_pos.mp (by omega)
     rcases hex_b with ⟨b,hb_mem⟩;simp only[mem_filter] at hb_mem;rcases hb_mem with ⟨hb_er,hub⟩
     have hex_a:((A.erase u).filter (fun a=>H.Adj a b)).Nonempty:=by
      have hadd:=b1 (A.erase u) (fun a=>H.Adj a b)
      have hneg:((A.erase u).filter (fun a=>¬ H.Adj a b)).card<=
        ((missStar H A B u v).erase (u,b0)).card:=by
       calc ((A.erase u).filter (fun a=>¬ H.Adj a b)).card
         =(((A.erase u).filter (fun a=>¬ H.Adj a b)) ×ˢ ({b}:Finset W)).card:=by simp
        _<=((missStar H A B u v).erase (u,b0)).card:=card_le_card (fun p hp=>by
          simp only[missStar,mem_product,mem_singleton,mem_filter,
           mem_erase] at hp ⊢
          refine ⟨fun h=>hp.1.1.1 (congrArg Prod.fst h),
           ⟨hp.1.1.2,hp.2 ▸ mem_of_mem_erase hb_er⟩,
           fun h=>hp.1.1.1 (congrArg Prod.fst h),hp.2 ▸ hp.1.2⟩)
      rw[card_erase_of_mem hu] at hadd;rw[card_erase_of_mem hb0_miss] at hneg;exact card_pos.mp (by omega)
     rcases hex_a with ⟨a,ha_mem⟩;simp only[mem_filter] at ha_mem;rcases ha_mem with ⟨ha_er,hab⟩;apply lift_left b hb_er hub a ha_er hab
     have hsub':missStar H (A.erase u) (B.erase b) a v⊆
       (missStar H A B u v).erase (u,b0):=by
      intro p hp;refine mem_erase.mpr ⟨?_,sub_left b a hp⟩;intro heq;simp only[missStar,mem_filter,mem_product,mem_erase] at hp;exact hp.1.1.1 (congrArg Prod.fst heq)
     have hle:=card_le_card hsub';rw[card_erase_of_mem hb0_miss] at hle;rw[card_erase_of_mem hu,card_erase_of_mem (mem_of_mem_erase hb_er)];omega
    ·
     push Not at hdu;have hne_miss:(missStar H A B u v).Nonempty:=card_pos.mp (by omega);rcases hne_miss with ⟨⟨a0,b0⟩,h0_mem⟩;have h0_info:=h0_mem;simp only[missStar,mem_filter,mem_product] at h0_info;rcases h0_info with ⟨⟨ha0A,hb0B⟩,h0_ne,hn0⟩;by_cases hb0v:b0≠v
     ·
      have hb0_er:b0∈B.erase v:=mem_erase.mpr ⟨hb0v,hb0B⟩;have hub0:H.Adj u b0:=hdu b0 hb0_er
      have hex_a:((A.erase u).filter (fun a=>H.Adj a b0)).Nonempty:=by
       have hadd:=b1 (A.erase u) (fun a=>H.Adj a b0)
       have hneg:((A.erase u).filter (fun a=>¬ H.Adj a b0)).card<=(missStar H A B u v).card:=by
        calc ((A.erase u).filter (fun a=>¬ H.Adj a b0)).card
          =(((A.erase u).filter (fun a=>¬ H.Adj a b0)) ×ˢ ({b0}:Finset W)).card:=by simp
         _<=(missStar H A B u v).card:=card_le_card (fun p hp=>by
           simp only[missStar,mem_product,mem_singleton,mem_filter,
            mem_erase] at hp ⊢
           exact ⟨⟨hp.1.1.2,hp.2 ▸ hb0B⟩,fun h=>hp.1.1.1 (congrArg Prod.fst h),hp.2 ▸ hp.1.2⟩)
       rw[card_erase_of_mem hu] at hadd;exact card_pos.mp (by omega)
      rcases hex_a with ⟨a,ha_mem⟩;simp only[mem_filter] at ha_mem;rcases ha_mem with ⟨ha_er,hab0⟩;apply lift_left b0 hb0_er hub0 a ha_er hab0
      have hsub':missStar H (A.erase u) (B.erase b0) a v⊆
        (missStar H A B u v).erase (a0,b0):=by
       intro p hp;refine mem_erase.mpr ⟨?_,sub_left b0 a hp⟩;intro heq;simp only[missStar,mem_filter,mem_product,mem_erase] at hp;exact hp.1.2.1 (congrArg Prod.snd heq)
      have hle:=card_le_card hsub';rw[card_erase_of_mem h0_mem] at hle;rw[card_erase_of_mem hu,card_erase_of_mem hb0B];omega
     ·
      push Not at hb0v;subst b0;have ha0u:a0≠u:=fun h=>h0_ne (by simp[h])
      have hex_a:((A.erase u).filter (fun a=>H.Adj a v)).Nonempty:=by
       have hadd:=b1 (A.erase u) (fun a=>H.Adj a v)
       have hneg:((A.erase u).filter (fun a=>¬ H.Adj a v)).card<=(missStar H A B u v).card:=by
        calc ((A.erase u).filter (fun a=>¬ H.Adj a v)).card
          =(((A.erase u).filter (fun a=>¬ H.Adj a v)) ×ˢ ({v}:Finset W)).card:=by simp
         _<=(missStar H A B u v).card:=card_le_card (fun p hp=>by
           simp only[missStar,mem_product,mem_singleton,mem_filter,
            mem_erase] at hp ⊢
           exact ⟨⟨hp.1.1.2,hp.2 ▸ hv⟩,fun h=>hp.1.1.1 (congrArg Prod.fst h),hp.2 ▸ hp.1.2⟩)
       rw[card_erase_of_mem hu] at hadd;exact card_pos.mp (by omega)
      rcases hex_a with ⟨a,ha_mem⟩;simp only[mem_filter] at ha_mem;rcases ha_mem with ⟨ha_er,hav⟩;have haA:a∈A:=mem_of_mem_erase ha_er;have hau:a≠u:=ne_of_mem_erase ha_er
      have hex_b:((B.erase v).filter (fun b=>H.Adj a b)).Nonempty:=by
       have hadd:=b1 (B.erase v) (fun b=>H.Adj a b)
       have hneg:((B.erase v).filter (fun b=>¬ H.Adj a b)).card<=
         ((missStar H A B u v).erase (a0,v)).card:=by
        calc ((B.erase v).filter (fun b=>¬ H.Adj a b)).card
          =(({a}:Finset W) ×ˢ ((B.erase v).filter (fun b=>¬ H.Adj a b))).card:=by simp
         _<=((missStar H A B u v).erase (a0,v)).card:=card_le_card (fun p hp=>by
           simp only[missStar,mem_product,mem_singleton,mem_filter,
            mem_erase] at hp ⊢
           refine ⟨fun h=>hp.2.1.1 (congrArg Prod.snd h),
            ⟨hp.1 ▸ haA,hp.2.1.2⟩,
            fun h=>hp.2.1.1 (congrArg Prod.snd h),hp.1 ▸ hp.2.2⟩)
       rw[card_erase_of_mem hv] at hadd;rw[card_erase_of_mem h0_mem] at hneg;exact card_pos.mp (by omega)
      rcases hex_b with ⟨b,hb_mem⟩;simp only[mem_filter] at hb_mem;rcases hb_mem with ⟨hb_er,hab⟩;have hbB:b∈B:=mem_of_mem_erase hb_er;have hu':u∈A.erase a:=mem_erase.mpr ⟨hau.symm,hu⟩
      have hdisj':Disjoint (A.erase a) (B.erase v):=
       hdisj.mono (erase_subset _ _) (erase_subset _ _)
      have hA':k<=(A.erase a).card:=by rw[card_erase_of_mem haA];omega
      have hB':k<=(B.erase v).card:=by rw[card_erase_of_mem hv];omega
      have hsub':missStar H (A.erase a) (B.erase v) u b⊆
        (missStar H A B u v).erase (a0,v):=by
       intro p hp;simp only[missStar,mem_filter,mem_product,mem_erase] at hp ⊢
       refine ⟨fun h=>hp.1.2.1 (congrArg Prod.snd h),
        ⟨hp.1.1.2,hp.1.2.2⟩,
        fun h=>hp.1.2.1 (congrArg Prod.snd h),hp.2.2⟩
      have hM':(missStar H (A.erase a) (B.erase v) u b).card+2<=
        min (A.erase a).card (B.erase v).card:=by
       have hle:=card_le_card hsub';rw[card_erase_of_mem h0_mem] at hle;rw[card_erase_of_mem haA,card_erase_of_mem hv];omega
      obtain ⟨q,hq_path,hq_len,hq_sup⟩:=
       ih hk_ge (A.erase a) (B.erase v) hdisj' hA' hB' u hu' b hb_er hM'
      have ha_notin:a∉q.reverse.support:=by
       rw[Walk.support_reverse,List.mem_reverse];intro hmem
       have:=hq_sup a hmem
       simp only[mem_union,mem_erase] at this;rcases this with ⟨hne,_⟩|⟨_,haB⟩
       . exact hne rfl
       . exact Finset.disjoint_left.mp hdisj haA haB
      have hv_notin:v∉q.support:=by
       intro hmem
       have:=hq_sup v hmem
       simp only[mem_union,mem_erase] at this;rcases this with ⟨_,hvA⟩|⟨hne,_⟩
       . exact Finset.disjoint_left.mp hdisj hvA hv
       . exact hne rfl
      have hv_ne_a:v≠a:=fun h=>Finset.disjoint_left.mp hdisj haA (h ▸ hv);let pRev:H.Walk v u:=.cons hav.symm (.cons hab q.reverse)
      have hpRev_path:pRev.IsPath:=by rw[Walk.cons_isPath_iff,Walk.cons_isPath_iff];refine ⟨⟨hq_path.reverse,ha_notin⟩,?_⟩;simp[Walk.support_cons,hv_ne_a,hv_notin]
      refine ⟨pRev.reverse,hpRev_path.reverse,?_,?_⟩
      . simp only[pRev,Walk.length_reverse,Walk.length_cons,hq_len];omega
      .
       intro w hw;rw[Walk.support_reverse,List.mem_reverse] at hw;simp only[pRev,Walk.support_cons,List.mem_cons] at hw;rcases hw with rfl|rfl|hwq
       . exact mem_union_right _ hv
       . exact mem_union_left _ haA
       .
        rw[Walk.support_reverse,List.mem_reverse] at hwq
        exact union_subset_union (erase_subset _ _) (erase_subset _ _)
         (hq_sup w hwq)
theorem brandt_bipartite_del :
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (x:V),
   (Fintype.card V-1) ^ 2+4 < 4*G.edgeSet.ncard->
   3∈G.cycleLengths->2*G.degree x < Fintype.card V->
   (G.induce ({x}ᶜ:Set V)).IsBipartite->
   ∀ c∈(G.induce ({x}ᶜ:Set V)).cycleLengths,
    ∀ j,4<=j->j < c->j∈G.cycleLengths:=by
 intro V _ G _ x hEdges hTri hDeg hBip c hc j hj4 hjc
 classical
 set H:=G.induce ({x}ᶜ:Set V);obtain ⟨C⟩:=hBip;set A:=univ.filter (fun v:({x}ᶜ:Set V)=>C v=0);set B:=univ.filter (fun v:({x}ᶜ:Set V)=>C v=1)
 have hdisj:Disjoint A B:=by rw[Finset.disjoint_left];intro v hvA hvB;simp only[A,B,mem_filter] at hvA hvB;exact absurd (hvA.2.symm.trans hvB.2) (by decide)
 have hunion:A∪B=univ:=by ext v;simp only[A,B,mem_union,mem_filter,mem_univ,true_and,iff_true];exact b200 (C v)
 have hcard_sum:A.card+B.card=Fintype.card V-1:=by rw[← card_union_of_disjoint hdisj,hunion,card_univ,card_compl_singleton]
 have hn_ge2:2<=Fintype.card V:=by
  rcases adj_of_three_mem_cycleLengths hTri with ⟨a,b,_,hab,_,_⟩
  have:2<=({a,b}:Finset V).card:=by rw[card_pair hab.ne]
  exact this.trans (card_le_univ _)
 have hEdge_eq:H.edgeFinset.card+G.degree x=G.edgeSet.ncard:=by rw[edgeSet_ncard_eq_card_edgeFinset];exact card_edgeFinset_induce_compl_add_degree G x
 have hH_dense:(Fintype.card V-2) ^ 2+7<=4*H.edgeFinset.card:=
  arith_del_low_deg hn_ge2 hEdges hDeg hEdge_eq
 have hH_edge_bip:H.edgeFinset.card+
   ((A ×ˢ B).filter (fun p=>¬ H.Adj p.1 p.2)).card=A.card*B.card:=by
  have h1:((A ×ˢ B).filter (fun p=>H.Adj p.1 p.2)).card+
    ((A ×ˢ B).filter (fun p=>¬ H.Adj p.1 p.2)).card=(A ×ˢ B).card:=
   b1 (A ×ˢ B) (fun p=>H.Adj p.1 p.2)
  rw[card_product] at h1
  have hbij:((A ×ˢ B).filter (fun p=>H.Adj p.1 p.2)).card=H.edgeFinset.card:=by
   refine card_bij (fun p _=>s(p.1,p.2)) ?_ ?_ ?_
   . intro p hp;simp only[mem_filter,SimpleGraph.mem_edgeFinset] at hp ⊢;exact hp.2
   .
    intro p1 hp1 p2 hp2 heq;simp only[mem_filter,mem_product,A,B,mem_univ,true_and] at hp1 hp2;rw[Sym2.eq_iff] at heq;rcases heq with ⟨h1,h2⟩|⟨h1,h2⟩
    . exact Prod.ext h1 h2
    . exfalso;have h0:C p1.1=0:=hp1.1.1;have h1':C p2.2=1:=hp2.1.2;rw[h1] at h0;exact absurd (h0.symm.trans h1') (by decide)
   .
    intro e he;induction e using Sym2.ind with
    | _ u v=>
     simp only[SimpleGraph.mem_edgeFinset] at he;have huv:H.Adj u v:=he;have hne:C u≠C v:=C.valid huv;rcases b200 (C u) with hCu|hCu <;> rcases b200 (C v) with hCv|hCv
     . exact (hne (hCu.trans hCv.symm)).elim
     . refine ⟨(u,v),?_,rfl⟩;simp only[mem_filter,mem_product,A,B,mem_univ,true_and];exact ⟨⟨hCu,hCv⟩,huv⟩
     . refine ⟨(v,u),?_,Sym2.eq_swap⟩;simp only[mem_filter,mem_product,A,B,mem_univ,true_and];exact ⟨⟨hCv,hCu⟩,huv.symm⟩
     . exact (hne (hCu.trans hCv.symm)).elim
  omega
 have hM_bound:((A ×ˢ B).filter (fun p=>¬ H.Adj p.1 p.2)).card+2<=min A.card B.card:=by
  apply bipartite_missing_le_min_sub_two _ hH_edge_bip
  have:A.card+B.card-1=Fintype.card V-2:=by omega
  rw[this];exact hH_dense
 have hex_tri:∃ u∈A,∃ v∈B,G.Adj x u.1/\G.Adj x v.1/\H.Adj u v:=by
  rcases adj_of_three_mem_cycleLengths hTri with ⟨a,b,c0,hab,hbc,hca⟩
  have huse:a=x\/b=x\/c0=x:=by
   by_contra hnot;push Not at hnot;rcases hnot with ⟨hax,hbx,hcx⟩
   have h3H:3∈H.cycleLengths:=
    three_mem_cycleLengths_of_triangle
     (a:=⟨a,hax⟩) (b:=⟨b,hbx⟩) (c:=⟨c0,hcx⟩) hab hbc hca
   exact not_three_mem_cycleLengths_of_isBipartite ⟨C⟩ h3H
  have hex_pair:∃ y z:({x}ᶜ:Set V),G.Adj x y.1/\G.Adj x z.1/\H.Adj y z:=by
   rcases huse with rfl|rfl|rfl
   . exact ⟨⟨b,hab.ne.symm⟩,⟨c0,hca.ne⟩,hab,hca.symm,hbc⟩
   . exact ⟨⟨c0,hbc.ne.symm⟩,⟨a,hab.ne⟩,hbc,hab.symm,hca⟩
   . exact ⟨⟨a,hca.ne.symm⟩,⟨b,hbc.ne⟩,hca,hbc.symm,hab⟩
  rcases hex_pair with ⟨y,z,hxy,hxz,hyz⟩;have hne:C y≠C z:=C.valid hyz;rcases b200 (C y) with hCy|hCy <;> rcases b200 (C z) with hCz|hCz
  . exact (hne (hCy.trans hCz.symm)).elim
  . exact ⟨y,by simp[A,hCy],z,by simp[B,hCz],hxy,hxz,hyz⟩
  . exact ⟨z,by simp[A,hCz],y,by simp[B,hCy],hxz,hxy,hyz.symm⟩
  . exact (hne (hCy.trans hCz.symm)).elim
 rcases hex_tri with ⟨u,huA,v,hvB,hxu,hxv,huv⟩;have hc_le:c<=2*min A.card B.card:=bipartite_cycle_le_two_mul_min C hc
 have hM_star:(missStar H A B u v).card+2<=min A.card B.card:=by
  have hsub:missStar H A B u v⊆(A ×ˢ B).filter (fun p=>¬ H.Adj p.1 p.2):=by intro p hp;simp only[missStar,mem_filter] at hp ⊢;exact ⟨hp.1,hp.2.2⟩
  have:=card_le_card hsub
  omega
 rcases Nat.even_or_odd j with ⟨k,rfl⟩|⟨k,rfl⟩
 ·
  have hk2:2<=k:=by omega
  have hkA:k<=A.card:=by omega
  have hkB:k<=B.card:=by omega
  obtain ⟨p,hp_path,hp_len,_⟩:=
   bipartite_path_of_missing_le H k hk2 A B hdisj hkA hkB u huA v hvB hM_star
  have hv_not_edge:s(v,u)∉p.edges:=by
   intro hmem;have hlen3:3<=p.length:=by omega
   cases p with
   | nil=>simp at hlen3
   | @cons _ w _ huw p1=>
    simp only[Walk.edges_cons,List.mem_cons] at hmem;rcases hmem with heq|hmem1
    .
     rw[Sym2.eq_iff] at heq;rcases heq with ⟨h1,_⟩|⟨h1,_⟩
     . exact absurd h1 huv.ne.symm
     .
      subst h1;rw[Walk.cons_isPath_iff] at hp_path;cases p1 with
      | nil=>simp at hlen3
      | cons _ _=>
       have hnd:=hp_path.1.support_nodup;simp only[Walk.support_cons,List.nodup_cons] at hnd;exact hnd.1 (Walk.end_mem_support _)
    ·
     rw[Walk.cons_isPath_iff] at hp_path;exact hp_path.2 (Walk.fst_mem_support_of_mem_edges p1 (Sym2.eq_swap ▸ hmem1))
  have hcycH:k+k∈H.cycleLengths:=by
   refine ⟨v,.cons huv.symm p,?_,?_⟩
   . rw[Walk.cons_isCycle_iff];exact ⟨hp_path,hv_not_edge⟩
   . simp[hp_len];omega
  exact induce_cycleLengths_subset G ({x}ᶜ:Set V) hcycH
 ·
  have hk2:2<=k:=by omega
  have hkA:k<=A.card:=by omega
  have hkB:k<=B.card:=by omega
  obtain ⟨p,hp_path,hp_len,_⟩:=
   bipartite_path_of_missing_le H k hk2 A B hdisj hkA hkB u huA v hvB hM_star
  let emb:=SimpleGraph.Embedding.induce (G:=G) ({x}ᶜ:Set V);let pG:G.Walk (emb.toHom u) (emb.toHom v):=p.map emb.toHom;have hxu':G.Adj x (emb.toHom u):=hxu;have hxv':G.Adj x (emb.toHom v):=hxv;have hpG_path:pG.IsPath:=hp_path.map emb.injective
  have hx_notin:x∉pG.support:=by intro hmem;simp only[pG,Walk.support_map,List.mem_map] at hmem;rcases hmem with ⟨w,_,hwx⟩;exact w.2 (Set.mem_singleton_iff.mpr hwx)
  have hpath2:(Walk.cons hxu' pG).IsPath:=by rw[Walk.cons_isPath_iff];exact ⟨hpG_path,hx_notin⟩
  have hnot_edge:s(emb.toHom v,x)∉(Walk.cons hxu' pG).edges:=by
   simp only[Walk.edges_cons,List.mem_cons,not_or];refine ⟨?_,?_⟩
   .
    rw[Sym2.eq_iff]
    rintro (⟨h1,_⟩|⟨h1,_⟩)
    . exact hxv'.ne.symm h1
    . exact huv.ne (emb.injective h1.symm)
   . intro hmem;exact hx_notin (Walk.snd_mem_support_of_mem_edges pG hmem)
  refine ⟨emb.toHom v,.cons hxv'.symm (.cons hxu' pG),?_,?_⟩
  . rw[Walk.cons_isCycle_iff];exact ⟨hpath2,hnot_edge⟩
  . simp only[pG,Walk.length_cons,Walk.length_map,hp_len];omega
lemma isBipartite_of_forall_cycle_even {V:Type*} [Fintype V] (G:SimpleGraph V)
  (heven:∀ m∈G.cycleLengths,Even m):G.IsBipartite:=by
 classical
 have hclosed:∀ L,∀ (a:V) (w:G.Walk a a),w.length=L->Even L:=by
  intro L;induction L using Nat.strongRecOn with
  | ind L ih=>
   intro a w hL;by_cases hnil:w.Nil
   .
    cases w with
    | nil=>simp at hL;rw[← hL];exact Even.zero
    | cons _ _=>simp at hnil
   ·
    by_cases hnd:w.support.tail.Nodup
    .
     cases w with
     | nil=>simp at hnil
     | @cons _ b _ hab w1=>
      cases w1 with
      | nil=>exact (hab.ne rfl).elim
      | @cons _ c _ hbc w2=>
       cases w2 with
       | nil=>
        simp only[Walk.length_cons,Walk.length_nil] at hL;rw[← hL];exact ⟨1,rfl⟩
       | @cons _ d _ hcd w3=>
        have hcyc:(Walk.cons hab (Walk.cons hbc (Walk.cons hcd w3))).IsCycle:=by
         rw[Walk.cons_isCycle_iff]
         have hp:(Walk.cons hbc (Walk.cons hcd w3)).IsPath:=by rw[Walk.isPath_def];simpa[Walk.support_cons] using hnd
         refine ⟨hp,?_⟩;intro hmem;rw[Walk.edges_cons,List.mem_cons] at hmem;rcases hmem with heq|hmem'
         .
          rw[Sym2.eq_iff] at heq;rcases heq with ⟨h1,_⟩|⟨h1,_⟩
          . exact hab.ne h1
          . subst h1;have hnd2:=hp.support_nodup;simp only[Walk.support_cons,List.nodup_cons] at hnd2;exact hnd2.2.1 (Walk.end_mem_support _)
         .
          have hb_in:b∈(Walk.cons hcd w3).support:=
           Walk.snd_mem_support_of_mem_edges _ hmem'
          have hnd2:=hp.support_nodup;simp only[Walk.support_cons,List.nodup_cons] at hnd2;exact hnd2.1 hb_in
        exact heven L ⟨a,_,hcyc,hL⟩
    ·
     cases w with
     | nil=>simp at hnil
     | @cons _ b _ hab w1=>
      have hnot_path:¬ w1.IsPath:=by intro hp;apply hnd;simpa[Walk.support_cons] using hp.support_nodup
      have hnot_nd:¬ w1.support.Nodup:=by rwa[← Walk.isPath_def]
      have hsplit:∀ {u v:V} (p:G.Walk u v),¬ p.support.Nodup->
        ∃ (x:V) (q1:G.Walk u x) (q2:G.Walk x x) (q3:G.Walk x v),
         ¬ q2.Nil/\p.length=q1.length+q2.length+q3.length:=by
       intro u v p;induction p with
       | nil=>intro h;simp at h
       | @cons u0 u1 v0 h01 p0 ihp=>
        intro hnd0;simp only[Walk.support_cons,List.nodup_cons,not_and] at hnd0;by_cases hu0:u0∈p0.support
        .
         refine ⟨u0,.nil,.cons h01 (p0.takeUntil u0 hu0),p0.dropUntil u0 hu0,
          by simp,?_⟩
         have hspec:=Walk.take_spec p0 hu0;have hlen_eq:=congrArg Walk.length hspec;simp only[Walk.length_append] at hlen_eq;simp only[Walk.length_cons,Walk.length_nil,zero_add];omega
        . obtain ⟨x,q1,q2,q3,hq2,hlen⟩:=ihp (hnd0 hu0);refine ⟨x,.cons h01 q1,q2,q3,hq2,?_⟩;simp only[Walk.length_cons];omega
      obtain ⟨x,q1,q2,q3,hq2_nn,hlen1⟩:=hsplit w1 hnot_nd
      have hq2_pos:0 < q2.length:=by
       cases q2 with
       | nil=>simp at hq2_nn
       | cons _ _=>simp
      let w_short:G.Walk a a:=.cons hab (q1.append q3)
      have hlen_short:w_short.length+q2.length=L:=by simp only[w_short,Walk.length_cons,Walk.length_append];rw[← hL,Walk.length_cons];omega
      have hshort_lt:w_short.length < L:=by omega
      have hq2_lt:q2.length < L:=by
       have:0 < w_short.length:=by simp[w_short]
       omega
      have hev1:=ih w_short.length hshort_lt a w_short rfl;have hev2:=ih q2.length hq2_lt x q2 rfl;rw[← hlen_short];exact hev1.add hev2
 let col:V->Fin 2:=fun v=>
  let r:=(G.connectedComponentMk v).out
  if h:G.Reachable r v then
   if Even (Classical.choice h).length then 0 else 1
  else 0
 refine ⟨SimpleGraph.Coloring.mk col ?_⟩;intro u v huv
 have hcomp:G.connectedComponentMk u=G.connectedComponentMk v:=
  SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv)
 set r:=(G.connectedComponentMk u).out
 have hru:G.Reachable r u:=by
  have:G.connectedComponentMk r=G.connectedComponentMk u:=
   Quot.out_eq (G.connectedComponentMk u)
  exact SimpleGraph.ConnectedComponent.exact this
 have hrv:G.Reachable r v:=hru.trans huv.reachable
 have hcol_u:col u=if Even (Classical.choice hru).length then 0 else 1:=by simp only[col,r,hru,dite_true]
 have hcol_v:col v=if Even (Classical.choice hrv).length then 0 else 1:=by
  simp only[col];have hcomp_out:(G.connectedComponentMk v).out=r:=by rw[← hcomp]
  have hrv':G.Reachable (G.connectedComponentMk v).out v:=hcomp_out ▸ hrv;simp only[hrv',dite_true]
  have hpar_aux:∀ (r1 r2:V) (h1:G.Reachable r1 v) (h2:G.Reachable r2 v),
    r1=r2->(Even (Classical.choice h1).length<->Even (Classical.choice h2).length):=by
   rintro r1 r2 h1 h2 rfl
   let p1:G.Walk r1 v:=Classical.choice h1;let p2:G.Walk r1 v:=Classical.choice h2;have hev:=hclosed (p1.append p2.reverse).length r1 (p1.append p2.reverse) rfl;simp only[Walk.length_append,Walk.length_reverse] at hev;exact Nat.even_add.mp hev
  have hpar:=hpar_aux (G.connectedComponentMk v).out r hrv' hrv hcomp_out;simp[hpar]
 rw[hcol_u,hcol_v];let pu:=Classical.choice hru;let pv:=Classical.choice hrv;let loop:G.Walk r r:=(pu.append (.cons huv .nil)).append pv.reverse;have hloop:Even loop.length:=hclosed loop.length r loop rfl;simp only[loop,Walk.length_append,Walk.length_cons,Walk.length_nil,Walk.length_reverse] at hloop;change (if Even pu.length then (0:Fin 2) else 1)≠(if Even pv.length then 0 else 1);by_cases heu:Even pu.length
 .
  have hnv:¬ Even pv.length:=by
   rcases heu with ⟨a,ha⟩
   rintro ⟨b,hb⟩
   rcases hloop with ⟨c,hc⟩;omega
  simp[heu,hnv]
 .
  have hev:Even pv.length:=by
   rw[Nat.not_even_iff_odd] at heu;rcases heu with ⟨a,ha⟩;rcases hloop with ⟨c,hc⟩;exact ⟨c-a-1,by omega⟩
  simp[heu,hev]
lemma mantel_edgeFinset {V:Type*} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (htf:3∉G.cycleLengths):4*G.edgeFinset.card<=(Fintype.card V) ^ 2:=by
 classical
 have hcf:G.CliqueFree 3:=by intro s hs;obtain ⟨hclique,hcard⟩:=hs;rw[card_eq_three] at hcard;rcases hcard with ⟨a,b,c,hab,hac,hbc,hs_eq⟩;subst hs_eq;have h1:G.Adj a b:=hclique (by simp) (by simp) hab;have h2:G.Adj b c:=hclique (by simp) (by simp) hbc;have h3:G.Adj c a:=hclique (by simp) (by simp) hac.symm;exact htf (three_mem_cycleLengths_of_triangle h1 h2 h3)
 have htur:=hcf.card_edgeFinset_le (r:=2);dsimp only at htur;set n:=Fintype.card V;rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
 .
  have hmod:n % 2=0:=by omega
  rw[hmod] at htur;simp only[Nat.reduceSub,mul_one,Nat.reduceMul,Nat.choose_zero_succ,add_zero] at htur;have hsq:n ^ 2=4*k ^ 2:=by rw[hk];ring
  have hdiv:n ^ 2 / 4=k ^ 2:=by rw[hsq];omega
  omega
 .
  have hmod:n % 2=1:=by omega
  rw[hmod] at htur
  simp only[Nat.reduceSub,mul_one,Nat.reduceMul,one_pow,
   Nat.choose_eq_zero_of_lt (by omega:1 < 2),add_zero] at htur
  have hsq:n ^ 2=4*(k ^ 2+k)+1:=by rw[hk];ring
  have hsub:n ^ 2-1=4*(k ^ 2+k):=by omega
  have hdiv:(n ^ 2-1) / 4=k ^ 2+k:=by rw[hsub];omega
  omega
lemma zmod_cycle_of_mem_cycleLengths {V:Type*} {G:SimpleGraph V} {m:ℕ}
  (hm:m∈G.cycleLengths) (hm3:3<=m) :
  ∃ f:ZMod m->V,Function.Injective f/\∀ i:ZMod m,G.Adj (f i) (f (i+1)):=by
 have:NeZero m:=⟨by omega⟩
 have:Fact (1 < m):=⟨by omega⟩
 rcases hm with ⟨a0,w,hw,hlen⟩;let vs:List V:=w.support.tail
 have hvs_len:vs.length=m:=by
  have h:=w.length_support;cases hsup:w.support with
  | nil=>exact (w.support_ne_nil hsup).elim
  | cons x xs=>
   simp only[vs,hsup,List.tail_cons,List.length_cons] at h ⊢;omega
 have hvs_nd:vs.Nodup:=hw.support_nodup;let f:ZMod m->V:=fun i=>vs[i.val]'(by rw[hvs_len];exact ZMod.val_lt i)
 have hf_inj:Function.Injective f:=by intro i j hij;exact ZMod.val_injective m ((List.Nodup.getElem_inj_iff hvs_nd).mp hij)
 have hf_adj:∀ i:ZMod m,G.Adj (f i) (f (i+1)):=by
  have hwalk_adj:∀ {u v:V} (p:G.Walk u v) (k:ℕ) (hk:k+1 < p.support.length),
    G.Adj (p.support[k]'(by omega)) (p.support[k+1]'hk):=by
   intro u v p;induction p with
   | nil=>intro k hk;simp at hk
   | @cons u0 u1 v0 h01 p0 ih=>
    intro k hk;cases k with
    | zero=>
     simp only[Walk.support_cons,List.getElem_cons_zero,List.getElem_cons_succ]
     have h0:p0.support[0]'(by simp)=u1:=by cases p0 <;> rfl
     simpa[h0] using h01
    | succ k'=>
     simp only[Walk.support_cons,List.getElem_cons_succ] at hk ⊢;exact ih k' (by simpa[Walk.support_cons] using hk)
  have hsup_eq:w.support=a0 :: vs:=by
   cases hsup:w.support with
   | nil=>exact (w.support_ne_nil hsup).elim
   | cons x xs=>
    have hx:x=a0:=by simpa[hsup] using w.head_support
    simp[vs,hsup,hx]
  have hlast:vs[m-1]'(by rw[hvs_len];omega)=a0:=by
   have hend:=Walk.getLast_support w;have hvs_ne:vs≠[]:=by intro h;simp[h] at hvs_len;omega
   have hgl:w.support.getLast (w.support_ne_nil)=vs.getLast hvs_ne:=by simp[hsup_eq,List.getLast_cons hvs_ne]
   rw[hgl,List.getLast_eq_getElem] at hend;simpa[hvs_len] using hend
  intro i;by_cases hi:i.val+1 < m
  .
   have hval1:(i+1).val=i.val+1:=by
    rw[ZMod.val_add,ZMod.val_one,Nat.mod_eq_of_lt hi]
   have hstep:=hwalk_adj w (i.val+1) (by rw[hsup_eq,List.length_cons,hvs_len];omega);simp only[hsup_eq,List.getElem_cons_succ] at hstep;simpa[f,hval1] using hstep
  .
   have hival:i.val=m-1:=by have:=ZMod.val_lt i;omega
   have hval1:(i+1).val=0:=by
    rw[ZMod.val_add,hival,ZMod.val_one]
    have:m-1+1=m:=by omega
    rw[this,Nat.mod_self]
   have hstep:=hwalk_adj w 0 (by rw[hsup_eq,List.length_cons,hvs_len];omega);simp only[hsup_eq,List.getElem_cons_zero,List.getElem_cons_succ] at hstep;simpa[f,hival,hval1,hlast] using hstep
 exact ⟨f,hf_inj,hf_adj⟩
lemma arc_path_of_zmod_cycle {V:Type*} {G:SimpleGraph V} {m:ℕ} [NeZero m]
  {f:ZMod m->V} (hf_inj:Function.Injective f)
  (hf_adj:∀ i:ZMod m,G.Adj (f i) (f (i+1))) :
  ∀ (d:ℕ),d < m->∀ (a:ZMod m),
   ∃ p:G.Walk (f a) (f (a+(d:ZMod m))),
    p.IsPath/\p.length=d/\
    ∀ x∈p.support,∃ t ≤ d,x=f (a+(t:ZMod m)):=by
 intro d;induction d with
 | zero=>
  intro _ a;rw[Nat.cast_zero,add_zero];refine ⟨Walk.nil,Walk.IsPath.nil,rfl,?_⟩;intro x hx;simp only[Walk.support_nil,List.mem_singleton] at hx;exact ⟨0,le_rfl,by simpa using hx⟩
 | succ d ih=>
  intro hd a;rw[show a+((d+1:ℕ):ZMod m)=(a+1)+(d:ZMod m) by push_cast;ring];obtain ⟨q,hq_path,hq_len,hq_sup⟩:=ih (by omega) (a+1)
  have ha_notin:f a∉q.support:=by
   intro hmem;rcases hq_sup (f a) hmem with ⟨t,ht,hft⟩;have hteq:a=a+1+(t:ZMod m):=hf_inj hft
   have h0:((t+1:ℕ):ZMod m)=0:=by push_cast;linear_combination -hteq
   have hval:=congrArg ZMod.val h0;rw[ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at hval;omega
  refine ⟨.cons (hf_adj a) q,?_,?_,?_⟩
  . rw[Walk.cons_isPath_iff];exact ⟨hq_path,ha_notin⟩
  . simp[hq_len]
  .
   intro x hx;simp only[Walk.support_cons,List.mem_cons] at hx;rcases hx with rfl|hxq
   . exact ⟨0,Nat.zero_le _,by simp⟩
   . rcases hq_sup x hxq with ⟨t,ht,rfl⟩;refine ⟨t+1,by omega,?_⟩;congr 1;push_cast;ring
lemma mem_cycleLengths_of_zmod_cycle {V:Type*} {G:SimpleGraph V} {m:ℕ}
  (hm3:3<=m) {f:ZMod m->V} (hf_inj:Function.Injective f)
  (hf_adj:∀ i:ZMod m,G.Adj (f i) (f (i+1))):m∈G.cycleLengths:=by
 have:NeZero m:=⟨by omega⟩
 have:Fact (1 < m):=⟨by omega⟩
 obtain ⟨p,hp_path,hp_len,_⟩:=arc_path_of_zmod_cycle hf_inj hf_adj (m-1) (by omega) 0
 have hlast:(0:ZMod m)+((m-1:ℕ):ZMod m)+1=0:=by rw[zero_add,Nat.cast_sub (by omega:1<=m),ZMod.natCast_self,Nat.cast_one];ring
 have hadj_close:G.Adj (f (0+((m-1:ℕ):ZMod m))) (f 0):=by
  convert hf_adj (0+((m-1:ℕ):ZMod m)) using 2
  exact hlast.symm
 have hnot_e:s(f (0+((m-1:ℕ):ZMod m)),f 0)∉p.edges:=
  b2 p hp_path (by omega) hadj_close
 refine ⟨f (0+((m-1:ℕ):ZMod m)),.cons hadj_close p,?_,?_⟩
 . rw[Walk.cons_isCycle_iff];exact ⟨hp_path,hnot_e⟩
 . simp[hp_len];omega
lemma triangle_of_nonbip_dense {V:Type*} [Fintype V] (G:SimpleGraph V)
  [DecidableRel G.Adj]
  (he:(Fintype.card V-1) ^ 2+4 < 4*G.edgeFinset.card)
  (hnb:¬ G.IsBipartite):3∈G.cycleLengths:=by
 classical
 by_contra htf
 have hex_odd:∃ m,m∈G.cycleLengths/\Odd m:=by
  by_contra hall;push Not at hall;apply hnb
  exact isBipartite_of_forall_cycle_even G (fun m hm=>by
   rw[← Nat.not_odd_iff_even];exact hall m hm)
 let s:=Nat.find hex_odd;have hs_spec:s∈G.cycleLengths/\Odd s:=Nat.find_spec hex_odd
 have hs_min:∀ m < s,m∈G.cycleLengths->¬ Odd m:=fun m hm hmem=>
  fun hodd=>Nat.find_min hex_odd hm ⟨hmem,hodd⟩
 have hs_ge5:5<=s:=by
  have hne3:s≠3:=fun h=>htf (h ▸ hs_spec.1);obtain ⟨hmem,⟨r,hr⟩⟩:=hs_spec;rcases hmem with ⟨a,w,hw,hlen⟩
  have hge3:3<=w.length:=by
   cases w with
   | nil=>
    have hnn:=hw.not_nil;simp at hnn
   | cons h1 w1=>
    cases w1 with
    | nil=>exact (h1.ne rfl).elim
    | cons h2 w2=>
     cases w2 with
     | nil=>
      exfalso;have hnd:=hw.isTrail.edges_nodup;simp[Sym2.eq_swap] at hnd
     | cons _ _=>simp
  omega
 have:NeZero s:=⟨by omega⟩
 have:Fact (1 < s):=⟨by omega⟩
 obtain ⟨f,hf_inj,hf_adj⟩:=zmod_cycle_of_mem_cycleLengths hs_spec.1 (by omega);set S:Finset V:=univ.image f
 have hS_card:S.card=s:=by rw[card_image_of_injective _ hf_inj,card_univ,ZMod.card]
 set R:Finset V:=univ \ S
 have hR_card:R.card+s=Fintype.card V:=by
  have hsub:S⊆univ:=subset_univ _
  have hcard:R.card=Fintype.card V-s:=by rw[card_sdiff_of_subset hsub,card_univ,hS_card]
  have hle:s<=Fintype.card V:=hS_card ▸ card_le_univ S;omega
 have hchordless:∀ i j:ZMod s,G.Adj (f i) (f j)->j=i+1\/i=j+1:=by
  intro i j hij;set d:=(j-i).val;have hd_lt:d < s:=ZMod.val_lt _
  have hd_ne0:d≠0:=by
   intro h0
   have:j-i=0:=(ZMod.val_eq_zero _).mp h0
   have:j=i:=sub_eq_zero.mp this
   exact hij.ne (congrArg f this.symm)
  by_cases hd1:d=1
  .
   left
   have:j-i=1:=by apply ZMod.val_injective s;rw[ZMod.val_one];exact hd1
   linear_combination this
  .
   by_cases hds:d=s-1
   .
    right
    have hneg1:((s-1:ℕ):ZMod s)=-1:=by rw[Nat.cast_sub (by omega:1<=s),ZMod.natCast_self,Nat.cast_one,zero_sub]
    have:j-i=-1:=by rw[← hneg1,← hds,ZMod.natCast_zmod_val]
    linear_combination -this
   ·
    exfalso
    have hdj:i+(d:ZMod s)=j:=by
     have:(d:ZMod s)=j-i:=ZMod.natCast_zmod_val _
     rw[this];ring
    have hdi:j+((s-d:ℕ):ZMod s)=i:=by
     have:((s-d:ℕ):ZMod s)=-(j-i):=by rw[Nat.cast_sub (le_of_lt hd_lt),ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val]
     rw[this];ring
    have mk_cyc:∀ (a b:ZMod s) (k:ℕ),2<=k->k<=s-2->
      a+(k:ZMod s)=b->G.Adj (f a) (f b)->k+1∈G.cycleLengths:=by
     intro a b k hk2 hks hab_eq hab_adj;subst hab_eq;obtain ⟨p,hp_path,hp_len,_⟩:=arc_path_of_zmod_cycle hf_inj hf_adj k (by omega) a
     have hnot_e:s(f (a+(k:ZMod s)),f a)∉p.edges:=
      b2 p hp_path (by omega) hab_adj.symm
     refine ⟨f (a+(k:ZMod s)),.cons hab_adj.symm p,?_,by simp[hp_len]⟩;rw[Walk.cons_isCycle_iff];exact ⟨hp_path,hnot_e⟩
    rcases hs_spec.2 with ⟨r,hr⟩;rcases Nat.even_or_odd d with ⟨q,hq⟩|⟨q,hq⟩
    . exact hs_min (d+1) (by omega) (mk_cyc i j d (by omega) (by omega) hdj hij) ⟨q,by omega⟩
    .
     exact hs_min ((s-d)+1) (by omega)
      (mk_cyc j i (s-d) (by omega) (by omega) hdi hij.symm) ⟨r-q,by omega⟩
 have hR_deg:∀ w∈R,(S.filter (fun u=>G.Adj w u)).card<=2:=by
  intro w hwR;have hwS:w∉S:=(mem_sdiff.mp hwR).2;by_contra hgt;push Not at hgt
  have h3:3<=(univ.filter (fun i:ZMod s=>G.Adj w (f i))).card:=by
   have heq:(univ.filter (fun i:ZMod s=>G.Adj w (f i))).card=
     (S.filter (fun u=>G.Adj w u)).card:=by
    refine card_bij (fun i _=>f i) ?_ ?_ ?_
    . intro i hi;simp only[S,mem_filter,mem_image,mem_univ,true_and] at hi ⊢;exact ⟨⟨i,rfl⟩,hi⟩
    . intro i1 _ i2 _ h;exact hf_inj h
    . intro u hu;simp only[S,mem_filter,mem_image,mem_univ,true_and] at hu;rcases hu with ⟨⟨i,rfl⟩,hadj⟩;exact ⟨i,by simp[hadj],rfl⟩
   omega
  obtain ⟨T,hT_sub,hT_card⟩:=exists_subset_card_eq h3;rw[card_eq_three] at hT_card;rcases hT_card with ⟨i1,i2,i3,h12,h13,h23,rfl⟩;have ha1:G.Adj w (f i1):=(mem_filter.mp (hT_sub (by simp))).2;have ha2:G.Adj w (f i2):=(mem_filter.mp (hT_sub (by simp))).2;have ha3:G.Adj w (f i3):=(mem_filter.mp (hT_sub (by simp))).2
  have mk_w_cyc:∀ (a b:ZMod s),a≠b->G.Adj w (f a)->G.Adj w (f b)->
    (b-a).val+2∈G.cycleLengths:=by
   intro a b hab hwa hwb;set d:=(b-a).val;have hd_lt:d < s:=ZMod.val_lt _
   have hab_eq:a+(d:ZMod s)=b:=by
    have:(d:ZMod s)=b-a:=ZMod.natCast_zmod_val _
    rw[this];ring
   obtain ⟨p,hp_path,hp_len,hp_sup⟩:=arc_path_of_zmod_cycle hf_inj hf_adj d hd_lt a;rw[← hab_eq] at hwb hab
   have hw_notin:w∉p.support:=by intro hmem;rcases hp_sup w hmem with ⟨t,_,hwt⟩;exact hwS (hwt ▸ mem_image_of_mem f (mem_univ _))
   have hpath2:(Walk.cons hwa p).IsPath:=by rw[Walk.cons_isPath_iff];exact ⟨hp_path,hw_notin⟩
   have hne_e:s(f (a+(d:ZMod s)),w)∉(Walk.cons hwa p).edges:=by
    simp only[Walk.edges_cons,List.mem_cons,not_or];refine ⟨?_,?_⟩
    .
     rw[Sym2.eq_iff]
     rintro (⟨h1,_⟩|⟨h1,_⟩)
     . exact hwb.ne.symm h1
     . exact hab (hf_inj h1.symm)
    . intro hmem;exact hw_notin (Walk.snd_mem_support_of_mem_edges p hmem)
   refine ⟨f (a+(d:ZMod s)),.cons hwb.symm (.cons hwa p),?_,by simp[hp_len]⟩;rw[Walk.cons_isCycle_iff];exact ⟨hpath2,hne_e⟩
  have hsort:∃ a b c:ZMod s,
    G.Adj w (f a)/\G.Adj w (f b)/\G.Adj w (f c)/\
    a≠b/\b≠c/\c≠a/\
    (b-a).val+(c-b).val+(a-c).val=s:=by
   set d2:=(i2-i1).val;set d3:=(i3-i1).val
   have hd2_pos:0 < d2:=by by_contra h0;exact h12 (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega))).symm
   have hd3_pos:0 < d3:=by by_contra h0;exact h13 (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega))).symm
   have hd2_lt:d2 < s:=ZMod.val_lt _;have hd3_lt:d3 < s:=ZMod.val_lt _
   have hd23:d2≠d3:=by
    intro h
    have:i2-i1=i3-i1:=ZMod.val_injective s h
    exact h23 (by linear_combination this)
   by_cases hlt:d2 < d3
   .
    refine ⟨i1,i2,i3,ha1,ha2,ha3,h12,h23,h13.symm,?_⟩
    have hbc:(i3-i2).val=d3-d2:=by
     have:i3-i2=((d3-d2:ℕ):ZMod s):=by rw[Nat.cast_sub (le_of_lt hlt),ZMod.natCast_zmod_val,ZMod.natCast_zmod_val];ring
     rw[this,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have hca:(i1-i3).val=s-d3:=by
     have:i1-i3=((s-d3:ℕ):ZMod s):=by rw[Nat.cast_sub (le_of_lt hd3_lt),ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val];ring
     rw[this,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega
   .
    refine ⟨i1,i3,i2,ha1,ha3,ha2,h13,h23.symm,h12.symm,?_⟩;have hlt':d3 < d2:=by omega
    have hcb:(i2-i3).val=d2-d3:=by
     have:i2-i3=((d2-d3:ℕ):ZMod s):=by rw[Nat.cast_sub (le_of_lt hlt'),ZMod.natCast_zmod_val,ZMod.natCast_zmod_val];ring
     rw[this,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have hba:(i1-i2).val=s-d2:=by
     have:i1-i2=((s-d2:ℕ):ZMod s):=by rw[Nat.cast_sub (le_of_lt hd2_lt),ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val];ring
     rw[this,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega
  rcases hsort with ⟨a,b,c,hwa,hwb,hwc,hab,hbc,hca,hsum⟩
  have hge2:∀ x y:ZMod s,x≠y->G.Adj w (f x)->G.Adj w (f y)->2<=(y-x).val:=by
   intro x y hxy hwx hwy
   have hpos:1<=(y-x).val:=by by_contra h0;exact hxy (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega))).symm
   by_contra hlt2;have h1:(y-x).val=1:=by omega
   have hyx:y=x+1:=by
    have:y-x=1:=ZMod.val_injective s (by rw[ZMod.val_one];exact h1)
    linear_combination this
   exact htf (three_mem_cycleLengths_of_triangle hwx (hyx ▸ hf_adj x) hwy.symm)
  have hda:=hge2 a b hab hwa hwb;have hdb:=hge2 b c hbc hwb hwc;have hdc:=hge2 c a hca hwc hwa;rcases hs_spec.2 with ⟨r,hr⟩;rcases Nat.even_or_odd (b-a).val with ⟨q1,hq1⟩|⟨q1,hq1⟩
  .
   rcases Nat.even_or_odd (c-b).val with ⟨q2,hq2⟩|⟨q2,hq2⟩
   . have hodd3:Odd ((a-c).val+2):=⟨r-q1-q2+1,by omega⟩;exact hs_min _ (by omega) (mk_w_cyc c a hca hwc hwa) hodd3
   . exact hs_min _ (by omega) (mk_w_cyc b c hbc hwb hwc) ⟨q2+1,by omega⟩
  . exact hs_min _ (by omega) (mk_w_cyc a b hab hwa hwb) ⟨q1+1,by omega⟩
 set ES:=G.edgeFinset.filter (fun e=>∀ u∈e,u∈S);set ER:=G.edgeFinset.filter (fun e=>∀ u∈e,u∈R);set ERS:=G.edgeFinset.filter (fun e=>(∃ u∈e,u∈R)/\(∃ v∈e,v∈S))
 have hpart:G.edgeFinset.card<=ES.card+ERS.card+ER.card:=by
  have hsub:G.edgeFinset⊆ES∪ERS∪ER:=by
   intro e he;induction e using Sym2.ind with
   | _ u v=>
    simp only[ES,ERS,ER,mem_union,mem_filter];by_cases hu:u∈S <;> by_cases hv:v∈S
    . left;left;refine ⟨he,fun x hx=>?_⟩;simp only[Sym2.mem_iff] at hx;rcases hx with rfl|rfl <;> assumption
    .
     left;right;refine ⟨he,⟨v,by simp,mem_sdiff.mpr ⟨mem_univ _,hv⟩⟩,
      ⟨u,by simp,hu⟩⟩
    .
     left;right;refine ⟨he,⟨u,by simp,mem_sdiff.mpr ⟨mem_univ _,hu⟩⟩,
      ⟨v,by simp,hv⟩⟩
    . right;refine ⟨he,fun x hx=>?_⟩;simp only[Sym2.mem_iff] at hx;rcases hx with rfl|rfl <;> exact mem_sdiff.mpr ⟨mem_univ _,by assumption⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
   (Nat.add_le_add_right (card_union_le _ _) _))
 have hES_le:ES.card<=s:=by
  have hsub:ES⊆univ.image (fun i:ZMod s=>s(f i,f (i+1))):=by
   intro e he;induction e using Sym2.ind with
   | _ u v=>
    simp only[ES,mem_filter,SimpleGraph.mem_edgeFinset] at he;have huS:u∈S:=he.2 u (by simp);have hvS:v∈S:=he.2 v (by simp);simp only[S,mem_image,mem_univ,true_and] at huS hvS;rcases huS with ⟨i,rfl⟩;rcases hvS with ⟨j,rfl⟩;rcases hchordless i j he.1 with rfl|rfl
    . exact mem_image_of_mem _ (mem_univ i)
    . rw[Sym2.eq_swap];exact mem_image_of_mem _ (mem_univ j)
  calc ES.card<=(univ.image (fun i:ZMod s=>s(f i,f (i+1)))).card:=
     card_le_card hsub
   _<=(univ:Finset (ZMod s)).card:=card_image_le
   _=s:=by rw[card_univ,ZMod.card]
 have hERS_le:ERS.card<=2*R.card:=by
  have hbij:ERS.card<=(R.biUnion (fun w=>(S.filter (fun u=>G.Adj w u)).image (fun u=>s(w,u)))).card:=by
   refine card_le_card (fun e he=>?_);induction e using Sym2.ind with
   | _ u v=>
    simp only[ERS,mem_filter,SimpleGraph.mem_edgeFinset] at he;simp only[mem_biUnion,mem_image,mem_filter];rcases he.2.1 with ⟨x,hx,hxR⟩;rcases he.2.2 with ⟨y,hy,hyS⟩;simp only[Sym2.mem_iff] at hx hy;have hxy:x≠y:=fun h=>(mem_sdiff.mp hxR).2 (h ▸ hyS);rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    . exact (hxy rfl).elim
    . exact ⟨x,hxR,y,⟨hyS,he.1⟩,rfl⟩
    . exact ⟨x,hxR,y,⟨hyS,he.1.symm⟩,Sym2.eq_swap⟩
    . exact (hxy rfl).elim
  calc ERS.card<=(R.biUnion (fun w=>(S.filter (fun u=>G.Adj w u)).image (fun u=>s(w,u)))).card:=hbij
   _<=∑ w∈R,((S.filter (fun u=>G.Adj w u)).image (fun u=>s(w,u))).card:=card_biUnion_le
   _<=∑ w∈R,(S.filter (fun u=>G.Adj w u)).card:=
     sum_le_sum (fun w _=>card_image_le)
   _<=∑ _w∈R,2:=sum_le_sum (fun w hw=>hR_deg w hw)
   _=2*R.card:=by simp[mul_comm]
 have hER_le:4*ER.card<=R.card ^ 2:=by
  let GR:=G.induce (R:Set V);have htfR:3∉GR.cycleLengths:=fun h=>htf (induce_cycleLengths_subset G _ h);have hman:=mantel_edgeFinset GR htfR;have hcardR:Fintype.card (R:Set V)=R.card:=Fintype.card_coe R;rw[hcardR] at hman
  have heq_ER:ER.card<=GR.edgeFinset.card:=by
   have hsub:ER⊆GR.edgeFinset.image (Sym2.map Subtype.val):=by
    intro e he;induction e using Sym2.ind with
    | _ u v=>
     simp only[ER,mem_filter,SimpleGraph.mem_edgeFinset] at he;have huR:u∈R:=he.2 u (by simp);have hvR:v∈R:=he.2 v (by simp);refine mem_image.mpr ⟨s(⟨u,huR⟩,⟨v,hvR⟩),?_,by simp⟩;rw[SimpleGraph.mem_edgeFinset];exact he.1
   exact (card_le_card hsub).trans card_image_le
  omega
 have hfinal:4*G.edgeFinset.card<=(Fintype.card V-1) ^ 2+4:=by
  set t:=R.card;have hnt:Fintype.card V=s+t:=by omega
  have h1:4*G.edgeFinset.card<=4*s+8*t+t ^ 2:=by omega
  have h2:4*s+8*t+t ^ 2<=(s+t-1) ^ 2+4:=by
   have hst:1<=s+t:=by omega
   zify [hst];nlinarith
  rw[hnt];exact h1.trans h2
 omega
theorem brandt_hamilton_of_has_pred_cycle
  (hPred:∀ (V:Type) [Fintype V] (G:SimpleGraph V),
   5<=Fintype.card V->
   (Fintype.card V-1) ^ 2+4 < 4*G.edgeSet.ncard->
   3∈G.cycleLengths->Fintype.card V∈G.cycleLengths->
   Fintype.card V-1∈G.cycleLengths) :
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V),
   (Fintype.card V-1) ^ 2+4 < 4*G.edgeSet.ncard->
   3∈G.cycleLengths->Fintype.card V∈G.cycleLengths->
   ∀ j,4<=j->j < Fintype.card V->j∈G.cycleLengths:=by
 suffices hmain:∀ n:ℕ,∀ (V:Type) [Fintype V] (G:SimpleGraph V),
   Fintype.card V=n->
   (n-1) ^ 2+4 < 4*G.edgeSet.ncard->
   3∈G.cycleLengths->n∈G.cycleLengths->
   ∀ j,4<=j->j < n->j∈G.cycleLengths by
  intro V _ G he h3 hham j hj4 hjn;exact hmain (Fintype.card V) V G rfl he h3 hham j hj4 hjn
 intro n;induction n using Nat.strongRecOn with
 | ind n ih=>
  intro V _ G hn he h3 hham j hj4 hjn
  classical
  have hn5:5<=n:=by omega
  have hpred:n-1∈G.cycleLengths:=
   hn ▸ hPred V G (hn ▸ hn5) (hn ▸ he) h3 (hn ▸ hham)
  by_cases hjeq:j=n-1
  . exact hjeq ▸ hpred
  .
   have hjlt:j < n-1:=by omega
   have hm3:3<=n-1:=by omega
   obtain ⟨f,hf_inj,hf_adj⟩:=zmod_cycle_of_mem_cycleLengths hpred hm3
   have:NeZero (n-1):=⟨by omega⟩
   set S:Finset V:=univ.image f
   have hS_card:S.card=n-1:=by rw[card_image_of_injective _ hf_inj,card_univ,ZMod.card]
   have hcompl_ne:(univ \ S).Nonempty:=by
    rw[nonempty_iff_ne_empty];intro hemp;have hsub:(univ:Finset V)⊆S:=sdiff_eq_empty_iff_subset.mp hemp
    have:=card_le_card hsub
    rw[card_univ,hn,hS_card] at this;omega
   rcases hcompl_ne with ⟨x,hx_mem⟩;have hxS:x∉S:=(mem_sdiff.mp hx_mem).2;by_cases hdeg:2*G.degree x < n
   .
    set H:=G.induce ({x}ᶜ:Set V)
    have hcardH:Fintype.card ({x}ᶜ:Set V)=n-1:=by rw[card_compl_singleton,hn]
    have hH_ham:n-1∈H.cycleLengths:=by
     have hf_ne_x:∀ i:ZMod (n-1),f i≠x:=fun i hi=>
      hxS (hi ▸ mem_image_of_mem f (mem_univ i))
     let fH:ZMod (n-1)->({x}ᶜ:Set V):=fun i=>⟨f i,hf_ne_x i⟩;have hfH_inj:Function.Injective fH:=fun i j h=>hf_inj (congrArg Subtype.val h);have hfH_adj:∀ i:ZMod (n-1),H.Adj (fH i) (fH (i+1)):=fun i=>hf_adj i;exact mem_cycleLengths_of_zmod_cycle hm3 hfH_inj hfH_adj
    by_cases hbip:H.IsBipartite
    . exact brandt_bipartite_del V G x (hn ▸ he) h3 (hn ▸ hdeg) hbip (n-1) hH_ham j hj4 hjlt
    .
     have hEdge_eq:H.edgeFinset.card+G.degree x=G.edgeSet.ncard:=by
      rw[edgeSet_ncard_eq_card_edgeFinset];exact card_edgeFinset_induce_compl_add_degree G x
     have hH_dense7:(n-2) ^ 2+7<=4*H.edgeFinset.card:=
      arith_del_low_deg (by omega) he hdeg hEdge_eq
     have hH_dense_fin:(Fintype.card ({x}ᶜ:Set V)-1) ^ 2+4 < 4*H.edgeFinset.card:=by
      rw[hcardH]
      have:n-1-1=n-2:=by omega
      rw[this];omega
     have hH3:3∈H.cycleLengths:=triangle_of_nonbip_dense H hH_dense_fin hbip
     have hH_dense_ncard:((n-1)-1) ^ 2+4 < 4*H.edgeSet.ncard:=by
      rw[edgeSet_ncard_eq_card_edgeFinset];rw[hcardH] at hH_dense_fin
      exact hH_dense_fin
     have hjH:j∈H.cycleLengths:=
      ih (n-1) (by omega) ({x}ᶜ:Set V) H hcardH hH_dense_ncard hH3 hH_ham j hj4 hjlt
     exact induce_cycleLengths_subset G _ hjH
   .
    push Not at hdeg
    have hS_eq:S=univ.erase x:=by
     apply eq_of_subset_of_card_le
     . intro u hu;exact mem_erase.mpr ⟨fun h=>hxS (h ▸ hu),mem_univ u⟩
     . rw[card_erase_of_mem (mem_univ x),card_univ,hn,hS_card]
    set Nx:Finset (ZMod (n-1)):=univ.filter (fun i=>G.Adj x (f i))
    have hNx_card:Nx.card=G.degree x:=by
     rw[← G.card_neighborFinset_eq_degree x];refine card_bij (fun i _=>f i) ?_ ?_ ?_
     . intro i hi;simp only[Nx,mem_filter,mem_univ,true_and] at hi;exact (G.mem_neighborFinset x (f i)).mpr hi
     . intro i1 _ i2 _ h;exact hf_inj h
     .
      intro u hu;have hxu:G.Adj x u:=(G.mem_neighborFinset x u).mp hu
      have huS:u∈S:=by rw[hS_eq];exact mem_erase.mpr ⟨hxu.ne.symm,mem_univ u⟩
      simp only[S,mem_image,mem_univ,true_and] at huS;rcases huS with ⟨i,rfl⟩;exact ⟨i,by simp[Nx,hxu],rfl⟩
    set d:ℕ:=j-2;have hd_ge2:2<=d:=by omega
    have hd_lt:d < n-1:=by omega
    set NxShift:=Nx.image (fun i=>i-(d:ZMod (n-1)))
    have hShift_card:NxShift.card=Nx.card:=
     card_image_of_injective _ (fun a b h=>by linear_combination h)
    have hnot_disj:¬ Disjoint Nx NxShift:=by
     intro hdj
     have hle:(Nx∪NxShift).card<=(univ:Finset (ZMod (n-1))).card:=
      card_le_univ _
     rw[card_union_of_disjoint hdj,hShift_card,hNx_card,
      card_univ,ZMod.card] at hle
     omega
    rw[not_disjoint_iff] at hnot_disj;rcases hnot_disj with ⟨a,ha_in,ha_sh⟩;simp only[NxShift,mem_image] at ha_sh;rcases ha_sh with ⟨b,hb_in,hba⟩;have hxa:G.Adj x (f a):=(mem_filter.mp ha_in).2;have hxb:G.Adj x (f b):=(mem_filter.mp hb_in).2;have hab_eq:a+(d:ZMod (n-1))=b:=by linear_combination -hba
    have hab_ne:a≠b:=by
     intro heq;have hd0:(d:ZMod (n-1))=0:=by linear_combination hab_eq-heq
     have hval:=congrArg ZMod.val hd0;rw[ZMod.val_natCast,Nat.mod_eq_of_lt hd_lt,ZMod.val_zero] at hval;omega
    obtain ⟨p,hp_path,hp_len,hp_sup⟩:=arc_path_of_zmod_cycle hf_inj hf_adj d hd_lt a;rw[← hab_eq] at hxb hab_ne
    have hx_notin:x∉p.support:=by intro hmem;rcases hp_sup x hmem with ⟨t,_,rfl⟩;exact hxS (mem_image_of_mem f (mem_univ _))
    have hpath2:(Walk.cons hxa p).IsPath:=by rw[Walk.cons_isPath_iff];exact ⟨hp_path,hx_notin⟩
    have hne_e:s(f (a+(d:ZMod (n-1))),x)∉(Walk.cons hxa p).edges:=by
     simp only[Walk.edges_cons,List.mem_cons,not_or];refine ⟨?_,?_⟩
     .
      rw[Sym2.eq_iff]
      rintro (⟨h1,_⟩|⟨h1,_⟩)
      . exact hxb.ne.symm h1
      . exact hab_ne (hf_inj h1.symm)
     . intro hmem;exact hx_notin (Walk.snd_mem_support_of_mem_edges p hmem)
    refine ⟨f (a+(d:ZMod (n-1))),.cons hxb.symm (.cons hxa p),?_,?_⟩
    . rw[Walk.cons_isCycle_iff];exact ⟨hpath2,hne_e⟩
    . simp[hp_len];omega
end Erdos65Part2
namespace Erdos65Part3
open SimpleGraph Finset
private lemma c0 {V:Type} {G:SimpleGraph V} :
  ∀ {u v x:V} {p:G.Walk u v} {e:Sym2 V},
   e∈p.edges->x∈e->x∈p.support
 | _,_,_,.nil,_,he,_=>by simp at he
 | u,_,x,.cons (v:=w) _ p,e,he,hx=>by
   simp only[Walk.edges_cons,List.mem_cons] at he;rcases he with rfl|he
   .
    simp only[Sym2.mem_iff] at hx;rcases hx with rfl|rfl
    . exact Walk.start_mem_support _
    . exact List.mem_cons_of_mem u (Walk.start_mem_support p)
   . exact List.mem_cons_of_mem u (c0 he hx)
private lemma c1 {V:Type} (G:SimpleGraph V) :
  ∀ (x:V) (xs:List V),(x :: xs).IsChain G.Adj->
   ∃ p:G.Walk x ((x :: xs).getLast (List.cons_ne_nil _ _)),
    p.support=x :: xs/\p.length=xs.length
 | x,[],_=>⟨.nil,rfl,rfl⟩
 | x,y :: rest,hchain=>by
   have hcc:=List.isChain_cons_cons.mp hchain
   obtain ⟨p,hpsupp,hplen⟩:=c1 G y rest hcc.2;refine ⟨.cons hcc.1 p,?_,?_⟩
   . simpa[Walk.support_cons] using hpsupp
   . simp[Walk.length_cons,hplen]
private lemma c2 {V:Type} {G:SimpleGraph V} {x z:V}
  (p:G.Walk x z) (hnd:p.support.Nodup) (hlen:2<=p.length) (hzx:G.Adj z x) :
  s(z,x)∉p.edges:=by
 cases p with
 | nil=>
   simp at hlen
 | cons h1 p1=>
   cases p1 with
   | nil=>
    simp at hlen
   | cons h2 p2=>
    rename_i y _
    have hnd':(x :: y :: p2.support).Nodup:=by simpa[Walk.support_cons] using hnd
    rw[List.nodup_cons] at hnd';obtain ⟨hx_not,hnd1⟩:=hnd';rw[List.nodup_cons] at hnd1;obtain ⟨hy_not,_⟩:=hnd1;have hz_mem:z∈p2.support:=p2.end_mem_support;have hyz:y≠z:=fun h=>hy_not (h ▸ hz_mem);intro hmem;rw[Walk.edges_cons,List.mem_cons] at hmem;rcases hmem with heq|hmem
    .
     rw[Sym2.eq_iff] at heq;rcases heq with ⟨hxz,_⟩|⟨hzy,_⟩
     . exact hzx.ne hxz
     . exact hyz hzy.symm
    .
     have hx_in:x∈(Walk.cons h2 p2).support:=
      c0 hmem (Sym2.mem_mk_right _ _)
     exact hx_not (by simpa[Walk.support_cons] using hx_in)
private lemma c3 {V:Type} (G:SimpleGraph V) (L:List V)
  (hlen:3<=L.length) (hnodup:L.Nodup) (hchain:L.IsChain G.Adj)
  (hclose:∀ h:L≠[],G.Adj (L.getLast h) (L.head h)) :
  L.length∈G.cycleLengths:=by
 cases L with
 | nil=>simp at hlen
 | cons x xs=>
   have hL:x :: xs≠[]:=List.cons_ne_nil x xs;obtain ⟨p,hpsupp,hplen⟩:=c1 G x xs hchain
   have hp_nd:p.support.Nodup:=by rw[hpsupp];exact hnodup
   have hp_path:p.IsPath:=by rw[Walk.isPath_def];exact hp_nd
   have hzx:G.Adj ((x :: xs).getLast hL) x:=hclose hL
   have hnotmem:s((x :: xs).getLast hL,x)∉p.edges:=
    c2 p hp_nd (by simp at hlen;omega) hzx
   let q:G.Walk ((x :: xs).getLast hL) ((x :: xs).getLast hL):=Walk.cons hzx p
   have hq_trail:q.IsTrail:=by rw[Walk.isTrail_def];exact List.nodup_cons.mpr ⟨hnotmem,hp_path.isTrail.edges_nodup⟩
   have hq_cyc:q.IsCycle:=
    {
     edges_nodup:=hq_trail.edges_nodup
     ne_nil:=by dsimp[q];intro h;cases h
     support_nodup:=by
      simpa[q,Walk.support_cons,hpsupp] using hnodup }
   exact ⟨(x :: xs).getLast hL,q,hq_cyc,by simp[q,Walk.length_cons,hplen]⟩
private lemma c4 {V:Type} {R:V->V->Prop}
  {L1 L2:List V} (h1ne:L1≠[]) (h2ne:L2≠[])
  (h1:L1.IsChain R) (h2:L2.IsChain R)
  (hadj:R (L1.getLast h1ne) (L2.head h2ne)) :
  (L1++L2).IsChain R:=by
 rw[List.isChain_append];refine ⟨h1,h2,?_⟩;intro x hx y hy
 have hx':x=L1.getLast h1ne:=by
  have:=List.getLast?_eq_some_getLast h1ne
  rw[hx] at this;exact Option.some.inj this
 have hy':y=L2.head h2ne:=by
  have:=List.head?_eq_some_head h2ne
  rw[hy] at this;exact Option.some.inj this
 rw[hx',hy'];exact hadj
private lemma c5 {V:Type} [Fintype V] {G:SimpleGraph V}
  {a:V} {w:G.Walk a a} (hw:w.IsCycle) :
  w.length<=Fintype.card V:=by
 classical
 have h1:w.length=w.support.tail.length:=by
  have:=w.length_support
  simp[List.length_tail,this]
 rw[h1,← List.toFinset_card_of_nodup hw.support_nodup];exact card_le_univ _
private lemma c6 {V:Type} [Fintype V] (G:SimpleGraph V) :
  G.cycleLengths.Finite:=by
 refine (Set.finite_le_nat (Fintype.card V)).subset ?_
 rintro m ⟨_,w,hw,rfl⟩
 exact c5 hw
private def c7 {V:Type} {G:SimpleGraph V} {S:Set V} :
  ∀ {u v:V} (p:G.Walk u v) (hu:u∈S) (hv:v∈S),
   (∀ z∈p.support,z∈S)->(G.induce S).Walk ⟨u,hu⟩ ⟨v,hv⟩
 | _,_,.nil,_,_,_=>.nil
 | u,_,.cons (v:=w) hadj p,hu,hv,hp=>
   let hw:w∈S:=hp w (by simp);have hadj':(G.induce S).Adj ⟨u,hu⟩ ⟨w,hw⟩:=hadj
   Walk.cons hadj' (c7 p hw hv (fun z hz=>hp z (by simp[hz])))
private lemma c8 {V:Type} {G:SimpleGraph V} {S:Set V} :
  ∀ {u v:V} (p:G.Walk u v) (hu:u∈S) (hv:v∈S) (hp:∀ z∈p.support,z∈S),
   (c7 p hu hv hp).map (SimpleGraph.Embedding.induce S).toHom=p
 | _,_,.nil,_,_,_=>rfl
 | _,_,.cons (v:=w) hadj p,_,hv,hp=>
   congrArg (Walk.cons hadj)
    (c8 p (hp w (by simp)) hv (fun z hz=>hp z (by simp[hz])))
private lemma c9 {V:Type} {G:SimpleGraph V}
  {a:V} {w:G.Walk a a} (hw:w.IsCycle) {S:Set V}
  (hS:∀ z∈w.support,z∈S) :
  w.length∈(G.induce S).cycleLengths:=by
 have ha:a∈S:=hS a w.start_mem_support;let w':(G.induce S).Walk ⟨a,ha⟩ ⟨a,ha⟩:=c7 w ha ha hS;let f:=(SimpleGraph.Embedding.induce (G:=G) S).toHom;have hmap:w'.map f=w:=c8 w ha ha hS
 have hlen:w'.length=w.length:=
  calc
   w'.length=(w'.map f).length:=(Walk.length_map f w').symm
   _=w.length:=congrArg Walk.length hmap
 have hedges:w'.edges.Nodup:=by
  have:(w'.edges.map (Sym2.map f)).Nodup:=by rw[← Walk.edges_map,hmap];exact hw.edges_nodup
  exact this.of_map _
 have hne:w'≠.nil:=by
  intro h
  have:w=.nil:=by rw[← hmap,h];rfl
  exact hw.ne_nil this
 have hsupp:w'.support.tail.Nodup:=by
  have:(w'.support.tail.map f).Nodup:=by rw[List.map_tail,← Walk.support_map,hmap];exact hw.support_nodup
  exact this.of_map _
 exact ⟨⟨a,ha⟩,w',
  {
   edges_nodup:=hedges
   ne_nil:=hne
   support_nodup:=hsupp },hlen⟩
private lemma c10 {V:Type} (G:SimpleGraph V) (S:Set V) :
  (G.induce S).cycleLengths⊆G.cycleLengths:=by
 rintro m ⟨x,w,hw,rfl⟩
 let e:=SimpleGraph.Embedding.induce (G:=G) S;exact ⟨e x,w.map e.toHom,hw.map e.injective,w.length_map _⟩
private lemma c11 {c s t1 t2:ℕ} (ht1:t1 < c) (ht2:t2 < c)
  (h:(s+t1) % c=(s+t2) % c):t1=t2:=by
 have hmod:t1 ≡ t2 [MOD c]:=Nat.ModEq.add_left_cancel' s h;rw[Nat.ModEq,Nat.mod_eq_of_lt ht1,Nat.mod_eq_of_lt ht2] at hmod;exact hmod
theorem brandt_low_deg_outside :
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
   (a:V) (w:G.Walk a a),
   Fintype.card V<=2*w.length->
   w.IsCycle->(∀ k∈G.cycleLengths,k<=w.length)->
   w.length < Fintype.card V->
   ∃ x∉w.support,2*G.degree x < Fintype.card V:=by
 classical
 intro V _ G _ a w hc_half hw hmax hc_lt;by_contra hcontra;push Not at hcontra;set n:=Fintype.card V;set c:=w.length;have hc3:3<=c:=hw.three_le_length;have hc_pos:0 < c:=by omega
 have:NeZero c:=⟨by omega⟩
 have hsupp_len:w.support.tail.length=c:=by
  have:=w.length_support
  simp[c,List.length_tail,this]
 have ha_mem_tail:a∈w.support.tail:=by
  have hlast_eq:w.support.getLast (Walk.support_ne_nil w)=a:=w.getLast_support
  have htail_ne:w.support.tail≠[]:=by
   intro h
   have:=congrArg List.length h
   simp[hsupp_len] at this;omega
  have hlast_tail:w.support.tail.getLast htail_ne=a:=
   (List.getLast_tail htail_ne).trans hlast_eq
  have hmem:w.support.tail.getLast htail_ne∈w.support.tail:=List.getLast_mem htail_ne;rwa[hlast_tail] at hmem
 have hmem_tail_iff:∀ x,x∈w.support<->x∈w.support.tail:=by
  intro x;cases h:w.support with
  | nil=>exact absurd h (Walk.support_ne_nil w)
  | cons u rest=>
    have hu:u=a:=by
     have:=w.head_support
     simp[h] at this;exact this
    subst hu;simp only[List.mem_cons,List.tail_cons];constructor
    .
     rintro (rfl|hx)
     . simpa[h] using ha_mem_tail
     . exact hx
    . exact Or.inr
 have hC_card:w.support.toFinset.card=c:=by
  have hEq:w.support.toFinset=w.support.tail.toFinset:=by ext x;simp[hmem_tail_iff]
  rw[hEq,List.toFinset_card_of_nodup hw.support_nodup,hsupp_len]
 have hex_out:∃ x:V,x∉w.support:=by
  by_contra hno;push Not at hno
  have huniv:w.support.toFinset=univ:=by ext x;simp[hno x]
  have:c=n:=by rw[← hC_card,huniv,card_univ]
  omega
 let IsOut (L:List V):Prop:=
  L≠[]/\L.Nodup/\(∀ u∈L,u∉w.support)/\L.IsChain G.Adj
 have hOut_len_le:∀ L,IsOut L->L.length<=n-c:=by
  intro L ⟨_,hnd,hout,_⟩
  have hdisj:Disjoint L.toFinset w.support.toFinset:=by rw[Finset.disjoint_left];intro u hu huc;exact hout u (List.mem_toFinset.mp hu) (List.mem_toFinset.mp huc)
  have hcard:=card_union_of_disjoint hdisj;have hle:(L.toFinset∪w.support.toFinset).card<=n:=card_le_univ _;rw[List.toFinset_card_of_nodup hnd,hC_card] at hcard;omega
 let lens:Finset ℕ:=(Icc 1 (n-c)).filter (fun k=>∃ L,IsOut L/\L.length=k)
 have hlens_ne:lens.Nonempty:=by obtain ⟨x0,hx0⟩:=hex_out;refine ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,[x0],?_,rfl⟩⟩;exact ⟨List.cons_ne_nil _ _,List.nodup_singleton _,by simpa using hx0,List.isChain_singleton _⟩
 let p:=lens.max' hlens_ne;have hp_mem:p∈lens:=max'_mem lens hlens_ne;obtain ⟨hp_icc,P,hP_out,hP_len⟩:=mem_filter.mp hp_mem;have hp_ge1:1<=p:=(mem_Icc.mp hp_icc).1;have hp_le:p<=n-c:=(mem_Icc.mp hp_icc).2
 have hp_max:∀ L,IsOut L->L.length<=p:=by
  intro L hL;have hL1:1<=L.length:=List.length_pos_of_ne_nil hL.1;have hL2:L.length<=n-c:=hOut_len_le L hL
  have hmem:L.length∈lens:=
   mem_filter.mpr ⟨mem_Icc.mpr ⟨hL1,hL2⟩,L,hL,rfl⟩
  exact le_max' lens L.length hmem
 have hdeg_split:∀ x:V,
   G.degree x=
    (G.neighborFinset x∩w.support.toFinset).card+
    (G.neighborFinset x \ w.support.toFinset).card:=by
  intro x;rw[← G.card_neighborFinset_eq_degree,card_inter_add_card_sdiff]
 have hout_deg_head:∀ (Q:List V) (hQ:IsOut Q),Q.length=p->
   (G.neighborFinset (Q.head hQ.1) \ w.support.toFinset).card<=p-1:=by
  intro Q hQ hQlen;let u:=Q.head hQ.1
  have hsub:G.neighborFinset u \ w.support.toFinset⊆Q.toFinset.erase u:=by
   intro y hy;rw[mem_sdiff,mem_neighborFinset,List.mem_toFinset] at hy;obtain ⟨hadj,hyout⟩:=hy;refine mem_erase.mpr ⟨hadj.ne',List.mem_toFinset.mpr ?_⟩;by_contra hynot
   have hQ':IsOut (y :: Q):=by
    refine ⟨List.cons_ne_nil _ _,List.nodup_cons.mpr ⟨hynot,hQ.2.1⟩,?_,?_⟩
    .
     intro z hz;rcases List.mem_cons.mp hz with rfl|hz
     . exact hyout
     . exact hQ.2.2.1 z hz
    .
     cases hQeq:Q with
     | nil=>exact absurd hQeq hQ.1
     | cons q0 qs=>
       have huq:u=q0:=by simp[u,hQeq]
       refine List.isChain_cons_cons.mpr ⟨?_,?_⟩
       . rw[← huq];exact hadj.symm
       . simpa[hQeq] using hQ.2.2.2
   have:=hp_max (y :: Q) hQ'
   simp[hQlen] at this
  calc
   (G.neighborFinset u \ w.support.toFinset).card
     <=(Q.toFinset.erase u).card:=card_le_card hsub
   _=Q.toFinset.card-1:=card_erase_of_mem (List.mem_toFinset.mpr (List.head_mem hQ.1))
   _=p-1:=by rw[List.toFinset_card_of_nodup hQ.2.1,hQlen]
 have hPrev_out:IsOut P.reverse:=by
  refine ⟨List.reverse_ne_nil_iff.mpr hP_out.1,List.nodup_reverse.mpr hP_out.2.1,?_,?_⟩
  . intro z hz;exact hP_out.2.2.1 z (List.mem_reverse.mp hz)
  . rw[List.isChain_reverse];exact hP_out.2.2.2.imp (fun _ _ h=>h.symm)
 have hPrev_len:P.reverse.length=p:=by rw[List.length_reverse,hP_len]
 let u0:=P.head hP_out.1;let u1:=P.getLast hP_out.1;have hu0_out:u0∉w.support:=hP_out.2.2.1 u0 (List.head_mem hP_out.1);have hu1_out:u1∉w.support:=hP_out.2.2.1 u1 (List.getLast_mem hP_out.1)
 have hu0_dout:(G.neighborFinset u0 \ w.support.toFinset).card<=p-1:=
  hout_deg_head P hP_out hP_len
 have hu1_eq_head:P.reverse.head hPrev_out.1=u1:=List.head_reverse hPrev_out.1
 have hu1_dout:(G.neighborFinset u1 \ w.support.toFinset).card<=p-1:=by rw[← hu1_eq_head];exact hout_deg_head P.reverse hPrev_out hPrev_len
 have hu1_has_C:(G.neighborFinset u1∩w.support.toFinset).Nonempty:=by by_contra hemp;rw[not_nonempty_iff_eq_empty] at hemp;have hd1:=hdeg_split u1;rw[hemp,card_empty,zero_add] at hd1;have hdeg1:=hcontra u1 hu1_out;omega
 let v0:Fin c->V:=fun i=>w.getVert (i.val+1)
 have hv0_getElem:∀ i:Fin c,v0 i=w.support.tail[i.val]'(by omega):=by
  intro i;have hlt:i.val+1 < w.support.length:=by rw[w.length_support];omega
  rw[List.getElem_tail,← Walk.getVert_eq_support_getElem w (by omega)]
 have hv0_inj:Function.Injective v0:=by intro i j hij;rw[hv0_getElem i,hv0_getElem j] at hij;exact Fin.ext ((List.Nodup.getElem_inj_iff hw.support_nodup).mp hij)
 have hv0_mem:∀ x,x∈w.support<->∃ i:Fin c,v0 i=x:=by
  intro x;rw[hmem_tail_iff,List.mem_iff_getElem];constructor
  .
   rintro ⟨idx,hidx,rfl⟩
   have hidx':idx < c:=by omega
   exact ⟨⟨idx,hidx'⟩,hv0_getElem ⟨idx,hidx'⟩⟩
  .
   rintro ⟨i,rfl⟩
   exact ⟨i.val,by omega,(hv0_getElem i).symm⟩
 have hv0_adj:∀ i:Fin c,G.Adj (v0 i) (v0 (i+1)):=by
  intro i;have h1mod:1 % c=1:=Nat.mod_eq_of_lt (by omega);by_cases hlast:i.val+1 < c
  .
   have hval:(i+1).val=i.val+1:=by
    simp[Fin.val_add,h1mod,Nat.mod_eq_of_lt hlast]
   change G.Adj (w.getVert (i.val+1)) (w.getVert ((i+1).val+1));rw[hval];exact w.adj_getVert_succ (by omega)
  .
   have heq:i.val+1=c:=by omega
   have hval:(i+1).val=0:=by simp[Fin.val_add,h1mod,heq]
   change G.Adj (w.getVert (i.val+1)) (w.getVert ((i+1).val+1));rw[heq,hval,Walk.getVert_length];have hadj0:=w.adj_getVert_succ hc_pos;simpa[Walk.getVert_zero] using hadj0
 obtain ⟨y1,hy1⟩:=hu1_has_C;rw[mem_inter,mem_neighborFinset,List.mem_toFinset] at hy1;obtain ⟨q,hq⟩:=(hv0_mem y1).mp hy1.2;let v:Fin c->V:=fun i=>v0 (i+q)
 have hv_inj:Function.Injective v:=
  hv0_inj.comp (fun _ _ h=>add_right_cancel h)
 have hv_mem:∀ x,x∈w.support<->∃ i:Fin c,v i=x:=by
  intro x;rw[hv0_mem];constructor
  .
   rintro ⟨i,rfl⟩
   exact ⟨i-q,by simp[v]⟩
  .
   rintro ⟨i,rfl⟩
   exact ⟨i+q,rfl⟩
 have hv_adj:∀ i:Fin c,G.Adj (v i) (v (i+1)):=by
  intro i
  have:i+1+q=(i+q)+1:=add_right_comm i 1 q
  simpa[v,this] using hv0_adj (i+q)
 have hu1_v0:G.Adj u1 (v 0):=by simpa[v,hq] using hy1.1
 let arc (s l:ℕ):List V:=
  (List.range l).map (fun t=>v ⟨(s+t) % c,Nat.mod_lt _ hc_pos⟩)
 have arc_len:∀ s l,(arc s l).length=l:=fun s l=>by simp[arc]
 have arc_mem:∀ s l x,x∈arc s l->x∈w.support:=by intro s l x hx;simp only[arc,List.mem_map,List.mem_range] at hx;obtain ⟨t,_,rfl⟩:=hx;exact (hv_mem _).mpr ⟨_,rfl⟩
 have arc_nodup:∀ s l,l<=c->(arc s l).Nodup:=by intro s l hl;rw[List.nodup_map_iff_inj_on List.nodup_range];intro t1 ht1 t2 ht2 heq;rw[List.mem_range] at ht1 ht2;exact c11 (by omega) (by omega) (congrArg Fin.val (hv_inj heq))
 have arc_chain:∀ s l,(arc s l).IsChain G.Adj:=by
  intro s l;rw[List.isChain_iff_getElem];intro i hi;simp only[arc,List.getElem_map,List.getElem_range];let idx:Fin c:=⟨(s+i) % c,Nat.mod_lt _ hc_pos⟩;have h1mod:1 % c=1:=Nat.mod_eq_of_lt (by omega)
  have hidx:(⟨(s+(i+1)) % c,Nat.mod_lt _ hc_pos⟩:Fin c)=idx+1:=by apply Fin.ext;change (s+(i+1)) % c=((s+i) % c+1 % c) % c;rw[← Nat.add_assoc,h1mod,Nat.add_mod (s+i) 1 c,h1mod]
  rw[hidx];exact hv_adj idx
 have arc_head:∀ s l (hl:1<=l),
   (arc s l).head (by intro h;have:=congrArg List.length h;simp[arc] at this;omega)=
    v ⟨s % c,Nat.mod_lt _ hc_pos⟩:=by
  intro s l hl;rw[List.head_eq_getElem_zero];simp[arc]
 have arc_last:∀ s l (hl:1<=l),
   (arc s l).getLast (by intro h;have:=congrArg List.length h;simp[arc] at this;omega)=
    v ⟨(s+l-1) % c,Nat.mod_lt _ hc_pos⟩:=by
  intro s l hl;rw[List.getLast_eq_getElem];simp only[arc,List.length_map,List.length_range,List.getElem_map,List.getElem_range];congr 1;apply Fin.ext;change (s+(l-1)) % c=(s+l-1) % c;congr 1;omega
 let NC:Finset (Fin c):=univ.filter (fun i=>G.Adj u0 (v i))
 have hNC_card:NC.card=(G.neighborFinset u0∩w.support.toFinset).card:=by
  have himg:NC.image v=G.neighborFinset u0∩w.support.toFinset:=by
   ext x
   simp only[NC,mem_image,mem_filter,mem_univ,true_and,
    mem_inter,mem_neighborFinset,List.mem_toFinset,hv_mem]
   constructor
   .
    rintro ⟨i,hadj,rfl⟩
    exact ⟨hadj,i,rfl⟩
   .
    rintro ⟨hadj,i,rfl⟩
    exact ⟨i,hadj,rfl⟩
  rw[← himg,card_image_of_injective _ hv_inj]
 have hno_consec:∀ i:Fin c,¬ (G.Adj u0 (v i)/\G.Adj u0 (v (i+1))):=by
  rintro i ⟨h1,h2⟩
  let A:=arc (i.val+1) c
  have hAne:A≠[]:=by intro h;have:=congrArg List.length h;simp[A,arc_len] at this;omega
  let L:=u0 :: A;have hLlen:L.length=c+1:=by simp[L,A,arc_len]
  have hLnd:L.Nodup:=by refine List.nodup_cons.mpr ⟨?_,arc_nodup (i.val+1) c le_rfl⟩;intro hmem;exact hu0_out (arc_mem _ _ _ hmem)
  have h1mod:1 % c=1:=Nat.mod_eq_of_lt (by omega)
  have hAhead:A.head hAne=v (i+1):=by rw[arc_head (i.val+1) c (by omega)];congr 1;apply Fin.ext;change (i.val+1) % c=(i.val+1 % c) % c;rw[h1mod]
  have hAlast:A.getLast hAne=v i:=by
   rw[arc_last (i.val+1) c (by omega)];congr 1;apply Fin.ext;change (i.val+1+c-1) % c=i.val
   have:i.val+1+c-1=i.val+c:=by omega
   rw[this,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  have hLchain:L.IsChain G.Adj:=by
   have:=c4 (List.cons_ne_nil u0 []) hAne
    (List.isChain_singleton u0) (arc_chain (i.val+1) c)
    (by simpa[hAhead] using h2)
   simpa[L] using this
  have hLclose:∀ h:L≠[],G.Adj (L.getLast h) (L.head h):=by intro h;have hlast:L.getLast h=A.getLast hAne:=List.getLast_cons hAne;rw[hlast,hAlast];exact h1.symm
  have hcyc:=c3 G L (by omega) hLnd hLchain hLclose;rw[hLlen] at hcyc
  have:=hmax (c+1) hcyc
  omega
 by_cases hp1:p=1
 .
  have hdout0:(G.neighborFinset u0 \ w.support.toFinset).card=0:=by omega
  have hd0:G.degree u0=NC.card:=by
   have:=hdeg_split u0
   omega
  have hdisj:Disjoint NC (NC.image (fun i:Fin c=>i+1)):=by rw[Finset.disjoint_left];intro j hj1 hj2;obtain ⟨i,hi,rfl⟩:=mem_image.mp hj2;exact hno_consec i ⟨(mem_filter.mp hi).2,(mem_filter.mp hj1).2⟩
  have hinj1:Function.Injective (fun i:Fin c=>i+1):=
   fun _ _ h=>add_right_cancel h
  have hcard_u:(NC∪NC.image (fun i:Fin c=>i+1)).card=2*NC.card:=by rw[card_union_of_disjoint hdisj,card_image_of_injective _ hinj1];omega
  have hle_c:(NC∪NC.image (fun i:Fin c=>i+1)).card<=c:=by simpa using card_le_univ (NC∪NC.image (fun i:Fin c=>i+1))
  have hdeg0:=hcontra u0 hu0_out;omega
 ·
  have hp2:2<=p:=by omega
  have hgap_lo:∀ i:Fin c,G.Adj u0 (v i)->i≠0->p+1<=i.val:=by
   intro i hadj hi0;have hi_pos:0 < i.val:=Nat.pos_of_ne_zero (fun h=>hi0 (Fin.ext h));by_contra hlt;push Not at hlt;let A:=arc i.val (c-i.val+1)
   have hAne:A≠[]:=by intro h;have:=congrArg List.length h;simp[A,arc_len] at this
   let L:=P.reverse++A
   have hLlen:L.length=p+(c-i.val+1):=by simp[L,A,arc_len,hPrev_len]
   have hLnd:L.Nodup:=by refine List.nodup_append.mpr ⟨hPrev_out.2.1,arc_nodup _ _ (by omega),?_⟩;intro x hx1 y hy2 hxy;subst hxy;exact hPrev_out.2.2.1 x hx1 (arc_mem _ _ x hy2)
   have hAhead:A.head hAne=v i:=by rw[arc_head i.val (c-i.val+1) (by omega)];congr 1;exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
   have hAlast:A.getLast hAne=v 0:=by
    rw[arc_last i.val (c-i.val+1) (by omega)];congr 1;apply Fin.ext;change (i.val+(c-i.val+1)-1) % c=0
    have:i.val+(c-i.val+1)-1=c:=by omega
    rw[this,Nat.mod_self]
   have hPrev_last:P.reverse.getLast hPrev_out.1=u0:=List.getLast_reverse hPrev_out.1
   have hLchain:L.IsChain G.Adj:=
    c4 hPrev_out.1 hAne hPrev_out.2.2.2 (arc_chain _ _)
     (by rw[hPrev_last,hAhead];exact hadj)
   have hLclose:∀ h:L≠[],G.Adj (L.getLast h) (L.head h):=by intro h;have hlast:L.getLast h=A.getLast hAne:=List.getLast_append_of_ne_nil h hAne;have hhead:L.head h=P.reverse.head hPrev_out.1:=List.head_append_of_ne_nil hPrev_out.1;rw[hlast,hhead,hAlast,hu1_eq_head];exact hu1_v0.symm
   have hcyc:=c3 G L (by omega) hLnd hLchain hLclose
   have:=hmax L.length hcyc
   omega
  have hgap_hi:∀ i:Fin c,G.Adj u0 (v i)->i≠0->p+1<=c-i.val:=by
   intro i hadj hi0;have hi_pos:0 < i.val:=Nat.pos_of_ne_zero (fun h=>hi0 (Fin.ext h));by_contra hlt;push Not at hlt;let A:=arc 0 (i.val+1)
   have hAne:A≠[]:=by intro h;have:=congrArg List.length h;simp[A,arc_len] at this
   let L:=P++A
   have hLlen:L.length=p+(i.val+1):=by simp[L,A,arc_len,hP_len]
   have hLnd:L.Nodup:=by refine List.nodup_append.mpr ⟨hP_out.2.1,arc_nodup _ _ (by omega),?_⟩;intro x hx1 y hy2 hxy;subst hxy;exact hP_out.2.2.1 x hx1 (arc_mem _ _ x hy2)
   have hAhead:A.head hAne=v 0:=arc_head 0 (i.val+1) (by omega)
   have hAlast:A.getLast hAne=v i:=by
    rw[arc_last 0 (i.val+1) (by omega)];congr 1;apply Fin.ext;change (0+(i.val+1)-1) % c=i.val
    have:0+(i.val+1)-1=i.val:=by omega
    rw[this,Nat.mod_eq_of_lt i.isLt]
   have hLchain:L.IsChain G.Adj:=
    c4 hP_out.1 hAne hP_out.2.2.2 (arc_chain _ _)
     (by rw[hAhead];exact hu1_v0)
   have hLclose:∀ h:L≠[],G.Adj (L.getLast h) (L.head h):=by intro h;have hlast:L.getLast h=A.getLast hAne:=List.getLast_append_of_ne_nil h hAne;have hhead:L.head h=P.head hP_out.1:=List.head_append_of_ne_nil hP_out.1;rw[hlast,hhead,hAlast];exact hadj.symm
   have hcyc:=c3 G L (by omega) hLnd hLchain hLclose
   have:=hmax L.length hcyc
   omega
  let S:Finset (Fin c):=NC.erase 0;by_cases hS:S.Nonempty
  ·
   obtain ⟨i0,hi0⟩:=hS;have hi0_ne:i0≠0:=(mem_erase.mp hi0).1;have hi0_adj:G.Adj u0 (v i0):=(mem_filter.mp (mem_erase.mp hi0).2).2
   have h2p2:2*p+2<=c:=by have h1:=hgap_lo i0 hi0_adj hi0_ne;have h2:=hgap_hi i0 hi0_adj hi0_ne;omega
   let T:Finset ℕ:=S.image Fin.val;have hT_card:T.card=S.card:=card_image_of_injective S Fin.val_injective
   have hT_bounds:∀ k∈T,p+1<=k/\k<=c-p-1:=by intro k hk;obtain ⟨i,hi,rfl⟩:=mem_image.mp hk;have hi_ne:i≠0:=(mem_erase.mp hi).1;have hi_adj:G.Adj u0 (v i):=(mem_filter.mp (mem_erase.mp hi).2).2;have h1:=hgap_lo i hi_adj hi_ne;have h2:=hgap_hi i hi_adj hi_ne;omega
   have hT_disj:Disjoint T (T.image (·+1)):=by
    rw[Finset.disjoint_left];intro m hm1 hm2;obtain ⟨j,hj,rfl⟩:=mem_image.mp hm1;obtain ⟨k,hk,hk1⟩:=mem_image.mp hm2;obtain ⟨i,hi,rfl⟩:=mem_image.mp hk;have hi_b:=hT_bounds i.val (mem_image_of_mem Fin.val hi);have h1mod:1 % c=1:=Nat.mod_eq_of_lt (by omega)
    have hji:j=i+1:=by apply Fin.ext;change j.val=(i.val+1 % c) % c;rw[h1mod,← hk1,Nat.mod_eq_of_lt (by omega)]
    rw[hji] at hj
    exact hno_consec i
     ⟨(mem_filter.mp (mem_erase.mp hi).2).2,
      (mem_filter.mp (mem_erase.mp hj).2).2⟩
   have hT_sub:T∪T.image (·+1)⊆Icc (p+1) (c-p):=by
    intro m hm;rcases mem_union.mp hm with hm|hm
    . have hb:=hT_bounds m hm;exact mem_Icc.mpr ⟨hb.1,by omega⟩
    . obtain ⟨k,hk,rfl⟩:=mem_image.mp hm;have hb:=hT_bounds k hk;exact mem_Icc.mpr ⟨by omega,by omega⟩
   have h2S:2*S.card<=c-2*p:=by
    have hinj:Function.Injective (fun k:ℕ=>k+1):=fun _ _ h=>Nat.succ.inj h
    have hcu:(T∪T.image (·+1)).card=2*S.card:=by rw[card_union_of_disjoint hT_disj,card_image_of_injective _ hinj,hT_card];omega
    have hle:=card_le_card hT_sub;rw[hcu,Nat.card_Icc] at hle;omega
   have hNC_le:NC.card<=S.card+1:=by
    have:=card_erase_le (s:=NC) (a:=(0:Fin c))
    by_cases h0:(0:Fin c)∈NC
    . have hcard0:=card_erase_of_mem h0;change S.card=NC.card-1 at hcard0;have hpos:1<=NC.card:=card_pos.mpr ⟨0,h0⟩;omega
    . have hEq:S=NC:=erase_eq_of_notMem h0;rw[hEq];omega
   have hdeg0:=hcontra u0 hu0_out;have hsp:=hdeg_split u0;omega
  ·
   rw[not_nonempty_iff_eq_empty] at hS
   have hNC_le1:NC.card<=1:=by
    by_cases h0:(0:Fin c)∈NC
    . have hcard0:=card_erase_of_mem h0;change S.card=NC.card-1 at hcard0;rw[hS,card_empty] at hcard0;omega
    . have hEq:S=NC:=erase_eq_of_notMem h0;rw[← hEq,hS,card_empty];omega
   have hdeg0:=hcontra u0 hu0_out;have hsp:=hdeg_split u0;have hNC_eq1:NC.card=1:=by omega
   have h0_mem:(0:Fin c)∈NC:=by by_contra h0;have hEq:S=NC:=erase_eq_of_notMem h0;rw[← hEq,hS,card_empty] at hNC_eq1;omega
   have hu0_v0:G.Adj u0 (v 0):=(mem_filter.mp h0_mem).2;have hpc:p=c:=by omega
   let L:=v 0 :: P;have hLlen:L.length=c+1:=by simp[L,hP_len,hpc]
   have hLnd:L.Nodup:=by refine List.nodup_cons.mpr ⟨?_,hP_out.2.1⟩;intro hmem;exact hP_out.2.2.1 (v 0) hmem ((hv_mem _).mpr ⟨0,rfl⟩)
   have hLchain:L.IsChain G.Adj:=by
    have:=c4 (List.cons_ne_nil (v 0) []) hP_out.1
     (List.isChain_singleton (v 0)) hP_out.2.2.2
     (by simpa[u0] using hu0_v0.symm)
    simpa[L] using this
   have hLclose:∀ h:L≠[],G.Adj (L.getLast h) (L.head h):=by intro h;have hlast:L.getLast h=P.getLast hP_out.1:=List.getLast_cons hP_out.1;rw[hlast];exact hu1_v0
   have hcyc:=c3 G L (by omega) hLnd hLchain hLclose;rw[hLlen] at hcyc
   have:=hmax (c+1) hcyc
   omega
private lemma c12 {V:Type} [Fintype V] (G:SimpleGraph V)
  (hnb:¬ G.IsBipartite)
  (hdense:(Fintype.card V-1) ^ 2+4 < 4*G.edgeSet.ncard) :
  3∈G.cycleLengths:=by
 classical
 by_contra hno3
 have hnotri:∀ u v w:V,G.Adj u v->G.Adj v w->G.Adj w u->False:=by
  intro u v w huv hvw hwu;have huv_ne:u≠v:=huv.ne;have hvw_ne:v≠w:=hvw.ne;have hwu_ne:w≠u:=hwu.ne
  have hnd:[u,v,w].Nodup:=by simp[huv_ne,hvw_ne,hwu_ne.symm]
  have hch:[u,v,w].IsChain G.Adj:=by simp[huv,hvw]
  have hcl:∀ h:[u,v,w]≠[],G.Adj ([u,v,w].getLast h) ([u,v,w].head h):=by intro _;simpa using hwu
  exact hno3 (c3 G [u,v,w] (by simp) hnd hch hcl)
 have hneV:(univ:Finset V).Nonempty:=by
  by_contra hemp;rw[not_nonempty_iff_eq_empty] at hemp
  have hEmpty:IsEmpty V:=⟨fun x=>by
   have:x∈(univ:Finset V):=mem_univ x
   rw[hemp] at this;exact notMem_empty x this⟩
  apply hnb;rw[SimpleGraph.isBipartite_iff_exists_isBipartiteWith];exact ⟨∅,∅,by simp,fun u _ _=>hEmpty.elim u⟩
 obtain ⟨v,_,hv_max⟩:=exists_max_image univ (fun u=>G.degree u) hneV;let A:Finset V:=G.neighborFinset v;have hA_card:A.card=G.degree v:=G.card_neighborFinset_eq_degree v
 have hA_indep:∀ a1∈A,∀ a2∈A,¬ G.Adj a1 a2:=by
  intro a1 ha1 a2 ha2 hadj
  exact hnotri v a1 a2 ((G.mem_neighborFinset v a1).mp ha1) hadj
   ((G.mem_neighborFinset v a2).mp ha2).symm
 have hex_edge:∃ x∉A,∃ y∉A,G.Adj x y:=by
  by_contra hno;push Not at hno;apply hnb;rw[SimpleGraph.isBipartite_iff_exists_isBipartiteWith];refine ⟨(A:Set V),(A:Set V)ᶜ,disjoint_compl_right,?_⟩;intro u w hadj;by_cases hu:u∈A
  . left;refine ⟨hu,?_⟩;intro hw;exact hA_indep u hu w hw hadj
  . right;refine ⟨hu,?_⟩;by_contra hw;exact hno u hu w hw hadj
 obtain ⟨x,hxA,y,hyA,hxy⟩:=hex_edge;have hxy_ne:x≠y:=hxy.ne;let S:Finset V:=(univ \ A) \ {x,y}
 have hS_card:S.card+A.card+2=Fintype.card V:=by
  have hsub1:({x,y}:Finset V)⊆univ \ A:=by
   intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl|rfl
   . exact mem_sdiff.mpr ⟨mem_univ _,hxA⟩
   . exact mem_sdiff.mpr ⟨mem_univ _,hyA⟩
  have hcard_pair:({x,y}:Finset V).card=2:=card_pair hxy_ne
  have h1:S.card=(univ \ A).card-({x,y}:Finset V).card:=
   card_sdiff_of_subset hsub1
  have h2:(univ \ A).card=Fintype.card V-A.card:=by rw[card_sdiff_of_subset (subset_univ A),card_univ]
  have hle1:A.card<=Fintype.card V:=card_le_univ A
  have hle2:2<=Fintype.card V-A.card:=by rw[← h2,← hcard_pair];exact card_le_card hsub1
  omega
 let E_S:Finset (Sym2 V):=S.biUnion (fun u=>G.incidenceFinset u);let fA:V->Sym2 V:=fun a=>if G.Adj a x then s(a,x) else s(a,y);let E_Axy:Finset (Sym2 V):=A.image fA;let E_xy:Finset (Sym2 V):={s(x,y)}
 have hcover:G.edgeFinset⊆E_S∪E_Axy∪E_xy:=by
  intro e he;induction e using Sym2.ind with
  | _ u w=>
    have hadj:G.Adj u w:=mem_edgeFinset.mp he;by_cases huS:u∈S
    .
     apply mem_union_left;apply mem_union_left
     exact mem_biUnion.mpr
      ⟨u,huS,(G.mem_incidenceFinset u s(u,w)).mpr ⟨mem_edgeFinset.mp he,Sym2.mem_mk_left u w⟩⟩
    .
     by_cases hwS:w∈S
     .
      apply mem_union_left;apply mem_union_left
      exact mem_biUnion.mpr
       ⟨w,hwS,(G.mem_incidenceFinset w s(u,w)).mpr ⟨mem_edgeFinset.mp he,Sym2.mem_mk_right u w⟩⟩
     .
      have hu_in:u∈A\/u=x\/u=y:=by
       by_cases huA:u∈A
       . exact Or.inl huA
       . right;by_contra hne;push Not at hne;apply huS;simp[S,huA,hne.1,hne.2]
      have hw_in:w∈A\/w=x\/w=y:=by
       by_cases hwA:w∈A
       . exact Or.inl hwA
       . right;by_contra hne;push Not at hne;apply hwS;simp[S,hwA,hne.1,hne.2]
      rcases hu_in with huA|hux|huy
      .
       rcases hw_in with hwA|hwx|hwy
       . exact absurd hadj (hA_indep u huA w hwA)
       . rw[hwx] at hadj ⊢;apply mem_union_left;apply mem_union_right;exact mem_image.mpr ⟨u,huA,by simp[fA,hadj]⟩
       . rw[hwy] at hadj ⊢;apply mem_union_left;apply mem_union_right;have hno_ux:¬ G.Adj u x:=fun hux'=>hnotri u x y hux' hxy hadj.symm;exact mem_image.mpr ⟨u,huA,by simp[fA,hno_ux]⟩
      .
       rw[hux] at hadj ⊢;rcases hw_in with hwA|hwx|hwy
       . apply mem_union_left;apply mem_union_right;exact mem_image.mpr ⟨w,hwA,by simp[fA,hadj.symm,Sym2.eq_swap]⟩
       . rw[hwx] at hadj;exact absurd hadj (G.loopless.irrefl x)
       . rw[hwy];exact mem_union_right _ (mem_singleton_self _)
      .
       rw[huy] at hadj ⊢;rcases hw_in with hwA|hwx|hwy
       . apply mem_union_left;apply mem_union_right;have hno_wx:¬ G.Adj w x:=fun hwx'=>hnotri w x y hwx' hxy hadj;exact mem_image.mpr ⟨w,hwA,by simp[fA,hno_wx,Sym2.eq_swap]⟩
       . rw[hwx];exact mem_union_right _ (by simp[E_xy,Sym2.eq_swap])
       . rw[hwy] at hadj;exact absurd hadj (G.loopless.irrefl y)
 have hES_le:E_S.card<=S.card*A.card:=by
  calc
   E_S.card<=∑ u∈S,(G.incidenceFinset u).card:=card_biUnion_le
   _=∑ u∈S,G.degree u:=by refine sum_congr rfl (fun u _=>G.card_incidenceFinset_eq_degree u)
   _<=∑ _u∈S,A.card:=by refine sum_le_sum (fun u _=>?_);rw[hA_card];exact hv_max u (mem_univ u)
   _=S.card*A.card:=by simp
 have hEA_le:E_Axy.card<=A.card:=card_image_le;have hExy_le:E_xy.card<=1:=by simp[E_xy]
 have hEdge_eq:G.edgeFinset.card=G.edgeSet.ncard:=
  G.edgeFinset_card.trans (Set.fintypeCard_eq_ncard _)
 have hEdge_le:G.edgeSet.ncard<=(S.card+1)*A.card+1:=by
  rw[← hEdge_eq]
  calc
   G.edgeFinset.card<=(E_S∪E_Axy∪E_xy).card:=card_le_card hcover
   _<=(E_S∪E_Axy).card+E_xy.card:=card_union_le _ _
   _<=E_S.card+E_Axy.card+E_xy.card:=by gcongr;exact card_union_le _ _
   _<=S.card*A.card+A.card+1:=by omega
   _=(S.card+1)*A.card+1:=by ring
 have hsum:S.card+1+A.card=Fintype.card V-1:=by omega
 have h4:4*((S.card+1)*A.card)<=(S.card+1+A.card) ^ 2:=by zify;nlinarith [sq_nonneg ((S.card:ℤ)+1-(A.card:ℤ))]
 rw[hsum] at h4;omega
private lemma c13 {n d e:ℕ}
  (hn:2<=n) (hd:2*d < n) (hde:d<=e)
  (hdense:(n-1) ^ 2+4 < 4*e) :
  (n-2) ^ 2+4 < 4*(e-d):=by
 rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
 .
  have hk:1<=k:=by omega
  have hdk:d+1<=k:=by omega
  have h1:(k+k-1) ^ 2+4=4*(k*(k-1))+5:=by zify [hk,(by omega:1<=k+k)];ring
  have hek:k*(k-1)+2<=e:=by omega
  have h2:(k+k-2) ^ 2+4=4*((k-1)*(k-1)+1):=by zify [hk,(by omega:2<=k+k)];ring
  have hstep:(k-1)*(k-1)+(k-1)=k*(k-1):=by zify [hk];ring
  omega
 .
  have hk:1<=k:=by omega
  have hdk:d<=k:=by omega
  have h1:(2*k+1-1) ^ 2+4=4*(k*k+1):=by
   have:2*k+1-1=2*k:=by omega
   rw[this];ring
  have hek:k*k+2<=e:=by omega
  have h2:(2*k+1-2) ^ 2+4=4*(k*(k-1)+1)+1:=by zify [hk,(by omega:2<=2*k+1)];ring
  have hstep:k*(k-1)+k=k*k:=by zify [hk];ring
  omega
private lemma c14 {n a e:ℕ}
  (ha:2<=a) (h2a:2*a<=n) (he:a*(n-a)<=e)
  (hband:(n-2*a) ^ 2+5 < 2*n) :
  a*(n-1) < 2*e/\(n-1) ^ 2+4 < 4*e:=by
 have hn1:1<=n:=by omega
 have hna:a<=n:=by omega
 constructor
 .
  zify [hn1,hna] at *
  nlinarith
 .
  zify [hn1,hna,h2a] at *
  nlinarith
private lemma c15
  (hEG:∀ (V:Type) [Fintype V] (G:SimpleGraph V) (k:ℕ),2<=k->
   k*(Fintype.card V-1) < 2*G.edgeSet.ncard->∃ m∈G.cycleLengths,k < m)
  {V:Type} [Fintype V] (G:SimpleGraph V)
  (hdense:(Fintype.card V-1) ^ 2+4 < 4*G.edgeSet.ncard)
  {a:V} {w:G.Walk a a} (hw:w.IsCycle)
  (hmax:∀ k∈G.cycleLengths,k<=w.length) :
  Fintype.card V<=2*w.length:=by
 have hw3:3<=w.length:=hw.three_le_length;by_cases hn:Fintype.card V<=6
 . omega
 .
  set k:=(Fintype.card V-1) / 2;have hk2:2<=k:=by omega
  have hk_le:2*k<=Fintype.card V-1:=Nat.mul_div_le (Fintype.card V-1) 2
  have hmul:k*(Fintype.card V-1) < 2*G.edgeSet.ncard:=by
   have hsq:2*(k*(Fintype.card V-1))<=(Fintype.card V-1) ^ 2:=by
    calc
     2*(k*(Fintype.card V-1))=(2*k)*(Fintype.card V-1):=by ring
     _<=(Fintype.card V-1)*(Fintype.card V-1):=
      Nat.mul_le_mul_right (Fintype.card V-1) hk_le
     _=(Fintype.card V-1) ^ 2:=by ring
   omega
  obtain ⟨m,hm,hkm⟩:=hEG V G k hk2 hmul;have hmw:m<=w.length:=hmax m hm;omega
private theorem brandt_weak_pancyclic
  (hEG:∀ (V:Type) [Fintype V] (G:SimpleGraph V) (k:ℕ),2<=k->
   k*(Fintype.card V-1) < 2*G.edgeSet.ncard->∃ m∈G.cycleLengths,k < m)
  (hHam:∀ (V:Type) [Fintype V] (G:SimpleGraph V),
   (Fintype.card V-1) ^ 2+4 < 4*G.edgeSet.ncard->
   3∈G.cycleLengths->Fintype.card V∈G.cycleLengths->
   ∀ j,4<=j->j < Fintype.card V->j∈G.cycleLengths)
  (hBip:∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (x:V),
   (Fintype.card V-1) ^ 2+4 < 4*G.edgeSet.ncard->
   3∈G.cycleLengths->2*G.degree x < Fintype.card V->
   (G.induce ({x}ᶜ:Set V)).IsBipartite->
   ∀ c∈(G.induce ({x}ᶜ:Set V)).cycleLengths,
    ∀ j,4<=j->j < c->j∈G.cycleLengths) :
  ∀ (n:ℕ) (V:Type) [Fintype V] (G:SimpleGraph V),
   Fintype.card V=n->
   (n-1) ^ 2+4 < 4*G.edgeSet.ncard->
   ¬ G.IsBipartite->
   ∀ c∈G.cycleLengths,∀ j,3<=j->j<=c->j∈G.cycleLengths:=by
 intro n;induction n using Nat.strong_induction_on with
 | h n ih=>
   classical
   intro V _ G hn hdense hnb
   have hdenseV:(Fintype.card V-1) ^ 2+4 < 4*G.edgeSet.ncard:=by simpa[hn] using hdense
   have h3:3∈G.cycleLengths:=c12 G hnb hdenseV;have hfin:G.cycleLengths.Finite:=c6 G;have hne:hfin.toFinset.Nonempty:=⟨3,hfin.mem_toFinset.mpr h3⟩;let L:=hfin.toFinset.max' hne;have hL_mem:L∈G.cycleLengths:=hfin.mem_toFinset.mp (max'_mem _ hne)
   have hL_max:∀ k∈G.cycleLengths,k<=L:=fun k hk=>
    le_max' _ k (hfin.mem_toFinset.mpr hk)
   obtain ⟨a,w,hw,hwlen⟩:=hL_mem
   have hw_max:∀ k∈G.cycleLengths,k<=w.length:=fun k hk=>by rw[hwlen];exact hL_max k hk
   have hL_le_n:L<=n:=by rw[← hn,← hwlen];exact c5 hw
   have h3_le_L:3<=L:=by rw[← hwlen];exact hw.three_le_length
   have hInterval:∀ j,3<=j->j<=L->j∈G.cycleLengths:=by
    intro j hj3 hjL;by_cases hj_eq3:j=3
    . rwa[hj_eq3]
    by_cases hj_eqL:j=L
    . rw[hj_eqL];exact ⟨a,w,hw,hwlen⟩
    have hj4:4<=j:=by omega
    have hj_ltL:j < L:=by omega
    by_cases hHamCase:L=n
    .
     have hn_cyc:Fintype.card V∈G.cycleLengths:=by
      rw[hn,← hHamCase];exact ⟨a,w,hw,hwlen⟩
     exact hHam V G hdenseV h3 hn_cyc j hj4 (by omega)
    .
     have hw_lt:w.length < Fintype.card V:=by omega
     have hw_half:Fintype.card V<=2*w.length:=
      c15 hEG G hdenseV hw hw_max
     obtain ⟨x,hx_out,hx_deg⟩:=
      brandt_low_deg_outside V G a w hw_half hw hw_max hw_lt
     let S:Set V:={x}ᶜ
     have hL_in_S:L∈(G.induce S).cycleLengths:=by
      rw[← hwlen]
      exact c9 hw
       (fun z hz=>by
        change z≠x
        rintro rfl
        exact hx_out hz)
     by_cases hbipS:(G.induce S).IsBipartite
     . exact hBip V G x hdenseV h3 hx_deg hbipS L hL_in_S j hj4 hj_ltL
     .
      have hcardS:Fintype.card S=n-1:=by
       rw[Fintype.card_compl_set,hn,Set.fintypeCard_eq_ncard,Set.ncard_singleton]
      have ec {U:Type} [Fintype U] (J:SimpleGraph U) [DecidableRel J.Adj] :
        J.edgeFinset.card=J.edgeSet.ncard:=
       J.edgeFinset_card.trans (Set.fintypeCard_eq_ncard _)
      have hedgeS:(G.induce S).edgeSet.ncard=G.edgeSet.ncard-G.degree x:=by
       rw[← ec (G.induce S),← ec G,SimpleGraph.card_edgeFinset_induce_compl_singleton,
        SimpleGraph.card_edgeFinset_deleteIncidenceSet]
      have hdeg_le_e:G.degree x<=G.edgeSet.ncard:=by
       rw[← ec G,← G.card_incidenceFinset_eq_degree]
       exact card_le_card
        (fun e he=>mem_edgeFinset.mpr ((G.mem_incidenceFinset x e).mp he).1)
      have hdenseS:((n-1)-1) ^ 2+4 < 4*(G.induce S).edgeSet.ncard:=by
       rw[hedgeS]
       have hret:=c13 (n:=n) (d:=G.degree x) (e:=G.edgeSet.ncard)
        (by omega) (by omega) hdeg_le_e hdense
       simpa[Nat.sub_sub] using hret
      have hj_in_S:j∈(G.induce S).cycleLengths:=
       ih (n-1) (by omega) S (G.induce S) hcardS hdenseS hbipS L hL_in_S j hj3 hjL
      exact c10 G S hj_in_S
   intro c hc j hj3 hjc;exact hInterval j hj3 (hjc.trans (hL_max c hc))
theorem assemble_H2
  (hEG:∀ (V:Type) [Fintype V] (G:SimpleGraph V) (k:ℕ),2<=k->
   k*(Fintype.card V-1) < 2*G.edgeSet.ncard->∃ m∈G.cycleLengths,k < m)
  (hHam:∀ (V:Type) [Fintype V] (G:SimpleGraph V),
   (Fintype.card V-1) ^ 2+4 < 4*G.edgeSet.ncard->
   3∈G.cycleLengths->Fintype.card V∈G.cycleLengths->
   ∀ j,4<=j->j < Fintype.card V->j∈G.cycleLengths)
  (hBip:∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (x:V),
   (Fintype.card V-1) ^ 2+4 < 4*G.edgeSet.ncard->
   3∈G.cycleLengths->2*G.degree x < Fintype.card V->
   (G.induce ({x}ᶜ:Set V)).IsBipartite->
   ∀ c∈(G.induce ({x}ᶜ:Set V)).cycleLengths,
    ∀ j,4<=j->j < c->j∈G.cycleLengths) :
  OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1.H2:=by
 intro n a V _ G hn ha h2a he hband hnb j hj;obtain ⟨hEG_hyp,hdense⟩:=c14 ha h2a he hband
 have hEG_V:a*(Fintype.card V-1) < 2*G.edgeSet.ncard:=by simpa[hn] using hEG_hyp
 obtain ⟨m,hm,ham⟩:=hEG V G a ha hEG_V;obtain ⟨hj2,hja⟩:=mem_Icc.mp hj
 exact brandt_weak_pancyclic hEG hHam hBip n V G hn hdense hnb m hm (j+1)
  (by omega) (by omega)
end Erdos65Part3

theorem OMA.solution : OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1.H2 :=
  Erdos65Part3.assemble_H2
    Erdos65Part1.erdos_gallai_cycle
    (Erdos65Part2.brandt_hamilton_of_has_pred_cycle
      (Erdos65Part2Pred.has_pred_cycle_of_caseC
        Erdos65Sec5.caseC_Mn_bound
        Erdos65Sec6.caseC_Mn1_bound))
    Erdos65Part2.brandt_bipartite_del
