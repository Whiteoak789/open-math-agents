import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! The exact original seven-sector arbitrary weighted conditional physical ring join. Original problem credit @nlhoahiep, merged reduction authors, @damred. -/

/- Exact own role source BenzenoidOriginalGeometryDefinitionsPureV1 49a2bcaa4c7bfa1ae0919d2006bd79b034aae3ef; mathematical declarations retained. -/
section
/-! Exact pinned original statement definitions, private namespace for narrow mathematical source checking, no conjecture theorem. Original source ea989134 with original credit @nlhoahiep; actual original definitional bridge required. -/
namespace Astra2.BenzenoidPhysicalModelNarrow
open BigOperators

/-- Two cells of the hexagonal tiling share an edge. -/
def cellAdj (c d : ℤ × ℤ) : Prop :=
  d - c ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ))

/-- The edge-sharing graph of the cells. -/
def cellGraph : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel cellAdj

/-- The three cells (hexagons) around a vertex of the tiling. -/
def cellsOf : ℤ × ℤ × Bool → Finset (ℤ × ℤ)
  | (a, b, true) => {(a, b), (a + 1, b), (a, b + 1)}
  | (a, b, false) => {(a + 1, b), (a, b + 1), (a + 1, b + 1)}

/-- The six corners of a cell. -/
def corners : ℤ × ℤ → Finset (ℤ × ℤ × Bool)
  | (a, b) => {(a, b, true), (a - 1, b, true), (a, b - 1, true),
      (a - 1, b - 1, false), (a - 1, b, false), (a, b - 1, false)}

/-- `H` is a benzenoid: nonempty, connected, and without holes. -/
def IsBenzenoid (H : Finset (ℤ × ℤ)) : Prop :=
  H.Nonempty ∧ (cellGraph.induce (H : Set (ℤ × ℤ))).Connected ∧
    (cellGraph.induce (H : Set (ℤ × ℤ))ᶜ).Connected

/-- The vertices of the benzenoid `H`. -/
def verts (H : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ × Bool) :=
  H.biUnion corners

/-- `u v` is an edge of the benzenoid `H`. -/
def IsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Prop :=
  u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2 ∧ ∃ c ∈ cellsOf u ∩ cellsOf v, c ∈ H

end Astra2.BenzenoidPhysicalModelNarrow

end
/- Exact own role source BenzenoidOriginalPhysicalDefinitionsNarrowV3 204337b03e65280243383d0dbe5989a34ddfdb53; mathematical declarations retained. -/
section
/-! Exact pinned original statement definitions, private namespace for narrow mathematical source checking, no conjecture theorem. Original source ea989134 with original credit @nlhoahiep; actual original definitional bridge required. -/
namespace Astra2.BenzenoidPhysicalModelNarrow
open BigOperators
/-- The magnetic Hückel matrix `A_θ` of the benzenoid `H`. -/
noncomputable def hamiltonian (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) :
    Matrix (verts H) (verts H) ℂ := by
  classical exact
    fun u v => if IsEdge H u v then Complex.exp (Complex.I * θ u v) else 0

/-- `Tr|A|`, the sum of the absolute values of the eigenvalues. -/
noncomputable def traceAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map fun z => ‖z‖).sum

end Astra2.BenzenoidPhysicalModelNarrow

end
/- Exact own role source BenzenoidOriginalClosedSixRingPhysicalLiteralInterfaceV1 ea42f274f8feb3febdd9e801ba68da6edd194f88; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingPhysicalLiteral
open Astra2.BenzenoidPhysicalModelNarrow Matrix
def H1 : Prop :=
  ∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→v i ≤ 1)→let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]); (M φ).det.re ≤ (M 0).det.re

def H2 : Prop := (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→v i ≤ 1)→let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=(let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]); (M φ).det.re ≤ (M 0).det.re) →
  let V := ℤ×ℤ×Bool
  let F (H:Finset (ℤ×ℤ)) (u:V):Prop:=cellsOf u⊆H
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop:=(∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z→z∉K→(cellsOf a∩cellsOf z).card ≤ 1
  let L (u v:V):Prop:=u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let P (H:Finset (ℤ×ℤ)):Prop:=∀ u v w z p,F H u→F H v→F H w→F H z→F H p→
    u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→
    (L u p∨L v p∨L w p∨L z p)→
    C H ({u,v,w,z,p}:Finset V) ∨ ∃ a b:ℤ,C H (R a b) ∧ ({u,v,w,z,p}:Finset V)⊆R a b
  ∀ H,IsBenzenoid H→P H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H3 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H:Finset (ℤ×ℤ)) (u:V):Prop:=cellsOf u⊆H
  let Q (u v:V):Prop:=u≠v ∧ 2 ≤ (cellsOf u∩cellsOf v).card
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop:=(∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z→z∉K→(cellsOf a∩cellsOf z).card ≤ 1
  let E (H:Finset (ℤ×ℤ)):Prop:=∀ f:Fin 6→V,Function.Injective f→(∀ i,F H (f i))→
    (∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧Q (f i) (f j))→C H (Finset.univ.image f)
  let L (u v:V):Prop:=u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let P (H:Finset (ℤ×ℤ)):Prop:=∀ u v w z p,F H u→F H v→F H w→F H z→F H p→
    u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→
    (L u p∨L v p∨L w p∨L z p)→
    C H ({u,v,w,z,p}:Finset V) ∨ ∃ a b:ℤ,C H (R a b) ∧ ({u,v,w,z,p}:Finset V)⊆R a b
  ∀ H,IsBenzenoid H→E H→¬P H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)
end Astra2.ClosedSixRingPhysicalLiteral

end
/- Exact own role source BenzenoidOriginalClosedSixRingPhysicalNoTopDefsInterfaceV1 816b2e499b54e4532b44d704234952f934279a28; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingPhysicalNoTopDefs
open Astra2.BenzenoidPhysicalModelNarrow Matrix
open scoped Matrix BigOperators
def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→ V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→ let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→ V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→ V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→ V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0 ≤ W u v)→(∀ u v,W u v ≤ W' u v)→∀(r r':V→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ r' u)→ P W r→ P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖ ≤ ‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let K (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→ z∉A→(cellsOf u∩cellsOf z).card ≤ 1
  let E (H:Finset C):Prop:=∀ u v w z p,f H u→ f H v→ f H w→ f H z→ f H p→ u≠w→ v≠z→ u≠z→ L u v→ L v w→ L w z→ p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→ K H ({u,v,w,z,p}:Finset V)
  ∀ H:Finset C,IsBenzenoid H→ E H→ G H

def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→ V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→ let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→ V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→ V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→ V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0 ≤ W u v)→(∀ u v,W u v ≤ W' u v)→∀(r r':V→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ r' u)→ P W r→ P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖ ≤ ‖(M 0 W' r' t).det‖
  let M (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6⊕Fin 6) (Fin 6⊕Fin 6) ℂ:=
    let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;
    Matrix.fromBlocks !![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C] (x•1) (x•1)
    !![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]
  (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→ v i ≤ 1)→(M v φ).det.re ≤ (M v 0).det.re)→
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,((∀ u∈R a b,cellsOf u⊆H)∧∀ u∈R a b,∀ z:V,cellsOf z⊆H→ z∉R a b→(cellsOf u∩cellsOf z).card ≤ 1)→(∀ K:Finset (ℤ×ℤ),K⊆H→ K.card<H.card→ IsBenzenoid K→ G K)→ G H

def H3 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ),
    A.IsHermitian → B.IsHermitian →
    (∀ t:ℝ,0 < t →
      ‖(1+(Complex.I/(t:ℂ))•A).det‖ ≤ ‖(1+(Complex.I/(t:ℂ))•B).det‖) →
    (A.charpoly.roots.map (fun z=>‖z‖)).sum ≤ (B.charpoly.roots.map (fun z=>‖z‖)).sum

end Astra2.ClosedSixRingPhysicalNoTopDefs

end
/- Exact own role source BenzenoidOriginalClosedSixRingLocalPartitionAndJoinObligationsV2 9e3acb2aa1aebbf80ffa6d1ece88cdf49655d77d; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingPhysicalLocalPartitionJoin
open Astra2.BenzenoidPhysicalModelNarrow Matrix
open scoped Matrix BigOperators SimpleGraph
def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let root (a b:ℤ):Fin 7→(ℤ×ℤ):= ![(a+1,b+1),(a,b+1),(a,b+2),(a+1,b+2),(a+2,b+1),(a+2,b),(a+1,b)]
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,((∀ u∈R a b,cellsOf u⊆H)∧∀ u∈R a b,∀ z:V,cellsOf z⊆H→ z∉R a b→(cellsOf u∩cellsOf z).card ≤ 1)→
    ∃ p:Fin 7→Finset (ℤ×ℤ), (∀ i,root a b i∈p i) ∧
      (∀ c,c∈H↔∃ i,c∈p i) ∧ (∀ i j,i≠j→Disjoint (p i) (p j)) ∧
      (∀ i j,i≠j→∀ u∈p i,∀ v∈p j,cellGraph.Adj u v → u=root a b i∧v=root a b j) ∧
      ∀ i,IsBenzenoid (p i) ∧ (p i).card<H.card

def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→ V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→ let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→ V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→ V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→ V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0 ≤ W u v)→(∀ u v,W u v ≤ W' u v)→∀(r r':V→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ r' u)→ P W r→ P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖ ≤ ‖(M 0 W' r' t).det‖
  let M (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6⊕Fin 6) (Fin 6⊕Fin 6) ℂ:=
    let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;
    Matrix.fromBlocks !![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C] (x•1) (x•1)
    !![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]
  (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→ v i ≤ 1)→(M v φ).det.re ≤ (M v 0).det.re)→
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let root (a b:ℤ):Fin 7→(ℤ×ℤ):= ![(a+1,b+1),(a,b+1),(a,b+2),(a+1,b+2),(a+2,b+1),(a+2,b),(a+1,b)]
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,((∀ u∈R a b,cellsOf u⊆H)∧∀ u∈R a b,∀ z:V,cellsOf z⊆H→ z∉R a b→(cellsOf u∩cellsOf z).card ≤ 1)→
    ∀ p:Fin 7→Finset (ℤ×ℤ), (∀ i,root a b i∈p i) →
      (∀ c,c∈H↔∃ i,c∈p i) → (∀ i j,i≠j→Disjoint (p i) (p j)) →
      (∀ i j,i≠j→∀ u∈p i,∀ v∈p j,cellGraph.Adj u v → u=root a b i∧v=root a b j) →
      (∀ i,IsBenzenoid (p i)) → (∀ i, G (p i)) → G H

/-- The actual weighted local ring is covered by the seven original rooted
sectors and their arbitrary-weight determinant gluing, with the strictly
smaller comparisons supplied exactly by the parent's hypothesis. -/
theorem original_local_ring_of_rooted_partition_join (h1:H1)(h2:H2) :
    Astra2.ClosedSixRingPhysicalNoTopDefs.H2 := by
  dsimp only [Astra2.ClosedSixRingPhysicalNoTopDefs.H2]
  intro scalar H hb a b hC hs
  obtain ⟨p,hroot,hcover,hdisj,hcross,hvalid⟩:=h1 H hb a b hC
  apply h2 scalar H hb a b hC p hroot hcover hdisj hcross (fun i=>(hvalid i).1)
  intro i
  exact hs (p i) (fun c hc=>(hcover c).mpr ⟨i,hc⟩) (hvalid i).2 (hvalid i).1
end Astra2.ClosedSixRingPhysicalLocalPartitionJoin

end
/- Exact own role source BenzenoidOriginalClosedSixRingLocalPartitionAndJoinCompactLiteralV2 864ae307016dad1aead886495404f3718ad878ee; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingPhysicalLocalPartitionJoinCompact
open Astra2.BenzenoidPhysicalModelNarrow Matrix
open scoped Matrix BigOperators SimpleGraph
def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let C:=ℤ×ℤ
  let f:=cellsOf
  let G (H:Finset C):=
    let P (W:V→V→ℝ)(r:V→ℝ):=∀ a b s,f (a,b,s)⊆H→let U (u:V):=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):=Matrix.diagonal (fun i:verts H=>(((r i.val)^2:ℝ):ℂ))+(Complex.I*(t:ℂ))•(Matrix.of fun i j:verts H=>(W i.val j.val:ℂ)*hamiltonian H θ i j)
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W Y:V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,Y v u=Y u v)→(∀ u v,0 ≤ W u v)→(∀ u v,W u v ≤ Y u v)→∀(r q:V→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ q u)→P W r→P Y q→∀ t:ℝ,0<t→‖(M θ W r t).det‖ ≤ ‖(M 0 Y q t).det‖
  let M (v:Fin 19→ℝ)(θ:Fin 7→ℝ):=
    let I:=Complex.I;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;
    Matrix.fromBlocks !![1,x,0,0,0,y 0 (-1);x,1,x,0,0,0;0,x,1,x,0,0;0,0,x,1,x,0;0,0,0,x,1,x;y 0 1,0,0,0,x,1] (x•1) (x•1) !![1+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),1+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),1+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),1+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),1+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),1+d 14+d 16]
  (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→ v i ≤ 1)→(M v φ).det.re ≤ (M v 0).det.re)→
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  let o (a b:ℤ):Fin 7→C:= ![(a+1,b+1),(a,b+1),(a,b+2),(a+1,b+2),(a+2,b+1),(a+2,b),(a+1,b)]
  ∀ H:Finset C,IsBenzenoid H→∀ a b:ℤ,((∀ u∈R a b,f u⊆H)∧∀ u∈R a b,∀ z:V,f z⊆H→z∉R a b→(f u∩f z).card ≤ 1)→
    ∀ p:Fin 7→Finset C,(∀ i,o a b i∈p i)→ (∀ c,c∈H↔∃ i,c∈p i)→(∀ i j,i≠j→Disjoint (p i) (p j))→ (∀ i j,i≠j→∀ u∈p i,∀ v∈p j,cellGraph.Adj u v → u=o a b i∧v=o a b j)→ (∀ i,IsBenzenoid (p i))→(∀ i,G (p i))→G H

theorem exact_compact_literal_equiv : H2=Astra2.ClosedSixRingPhysicalLocalPartitionJoin.H2 := by rfl

theorem actual_compact_original_local_ring_of_rooted_partition_join
    (h1:Astra2.ClosedSixRingPhysicalLocalPartitionJoin.H1)(h2:H2) :
    Astra2.ClosedSixRingPhysicalNoTopDefs.H2 := by
  rw [exact_compact_literal_equiv] at h2
  exact Astra2.ClosedSixRingPhysicalLocalPartitionJoin.original_local_ring_of_rooted_partition_join h1 h2
end Astra2.ClosedSixRingPhysicalLocalPartitionJoinCompact

end
/- Exact own role source BenzenoidOriginalClosedSixRingPhysicalWeightedSplitInterfaceV2 5d300b4b171eb3c746fc6725ea6acc37d9f6a209; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingPhysicalWeightedSplit
open Astra2.BenzenoidPhysicalModelNarrow Matrix
open scoped Matrix BigOperators
def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0 ≤ W u v)→(∀ u v,W u v ≤ W' u v)→∀(r r':V→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖ ≤ ‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let K (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card ≤ 1
  let E (H:Finset C):Prop:=∀ u v w z p,f H u→f H v→f H w→f H z→f H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→K H ({u,v,w,z,p}:Finset V)
  ∀ H:Finset C,IsBenzenoid H→E H→G H

def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0 ≤ W u v)→(∀ u v,W u v ≤ W' u v)→∀(r r':V→ℝ),(∀ u,1 ≤ r u)→(∀ u,r u ≤ r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖ ≤ ‖(M 0 W' r' t).det‖
  let M (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6⊕Fin 6) (Fin 6⊕Fin 6) ℂ:=
    let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;
    Matrix.fromBlocks !![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C] (x•1) (x•1)
    !![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16]
  (∀ (v:Fin 19→ℝ) (φ:Fin 7→ℝ),(∀ i,0 ≤ v i)→(∀ p∈([(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]:List (Fin 19×Fin 19)),(v p.2)^2 ≤ v p.1)→(∀ i,i≠0→v i ≤ 1)→(M v φ).det.re ≤ (M v 0).det.re)→
  let R (a b:ℤ):Finset V:={(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,((∀ u∈R a b,cellsOf u⊆H)∧∀ u∈R a b,∀ z:V,cellsOf z⊆H→z∉R a b→(cellsOf u∩cellsOf z).card ≤ 1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
end Astra2.ClosedSixRingPhysicalWeightedSplit

end
/- Exact own role source BenzenoidOriginalClosedSixRingSchurLiteralMatrixDataV1 8264549c7bd31297b36856b0829a00293d5d9c6b; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingSchurLiteral
open Matrix
noncomputable def A6 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1);x,C,x,0,0,0;0,x,C,x,0,0;0,0,x,C,x,0;0,0,0,x,C,x;y 0 1,0,0,0,x,C])
noncomputable def D6 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6) (Fin 6) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])
noncomputable def M12 (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])
end Astra2.ClosedSixRingSchurLiteral

end
/- Exact own role source BenzenoidOriginalClosedSixRingSchurLiteralBlockTopLeftV2 630a177864c4128a9d14c8b100770e1a5eeeefe6; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingSchurLiteral
open Matrix
theorem blockTopLeft (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(i j:Fin 6):
    M12 v θ ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inl i)) ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inl j))=A6 v θ i j := by
  fin_cases i <;> fin_cases j <;> simp [M12,A6,D6,Matrix.smul_apply,Matrix.one_apply,finSumFinEquiv]
end Astra2.ClosedSixRingSchurLiteral

end
/- Exact own role source BenzenoidOriginalClosedSixRingSchurLiteralBlockTopRightV2 fed408d01bb2227bd694a42a2584e1bbf81f372e; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingSchurLiteral
open Matrix
theorem blockTopRight (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(i j:Fin 6):
    M12 v θ ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inl i)) ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inr j))=((Complex.I*(v 0:ℂ))•(1:Matrix (Fin 6) (Fin 6) ℂ)) i j := by
  fin_cases i <;> fin_cases j <;> simp [M12,A6,D6,Matrix.smul_apply,Matrix.one_apply,finSumFinEquiv]
end Astra2.ClosedSixRingSchurLiteral

end
/- Exact own role source BenzenoidOriginalClosedSixRingSchurLiteralBlockBottomLeftV2 8262b180df9607d80c0559e1f8c52ecea6ca2d62; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingSchurLiteral
open Matrix
theorem blockBottomLeft (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(i j:Fin 6):
    M12 v θ ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inr i)) ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inl j))=((Complex.I*(v 0:ℂ))•(1:Matrix (Fin 6) (Fin 6) ℂ)) i j := by
  fin_cases i <;> fin_cases j <;> simp [M12,A6,D6,Matrix.smul_apply,Matrix.one_apply,finSumFinEquiv]
end Astra2.ClosedSixRingSchurLiteral

end
/- Exact own role source BenzenoidOriginalClosedSixRingSchurLiteralBlockBottomRightV2 0ec4deff9df8d0f7f7a2dc2c01e926085cdc2b01; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingSchurLiteral
open Matrix
theorem blockBottomRight (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(i j:Fin 6):
    M12 v θ ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inr i)) ((finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (Sum.inr j))=D6 v θ i j := by
  fin_cases i <;> fin_cases j <;> simp [M12,A6,D6,Matrix.smul_apply,Matrix.one_apply,finSumFinEquiv]
end Astra2.ClosedSixRingSchurLiteral

end
/- Exact own role source BenzenoidOriginalClosedSixRingSchurLiteralBlockAssemblyV3 f74e6f8562e2a3fd58eeec7ec585e97b28e3ae80; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingSchurLiteral
open Matrix
theorem literalBlocks (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
    (M12 v θ).submatrix (finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12) (finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12)=
      Matrix.fromBlocks (A6 v θ) ((Complex.I*(v 0:ℂ))•(1:Matrix (Fin 6) (Fin 6) ℂ))
        ((Complex.I*(v 0:ℂ))•(1:Matrix (Fin 6) (Fin 6) ℂ)) (D6 v θ) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact blockTopLeft v θ i j
  · exact blockTopRight v θ i j
  · exact blockBottomLeft v θ i j
  · exact blockBottomRight v θ i j
end Astra2.ClosedSixRingSchurLiteral

end
/- Exact own role source BenzenoidOriginalClosedSixRingBlockScalarLiteralOnlyV1 f2571b06d01640637e9280f348f84057ebf95b5a; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingPhysicalWeightedSplit
open Astra2.ClosedSixRingSchurLiteral Matrix
noncomputable def blockMatrix (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 6⊕Fin 6) (Fin 6⊕Fin 6) ℂ :=
  Matrix.fromBlocks (A6 v θ) ((Complex.I*(v 0:ℂ))•1) ((Complex.I*(v 0:ℂ))•1) (D6 v θ)
theorem blockMatrix_det_eq (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    (blockMatrix v φ).det=(M12 v φ).det := by
  rw [←Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin 6⊕Fin 6 ≃ Fin 12),literalBlocks]
  rfl
end Astra2.ClosedSixRingPhysicalWeightedSplit

end
/- Exact own role source BenzenoidOriginalClosedSixRingWeightedLiteralDataV2 867512e48b8ea319f65a08ade7da7b76b2cf0df5; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingPhysicalWeightedSplit
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix BigOperators
open Matrix

abbrev V := ℤ×ℤ×Bool
abbrev C := ℤ×ℤ

def terminal (a b : ℤ) (s : Bool) : Fin 3→V :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]
def unload (W : V→V→ℝ) (r : V→ℝ) (u : V) : Prop :=
  r u=1 ∧ ∀ v,W u v=1 ∧ W v u=1
def isProtected (H : Finset C) (W : V→V→ℝ) (r : V→ℝ) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H → unload W r (a,b,s) ∧ ∀ k,unload W r (terminal a b s k)
noncomputable def loaded (H : Finset C) (θ : V→V→ℝ) (W : V→V→ℝ) (r : V→ℝ) (t : ℝ) :
    Matrix (verts H) (verts H) ℂ :=
  let d : Matrix (verts H) (verts H) ℂ := Matrix.diagonal (fun i => ((r i.val)^2:ℝ))
  let A : Matrix (verts H) (verts H) ℂ := fun i j => (W i.val j.val:ℂ)*hamiltonian H θ i j
  d + (Complex.I*(t:ℂ)) • A
def good (H : Finset C) : Prop :=
  ∀ (θ : V→V→ℝ),(∀ u v,θ v u= -θ u v)→
  ∀ (W W' : V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→
    (∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→
  ∀ (r r' : V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→
    isProtected H W r→isProtected H W' r'→∀ t:ℝ,0<t→
    ‖(loaded H θ W r t).det‖≤‖(loaded H (fun _ _=>0) W' r' t).det‖
end Astra2.ClosedSixRingPhysicalWeightedSplit

end
/- Exact own role source BenzenoidOneInteriorSchurV1 b2a281347dca364a8a13cb8b9d76601bcdfb7f3b; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

open scoped Matrix ComplexOrder

/-- Exact general block determinant with the actual nonsingular inverse. -/
theorem det_sector_schur {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (D : Matrix m m ℂ)
    (B : Matrix m n ℂ) (C : Matrix n m ℂ) (A : Matrix n n ℂ)
    (hD : IsUnit D) :
    (Matrix.fromBlocks D B C A).det = D.det * (A - C*D⁻¹*B).det := by
  letI : Invertible D := hD.invertible
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]

/-- The actual lower-right inverse block of a unit-diagonal bipartite block matrix. -/
theorem inverse_opposite_block {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (h : IsUnit (1-C*B : Matrix n n ℂ)) (i j : n) :
    ((Matrix.fromBlocks (1 : Matrix m m ℂ) B C (1 : Matrix n n ℂ))⁻¹)
        (Sum.inr i) (Sum.inr j) = ((1-C*B : Matrix n n ℂ)⁻¹) i j := by
  letI : Invertible (1 : Matrix m m ℂ) := invertibleOne
  letI : Invertible (1-C*(⅟(1 : Matrix m m ℂ))*B : Matrix n n ℂ) :=
    (show IsUnit (1-C*(⅟(1 : Matrix m m ℂ))*B : Matrix n n ℂ) by simpa using h).invertible
  letI := Matrix.fromBlocks₁₁Invertible (1 : Matrix m m ℂ) B C (1 : Matrix n n ℂ)
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
  simp [Matrix.invOf_eq_nonsing_inv]

/-- The Schur complement of I+i t times the physical bipartite adjacency. -/
lemma bipartite_schur_eq_gram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (t : ℝ) :
    (1-(Complex.I*(t:ℂ)) • Cᴴ * ((Complex.I*(t:ℂ)) • C) : Matrix n n ℂ) =
    1+t^2 • (Cᴴ*C) := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : (Complex.I*(t:ℂ))*(Complex.I*(t:ℂ)) = -((t^2:ℝ):ℂ) := by
    push_cast
    calc
      _ = Complex.I^2*(t:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [h,neg_smul,sub_neg_eq_add]
  rfl

theorem actual_internal_inverse_block {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (C : Matrix m n ℂ) (t : ℝ) (i j : n) :
    ((Matrix.fromBlocks (1 : Matrix m m ℂ) ((Complex.I*(t:ℂ)) • C)
        ((Complex.I*(t:ℂ)) • Cᴴ) (1 : Matrix n n ℂ))⁻¹)
      (Sum.inr i) (Sum.inr j) =
    ((1+t^2 • (Cᴴ*C) : Matrix n n ℂ)⁻¹) i j := by
  have hS := bipartite_schur_eq_gram C t
  have hp : (t^2 • (Cᴴ*C)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self C).smul (sq_nonneg t)
  have he : (1+t^2 • (Cᴴ*C) : Matrix n n ℂ).PosDef :=
    Matrix.PosDef.one.add_posSemidef hp
  have hu : IsUnit (1-(Complex.I*(t:ℂ)) • Cᴴ * ((Complex.I*(t:ℂ)) • C) : Matrix n n ℂ) := hS ▸ he.isUnit
  rw [inverse_opposite_block _ _ hu, hS]


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorContractionV1 9a6ce2d6e3a59a06dc5ab811dbb831eb786fed0a; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

open scoped ComplexOrder Matrix

lemma scalar_contraction_bound (a c b : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (ha1 : a ≤ 1) (hc1 : c ≤ 1)
    (hbc : b^2 ≤ a*c) (hcomp : b^2 ≤ (1-a)*(1-c)) :
    b ≤ 1/2 ∧ b^2 ≤ a ∧ b^2 ≤ c := by
  have hs : b^2 ≤ (1/2:ℝ)^2 := by
    by_cases h : a+c ≤ 1
    · have h' := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 1+a+c)
      nlinarith only [hbc,h',sq_nonneg (a-c)]
    · have hsum : (1-a)+(1-c) ≤ 1 := by linarith
      have h' := mul_nonneg (sub_nonneg.mpr hsum) (by linarith : 0 ≤ 1+(1-a)+(1-c))
      nlinarith only [hcomp,h',sq_nonneg ((1-a)-(1-c))]
  have hh : b ≤ 1/2 := by
    by_contra hn
    have hpos : 0 < (b-1/2)*(b+1/2) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hs,hpos]
  exact ⟨hh,hbc.trans (by simpa using mul_le_mul_of_nonneg_left hc1 ha),
    hbc.trans (by simpa using mul_le_mul_of_nonneg_right ha1 hc)⟩

lemma psd_two_offdiag_bound (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) :
    ‖A 0 1‖^2 ≤ (A 0 0).re * (A 1 1).re := by
  have h0 := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 0 0)).2
  have h1 := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 1 1)).2
  change (A 0 0).im = 0 at h0
  change (A 1 1).im = 0 at h1
  have hd : 0 ≤ A.det.re := (RCLike.nonneg_iff.mp hA.det_nonneg).1
  rw [Matrix.det_fin_two, ← hA.isHermitian.apply 1 0] at hd
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im,h0,h1,mul_zero,sub_zero] at hd
  have hn : ‖A 0 1‖^2 = (A 0 1).re^2 + (A 0 1).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  nlinarith only [hd,hn]

/-- Every positive contraction on two coordinates has effective off-diagonal
    modulus at most one half, and the two diagonal Cauchy bounds. -/
theorem psd_contraction_two (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.PosSemidef) (hB : (1-A).PosSemidef) :
    ‖A 0 1‖ ≤ 1/2 ∧ ‖A 0 1‖^2 ≤ (A 0 0).re ∧
      ‖A 0 1‖^2 ≤ (A 1 1).re := by
  have ha : 0 ≤ (A 0 0).re := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 0 0)).1
  have hc : 0 ≤ (A 1 1).re := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 1 1)).1
  have ha' : 0 ≤ ((1-A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re :=
    (RCLike.nonneg_iff.mp (hB.diag_nonneg : 0 ≤ (1-A) 0 0)).1
  have hc' : 0 ≤ ((1-A : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re :=
    (RCLike.nonneg_iff.mp (hB.diag_nonneg : 0 ≤ (1-A) 1 1)).1
  have ha1 : (A 0 0).re ≤ 1 := by simpa [Matrix.sub_apply,Matrix.one_apply] using ha'
  have hc1 : (A 1 1).re ≤ 1 := by simpa [Matrix.sub_apply,Matrix.one_apply] using hc'
  have hcomp := psd_two_offdiag_bound (1-A) hB
  have hcomp' : ‖A 0 1‖^2 ≤ (1-(A 0 0).re)*(1-(A 1 1).re) := by
    simpa [Matrix.sub_apply,Matrix.one_apply] using hcomp
  exact scalar_contraction_bound _ _ _ ha hc (norm_nonneg _) ha1 hc1
    (psd_two_offdiag_bound A hA) hcomp'


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorGramContractionV3 72ff63c45625fdb82badb11b685a646c166f8b7f; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

open scoped ComplexOrder Matrix

/-- The opposite-colour block of the internal inverse, expressed as a Gram
    resolvent, is positive and bounded above by the identity. -/
theorem gram_inverse_contraction {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ((1+x • (Cᴴ * C) : Matrix n n ℂ)⁻¹).PosSemidef ∧
    (1-(1+x • (Cᴴ * C) : Matrix n n ℂ)⁻¹).PosSemidef := by
  let X : Matrix n n ℂ := x • (Cᴴ*C)
  let G : Matrix n n ℂ := 1+X
  have hX : X.PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self C).smul hx
  have hG : G.PosDef := Matrix.PosDef.one.add_posSemidef hX
  have hGi : G⁻¹.PosSemidef := hG.inv.posSemidef
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hGG := Matrix.mul_nonsing_inv G hdet
  have hG'G := Matrix.nonsing_inv_mul G hdet
  have hX2 : (X*X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  have hQ : (X+X*X).PosSemidef := hX.add hX2
  have hc := hQ.conjTranspose_mul_mul_same G⁻¹
  rw [hGi.isHermitian.eq] at hc
  have hform : X+X*X=G*G-G := by
    unfold G
    noncomm_ring
  have he : G⁻¹*(X+X*X)*G⁻¹=1-G⁻¹ := by
    rw [hform,mul_sub,sub_mul,←mul_assoc G⁻¹ G G,hG'G,one_mul,hGG,one_mul]
  rw [he] at hc
  exact ⟨hGi,hc⟩

theorem general_contraction_offdiag {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (hP : P.PosSemidef) (hQ : (1-P).PosSemidef)
    (u v : n) (huv : u≠v) :
    ‖P u v‖ ≤ 1/2 ∧ ‖P u v‖^2 ≤ (P u u).re ∧
      ‖P u v‖^2 ≤ (P v v).re := by
  let e : Fin 2 → n := ![u,v]
  have hP' : (P.submatrix e e).PosSemidef := hP.submatrix e
  have hQ' : (1-P.submatrix e e).PosSemidef := by
    have hh := hQ.submatrix e
    convert hh using 1
    ext i j
    simp only [Matrix.sub_apply,Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,e,huv,huv.symm]
  simpa [Matrix.submatrix_apply,e] using
    psd_contraction_two (P.submatrix e e) hP' hQ'


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorBipartiteV3 d39b92e8d8a4bd2cc86636e93c8a59896abe466c; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

lemma reindex_inverse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (e : n ≃ m) (hA : IsUnit A) :
    (A.submatrix e e)⁻¹=A⁻¹.submatrix e e := by
  let B := A.submatrix e e
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdet' : IsUnit B.det := by
    unfold B
    rw [Matrix.det_submatrix_equiv_self]
    exact hdet
  have he : B*(A⁻¹.submatrix e e)=1 := by
    unfold B
    rw [Matrix.submatrix_mul_equiv,Matrix.mul_nonsing_inv _ hdet,Matrix.submatrix_one_equiv e]
  calc
    B⁻¹=B⁻¹*1 := by simp
    _=B⁻¹*(B*(A⁻¹.submatrix e e)) := by rw [he]
    _=A⁻¹.submatrix e e := Matrix.nonsing_inv_mul_cancel_left _ _ hdet'

def splitColor {ι : Type*} (color : ι → Bool) (s : Bool) :=
  Equiv.sumCompl (fun i=>color i≠s)

noncomputable def bipartiteBlock {ι : Type*} (color : ι → Bool) (s : Bool)
    (A : Matrix ι ι ℂ) :
    Matrix {i // color i≠s} {i // ¬color i≠s} ℂ := fun i j=>A i.val j.val

theorem bipartite_reindex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) :
    (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).submatrix
      (splitColor color s) (splitColor color s) =
      Matrix.fromBlocks (1 : Matrix {i // color i≠s} {i // color i≠s} ℂ)
        ((Complex.I*(t:ℂ)) • bipartiteBlock color s A)
        ((Complex.I*(t:ℂ)) • (bipartiteBlock color s A)ᴴ)
        (1 : Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ) := by
  classical
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · have hc : color i.val=color j.val := by
      have hi := i.property
      have hj := j.property
      cases h₁ : color i.val <;> cases h₂ : color j.val <;> cases s <;> simp_all
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,hz _ _ hc,Subtype.ext_iff]
  · have hn : i.val≠j.val := by intro e; exact i.property (e.symm ▸ not_not.mp j.property)
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,bipartiteBlock,hn]
  · have hn : i.val≠j.val := by intro e; exact j.property (e ▸ not_not.mp i.property)
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,bipartiteBlock,Matrix.conjTranspose_apply,hn]
    exact Or.inl (hA.apply i.val j.val).symm
  · have hc : color i.val=color j.val :=
      (not_not.mp i.property).trans (not_not.mp j.property).symm
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,hz _ _ hc,Subtype.ext_iff]

theorem bipartite_det_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) :
    0 < (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).det := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  let C := bipartiteBlock color s A
  have hh : D.det=(1+t^2 • (Cᴴ*C) : Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ).det := by
    rw [←Matrix.det_submatrix_equiv_self (splitColor color s) D]
    change (D.submatrix (splitColor color s) (splitColor color s)).det=_
    rw [show D.submatrix (splitColor color s) (splitColor color s)=_ from bipartite_reindex A color s hA hz t]
    rw [det_sector_schur _ _ _ _ isUnit_one,Matrix.det_one,one_mul,inv_one,Matrix.mul_one,bipartite_schur_eq_gram]
  rw [show (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).det=D.det from rfl,hh]
  exact (Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self C).smul (sq_nonneg t))).det_pos

theorem bipartite_same_color_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (u v : {i // ¬color i≠s}) :
    ((1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ)⁻¹) u.val v.val =
    ((1+t^2 • ((bipartiteBlock color s A)ᴴ*bipartiteBlock color s A) :
      Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ)⁻¹) u v := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr
    (isUnit_iff_ne_zero.mpr (ne_of_gt (bipartite_det_positive A color s hA hz t)))
  have he : D⁻¹ u.val v.val =
      (D.submatrix (splitColor color s) (splitColor color s))⁻¹ (Sum.inr u) (Sum.inr v) := by
    rw [reindex_inverse D _ hD]
    rfl
  change D⁻¹ u.val v.val=_
  rw [he,show D.submatrix (splitColor color s) (splitColor color s)=_ from bipartite_reindex A color s hA hz t]
  exact actual_internal_inverse_block _ _ _ _


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidWeightedBipartiteNormalizeV2 4fd074bc57a966cc497f5fb607037715bdb2942b; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Positive diagonal weights introduced by eliminating an attached physical
component can be normalized by a real diagonal congruence. -/
noncomputable def fluxScale {ι : Type*} [DecidableEq ι] (r : ι → ℝ) :
    Matrix ι ι ℂ := Matrix.diagonal (fun i=>(r i:ℂ))

noncomputable def fluxNormalize {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ) :
    Matrix ι ι ℂ := fun i j=>((r i:ℂ)⁻¹)*A i j*((r j:ℂ)⁻¹)

noncomputable def weightedShift {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ι → ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i=>((r i^2:ℝ):ℂ))+(Complex.I*(t:ℂ)) • A

lemma fluxNormalize_hermitian {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ)
    (hA : A.IsHermitian) : (fluxNormalize A r).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,fluxNormalize,star_mul,star_inv₀,Complex.star_def,Complex.conj_ofReal]
  rw [← Complex.star_def,hA.apply i j]
  ring

lemma fluxNormalize_same_color {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ)
    (color : ι → Bool) (hz : ∀ i j,color i=color j→A i j=0) :
    ∀ i j,color i=color j→fluxNormalize A r i j=0 := by
  intro i j h
  simp [fluxNormalize,hz i j h]

lemma fluxScale_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (hr : ∀ i, r i≠0) :
    fluxScale r*fluxScale (fun i=>(r i)⁻¹)=1 ∧
    fluxScale (fun i=>(r i)⁻¹)*fluxScale r=1 := by
  constructor <;> ext i j <;> by_cases he : i=j <;> simp [fluxScale,Matrix.diagonal_mul,Matrix.one_apply, he,hr i,hr j]

theorem weightedShift_normalize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,r i≠0) (t : ℝ) :
    weightedShift A r t=fluxScale r*(1+(Complex.I*(t:ℂ)) • fluxNormalize A r)*fluxScale r := by
  ext i j
  simp only [weightedShift,fluxScale,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.add_apply,Matrix.smul_apply,fluxNormalize,Matrix.one_apply,Matrix.diagonal_apply]
  have hi : (r i:ℂ)≠0 := by exact_mod_cast hr i
  have hj : (r j:ℂ)≠0 := by exact_mod_cast hr j
  have hi' : (r i:ℂ)*(r i:ℂ)⁻¹=1 := mul_inv_cancel₀ hi
  have hj' : (r j:ℂ)*(r j:ℂ)⁻¹=1 := mul_inv_cancel₀ hj
  by_cases h : i=j
  · subst j
    simp only [if_pos rfl]
    push_cast
    calc
      _ = (r i:ℂ)^2+Complex.I*(t:ℂ)*A i i := rfl
      _ = (r i:ℂ)^2+Complex.I*(t:ℂ)*A i i*((r i:ℂ)*(r i:ℂ)⁻¹)^2 := by rw [hi']; ring
      _ = _ := by ring
  · simp only [if_neg h,zero_add]
    calc
      _ = Complex.I*(t:ℂ)*A i j*((r i:ℂ)*(r i:ℂ)⁻¹)*((r j:ℂ)*(r j:ℂ)⁻¹) := by rw [hi',hj'];ring
      _ = _ := by ring

theorem weightedShift_det_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) :
    0<(weightedShift A r t).det := by
  have hp := bipartite_det_positive (fluxNormalize A r) color s
    (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t
  have hL : 0<(fluxScale r).det := by
    unfold fluxScale
    rw [Matrix.det_diagonal,←Complex.ofReal_prod]
    exact_mod_cast Finset.prod_pos (fun i _=>hr i)
  rw [weightedShift_normalize A r (fun i=>ne_of_gt (hr i)) t,Matrix.det_mul,Matrix.det_mul]
  exact mul_pos (mul_pos hL hp) hL

theorem weightedShift_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) :
    (weightedShift A r t)⁻¹=fluxScale (fun i=>(r i)⁻¹)*
      (1+(Complex.I*(t:ℂ)) • fluxNormalize A r)⁻¹*fluxScale (fun i=>(r i)⁻¹) := by
  let L := fluxScale r
  let J := fluxScale (fun i=>(r i)⁻¹)
  let N := (1+(Complex.I*(t:ℂ)) • fluxNormalize A r : Matrix ι ι ℂ)
  have hn : IsUnit N.det := isUnit_iff_ne_zero.mpr (ne_of_gt
    (bipartite_det_positive (fluxNormalize A r) color s (fluxNormalize_hermitian A r hA)
      (fluxNormalize_same_color A r color hz) t))
  have hd : IsUnit (weightedShift A r t).det := isUnit_iff_ne_zero.mpr (ne_of_gt
    (weightedShift_det_positive A r hr color s hA hz t))
  have hm : weightedShift A r t=L*N*L :=
    weightedShift_normalize A r (fun i=>ne_of_gt (hr i)) t
  have hlj : L*J=1 := (fluxScale_cancel r (fun i=>ne_of_gt (hr i))).1
  have hnn : N*N⁻¹=1 := Matrix.mul_nonsing_inv N hn
  have hright : weightedShift A r t*(J*N⁻¹*J)=1 := by
    rw [hm]
    calc
      _=L*(N*(L*J)*N⁻¹)*J := by noncomm_ring
      _=1 := by rw [hlj,mul_one,hnn,mul_one,hlj]
  calc
    _=(weightedShift A r t)⁻¹*1 := by simp
    _=(weightedShift A r t)⁻¹*(weightedShift A r t*(J*N⁻¹*J)) := by rw [hright]
    _=_ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidFiveLaurentNarrowV1 0d82eec0949161285efe6a1df043321b2c94c6da; mathematical declarations retained. -/
section

/-! Sparse determinant engine adapted to five phase coordinates from @yhay81,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

abbrev Exp5 := ℤ × ℤ × ℤ × ℤ × ℤ
abbrev LPoly := List (ℤ × Exp5)
abbrev UPoly := List (ℕ × LPoly)

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp5)
  deriving DecidableEq

def dotVec (v : Exp5) (φ : Fin 5 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2.1 : ℝ) * φ 3 + (v.2.2.2.2 : ℝ) * φ 4

def addVec (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

def negVec (a : Exp5) : Exp5 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2)

def ltVec (a b : Exp5) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 != b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1
  else a.2.2.2.2 < b.2.2.2.2

def insertLP (c : ℤ) (v : Exp5) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

def addLP (p q : LPoly) : LPoly :=
  p.foldl (fun acc x => insertLP x.1 x.2 acc) q

def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

def addUP (p q : UPoly) : UPoly :=
  p.foldl (fun acc x => insertUP x.1 x.2 acc) q

def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

noncomputable def evalLP (φ : Fin 5 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

noncomputable def evalUP (φ : Fin 5 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

noncomputable def evalEntryOff (φ : Fin 5 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

noncomputable def evalEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma dotVec_add (a b : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

lemma dotVec_neg (a : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

lemma dotVec_zero (φ : Fin 5 → ℝ) : dotVec (0, 0, 0, 0, 0) φ = 0 := by
  simp [dotVec]

lemma evalLP_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

lemma evalLP_addLP (φ : Fin 5 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q := by
  unfold addLP
  induction p generalizing q with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalLP_insertLP, evalLP]
    ring

lemma evalUP_insertUP (φ : Fin 5 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

lemma evalUP_addUP (φ : Fin 5 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q := by
  unfold addUP
  induction p generalizing q with
  | nil => simp [evalUP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalUP_insertUP, evalUP]
    ring

lemma evalLP_neg (φ : Fin 5 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

lemma evalUP_negUP (φ : Fin 5 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

lemma evalLP_shiftScale (φ : Fin 5 → ℝ) (sc : ℤ) (e : Exp5) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

lemma evalUP_shiftScaleUP (φ : Fin 5 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0, 0, 0, 0, 0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

lemma evalUP_mulEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0, 0, 0, 0, 0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows

lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 5 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

noncomputable def evalLPR (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

noncomputable def evalUPR (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

lemma evalLP_re (φ : Fin 5 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma evalUP_re (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

lemma evalUPR_le_of_rows (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)


end Astra2.BenzenoidFive

end
/- Exact own role source BenzenoidFiveToolsNarrowV2 d30e7f164c68087fe8ec714413999a0b65ec6b89; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidFive

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]



def zeroVec : Exp5 := (0,0,0,0,0)

noncomputable def gap (φ : Fin 5 → ℝ) (v : Exp5) : ℝ :=
  1 - Real.cos (dotVec v φ)

lemma gap_nonneg (φ : Fin 5 → ℝ) (v : Exp5) : 0 ≤ gap φ v :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma gap_zero (φ : Fin 5 → ℝ) : gap φ zeroVec = 0 := by
  simp [gap,zeroVec,dotVec_zero]

lemma gap_neg (φ : Fin 5 → ℝ) (v : Exp5) : gap φ (negVec v) = gap φ v := by
  simp [gap,dotVec_neg,Real.cos_neg]

lemma gap_add (φ : Fin 5 → ℝ) (a b : Exp5) :
    gap φ (addVec a b) ≤ 2*gap φ a + 2*gap φ b := by
  simpa [gap,dotVec_add] using one_sub_cos_add_le_narrow (dotVec a φ) (dotVec b φ)

noncomputable def evalGap (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c,v)::tl => (c:ℝ)*gap φ v + evalGap φ tl

lemma evalGap_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalGap φ (insertLP c v p) = (c:ℝ)*gap φ v + evalGap φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c=0
    · simp [hc,evalGap]
    · simp [hc,evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c',v'⟩
    unfold insertLP
    by_cases hv : v=v'
    · subst hv
      by_cases hs : c+c'=0
      · simp [hs,evalGap]
        have H : (c:ℝ)+(c':ℝ)=0 := by exact_mod_cast hs
        linear_combination -H * gap φ v
      · simp [hs,evalGap];push_cast;ring
    · by_cases hlt : ltVec v v'=true
      · by_cases hc : c=0
        · simp [hv,hlt,hc,evalGap]
        · simp [hv,hlt,hc,evalGap]
      · simp [hv,hlt,evalGap,ih];ring

def gapCanon (v : Exp5) : Exp5 :=
  if ltVec v zeroVec then negVec v else v

lemma gapCanon_eq (φ : Fin 5 → ℝ) (v : Exp5) :
    gap φ (gapCanon v)=gap φ v := by
  unfold gapCanon
  split_ifs
  · exact gap_neg _ _
  · rfl

def normGapLP : LPoly → LPoly
  | [] => []
  | (c,v)::tl =>
    if v=zeroVec then normGapLP tl else insertLP c (gapCanon v) (normGapLP tl)

lemma evalGap_norm (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ (normGapLP p)=evalGap φ p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    by_cases hv : v=zeroVec
    · simp [normGapLP,hv,evalGap,gap_zero,ih]
    · simp [normGapLP,hv,evalGap_insertLP,gapCanon_eq,evalGap,ih]

lemma evalGap_eq (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ p=evalLPR (fun _ => 0) p-evalLPR φ p := by
  induction p with
  | nil => simp [evalGap,evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp [evalGap,evalLPR,gap,dotVec,ih]
    ring

abbrev CompList := List (ℕ × Exp5 × Exp5)
abbrev Residual := List (ℕ × Exp5)
abbrev CertRow := CompList × Residual

def compLP : CompList → Residual → LPoly
  | [], R => R.map fun (c,v) => ((c:ℤ),v)
  | (c,a,b)::cs, R =>
    (2*(c:ℤ),a)::(2*(c:ℤ),b)::(-(c:ℤ),addVec a b)::compLP cs R

lemma evalGap_residual (φ : Fin 5 → ℝ) (R : Residual) :
    0 ≤ evalGap φ (R.map fun (c,v) => ((c:ℤ),v)) := by
  induction R with
  | nil => simp [evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp only [List.map_cons,evalGap,Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _ _)) ih

lemma compLP_nonneg (φ : Fin 5 → ℝ) (C : CompList) (R : Residual) :
    0 ≤ evalGap φ (compLP C R) := by
  induction C with
  | nil => exact evalGap_residual φ R
  | cons hd tl ih =>
    rcases hd with ⟨c,a,b⟩
    simp only [compLP,evalGap,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast]
    have H := mul_le_mul_of_nonneg_left (gap_add φ a b) (Nat.cast_nonneg c : (0:ℝ)≤c)
    nlinarith [ih]

lemma evalLPR_le_cert (φ : Fin 5 → ℝ) (p : LPoly) (C : CertRow)
    (h : normGapLP p=normGapLP (compLP C.1 C.2)) :
    evalLPR φ p ≤ evalLPR (fun _=>0) p := by
  have H := congrArg (evalGap φ) h
  rw [evalGap_norm,evalGap_norm] at H
  have G := compLP_nonneg φ C.1 C.2
  rw [← H,evalGap_eq] at G
  linarith

def normUP (p : UPoly) : List LPoly := p.map fun r => normGapLP r.2

def normCert (C : List CertRow) : List LPoly :=
  C.map fun r => normGapLP (compLP r.1 r.2)

lemma evalUPR_le_cert (φ : Fin 5 → ℝ) (p : UPoly) (C : List CertRow) (x : ℝ) (hx : 0≤x)
    (h : normUP p=normCert C) :
    evalUPR φ p x ≤ evalUPR (fun _=>0) p x := by
  induction p generalizing C with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    cases C with
    | nil => simp [normUP,normCert] at h
    | cons cd ct =>
      have H : normGapLP hd.2::normUP tl = normGapLP (compLP cd.1 cd.2)::normCert ct := h
      obtain ⟨hp, ht⟩ := List.cons.inj H
      simp only [evalUPR]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalLPR_le_cert φ hd.2 cd hp) (pow_nonneg hx _))
        (ih ct ht)

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable def phaseEntry (φ : Fin 5 → ℝ) (v : Exp5) : ℂ :=
  Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma phaseEntry_mul_star (φ : Fin 5 → ℝ) (v w : Exp5) :
    phaseEntry φ v * star (phaseEntry φ w) = phaseEntry φ (addVec v (negVec w)) := by
  simp only [phaseEntry,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp [dotVec_add,dotVec_neg]
  ring

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

noncomputable def codedB {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => if adj i j=true then phaseEntry φ (vec i j) else 0

lemma BBH_sum {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k =
      ∑ j ∈ common adj i k, phaseEntry φ (addVec (vec i j) (negVec (vec k j))) := by
  classical
  rw [Matrix.mul_apply,common,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [codedB,Matrix.conjTranspose_apply]
  by_cases hi : adj i j=true <;> by_cases hk : adj k j=true <;> simp [hi,hk]
  exact phaseEntry_mul_star φ (vec i j) (vec k j)

lemma BBH_eq {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (M : Fin m → Fin m → Entry)
    (hd : ∀ i, M i i=Entry.diag ((common adj i i).card : ℤ))
    (hoff : ∀ i k, i≠k →
      (common adj i k=∅ ∧ M i k=Entry.zero) ∨
      ∃ j : Fin n, common adj i k={j} ∧ M i k=Entry.off (addVec (vec i j) (negVec (vec k j))))
    (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k = evalEntryOff φ (M i k) := by
  rw [BBH_sum]
  by_cases h : i=k
  · subst k
    rw [hd]
    simp only [evalEntryOff]
    have E (j : Fin n) : phaseEntry φ (addVec (vec i j) (negVec (vec i j)))=1 := by
      simp only [phaseEntry,dotVec_add,dotVec_neg,add_neg_cancel,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    simp only [E,Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · rcases hoff i k h with ⟨he,hM⟩|⟨j,hj,hM⟩
    · simp [he,hM,evalEntryOff]
    · simp [hj,hM,evalEntryOff,phaseEntry]

end Astra2.BenzenoidFive

end
/- Exact own role source BenzenoidOneInteriorCoreV2 714d627505d2209aec600ace77cc12a74f4cebb2; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

open Astra2.BenzenoidFive

noncomputable def rgap (φ : ℝ) : ℝ := 1 - Real.cos φ

lemma rgap_nonneg (φ : ℝ) : 0 ≤ rgap φ := by
  exact sub_nonneg.mpr (Real.cos_le_one _)

lemma rgap_add (a b : ℝ) : rgap (a + b) ≤ 2 * rgap a + 2 * rgap b := by
  simpa [rgap] using one_sub_cos_add_le_narrow a b

noncomputable def coreDet
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) : ℝ :=
  d₁ * d₂ * d₃ -
    d₃ * (x^2 + b₁^2 - 2*x*b₁*Real.cos φ₁) -
    d₁ * (x^2 + b₂^2 - 2*x*b₂*Real.cos φ₂) -
    d₂ * (x^2 + b₃^2 - 2*x*b₃*Real.cos φ₃) +
  2 * (x^3 - x^2 * (b₁*Real.cos φ₁ + b₂*Real.cos φ₂ + b₃*Real.cos φ₃) +
    x * (b₁*b₂*Real.cos (φ₁+φ₂) + b₂*b₃*Real.cos (φ₂+φ₃) +
         b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)))

/-- Actual expanded three-sector determinant difference, with quantitative
    strict residuals of the inner one-vertex compensation. -/
lemma core_align_quantitative
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
      x*b₃*(d₂-x)*rgap φ₃) ≤
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 -
      coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  have hB : 0 ≤ b₁*b₂*b₃ := by positivity
  have h1 : 0 ≤ x*b₁*(d₃-x) - 2*b₁*b₂*b₃ - x*b₁ := by
    calc
      0 ≤ x*(d₃-x)*b₁ - (x+2*b₂*b₃)*b₁ :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcomp hb₁)
      _ = _ := by ring
  have h23 : 0 ≤ x*b₂*b₃ - 2*b₁*b₂*b₃ := by
    calc
      0 ≤ x*(b₂*b₃) - (2*b₁)*(b₂*b₃) :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hhalf (mul_nonneg hb₂ hb₃))
      _ = _ := by ring
  have ha := mul_nonneg h1 (rgap_nonneg φ₁)
  have hc := mul_nonneg h23 (rgap_nonneg (φ₂+φ₃))
  have hd := mul_nonneg (mul_nonneg (mul_nonneg hx hb₁) hb₂) (rgap_nonneg (φ₁+φ₂))
  have he := mul_nonneg (mul_nonneg (mul_nonneg hx hb₃) hb₁) (rgap_nonneg (φ₃+φ₁))
  have hf := mul_nonneg hB (sub_nonneg.mpr (rgap_add φ₁ (φ₂+φ₃)))
  let R := (x*b₁*(d₃-x)-2*b₁*b₂*b₃-x*b₁)*rgap φ₁ +
      (x*b₂*b₃-2*b₁*b₂*b₃)*rgap (φ₂+φ₃) +
      (x*b₁*b₂)*rgap (φ₁+φ₂) + (x*b₃*b₁)*rgap (φ₃+φ₁) +
      (b₁*b₂*b₃)*(2*rgap φ₁+2*rgap (φ₂+φ₃)-rgap (φ₁+(φ₂+φ₃)))
  have hR : 0 ≤ R := add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hc) hd) he) hf
  calc
    _ ≤ 2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
        x*b₃*(d₂-x)*rgap φ₃) + 2*R :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hR)
    _ = _ := by
      unfold R coreDet rgap
      simp only [add_zero, Real.cos_zero]
      ring

/-- Actual real three-terminal Schur determinant after effective alignment. -/
lemma core_glue_det
    (x da db dc p q u v b : ℝ) :
    Matrix.det (!![da+u,x-b,p; x-b,db+v,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ) =
     Matrix.det (!![da,x,p; x,db,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ)
       + (db*dc-q^2)*u + (da*dc-p^2)*v + dc*(u*v-b^2) + 2*(x*dc-p*q)*b := by
  simp [Matrix.det_fin_three]
  ring

lemma core_glue_nonnegative_coefficient
    (x dc p q : ℝ) (hx : 0 ≤ x) (hd : x ≤ dc)
    (hp : 0 ≤ p) (hpp : p ≤ x) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ x*dc-p*q := by
  have h₁ := mul_le_mul_of_nonneg_right hpp hq
  have h₂ := mul_le_mul_of_nonneg_left hqq hx
  have h₃ := mul_le_mul_of_nonneg_left hd hx
  linarith


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorScalarGlueV1 93ab2dc87f067d61823b6f5544e89113b3aafc1f; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

/-- Schur sector data: the internal determinant, effective terminal diagonal
    increments, and rotated modulus of the terminal coupling. -/
structure SectorData where
  D : ℝ
  α : ℝ
  β : ℝ
  b : ℝ

def SectorData.Valid (x : ℝ) (s : SectorData) : Prop :=
  0 < s.D ∧ 0 ≤ s.α ∧ 0 ≤ s.β ∧ 0 ≤ s.b ∧
  2*s.b ≤ x ∧ s.b^2 ≤ x*s.α ∧ s.b^2 ≤ x*s.β ∧ s.b^2 ≤ s.α*s.β

def SectorData.InvariantsLE (s t : SectorData) : Prop :=
  s.D ≤ t.D ∧ s.D*s.α ≤ t.D*t.α ∧ s.D*s.β ≤ t.D*t.β ∧
  s.D*(s.α*s.β-s.b^2) ≤ t.D*(t.α*t.β-t.b^2) ∧ s.D*s.b ≤ t.D*t.b

noncomputable def gluedScore (x : ℝ) (s t u : SectorData) (φ ψ χ : ℝ) : ℝ :=
  s.D*t.D*u.D *
    coreDet x (1+x+s.α+u.β) (1+x+s.β+t.α) (1+x+t.β+u.α)
      s.b t.b u.b φ ψ χ

theorem gluedScore_align (x : ℝ) (s t u : SectorData) (φ ψ χ : ℝ)
    (hx : 0 ≤ x) (hs : s.Valid x) (ht : t.Valid x) (hu : u.Valid x) :
    gluedScore x s t u φ ψ χ ≤ gluedScore x s t u 0 0 0 := by
  obtain ⟨hDs,has,hbs,hss,hhalf,_,_,_⟩ := hs
  obtain ⟨hDt,hat,hbt,hst,_,_,htc,_⟩ := ht
  obtain ⟨hDu,hau,hbu,hsu,_,huc,_,_⟩ := hu
  have hc : x+2*t.b*u.b ≤ x*((1+x+t.β+u.α)-x) := by
    nlinarith only [htc,huc,sq_nonneg (t.b-u.b)]
  have he := core_align_quantitative x (1+x+s.α+u.β) (1+x+s.β+t.α)
    (1+x+t.β+u.α) s.b t.b u.b φ ψ χ hx hss hst hsu
      (by linarith) (by linarith) (by linarith) hhalf hc
  have ha := rgap_nonneg φ
  have hb := rgap_nonneg ψ
  have hχ := rgap_nonneg χ
  have hnon : 0 ≤ 2*(x*s.b*rgap φ+
    x*t.b*((1+x+s.α+u.β)-x)*rgap ψ+
    x*u.b*((1+x+s.β+t.α)-x)*rgap χ) := by
    have h₁ : 0≤(1+x+s.α+u.β)-x := by linarith
    have h₂ : 0≤(1+x+s.β+t.α)-x := by linarith
    positivity
  have hdet := sub_nonneg.mp (hnon.trans he)
  exact mul_le_mul_of_nonneg_left hdet (by positivity)

noncomputable def outsideDet (x a b c d r s : ℝ) : ℝ :=
  (Matrix.det (!![1+x+a,x,x-r; x,1+x+b,x-s; x-r,x-s,1+x+c+d] :
    Matrix (Fin 3) (Fin 3) ℝ))

/-- The actual outside Schur determinant is strictly positive even with one
    entire sector's terminal correction omitted. This is a polynomial proof,
    using the two remaining sector positive-compression inequalities. -/
lemma outsideDet_pos (x a b c d r s : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hR : r^2≤a*d) (hS : s^2≤b*c) :
    0 < outsideDet x a b c d r s := by
  have hform : outsideDet x a b c d r s =
    (1+a)*(1+b)+(1+a)*c+(1+b)*d+(1+a)*(b*c-s^2)+(1+b)*(a*d-r^2) +
      x*(a*b+a*c+(a*d-r^2)+2*a*s+2*a+(b*c-s^2)+b*d+2*b*r+2*b+
        2*c+2*d+2*r*s+2*r+2*s+3) := by
    simp [outsideDet,Matrix.det_fin_three]
    ring
  rw [hform]
  have hR' := sub_nonneg.mpr hR
  have hS' := sub_nonneg.mpr hS
  positivity

lemma aligned_core_is_det (x d₁ d₂ d₃ b₁ b₂ b₃ : ℝ) :
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 =
      Matrix.det (!![d₁,x-b₁,x-b₃; x-b₁,d₂,x-b₂; x-b₃,x-b₂,d₃] :
        Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [coreDet,Matrix.det_fin_three]
  ring

lemma two_by_two_coefficient (x d e q : ℝ) (hx : 0 ≤ x)
    (hd : x ≤ d) (he : x ≤ e) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ d*e-q^2 := by
  have h₁ : 0 ≤ (d-x)*e := mul_nonneg (sub_nonneg.mpr hd) (hx.trans he)
  have h₂ : 0 ≤ x*(e-x) := mul_nonneg hx (sub_nonneg.mpr he)
  have h₃ : 0 ≤ (x-q)*(x+q) := mul_nonneg (sub_nonneg.mpr hqq) (add_nonneg hx hq)
  nlinarith only [h₁,h₂,h₃]

/-- After effective alignment the five physically meaningful invariant
    comparisons suffice for replacing one actual sector. -/
theorem gluedScore_replace_first (x : ℝ) (s s' t u : SectorData)
    (hx : 0 ≤ x) (ht : t.Valid x) (hu : u.Valid x) (hle : s.InvariantsLE s') :
    gluedScore x s t u 0 0 0 ≤ gluedScore x s' t u 0 0 0 := by
  obtain ⟨hDt,hat,hbt,hst,hht,_,_,hct⟩ := ht
  obtain ⟨hDu,hau,hbu,hsu,hhu,_,_,hcu⟩ := hu
  obtain ⟨hD,hA,hB,hP,hC⟩ := hle
  let da := 1+x+u.β
  let db := 1+x+t.α
  let dc := 1+x+t.β+u.α
  let p := x-u.b
  let q := x-t.b
  let K := outsideDet x u.β t.α t.β u.α u.b t.b
  have hk : 0 ≤ K := (outsideDet_pos x u.β t.α t.β u.α u.b t.b hx hbu hat hbt hau hsu hst
    (by simpa [mul_comm] using hcu) hct).le
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p ≤ x := by dsimp [p]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ x := by dsimp [q]; linarith
  have hda : x ≤ da := by dsimp [da]; linarith
  have hdb : x ≤ db := by dsimp [db]; linarith
  have hdc : x ≤ dc := by dsimp [dc]; linarith
  let A := db*dc-q^2
  let B := da*dc-p^2
  let C := 2*(x*dc-p*q)
  have hA0 : 0 ≤ A := two_by_two_coefficient _ _ _ _ hx hdb hdc hq0 hq1
  have hB0 : 0 ≤ B := two_by_two_coefficient _ _ _ _ hx hda hdc hp0 hp1
  have hC0 : 0 ≤ C := mul_nonneg (by norm_num)
    (core_glue_nonnegative_coefficient _ _ _ _ hx hdc hp0 hp1 hq0 hq1)
  have hc0 : 0 ≤ dc := hx.trans hdc
  have he (v : SectorData) : gluedScore x v t u 0 0 0 =
      (t.D*u.D)*(K*v.D+A*(v.D*v.α)+B*(v.D*v.β)+
        dc*(v.D*(v.α*v.β-v.b^2))+C*(v.D*v.b)) := by
    unfold gluedScore
    rw [aligned_core_is_det]
    have hdet := core_glue_det x da db dc p q v.α v.β v.b
    unfold da db dc p q at hdet
    rw [show 1+x+v.α+u.β=1+x+u.β+v.α by ring] 
    rw [show 1+x+v.β+t.α=1+x+t.α+v.β by ring]
    rw [hdet]
    unfold K A B C da db dc p q outsideDet
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hDt.le hDu.le)
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hD hk) (mul_le_mul_of_nonneg_left hA hA0))
    (mul_le_mul_of_nonneg_left hB hB0)) (mul_le_mul_of_nonneg_left hP hc0))
    (mul_le_mul_of_nonneg_left hC hC0)

lemma gluedScore_rotate (x : ℝ) (s t u : SectorData) :
    gluedScore x s t u 0 0 0=gluedScore x t u s 0 0 0 := by
  simp [gluedScore,coreDet]
  ring

theorem three_sector_invariant_comparison (x : ℝ) (s s' t t' u u' : SectorData)
    (φ ψ χ : ℝ) (hx : 0 ≤ x)
    (hs : s.Valid x) (ht : t.Valid x) (hu : u.Valid x)
    (hs' : s'.Valid x) (ht' : t'.Valid x) (hu' : u'.Valid x)
    (hss : s.InvariantsLE s') (htt : t.InvariantsLE t') (huu : u.InvariantsLE u') :
    gluedScore x s t u φ ψ χ ≤ gluedScore x s' t' u' 0 0 0 := by
  calc
    _ ≤ gluedScore x s t u 0 0 0 := gluedScore_align x s t u φ ψ χ hx hs ht hu
    _ ≤ gluedScore x s' t u 0 0 0 := gluedScore_replace_first x s s' t u hx ht hu hss
    _ = gluedScore x t u s' 0 0 0 := gluedScore_rotate x s' t u
    _ ≤ gluedScore x t' u s' 0 0 0 := gluedScore_replace_first x t t' u s' hx hu hs' htt
    _ = gluedScore x u s' t' 0 0 0 := gluedScore_rotate x t' u s'
    _ ≤ gluedScore x u' s' t' 0 0 0 := gluedScore_replace_first x u u' s' t' hx hs' ht' huu
    _ = _ := gluedScore_rotate x u' s' t'


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorCouplingV1 32d32d5c2e73048edf10f56f4a466bb2eb31b06f; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

noncomputable def terminalCouplingB {ι : Type*} [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ) : Matrix ι (Fin 2) ℂ :=
  fun i j=>if i=e j then Complex.I*(t:ℂ)*z j else 0

noncomputable def terminalCouplingC {ι : Type*} [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ) : Matrix (Fin 2) ι ℂ :=
  fun i j=>if j=e i then Complex.I*(t:ℂ)*star (z i) else 0

noncomputable def effectiveSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (D : Matrix ι ι ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(terminalCouplingC e z t*D⁻¹*terminalCouplingB e z t)

lemma terminalCoupling_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (P : Matrix ι ι ℂ) (t : ℝ)
    (i j : Fin 2) :
    (terminalCouplingC e z t*P*terminalCouplingB e z t) i j =
      -((t^2:ℝ):ℂ)*star (z i)*P (e i) (e j)*z j := by
  classical
  have he (k : ι) : (terminalCouplingC e z t*P) i k =
      Complex.I*(t:ℂ)*star (z i)*P (e i) k := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
    · simp [terminalCouplingC]
    · intro a _ hne; simp [terminalCouplingC,hne]
    · simp
  rw [Matrix.mul_apply,Finset.sum_eq_single (e j)]
  · rw [he]
    simp only [terminalCouplingB,if_pos rfl]
    push_cast
    calc
      _=Complex.I^2*(t:ℂ)^2*star (z i)*P (e i) (e j)*z j := by ring
      _=_ := by rw [Complex.I_sq]; ring
  · intro a _ hne; simp [terminalCouplingB,hne]
  · simp

lemma effectiveSector_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (D : Matrix ι ι ℂ) (t : ℝ) (i j : Fin 2) :
    effectiveSector e z D t i j =
      ((t^2:ℝ):ℂ)*star (z i)*D⁻¹ (e i) (e j)*z j := by
  rw [effectiveSector,Matrix.neg_apply,terminalCoupling_product]
  ring

noncomputable def gramSector (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j=>(x:ℂ)*star (z i)*P i j*z j

lemma gramSector_posSemidef (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ)
    (x : ℝ) (hx : 0 ≤ x) (hP : P.PosSemidef) :
    (gramSector P z x).PosSemidef := by
  let U := Matrix.diagonal z
  have h := (hP.conjTranspose_mul_mul_same U).smul hx
  convert h using 1
  ext i j
  simp [gramSector,U,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply]
  ring

lemma gramSector_diag (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ)
    (hz : ∀ i,‖z i‖=1) (i : Fin 2) : gramSector P z x i i=(x:ℂ)*P i i := by
  have h : star (z i)*z i=1 := by
    apply Complex.ext
    · simp [Complex.star_def,Complex.mul_re,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz]
    · simp [Complex.star_def,Complex.mul_im]; ring
  unfold gramSector
  calc
    _=(x:ℂ)*P i i*(star (z i)*z i) := by ring
    _=_ := by rw [h,mul_one]

lemma gramSector_norm (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ)
    (hx : 0 ≤ x) (hz : ∀ i,‖z i‖=1) (i j : Fin 2) :
    ‖gramSector P z x i j‖=x*‖P i j‖ := by
  simp [gramSector,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hz]

noncomputable def dataOf (d : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) : SectorData :=
  ⟨d,(S 0 0).re,(S 1 1).re,‖S 0 1‖⟩

theorem gramSector_dataValid (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x d : ℝ)
    (hx : 0 ≤ x) (hd : 0 < d) (hz : ∀ i,‖z i‖=1)
    (hP : P.PosSemidef) (hQ : (1-P).PosSemidef) :
    (dataOf d (gramSector P z x)).Valid x := by
  have h := psd_contraction_two P hP hQ
  have hS := gramSector_posSemidef P z x hx hP
  have hS0 : 0 ≤ (gramSector P z x 0 0).re :=
    (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ gramSector P z x 0 0)).1
  have hS1 : 0 ≤ (gramSector P z x 1 1).re :=
    (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ gramSector P z x 1 1)).1
  change 0<d ∧ _ 
  refine ⟨hd,hS0,hS1,norm_nonneg _,?_,?_,?_,psd_two_offdiag_bound _ hS⟩
  · change 2*‖gramSector P z x 0 1‖≤x
    rw [gramSector_norm P z x hx hz]
    have hn := mul_le_mul_of_nonneg_left h.1 hx
    linarith
  · change ‖gramSector P z x 0 1‖^2≤x*(gramSector P z x 0 0).re
    rw [gramSector_norm P z x hx hz,gramSector_diag P z x hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left h.2.1 (sq_nonneg x)]
  · change ‖gramSector P z x 0 1‖^2≤x*(gramSector P z x 1 1).re
    rw [gramSector_norm P z x hx hz,gramSector_diag P z x hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg x)]


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidWeightedSectorContractionV2 d78b6251e2f1f2375c9668eac8820f673dcc754e; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

/-- A real coordinate contraction preserves the positive-contraction
interval; this handles added diagonal load from another region. -/
theorem diagonal_scale_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : (1-P).PosSemidef)
    (r : ι → ℝ) (hr : ∀ i,1≤r i) :
    (fluxScale (fun i=>(r i)⁻¹)*P*fluxScale (fun i=>(r i)⁻¹)).PosSemidef ∧
    (1-fluxScale (fun i=>(r i)⁻¹)*P*fluxScale (fun i=>(r i)⁻¹)).PosSemidef := by
  let J := fluxScale (fun i=>(r i)⁻¹)
  have hj : Jᴴ=J := by
    ext i j
    by_cases h : i=j
    · subst j; simp [J,fluxScale,Matrix.conjTranspose_apply]
    · simp [J,fluxScale,Matrix.conjTranspose_apply,h,Ne.symm h]
  have h1 := hP.conjTranspose_mul_mul_same J
  rw [hj] at h1
  have h2 := hQ.conjTranspose_mul_mul_same J
  rw [hj] at h2
  have h3 : (1-J*J).PosSemidef := by
    have H : 1-J*J=Matrix.diagonal (fun i=>((1-(r i)⁻¹^2:ℝ):ℂ)) := by
      ext i j
      by_cases h : i=j
      · subst j; simp [J,fluxScale,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.one_apply,pow_two]
      · simp [J,fluxScale,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.one_apply,h]
    rw [H]
    apply Matrix.PosSemidef.diagonal
    intro i
    have hp : 0≤(r i)⁻¹ := inv_nonneg.mpr (by linarith [hr i])
    have hle : (r i)⁻¹≤1 := (inv_le_one₀ (by linarith [hr i])).mpr (hr i)
    change (0:ℂ)≤((1-(r i)⁻¹^2:ℝ):ℂ)
    exact_mod_cast (show 0≤1-(r i)⁻¹^2 by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hle),hle])
  refine ⟨h1,?_⟩
  have he : 1-J*P*J=(1-J*J)+J*(1-P)*J := by noncomm_ring
  rw [he]
  exact h3.add h2

theorem weighted_same_color_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (he : Function.Injective e) :
    ((weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef ∧
    (1-(weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef := by
  classical
  let C := bipartiteBlock color s (fluxNormalize A r)
  let G := (1+t^2 • (Cᴴ*C))⁻¹
  have hG := gram_inverse_contraction C (t^2) (sq_nonneg t)
  have hP : (G.submatrix e e).PosSemidef := hG.1.submatrix e
  have hQ : (1-G.submatrix e e).PosSemidef := by
    have h := hG.2.submatrix e
    convert h using 1
    ext j k
    simp [Matrix.sub_apply,Matrix.submatrix_apply,Matrix.one_apply,he.eq_iff,G]
  have heq : (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)=
      fluxScale (fun j=>(r (e j).val)⁻¹)*(G.submatrix e e)*fluxScale (fun j=>(r (e j).val)⁻¹) := by
    ext j k
    rw [weightedShift_inverse A r (fun i=>by linarith [hr i]) color s hA hz t]
    simp only [Matrix.submatrix_apply,fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rw [bipartite_same_color_inverse (fluxNormalize A r) color s
      (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t (e j) (e k)]
  rw [heq]
  exact diagonal_scale_contraction _ hP hQ _ (fun j=>hr (e j).val)

/-- The weighted internal sector still obeys exactly the same two-terminal
validity cone used in the full one-interior and adjacent-two proofs. -/
theorem weighted_sector_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (he : Function.Injective e)
    (z : Fin 2 → ℂ) (hz' : ∀ j,‖z j‖=1) :
    (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t).PosSemidef ∧
    (dataOf (weightedShift A r t).det.re
      (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t)).Valid (t^2) := by
  let P := (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)
  have hP := weighted_same_color_contraction A r hr color s hA hz t e he
  have heq : effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t=gramSector P z (t^2) := by
    ext i j
    rw [effectiveSector_apply]
    rfl
  have hD := weightedShift_det_positive A r (fun i=>by linarith [hr i]) color s hA hz t
  rw [heq]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) (RCLike.pos_iff.mp hD).1 hz' hP.1 hP.2⟩

end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorFillBaseGeometryOnlyNarrowV2 b2a8765d70e4f98aa405c66f5b9262139eda053a; mathematical declarations retained. -/
section
/-! Exact role-private narrow original lattice filling prerequisites, extracted unchanged from the previously kernel-positive source f9e22068. Original credits including the original problem and merged reduction authors retained. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool

lemma grid_neighbors (a b c d : ℤ) :
    cellGraph.Adj (a,b) (c,d) ↔
      (c,d)=(a+1,b) ∨ (c,d)=(a-1,b) ∨ (c,d)=(a,b+1) ∨
      (c,d)=(a,b-1) ∨ (c,d)=(a+1,b-1) ∨ (c,d)=(a-1,b+1) := by
  simp [cellGraph, cellAdj, Prod.mk_sub_mk, Prod.mk.injEq] <;> omega

lemma corner_iff (c : Cell) (v : Vertex) : v ∈ corners c ↔ c ∈ cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

lemma vert_iff (H : Finset Cell) (v : Vertex) :
    v ∈ verts H ↔ ∃ c ∈ H, c ∈ cellsOf v := by
  simp [verts,corner_iff]

lemma cells_card (v : Vertex) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,s⟩
  cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega)

lemma no_triple (H : Finset Cell)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) (v : Vertex) :
    ¬ cellsOf v ⊆ H := by
  intro hs
  have he : cellsOf v ∩ H = cellsOf v := Finset.inter_eq_left.mpr hs
  have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
  obtain ⟨c,hc⟩ := hnon
  have hv := (vert_iff H v).mpr ⟨c,hs hc,hc⟩
  have h := hcata v hv
  rw [he,cells_card] at h
  omega

def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

lemma inter_diag (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b,false) = {(a+1,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_horizontal (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b-1,false) = {(a,b),(a+1,b)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_vertical (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a-1,b,false) = {(a,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma lace_symm {u v : Vertex} (h : lace u v) : lace v u :=
  ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩

lemma lace_up (a b : ℤ) (w : Vertex) :
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false) := by
  constructor
  · intro h
    obtain ⟨hn,hc⟩ := h
    have hlt : 1<(cellsOf (a,b,true) ∩ cellsOf w).card := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    rcases w with ⟨c,d,s⟩
    cases s <;> simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
  · rintro (rfl|rfl|rfl)
    · refine ⟨by simp,?_⟩
      rw [inter_diag, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_horizontal, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_vertical, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega

lemma lace_down (a b : ℤ) (w : Vertex) :
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true) := by
  constructor
  · intro h
    rcases w with ⟨c,d,s⟩
    cases s
    · obtain ⟨hn,hc⟩ := h
      have hlt : 1<(cellsOf (a,b,false) ∩ cellsOf (c,d,false)).card := by omega
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
      rcases x with ⟨i,j⟩
      rcases y with ⟨k,l⟩
      simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
    · have h' := (lace_up c d (a,b,false)).mp (lace_symm h)
      simp only [Prod.mk.injEq, and_true] at h' ⊢
      omega
  · rintro (rfl|rfl|rfl) <;> apply lace_symm
    · exact (lace_up a b _).mpr (Or.inl rfl)
    · exact (lace_up a (b+1) _).mpr (Or.inr (Or.inl (by congr <;> omega)))
    · exact (lace_up (a+1) b _).mpr (Or.inr (Or.inr (by congr <;> omega)))

end FluxHex

namespace FluxHex
lemma connected_constant {V β : Type*} (G : SimpleGraph V) (c : G.Connected)
    (f : V → β) (hf : ∀ u v, G.Adj u v → f u=f v) (u v : V) : f u=f v := by
  obtain ⟨p⟩ := c.preconnected u v
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf _ _ h).trans ih

lemma cell_bounds (H : Finset Cell) :
    ∃ B A : ℤ, (∀ a b, b<B → (a,b)∉H) ∧ (∀ a b, A<a → (a,b)∉H) := by
  induction H using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert c H hc ih =>
    obtain ⟨B,A,hB,hA⟩ := ih
    refine ⟨min B c.2,max A c.1,?_,?_⟩
    · intro a b hb h
      rcases Finset.mem_insert.mp h with e | h
      · have hb' : b < c.2 := lt_of_lt_of_le hb (min_le_right _ _)
        have he : b = c.2 := congrArg Prod.snd e
        exact (lt_irrefl _ ) (he ▸ hb')
      · exact hB a b (lt_of_lt_of_le hb (min_le_left _ _)) h
    · intro a b ha h
      rcases Finset.mem_insert.mp h with e | h
      · have ha' : c.1 < a := lt_of_le_of_lt (le_max_right _ _) ha
        have he : a = c.1 := congrArg Prod.fst e
        exact (lt_irrefl _ ) (he ▸ ha')
      · exact hA a b (lt_of_le_of_lt (le_max_left _ _) ha) h



end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorFillParityNarrowV1 db27b1033ece2a23d644c5582bdd9f83d25960cd; mathematical declarations retained. -/
section
/-! Exact role-private narrow original lattice filling prerequisites, extracted unchanged from the previously kernel-positive source f9e22068. Original credits including the original problem and merged reduction authors retained. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open Finset
open scoped BigOperators
namespace FluxParity
abbrev F₂ := ZMod 2
lemma add_self_zero (x : F₂) : x+x=0 := ZModModule.add_self x

noncomputable def pref (A : ℤ) (f : ℤ → F₂) (a : ℤ) : F₂ :=
  ∑ i ∈ Ico A a, f i

lemma pref_left (A : ℤ) (f : ℤ → F₂) (a : ℤ) (ha : a ≤ A) : pref A f a = 0 := by
  simp [pref, Finset.Ico_eq_empty_of_le ha]

lemma pref_step (A : ℤ) (f : ℤ → F₂) (hf : ∀ i < A, f i=0) (a : ℤ) :
    pref A f (a+1) = pref A f a + f a := by
  by_cases ha : A ≤ a
  · have hs : Ico A (a+1) = insert a (Ico A a) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [pref, hs, Finset.sum_insert (by simp), ← pref, add_comm]
  · have hlt : a < A := lt_of_not_ge ha
    rw [pref_left A f (a+1) (by omega), pref_left A f a hlt.le, hf a hlt, add_zero]

lemma shift_horizontal (A : ℤ) (h : ℤ → ℤ → F₂) (hzero : ∀ x < A, ∀ y, h x y=0)
    (a b : ℤ) :
    pref A (fun x => h x b) (a+1) + pref A (fun x => h x b) a = h a b := by
  rw [pref_step A _ (fun x hx => hzero x hx b)]
  rw [show pref A (fun x => h x b) a + h a b + pref A (fun x => h x b) a =
      (pref A (fun x => h x b) a + pref A (fun x => h x b) a) + h a b by abel,
      add_self_zero, zero_add]

lemma shift_vertical (A : ℤ) (h v : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (curl : ∀ x y, h x y+h x (y+1)=v x y+v (x+1) y)
    (a b : ℤ) :
    pref A (fun x => h x b) a + pref A (fun x => h x (b+1)) a = v a b := by
  by_cases ha : A≤a
  · induction a, ha using Int.leInduction with
    | base => simp [pref, vzero A le_rfl]
    | succ x hx ih =>
      rw [pref_step A _ (fun z hz => hzero z hz b),
        pref_step A _ (fun z hz => hzero z hz (b+1))]
      calc
        _ = (pref A (fun z => h z b) x + pref A (fun z => h z (b+1)) x) +
              (h x b + h x (b+1)) := by abel
        _ = v (x+1) b := by
          rw [ih, curl, ← add_assoc, add_self_zero, zero_add]
  · have hle : a ≤ A := le_of_lt (lt_of_not_ge ha)
    rw [pref_left A _ a hle, pref_left A _ a hle, vzero a hle, add_zero]

lemma add_swap_cancel (x y : F₂) : x + (x+y) = y := by rw [←add_assoc,add_self_zero,zero_add]

theorem triangle_potential (A : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (up : ∀ x y, h x y+v x y+d x y=0)
    (down : ∀ x y, h x (y+1)+v (x+1) y+d x y=0) :
    ∃ p : ℤ → ℤ → F₂,
      (∀ a≤A, ∀ b, p a b=0) ∧
      (∀ a b, p (a+1) b + p a b = h a b) ∧
      (∀ a b, p a (b+1) + p a b = v a b) ∧
      (∀ a b, p (a+1) b + p a (b+1)=d a b) := by
  have solve (x y z : F₂) (H : x+y+z=0) : x+y=z := by
    calc x+y = (x+y+z)+z := by rw [add_assoc,add_self_zero,add_zero]
         _ = z := by rw [H,zero_add]
  have sq (x y : ℤ) : h x y+h x (y+1)=v x y+v (x+1) y := by
    have H := solve _ _ _ (up x y)
    have V := solve _ _ _ (down x y)
    calc
      _ = ((h x y+v x y)+(h x (y+1)+v (x+1) y)) + (v x y+v (x+1) y) := by
        calc
          _ = h x y+h x (y+1)+(v x y+v x y)+(v (x+1) y+v (x+1) y) := by
            rw [add_self_zero,add_self_zero,add_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,add_self_zero,zero_add]
  let p (a b:ℤ) := pref A (fun x=>h x b) a
  refine ⟨p, fun a ha b => pref_left A _ a ha, ?_, ?_, ?_⟩
  · exact shift_horizontal A h hzero
  · intro a b
    rw [add_comm]
    exact shift_vertical A h v hzero vzero sq a b
  · intro a b
    have H := shift_horizontal A h hzero a b
    have V := shift_vertical A h v hzero vzero sq a b
    change p (a+1) b + p a (b+1)=d a b
    change p (a+1) b + p a b = h a b at H
    change p a b + p a (b+1) = v a b at V
    calc
      _ = (p (a+1) b+p a b)+(p a b+p a (b+1)) := by
        calc
          _ = p (a+1) b + p a (b+1) + (p a b+p a b) := by rw [add_self_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,solve _ _ _ (up a b)]

lemma eq_of_sum_zero (x y : F₂) (h : x+y=0) : x=y := by
  calc x = (x+y)+y := by rw [add_assoc,add_self_zero,add_zero]
       _ = y := by rw [h,zero_add]

theorem triangle_fill (B : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ a b, b<B → h a b=0)
    (vzero : ∀ a b, b<B → v a b=0)
    (dzero : ∀ a b, b<B → d a b=0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → F₂,
      (∀ a b, U a b+D a (b-1)=h a b) ∧
      (∀ a b, U a b+D (a-1) b=v a b) ∧
      (∀ a b, U a b+D a b=d a b) ∧
      (∀ a, (∀ b, h a b=0 ∧ d a b=0) → (∀ b, U a b=0 ∧ D a b=0)) := by
  let H (x y : ℤ) := h y x+d y x
  let V (x y : ℤ) := v (y+1) (x-1)+d (y+1) (x-1)
  have hz : ∀ x<B, ∀ y, H x y=0 := by
    intro x hx y
    simp [H,hzero y x hx,dzero y x hx]
  have vz : ∀ x≤B, ∀ y, V x y=0 := by
    intro x hx y
    simp [V,vzero (y+1) (x-1) (by omega),dzero (y+1) (x-1) (by omega)]
  have curl (x y : ℤ) : H x y+H x (y+1)=V x y+V (x+1) y := by
    apply eq_of_sum_zero
    have e := even (y+1) x
    have e' : h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+
        d y x+d (y+1) (x-1)=0 := by
      simpa only [add_sub_cancel_right] using e
    unfold H V
    rw [add_sub_cancel_right]
    calc
      _ = (h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+d y x+d (y+1) (x-1))+
          (d (y+1) x+d (y+1) x) := by abel
      _ = 0 := by rw [e',add_self_zero,add_zero]
  let D (a b : ℤ) := pref B (fun x=>H x a) (b+1)
  let U (a b : ℤ) := D a b + d a b
  refine ⟨U,D,?_,?_,?_,?_⟩
  · intro a b
    have H' := shift_horizontal B H hz b a
    change D a b + pref B (fun x=>H x a) b = h a b+d a b at H'
    have HD : pref B (fun x=>H x a) b = D a (b-1) := by unfold D; rw [sub_add_cancel]
    rw [HD] at H'
    change D a b+d a b+D a (b-1)=h a b
    calc
      _ = (D a b+D a (b-1))+d a b := by abel
      _ = _ := by rw [H',add_assoc,add_self_zero,add_zero]
  · intro a b
    have V' := shift_vertical B H V hz vz curl (b+1) (a-1)
    dsimp only [V] at V'
    simp only [sub_add_cancel, add_sub_cancel_right] at V'
    change D (a-1) b+D a b=v a b+d a b at V'
    change D a b+d a b+D (a-1) b=v a b
    calc
      _ = (D (a-1) b+D a b)+d a b := by abel
      _ = _ := by rw [V',add_assoc,add_self_zero,add_zero]
  · intro a b
    change D a b+d a b+D a b=d a b
    calc _ = (D a b+D a b)+d a b := by abel
         _ = _ := by rw [add_self_zero,zero_add]
  · intro a ha b
    have HD : D a b=0 := by
      unfold D H pref
      apply Finset.sum_eq_zero
      intro i hi
      rw [(ha i).1,(ha i).2,add_zero]
    exact ⟨by simp [U,HD,(ha b).2],HD⟩

end FluxParity
end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorFillCutV1GeometryOnlyV1 e5bc6bb138f22f0e321fa88b3a2429a4e4c1f337; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

theorem one_triangle_cut_no_even_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w = (a₀,b₀,s))
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (hcut : d a₀ b₀ = 0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    (∀ a b, h a b=0) ∧ (∀ a b, v a b=0) ∧ (∀ a b, d a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  have bot : U a₀ b₀=0 ∧ D a₀ b₀=0 := by
    cases s
    · have hU : U a₀ b₀=0 := by
        apply Uout
        intro h
        have e := huniq (a₀,b₀,true) h
        simp at e
      have e := eD a₀ b₀
      rw [hU,zero_add,hcut] at e
      exact ⟨hU,e⟩
    · have hD : D a₀ b₀=0 := by
        apply Dout
        intro h
        have e := huniq (a₀,b₀,false) h
        simp at e
      have e := eD a₀ b₀
      rw [hD,add_zero,hcut] at e
      exact ⟨e,hD⟩
  have AU (a b : ℤ) : U a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.1
    · apply Uout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,true) hsub))
  have AD (a b : ℤ) : D a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.2
    · apply Dout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,false) hsub))
  exact ⟨fun a b => by simpa only [AU,AD,add_zero] using (eH a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eV a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eD a b).symm⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorDualCycleV1GeometryOnlyV1 c2e4fa4c2451065037b98cc3dcdde4540ff112de; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators
namespace FluxCycle
abbrev F₂ := ZMod 2

noncomputable def flag {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : F₂ := by
  classical
  exact if p.toSubgraph.Adj x y then 1 else 0

lemma flag_symm {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y = flag p y x := by
  classical
  unfold flag
  rw [show p.toSubgraph.Adj x y = p.toSubgraph.Adj y x from propext ⟨fun h=>h.symm,fun h=>h.symm⟩]

lemma flag_nonzero {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y≠0 ↔ p.toSubgraph.Adj x y := by
  classical
  unfold flag
  split <;> simp_all

lemma cycle_neighbor_parity {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) (x : V)
    (N : Finset V) (hN : ∀ y, G.Adj x y → y∈N) :
    (∑ y ∈ N, flag p x y)=0 := by
  classical
  let T := N.filter (p.toSubgraph.Adj x)
  have he : (↑T : Set V)=p.toSubgraph.neighborSet x := by
    ext y
    simp only [T,Finset.mem_coe, Finset.mem_filter, SimpleGraph.Subgraph.mem_neighborSet]
    exact ⟨fun h=>h.2,fun h=>⟨hN y (p.toSubgraph.adj_sub h),h⟩⟩
  have hc : (T.card : F₂)=0 := by
    by_cases h : x∈p.support
    · have h' := hp.ncard_neighborSet_toSubgraph_eq_two h
      rw [←he, Set.ncard_coe_finset] at h'
      rw [h']
      decide
    · have ht : T=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact h (p.mem_support_of_adj_toSubgraph (Finset.mem_filter.mp hy).2)
      simp [ht]
  unfold flag
  rw [←Finset.sum_filter]
  simpa [T] using hc

end FluxCycle

namespace FluxHex
open FluxCycle
open scoped BigOperators
lemma grid_sum_neighbors (a b : ℤ) (f : Cell → FluxCycle.F₂) :
    (∑ w ∈ ({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell), f w)
    = f (a+1,b)+f (a-1,b)+f (a,b+1)+f (a,b-1)+f (a-1,b+1)+f (a+1,b-1) := by
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] <;> abel

theorem every_dual_cycle_contains_unique_diagonal (H : Finset Cell)
    (hB : IsBenzenoid H) (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w=(a₀,b₀,s))
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle) :
    (c.map (⟨Subtype.val, fun {_ _} h => h⟩ :
      cellGraph.induce (H : Set Cell) →g cellGraph)).toSubgraph.Adj
      (a₀+1,b₀) (a₀,b₀+1) := by
  classical
  by_contra hnc
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  have hcut : d a₀ b₀=0 := by
    by_contra hn
    exact hnc ((flag_nonzero p _ _).mp hn)
  have allzero := one_triangle_cut_no_even_flags H hB a₀ b₀ s huniq h v d
    (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
    (fun a b => flagH (a+1,b) (a,b+1)) hcut heven
  have hadj := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,b,ha⟩ : ∃ a b, φ u=(a,b) := ⟨(φ u).1,(φ u).2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, p.snd=(i,j) := ⟨p.snd.1,p.snd.2,rfl⟩
  have hadj' : p.toSubgraph.Adj (a,b) (i,j) := by simpa only [ha,hb] using hadj
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hadj'
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hadj') with e|e|e|e|e|e
  · rw [e] at H0
    exact H0 (allzero.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [h,sub_add_cancel] using allzero.1 (a-1) b)
  · rw [e] at H0
    exact H0 (allzero.2.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [v,sub_add_cancel] using allzero.2.1 a (b-1))
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 a (b-1))
  · rw [e] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 (a-1) b)

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorDualTreeV1GeometryOnlyV1 3917f45a002f01907d3a2099cad31a359bcae1c1; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph

/-- If every cycle contains one fixed edge and that edge is not a bridge,
    deleting it gives a tree. -/
theorem mandatory_edge_tree {V : Type*} (G : SimpleGraph V) (x y : V)
    (hconn : G.Connected) (hnb : ¬ G.IsBridge s(x,y))
    (hcy : ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.toSubgraph.Adj x y) :
    (G.deleteEdges {s(x,y)}).IsTree := by
  refine ⟨hconn.connected_delete_edge_of_not_isBridge hnb, ?_⟩
  intro u p hp
  have hle : G.deleteEdges {s(x,y)} ≤ G := SimpleGraph.deleteEdges_le _
  have hp' : (p.mapLe hle).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle)
      (fun a b h => h)).mpr hp
  have h := hcy u (p.mapLe hle) hp'
  have ha := (SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mp h
  have hd := p.toSubgraph.adj_sub ha
  exact (SimpleGraph.deleteEdges_adj.mp hd).2 (Set.mem_singleton _)

namespace FluxHex

/-- The diagonal endpoints of the unique complete triangular face are
    connected via its third cell even after their shared edge is deleted. -/
theorem unique_triangle_delete_diag_tree (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s) ⊆ H)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w=(a,b,s))
    (x y : ↑(H : Set Cell)) (hx : x.val=(a+1,b)) (hy : y.val=(a,b+1)) :
    ((cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}).IsTree := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let c : Cell := if s then (a,b) else (a+1,b+1)
  have hc : c ∈ H := by apply htri; cases s <;> simp [c,cellsOf]
  let z : ↑(H : Set Cell) := ⟨c,hc⟩
  have hz : z.val=c := rfl
  have hxz : G.Adj x z := by
    change cellGraph.Adj x.val z.val
    rw [hx,hz]
    cases s <;> simp [c,grid_neighbors]
  have hzy : G.Adj z y := by
    change cellGraph.Adj z.val y.val
    rw [hy,hz]
    cases s <;> simp [c,grid_neighbors]
  have hxy : x≠y := by
    intro e
    have := congrArg Subtype.val e
    rw [hx,hy] at this
    simp [Prod.mk.injEq] at this
  have hnb : ¬ G.IsBridge s(x,y) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    have h₁ : (G.deleteEdges {s(x,y)}).Adj x z := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hxz,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun h => h.elim (fun h => hzy.ne h.2) (fun h => hxy h.1)
    have h₂ : (G.deleteEdges {s(x,y)}).Adj z y := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hzy,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun h => h.elim (fun h => hxz.ne h.1.symm) (fun h => hxy h.2.symm)
    exact h₁.reachable.trans h₂.reachable
  apply mandatory_edge_tree G x y hB.2.1 hnb
  intro u p hp
  have he := every_dual_cycle_contains_unique_diagonal H hB a b s huniq p hp
  rw [←hx,←hy,SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj] at he
  obtain ⟨u',v',hh,hu,hv⟩ := he
  have eu : u'=x := Subtype.ext hu
  have ev : v'=y := Subtype.ext hv
  rwa [eu,ev] at hh


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorLeafV5GeometryOnlyV2 8b36c97ad70c02151da16a8e3260471d58a3b93c; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators
open Finset

/-- A connected finite unicyclic graph with a distinguished triangle
    has a leaf outside that triangle unless the triangle is the entire graph. -/
theorem triangle_outside_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card = Fintype.card V)
    (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hproper : ∃ w : V, w ∉ ({x,y,z} : Finset V)) :
    ∃ w : V, w ∉ ({x,y,z} : Finset V) ∧ G.degree w=1 := by
  classical
  letI : Nontrivial V := ⟨x,y,hxy.ne⟩
  have two {u a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : a≠b) :
      2 ≤ G.degree u := by
    have hsub : ({a,b} : Finset V) ⊆ G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · simpa using ha
      · simpa using hb
    have h := Finset.card_le_card hsub
    simpa [hab,G.card_neighborFinset_eq_degree] using h
  have three {u a b c : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
      (hab : a≠b) (hac : a≠c) (hbc : b≠c) : 3 ≤ G.degree u := by
    have hsub : ({a,b,c} : Finset V) ⊆ G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · simpa using ha
      · simpa using hb
      · simpa using hc
    have h := Finset.card_le_card hsub
    simpa [hab,hac,hbc,G.card_neighborFinset_eq_degree] using h
  by_contra hn
  push_neg at hn
  have hle (u : V) : 2 ≤ G.degree u := by
    by_cases h : u∈({x,y,z}:Finset V)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact two hxy hzx.symm hyz.ne
      · exact two hyz hxy.symm hzx.ne
      · exact two hzx hyz.symm hxy.ne
    · have hp := hconn.preconnected.degree_pos_of_nontrivial u
      have hh := hn u h
      omega
  have htotal : (∑ u : V, (2:ℕ)) = ∑ u : V, G.degree u := by
    rw [G.sum_degrees_eq_twice_card_edges,hcard]
    simp [Nat.mul_comm]
  have hdeg (u : V) : G.degree u=2 :=
    (((Finset.sum_eq_sum_iff_of_le fun v (_ : v∈Finset.univ) => hle v).mp htotal) u (Finset.mem_univ _)).symm
  have stable (u v : V) (h : G.Adj u v) (hu : u∈({x,y,z}:Finset V)) :
      v∈({x,y,z}:Finset V) := by
    by_contra hv
    have hvx : v≠x := fun e => hv (by simp [e])
    have hvy : v≠y := fun e => hv (by simp [e])
    have hvz : v≠z := fun e => hv (by simp [e])
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · have h := three hxy hzx.symm h hyz.ne hvy.symm hvz.symm
      rw [hdeg] at h; omega
    · have h := three hyz hxy.symm h hzx.ne hvz.symm hvx.symm
      rw [hdeg] at h; omega
    · have h := three hzx hyz.symm h hxy.ne hvx.symm hvy.symm
      rw [hdeg] at h; omega
  obtain ⟨w,hw⟩ := hproper
  let f : V → Prop := fun u => u∈({x,y,z}:Finset V)
  have he := FluxHex.connected_constant G hconn f
    (fun u v h => propext ⟨stable u v h,stable v u h.symm⟩) x w
  have hfw : f w := he ▸ (show f x by simp [f])
  exact hw hfw

namespace FluxHex
open Astra2.BenzenoidPhysicalModelNarrow

theorem triple_subset_iff (H : Finset Cell) (v : Vertex) :
    cellsOf v ⊆ H ↔ v∈verts H ∧ (cellsOf v∩H).card=3 := by
  constructor
  · intro hs
    have he : cellsOf v∩H=cellsOf v := Finset.inter_eq_left.mpr hs
    have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
    obtain ⟨c,hc⟩ := hnon
    exact ⟨(vert_iff H v).mpr ⟨c,hs hc,hc⟩,by rw [he,cells_card]⟩
  · rintro ⟨hv,hc⟩
    apply Finset.inter_eq_left.mp
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hc,cells_card]

theorem unique_triple_subset (H : Finset Cell)
    (h : ((verts H).filter fun v => (cellsOf v∩H).card=3).card=1) :
    ∃ v : Vertex, cellsOf v⊆H ∧ ∀ w : Vertex, cellsOf w⊆H → w=v := by
  classical
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h
  have hvm : v∈(verts H).filter (fun w => (cellsOf w∩H).card=3) := by rw [hv];simp
  refine ⟨v,(triple_subset_iff _ _).mpr (Finset.mem_filter.mp hvm),?_⟩
  intro w hw
  have hm : w ∈ (verts H).filter (fun w => (cellsOf w∩H).card=3) := by
    rw [Finset.mem_filter]
    exact (triple_subset_iff H w).mp hw
  rw [hv,Finset.mem_singleton] at hm
  exact hm


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorPhysicalLeafV5GeometryOnlyV1PhysicalRepairV1 9398f7b9865a68907e33942ae2a8d89a0a491a96; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Every larger physical benzenoid with one complete triangle has a genuine
    dual leaf not in that triangle. -/
theorem one_interior_physical_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s))
    (hproper : ∃ w∈H, w∉cellsOf (a,b,s)) :
    ∃ u : ↑(H : Set Cell), u.val∉cellsOf (a,b,s) ∧
      (cellGraph.induce (H : Set Cell)).degree u=1 := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let x : ↑(H : Set Cell) := ⟨(a+1,b),htri (by cases s <;> simp [cellsOf])⟩
  let y : ↑(H : Set Cell) := ⟨(a,b+1),htri (by cases s <;> simp [cellsOf])⟩
  let c : Cell := if s then (a,b) else (a+1,b+1)
  let z : ↑(H : Set Cell) := ⟨c,htri (by cases s <;> simp [c,cellsOf])⟩
  have hx : x.val=(a+1,b) := rfl
  have hy : y.val=(a,b+1) := rfl
  have hz : z.val=c := rfl
  have hxy : G.Adj x y := by
    change cellGraph.Adj x.val y.val
    rw [hx,hy]
    apply (grid_neighbors ..).mpr
    right; right; right; right; right
    congr <;> omega
  have hyz : G.Adj y z := by
    change cellGraph.Adj y.val z.val
    rw [hy,hz]
    cases s <;> simp [c,grid_neighbors]
  have hzx : G.Adj z x := by
    change cellGraph.Adj z.val x.val
    rw [hx,hz]
    cases s <;> simp [c,grid_neighbors]
  have tree := unique_triangle_delete_diag_tree H hB a b s htri huniq x y hx hy
  have hmem : s(x,y) ∈ G.edgeFinset := by
    simpa using hxy
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  have hcd : (G.deleteEdges {s(x,y)}).edgeSet.ncard + 1 = Nat.card ↑(H : Set Cell) := by
    simpa only [Nat.card_coe_set_eq] using hcard
  rw [SimpleGraph.edgeSet_deleteEdges,
    Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr hxy)] at hcd
  have hgcard : G.edgeFinset.card=Fintype.card ↑(H : Set Cell) := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card]
    exact hcd
  have hcore (v : ↑(H : Set Cell)) :
      v∈({x,y,z}:Finset ↑(H : Set Cell)) ↔ v.val∈cellsOf (a,b,s) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff,hx,hy,hz]
    cases s <;> simp [c,cellsOf] <;> tauto
  obtain ⟨w,hw,hwo⟩ := hproper
  let w' : ↑(H : Set Cell) := ⟨w,hw⟩
  have hnoncore : w'∉({x,y,z}:Finset ↑(H : Set Cell)) :=
    fun h => hwo ((hcore w').mp h)
  obtain ⟨u,hu,hd⟩ := triangle_outside_leaf G hB.2.1 hgcard x y z hxy hyz hzx
    ⟨w',hnoncore⟩
  exact ⟨u,fun h => hu ((hcore u).mpr h),hd⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorEraseLeafV3GeometryOnlyV2 8675b88c1c151e39c71dbecdd2b7c0d948ba76a8; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Deleting a genuine leaf cell preserves both adjacently connected region
    and connected empty-cell complement. This is general, not a finite test. -/
theorem benzenoid_erase_dual_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (u : ↑(H : Set Cell)) (hdeg : (cellGraph.induce (H : Set Cell)).degree u=1) :
    IsBenzenoid (H.erase u.val) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  change G.degree u=1 at hdeg
  obtain ⟨w,hw,hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  let T := H.erase u.val
  have hwT : w.val∈T := by
    refine Finset.mem_erase.mpr ⟨?_,w.property⟩
    intro e
    exact hw.ne (Subtype.ext e.symm)
  have hTsub : (T : Set Cell)⊆(H:Set Cell) := by
    intro x hx
    exact Finset.mem_of_mem_erase hx
  let f : G.induce ({u}ᶜ : Set ↑(H:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
    ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
      ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>h⟩
  have hsurj : Function.Surjective f := by
    intro x
    let y : ↑(H:Set Cell) := ⟨x.val,hTsub x.property⟩
    have hy : y∈({u}ᶜ:Set ↑(H:Set Cell)) := by
      intro e
      exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
    refine ⟨⟨y,hy⟩,?_⟩
    exact Subtype.ext rfl
  have hConnT : (cellGraph.induce (T:Set Cell)).Connected :=
    (hB.2.1.induce_compl_singleton_of_degree_eq_one hdeg).map f hsurj
  let r : Cell := (u.val.1+1,u.val.2)
  let l : Cell := (u.val.1-1,u.val.2)
  have hr : cellGraph.Adj u.val r := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1+1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inl rfl)
  have hl : cellGraph.Adj u.val l := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1-1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inl rfl))
  have houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u.val c := by
    by_cases hR : r∈H
    · by_cases hL : l∈H
      · let r' : ↑(H:Set Cell) := ⟨r,hR⟩
        let l' : ↑(H:Set Cell) := ⟨l,hL⟩
        have hR' : G.Adj u r' := hr
        have hL' : G.Adj u l' := hl
        have e : r=l := congrArg Subtype.val ((hunique r' hR').trans (hunique l' hL').symm)
        unfold r l at e
        have := (Prod.mk.inj e).1
        omega
      · exact ⟨l,hL,hl⟩
    · exact ⟨r,hR,hr⟩
  obtain ⟨c,hc,huc⟩ := houtside
  have he : (T:Set Cell)ᶜ = (H:Set Cell)ᶜ ∪ {u.val} := by
    ext d
    change d∉H.erase u.val ↔ d∉H ∨ d=u.val
    simp only [Finset.mem_erase]
    tauto
  have hsingle : (cellGraph.induce ({u.val}:Set Cell)).Preconnected :=
    SimpleGraph.Preconnected.of_subsingleton
  have hC : (cellGraph.induce (T:Set Cell)ᶜ).Connected := by
    rw [he]
    exact SimpleGraph.connected_induce_union hB.2.2.preconnected hsingle hc
      (Set.mem_singleton _) huc.symm
  exact ⟨⟨w.val,hwT⟩,hConnT,hC⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorGraftOrderV3GeometryOnlyV1PhysicalRepairV1EraseRepairV1 8935e5eeff789fc2c3294de5bf603b83554626a0; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- An actual finite cell set obtained from a prescribed core by successive
    single-edge leaf grafts. -/
inductive GraftedCells (core : Finset Cell) : Finset Cell → Prop where
  | base : GraftedCells core core
  | add (S : Finset Cell) (c : Cell) :
      GraftedCells core S → c∉S →
      (∃! d : Cell, d∈S ∧ cellGraph.Adj c d) →
      GraftedCells core (insert c S)

/-- The arbitrary-size physical one-interior-vertex geometry is a genuine
    triangle core followed by successive single-edge grafts. -/
theorem one_interior_graft_order (H : Finset Cell) (a b : ℤ) (s : Bool)
    (hB : IsBenzenoid H)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s)) :
    GraftedCells (cellsOf (a,b,s)) H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : H=cellsOf (a,b,s)
    · rw [h]; exact GraftedCells.base
    · have hproper : ∃ w∈H, w∉cellsOf (a,b,s) := by
        by_contra hn
        push_neg at hn
        exact h (Finset.Subset.antisymm hn htri)
      obtain ⟨u,hu,hdeg⟩ := one_interior_physical_leaf H hB a b s htri huniq hproper
      let S := H.erase u.val
      have hBS : IsBenzenoid S := benzenoid_erase_dual_leaf H hB u hdeg
      have hs : S⊂H := Finset.erase_ssubset u.property
      have htriS : cellsOf (a,b,s)⊆S := by
        intro w hw
        apply Finset.mem_erase.mpr
        exact ⟨fun e => hu (e ▸ hw),htri hw⟩
      have huniqS (w : Vertex) (hw : cellsOf w⊆S) : w=(a,b,s) :=
        huniq w (fun x hx => Finset.mem_of_mem_erase (hw hx))
      have below := ih S hs hBS htriS huniqS
      have hnew : u.val∉S := by simp [S]
      obtain ⟨v,hv,hvuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hvS : v.val∈S := Finset.mem_erase.mpr
        ⟨fun e => hv.ne (Subtype.ext e.symm),v.property⟩
      have hneighbor : ∃! d : Cell, d∈S ∧ cellGraph.Adj u.val d := by
        refine ⟨v.val,⟨hvS,hv⟩,?_⟩
        rintro d ⟨hd,hud⟩
        let d' : ↑(H:Set Cell) := ⟨d,Finset.mem_of_mem_erase hd⟩
        have h : (cellGraph.induce (H:Set Cell)).Adj u d' := hud
        exact congrArg Subtype.val (hvuniq d' h)
      have out := GraftedCells.add _ _ below hnew hneighbor
      simpa only [S,Finset.insert_erase u.property] using out

/-- The actual registered predicate with exactly one triple vertex produces
    a concrete triangular core/graft history. -/
theorem one_interior_graft_of_card (H : Finset Cell) (hB : IsBenzenoid H)
    (h : ((verts H).filter fun w => (cellsOf w∩H).card=3).card=1) :
    ∃ a b : ℤ, ∃ s : Bool, GraftedCells (cellsOf (a,b,s)) H := by
  obtain ⟨⟨a,b,s⟩,htri,huniq⟩ := unique_triple_subset H h
  exact ⟨a,b,s,one_interior_graft_order H a b s hB htri huniq⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorSectorPartitionV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1 1dfedd8f1c83afe33cbfda60e259504fd1170eef; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

lemma core_subset_of_grafted {core S : Finset Cell} (h : GraftedCells core S) :
    core⊆S := by
  induction h with
  | base => exact Finset.Subset.rfl
  | add S c h hc hneighbor ih => exact ih.trans (Finset.subset_insert c S)

/-- Partition the actual physical cell set by the three roots of its
    single-edge graft history. All inter-sector adjacencies are original core edges. -/
structure SectorPartition (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  graft : ∀ i, GraftedCells {core i} (part i)
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j

theorem sector_partition_of_graft (core : Fin 3 → Cell)
    (hc : Function.Injective core) (H : Finset Cell)
    (h : GraftedCells (Finset.univ.image core) H) :
    Nonempty (SectorPartition core H) := by
  classical
  induction h with
  | base =>
    refine ⟨⟨(fun i => {core i}), (fun _ => GraftedCells.base), ?_, ?_, ?_⟩⟩
    · intro c
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
    · intro i j hij
      simp [hc.ne hij]
    · intro i j hij u hu v hv hadj
      simp only [Finset.mem_singleton] at hu hv
      exact ⟨hu,hv⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : Fin 3 → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : Fin 3) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : Fin 3) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : Fin 3) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : Fin 3) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorSectorVerticesV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1 bc83686681cbc540f3f302505246c2e015913441; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Two distinct original cells meeting one physical vertex are adjacent.
    This elementary lemma is adapted from da5a685f, retaining the lattice. -/
lemma sector_cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v)
    (hd : d∈cellsOf v) (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega

lemma sector_core_mem {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i : Fin 3) : core i∈p.part i :=
  core_subset_of_grafted (p.graft i) (by simp)

theorem sector_vertex_shared_cell {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1

theorem sector_vertices_inter {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := sector_vertex_shared_cell p i j hne u hj c hc hcu
    have e2 := sector_vertex_shared_cell p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,sector_core_mem p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,sector_core_mem p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/
theorem sector_shared_vertex_edge_iff {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := sector_vertex_shared_cell p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,sector_core_mem p i⟩⟩

theorem sector_edge_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩

theorem sector_vertex_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorActualPartitionV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1 748d03d3d0b560aa0d94fc194f5b412c4c435c36; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

def coreCells (a b : ℤ) (s : Bool) : Fin 3 → Cell :=
  ![(a+1,b),(a,b+1),if s then (a,b) else (a+1,b+1)]

lemma coreCells_image (a b : ℤ) (s : Bool) :
    Finset.univ.image (coreCells a b s)=cellsOf (a,b,s) := by
  classical
  ext c
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> cases s <;> simp [coreCells,cellsOf]
  · intro hc
    cases s
    · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · exact ⟨2,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩

lemma coreCells_injective (a b : ℤ) (s : Bool) : Function.Injective (coreCells a b s) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> cases s <;> simp_all [coreCells,Prod.mk.injEq] <;> omega

lemma coreCells_adj (a b : ℤ) (s : Bool) (i j : Fin 3) (hne : i≠j) :
    cellGraph.Adj (coreCells a b s i) (coreCells a b s j) := by
  fin_cases i <;> fin_cases j <;> cases s <;> simp_all [coreCells,grid_neighbors,Prod.mk.injEq] <;> omega

theorem actual_one_interior_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s)) :
    Nonempty (SectorPartition (coreCells a b s) H) := by
  have g := one_interior_graft_order H a b s hB htri huniq
  rw [←coreCells_image] at g
  exact sector_partition_of_graft _ (coreCells_injective a b s) H g

/-- No genuine sector contains a triple vertex: the unique original triple
    requires all three distinct core cells, in different sectors. -/
theorem actual_sector_no_triple (H : Finset Cell) (a b : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    ∀ v∈verts (p.part i), (cellsOf v∩p.part i).card≤2 := by
  intro v hv
  by_contra hn
  have hcard : (cellsOf v∩p.part i).card=3 := by
    have hc := Finset.card_le_card (Finset.inter_subset_left :
      cellsOf v∩p.part i⊆cellsOf v)
    rw [cells_card] at hc
    omega
  have he : cellsOf v∩p.part i=cellsOf v := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hcard,cells_card]
  have hsub : cellsOf v⊆p.part i := Finset.inter_eq_left.mp he
  have hv0 := huniq v (fun c hc => (p.cover c).mpr ⟨i,hsub hc⟩)
  obtain ⟨j,hji⟩ := exists_ne i
  have hcore : coreCells a b s j∈cellsOf v := by
    rw [hv0,←coreCells_image]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hj : coreCells a b s j∈p.part j :=
    core_subset_of_grafted (p.graft j) (by simp)
  exact Finset.disjoint_left.mp (p.disj i j hji.symm) (hsub hcore) hj


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTerminalCoordinatesDataV1 1e28c7fe5d994c03a31936f73ab5485c827548fe; mathematical declarations retained. -/
section

/-! Exact local coordinate geometry from the pinned original physical
hexagonal lattice, isolated from the large spectral/topological imports.
The two neighbor identities are generic in the original already-proved
lace classification and do not duplicate that global prerequisite. -/
namespace Astra2.BenzenoidTerminalCoordinates
open Finset
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool
def cellsOf : ℤ × ℤ × Bool → Finset (ℤ × ℤ)
  | (a, b, true) => {(a, b), (a + 1, b), (a, b + 1)}
  | (a, b, false) => {(a + 1, b), (a, b + 1), (a + 1, b + 1)}

def corners : ℤ × ℤ → Finset (ℤ × ℤ × Bool)
  | (a, b) => {(a, b, true), (a - 1, b, true), (a, b - 1, true),
      (a - 1, b - 1, false), (a - 1, b, false), (a, b - 1, false)}

def IsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Prop :=
  u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2 ∧ ∃ c ∈ cellsOf u ∩ cellsOf v, c ∈ H
def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

def coreCells (a b : ℤ) (s : Bool) : Fin 3 → Cell :=
  ![(a+1,b),(a,b+1),if s then (a,b) else (a+1,b+1)]

abbrev UpClassification : Prop :=
  ∀ (a b : ℤ) (w : Vertex),
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false)

abbrev DownClassification : Prop :=
  ∀ (a b : ℤ) (w : Vertex),
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true)

/-- Terminal k lies on exactly the two core hexagons other than k. -/
def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]

/-- The noncentral neighbor of terminal k in the i-th core cell.
    Diagonal entries are immaterial and never used. -/
def terminalNext (a b : ℤ) (s : Bool) (i k : Fin 3) : Vertex :=
  if s then
    (![![(a,b,true),(a+1,b-1,true),(a+1,b,true)],
       ![(a-1,b+1,true),(a,b,true),(a,b+1,true)],
       ![(a-1,b,true),(a,b-1,true),(a,b,true)]] : Fin 3 → Fin 3 → Vertex) i k
  else
    (![![(a,b,false),(a+1,b-1,false),(a,b-1,false)],
       ![(a-1,b+1,false),(a,b,false),(a-1,b,false)],
       ![(a,b+1,false),(a+1,b,false),(a,b,false)]] : Fin 3 → Fin 3 → Vertex) i k

/-- Translation of an actual lattice vertex from its origin coordinates. -/
def terminalTranslate (a b : ℤ) (v : Vertex) : Vertex :=
  (a+v.1,b+v.2.1,v.2.2)

lemma terminalTranslate_injective (a b : ℤ) : Function.Injective (terminalTranslate a b) := by
  rintro ⟨x,y,s⟩ ⟨u,v,t⟩ h
  simp only [terminalTranslate,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega,h.2.2⟩

lemma terminal_translate (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k=terminalTranslate a b (terminal 0 0 s k) := by
  fin_cases k <;> cases s
  · change (a,b+1,true)=(a+(0:ℤ),b+(1:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a-1,b,false)=(a+(-1:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a+1,b,true)=(a+(1:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b-1,false)=(a+(0:ℤ),b+(-1:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)

lemma terminalNext_translate (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminalNext a b s i k=terminalTranslate a b (terminalNext 0 0 s i k) := by
  fin_cases i <;> fin_cases k <;> cases s
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a+1,b-1,false)=(a+(1:ℤ),b+(-1:ℤ),false)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a+1,b-1,true)=(a+(1:ℤ),b+(-1:ℤ),true)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a,b-1,false)=(a+(0:ℤ),b+(-1:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a+1,b,true)=(a+(1:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a-1,b+1,false)=(a+(-1:ℤ),b+(1:ℤ),false)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a-1,b+1,true)=(a+(-1:ℤ),b+(1:ℤ),true)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a-1,b,false)=(a+(-1:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b+1,true)=(a+(0:ℤ),b+(1:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a,b+1,false)=(a+(0:ℤ),b+(1:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a-1,b,true)=(a+(-1:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a+1,b,false)=(a+(1:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b-1,true)=(a+(0:ℤ),b+(-1:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)

/-- The six small finite facts are checked at the literal origin
inside the kernel and transported by the injective integer translation.
This avoids repeating symbolic arithmetic for every index combination. -/
lemma origins_terminal_injective :
    ∀ (s : Bool) (i j : Fin 3),terminal 0 0 s i=terminal 0 0 s j→i=j := by
  decide +kernel

lemma origins_terminal_color :
    ∀ (s : Bool) (k : Fin 3),(terminal 0 0 s k).2.2= !s := by
  decide +kernel

lemma origins_terminal_not_center :
    ∀ (s : Bool) (k : Fin 3),terminal 0 0 s k≠(0,0,s) := by
  decide +kernel

lemma origins_next_not_center :
    ∀ (s : Bool) (i k : Fin 3),i≠k→terminalNext 0 0 s i k≠(0,0,s) := by
  decide +kernel

lemma origins_next_not_terminal :
    ∀ (s : Bool) (i k l : Fin 3),terminalNext 0 0 s i k≠terminal 0 0 s l := by
  decide +kernel

lemma origins_next_injective_offdiag :
    ∀ (s : Bool) (i k l : Fin 3),i≠k→i≠l→k≠l→
      terminalNext 0 0 s i k≠terminalNext 0 0 s i l := by
  decide +kernel

lemma terminal_injective (a b : ℤ) (s : Bool) : Function.Injective (terminal a b s) := by
  intro i j h
  rw [terminal_translate a b s i,terminal_translate a b s j] at h
  exact origins_terminal_injective s i j (terminalTranslate_injective a b h)

lemma terminal_color (a b : ℤ) (s : Bool) (k : Fin 3) : (terminal a b s k).2.2 = !s := by
  rw [terminal_translate]
  exact origins_terminal_color s k

lemma terminal_ne_center (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k ≠ (a,b,s) := by
  rw [terminal_translate]
  intro h
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  exact origins_terminal_not_center s k (terminalTranslate_injective a b (h.trans hc.symm))

lemma terminalNext_ne_center (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k ≠ (a,b,s) := by
  rw [terminalNext_translate]
  intro h
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  exact origins_next_not_center s i k hik (terminalTranslate_injective a b (h.trans hc.symm))

lemma terminalNext_ne_terminal (a b : ℤ) (s : Bool) (i k l : Fin 3) :
    terminalNext a b s i k ≠ terminal a b s l := by
  rw [terminalNext_translate,terminal_translate]
  intro h
  exact origins_next_not_terminal s i k l (terminalTranslate_injective a b h)

lemma terminalNext_inj_offdiag (a b : ℤ) (s : Bool) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l) :
    terminalNext a b s i k ≠ terminalNext a b s i l := by
  rw [terminalNext_translate a b s i k,terminalNext_translate a b s i l]
  intro h
  exact origins_next_injective_offdiag s i k l hik hil hkl (terminalTranslate_injective a b h)

end Astra2.BenzenoidTerminalCoordinates

end
/- Exact own role source BenzenoidTerminalCoordinatesCornersV1 167a358393a43615b18250c9fda479a28ba470fa; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidTerminalCoordinates
open Finset

def terminalCellTranslate (a b : ℤ) (c : Cell) : Cell :=
  (a+c.1,b+c.2)

def terminalTranslateEmbedding (a b : ℤ) : Vertex ↪ Vertex :=
  ⟨terminalTranslate a b,terminalTranslate_injective a b⟩

lemma terminalCoreCells_translate (a b : ℤ) (s : Bool) (i : Fin 3) :
    coreCells a b s i=terminalCellTranslate a b (coreCells 0 0 s i) := by
  fin_cases i <;> cases s
  · change (a+1,b)=(a+(1:ℤ),b+(0:ℤ))
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (by change b=b+(0:ℤ); omega)
  · change (a+1,b)=(a+(1:ℤ),b+(0:ℤ))
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (by change b=b+(0:ℤ); omega)
  · change (a,b+1)=(a+(0:ℤ),b+(1:ℤ))
    exact Prod.ext (by change a=a+(0:ℤ); omega) (by change b+1=b+(1:ℤ); omega)
  · change (a,b+1)=(a+(0:ℤ),b+(1:ℤ))
    exact Prod.ext (by change a=a+(0:ℤ); omega) (by change b+1=b+(1:ℤ); omega)
  · change (a+1,b+1)=(a+(1:ℤ),b+(1:ℤ))
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (by change b+1=b+(1:ℤ); omega)
  · change (a,b)=(a+(0:ℤ),b+(0:ℤ))
    exact Prod.ext (by change a=a+(0:ℤ); omega) (by change b=b+(0:ℤ); omega)

/-- All six corners translate by exactly the same injective physical
vertex map. Finite intersection of the original cell corners therefore
commutes with actual integer translation, not just their number. -/
lemma terminalCorners_translate (a b : ℤ) (c : Cell) :
    corners (terminalCellTranslate a b c)=(corners c).map (terminalTranslateEmbedding a b) := by
  rcases c with ⟨x,y⟩
  have hx : a+x-1=a+(x-1) := by omega
  have hy : b+y-1=b+(y-1) := by omega
  simp [terminalCellTranslate,corners,Finset.map_insert,Finset.map_singleton,
    terminalTranslateEmbedding,terminalTranslate,hx,hy]

lemma origins_core_corners_inter :
    ∀ (s : Bool) (i j k : Fin 3),i≠j→i≠k→j≠k→
      corners (coreCells 0 0 s i)∩corners (coreCells 0 0 s j)={(0,0,s),terminal 0 0 s k} := by
  decide +kernel

lemma origins_core_terminal_mem :
    ∀ (s : Bool) (i k : Fin 3),terminal 0 0 s k∈corners (coreCells 0 0 s i)↔i≠k := by
  decide +kernel

lemma origins_core_center_mem :
    ∀ (s : Bool) (i : Fin 3),(0,0,s)∈corners (coreCells 0 0 s i) := by
  decide +kernel

lemma core_corners_inter (a b : ℤ) (s : Bool) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    corners (coreCells a b s i)∩corners (coreCells a b s j)={(a,b,s),terminal a b s k} := by
  let E := terminalTranslateEmbedding a b
  have hc : E (0,0,s)=(a,b,s) := by simp [E,terminalTranslateEmbedding,terminalTranslate]
  have ht : E (terminal 0 0 s k)=terminal a b s k := (terminal_translate a b s k).symm
  calc
    _ = (corners (coreCells 0 0 s i)∩corners (coreCells 0 0 s j)).map E := by
      rw [terminalCoreCells_translate a b s i,terminalCoreCells_translate a b s j,
        terminalCorners_translate a b (coreCells 0 0 s i),
        terminalCorners_translate a b (coreCells 0 0 s j),Finset.map_inter]
    _ = ({(0,0,s),terminal 0 0 s k} : Finset Vertex).map E := by
      rw [origins_core_corners_inter s i j k hij hik hjk]
    _ = _ := by rw [Finset.map_insert,Finset.map_singleton,hc,ht]

lemma core_terminal_mem_iff (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminal a b s k∈corners (coreCells a b s i) ↔ i≠k := by
  rw [terminal_translate a b s k,terminalCoreCells_translate a b s i,terminalCorners_translate a b (coreCells 0 0 s i)]
  change terminalTranslateEmbedding a b (terminal 0 0 s k)∈
      (corners (coreCells 0 0 s i)).map (terminalTranslateEmbedding a b) ↔ i≠k
  rw [Finset.mem_map']
  exact origins_core_terminal_mem s i k

lemma core_center_mem (a b : ℤ) (s : Bool) (i : Fin 3) :
    (a,b,s)∈corners (coreCells a b s i) := by
  have hc : terminalTranslateEmbedding a b (0,0,s)=(a,b,s) := by
    simp [terminalTranslateEmbedding,terminalTranslate]
  rw [←hc,terminalCoreCells_translate a b s i,terminalCorners_translate a b (coreCells 0 0 s i),Finset.mem_map']
  exact origins_core_center_mem s i

end Astra2.BenzenoidTerminalCoordinates

end
/- Exact own role source BenzenoidTerminalCoordinatesNeighborsV1 cd8acd8c48c6f21e317b054b12f4aa9550cfebb7; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidTerminalCoordinates
open Finset

lemma edge_singleton_lace_iff (c : Cell) (u v : Vertex) :
    IsEdge {c} u v ↔ lace u v ∧ c∈cellsOf u ∧ c∈cellsOf v := by
  simp only [IsEdge,lace]
  constructor
  · rintro ⟨h1,h2,⟨d,hd,he⟩⟩
    rw [Finset.mem_singleton.mp he] at hd
    exact ⟨⟨h1,h2⟩,Finset.mem_inter.mp hd⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨h1,h2,⟨c,Finset.mem_inter.mpr ⟨h3,h4⟩,by simp⟩⟩

lemma terminalCellTranslate_injective (a b : ℤ) :
    Function.Injective (terminalCellTranslate a b) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [terminalCellTranslate,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega⟩

def terminalCellTranslateEmbedding (a b : ℤ) : Cell ↪ Cell :=
  ⟨terminalCellTranslate a b,terminalCellTranslate_injective a b⟩

lemma terminalCellsOf_translate (a b : ℤ) (u : Vertex) :
    cellsOf (terminalTranslate a b u)=(cellsOf u).map (terminalCellTranslateEmbedding a b) := by
  rcases u with ⟨x,y,s⟩
  have hx : a+x+1=a+(x+1) := by omega
  have hy : b+y+1=b+(y+1) := by omega
  cases s <;>
    simp [terminalTranslate,cellsOf,Finset.map_insert,Finset.map_singleton,
      terminalCellTranslateEmbedding,terminalCellTranslate,hx,hy]

/-- The actual singleton physical edge relation, including the
intersection cardinality of the two incident-cell triangles, commutes
with integer translation. -/
lemma terminalEdge_translate (a b : ℤ) (c : Cell) (u v : Vertex) :
    IsEdge {terminalCellTranslate a b c} (terminalTranslate a b u) (terminalTranslate a b v) ↔
      IsEdge {c} u v := by
  have heq : terminalTranslate a b u≠terminalTranslate a b v ↔ u≠v :=
    ⟨fun h e=>h (congrArg (terminalTranslate a b) e),
      fun h e=>h (terminalTranslate_injective a b e)⟩
  have hmem (w : Vertex) : terminalCellTranslate a b c∈
      (cellsOf w).map (terminalCellTranslateEmbedding a b) ↔ c∈cellsOf w :=
    Finset.mem_map' (terminalCellTranslateEmbedding a b)
  simp only [edge_singleton_lace_iff,lace,terminalCellsOf_translate,
    ←Finset.map_inter,Finset.card_map,heq,hmem]

def terminalUntranslate (a b : ℤ) (v : Vertex) : Vertex :=
  (v.1-a,v.2.1-b,v.2.2)

lemma terminalTranslate_untranslate (a b : ℤ) (v : Vertex) :
    terminalTranslate a b (terminalUntranslate a b v)=v := by
  rcases v with ⟨x,y,t⟩
  simp [terminalTranslate,terminalUntranslate,Prod.mk.injEq] <;> omega

/-- The actual public corner-incidence equivalence, proved from
the same lattice definitions without importing the spectral graph. -/
lemma exact_corner_iff (c : Cell) (v : Vertex) : v∈corners c ↔ c∈cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

instance decidableSingletonEdge (H : Finset Cell) (u v : Vertex) :
    Decidable (IsEdge H u v) := by
  unfold IsEdge
  infer_instance

abbrev CoreOriginCorner (s : Bool) (i : Fin 3) :=
  {v : Vertex // v∈corners (coreCells 0 0 s i)}

/-- The exact literal six-corner kernel checks at the origin. A
non-corner cannot be a singleton cell edge, so these checks exhaust all
actual candidate neighbors without any arbitrary coordinate bound. -/
lemma origins_center_neighbors_check :
    ∀ (s : Bool) (i : Fin 3) (v : CoreOriginCorner s i),
      IsEdge {coreCells 0 0 s i} (0,0,s) v.val ↔
        ∃ k : Fin 3,i≠k ∧ v.val=terminal 0 0 s k := by
  decide +kernel

lemma origins_terminal_neighbors_check :
    ∀ (s : Bool) (i k : Fin 3),i≠k→∀ v : CoreOriginCorner s i,
      IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) v.val ↔
        v.val=(0,0,s) ∨ v.val=terminalNext 0 0 s i k := by
  decide +kernel

lemma origins_next_mem :
    ∀ (s : Bool) (i k : Fin 3),i≠k→terminalNext 0 0 s i k∈corners (coreCells 0 0 s i) := by
  decide +kernel

lemma origins_core_center_neighbors (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells 0 0 s i} (0,0,s) v ↔
      ∃ k : Fin 3,i≠k ∧ v=terminal 0 0 s k := by
  by_cases hv : v∈corners (coreCells 0 0 s i)
  · exact origins_center_neighbors_check s i ⟨v,hv⟩
  · constructor
    · intro h
      exact False.elim (hv ((exact_corner_iff _ _).mpr ((edge_singleton_lace_iff _ _ _).mp h).2.2))
    · rintro ⟨k,hk,hv'⟩
      subst v
      exact False.elim (hv ((origins_core_terminal_mem s i k).mpr hk))

lemma origins_core_terminal_neighbors (s : Bool) (i k : Fin 3)
    (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) v ↔
      v=(0,0,s) ∨ v=terminalNext 0 0 s i k := by
  by_cases hv : v∈corners (coreCells 0 0 s i)
  · exact origins_terminal_neighbors_check s i k hik ⟨v,hv⟩
  · constructor
    · intro h
      exact False.elim (hv ((exact_corner_iff _ _).mpr ((edge_singleton_lace_iff _ _ _).mp h).2.2))
    · rintro (rfl|rfl)
      · exact False.elim (hv (origins_core_center_mem s i))
      · exact False.elim (hv (origins_next_mem s i k hik))

lemma core_center_neighbors (a b : ℤ) (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells a b s i} (a,b,s) v ↔ ∃ k : Fin 3,i≠k ∧ v=terminal a b s k := by
  let w := terminalUntranslate a b v
  have hv : terminalTranslate a b w=v := terminalTranslate_untranslate a b v
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  calc
    _ ↔ IsEdge {coreCells 0 0 s i} (0,0,s) w := by
      rw [terminalCoreCells_translate a b s i,←hc,←hv,terminalEdge_translate]
    _ ↔ ∃ k : Fin 3,i≠k ∧ w=terminal 0 0 s k :=
      origins_core_center_neighbors s i w
    _ ↔ _ := by
      constructor
      · rintro ⟨k,hk,hw⟩
        refine ⟨k,hk,?_⟩
        rw [terminal_translate a b s k,←hw,hv]
      · rintro ⟨k,hk,hw⟩
        refine ⟨k,hk,terminalTranslate_injective a b ?_⟩
        rw [hv,hw,terminal_translate a b s k]

lemma core_terminal_neighbors (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells a b s i} (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  let w := terminalUntranslate a b v
  have hv : terminalTranslate a b w=v := terminalTranslate_untranslate a b v
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  calc
    _ ↔ IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) w := by
      rw [terminalCoreCells_translate a b s i,terminal_translate a b s k,←hv,terminalEdge_translate]
    _ ↔ w=(0,0,s) ∨ w=terminalNext 0 0 s i k :=
      origins_core_terminal_neighbors s i k hik w
    _ ↔ _ := by
      constructor
      · rintro (hw|hw)
        · exact Or.inl (hv.symm.trans ((congrArg (terminalTranslate a b) hw).trans hc))
        · right
          rw [terminalNext_translate a b s i k,←hw,hv]
      · rintro (hw|hw)
        · left
          apply terminalTranslate_injective a b
          rw [hv,hw,hc]
        · right
          apply terminalTranslate_injective a b
          rw [hv,hw,terminalNext_translate a b s i k]

end Astra2.BenzenoidTerminalCoordinates

end
/- Exact own role source BenzenoidOneInteriorTerminalsV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1 8e6fb2874326db593e91d7e8506c4919f7eb6fcf; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Terminal k lies on exactly the two core hexagons other than k. -/
def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]

/-- The noncentral neighbor of terminal k in the i-th core cell.
    Diagonal entries are immaterial and never used. -/
def terminalNext (a b : ℤ) (s : Bool) (i k : Fin 3) : Vertex :=
  if s then
    (![![(a,b,true),(a+1,b-1,true),(a+1,b,true)],
       ![(a-1,b+1,true),(a,b,true),(a,b+1,true)],
       ![(a-1,b,true),(a,b-1,true),(a,b,true)]] : Fin 3 → Fin 3 → Vertex) i k
  else
    (![![(a,b,false),(a+1,b-1,false),(a,b-1,false)],
       ![(a-1,b+1,false),(a,b,false),(a-1,b,false)],
       ![(a,b+1,false),(a+1,b,false),(a,b,false)]] : Fin 3 → Fin 3 → Vertex) i k

lemma terminal_injective (a b : ℤ) (s : Bool) : Function.Injective (terminal a b s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminal_injective a b s

lemma terminal_color (a b : ℤ) (s : Bool) (k : Fin 3) : (terminal a b s k).2.2 = !s := by
  exact Astra2.BenzenoidTerminalCoordinates.terminal_color a b s k

lemma terminal_ne_center (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k ≠ (a,b,s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminal_ne_center a b s k

lemma core_corners_inter (a b : ℤ) (s : Bool) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    corners (coreCells a b s i)∩corners (coreCells a b s j)={(a,b,s),terminal a b s k} := by
  exact Astra2.BenzenoidTerminalCoordinates.core_corners_inter a b s i j k hij hik hjk

lemma core_terminal_mem_iff (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminal a b s k∈corners (coreCells a b s i) ↔ i≠k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_terminal_mem_iff a b s i k

lemma core_center_mem (a b : ℤ) (s : Bool) (i : Fin 3) :
    (a,b,s)∈corners (coreCells a b s i) := by
  exact Astra2.BenzenoidTerminalCoordinates.core_center_mem a b s i

lemma edge_singleton_lace_iff (c : Cell) (u v : Vertex) :
    IsEdge {c} u v ↔ lace u v ∧ c∈cellsOf u ∧ c∈cellsOf v := by
  exact Astra2.BenzenoidTerminalCoordinates.edge_singleton_lace_iff c u v

lemma core_center_neighbors (a b : ℤ) (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells a b s i} (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_center_neighbors a b s i v

lemma core_terminal_neighbors (a b : ℤ) (s : Bool) (i k : Fin 3)
    (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells a b s i} (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_terminal_neighbors a b s i k hik v

lemma terminalNext_ne_center (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k ≠ (a,b,s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_ne_center a b s i k hik

lemma terminalNext_ne_terminal (a b : ℤ) (s : Bool) (i k l : Fin 3) :
    terminalNext a b s i k ≠ terminal a b s l := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_ne_terminal a b s i k l

lemma terminalNext_inj_offdiag (a b : ℤ) (s : Bool) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l) :
    terminalNext a b s i k ≠ terminalNext a b s i l := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_inj_offdiag a b s i k l hik hil hkl


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorSectorIncidenceV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1 b4ed5649d9525b9f2a179949f8e1ee74dd0c0271; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

lemma exists_third_sector (i j : Fin 3) (hne : i≠j) :
    ∃ k : Fin 3, i≠k ∧ j≠k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

lemma actual_center_in_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (a,b,s)∈verts (p.part i) := by
  exact (vert_iff _ _).mpr ⟨_,sector_core_mem p i,
    (corner_iff _ _).mp (core_center_mem a b s i)⟩

lemma actual_terminal_in_sector_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) :
    terminal a b s k∈verts (p.part i) ↔ i≠k := by
  have yes (j : Fin 3) (hjk : j≠k) : terminal a b s k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,sector_core_mem p j,
      (corner_iff _ _).mp ((core_terminal_mem_iff a b s j k).mpr hjk)⟩
  refine ⟨?_,yes i⟩
  intro hi h
  obtain ⟨j,hji⟩ := exists_ne i
  have hj := yes j (by simpa only [←h] using hji)
  have hc : terminal a b s k∈verts (p.part i)∩verts (p.part j) :=
    Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hji.symm] at hc
  exact (core_terminal_mem_iff a b s i k).mp (Finset.mem_inter.mp hc).1 h

theorem actual_sector_center_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    IsEdge (p.part i) (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  obtain ⟨j,hji⟩ := exists_ne i
  rw [sector_shared_vertex_edge_iff p i j hji.symm _ _ (actual_center_in_sector p j)]
  exact core_center_neighbors a b s i v

theorem actual_sector_terminal_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) (v : Vertex) :
    IsEdge (p.part i) (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  obtain ⟨j,hij,hkj⟩ := exists_third_sector i k hik
  rw [sector_shared_vertex_edge_iff p i j hij _ _
    ((actual_terminal_in_sector_iff p j k).mpr hkj.symm)]
  exact core_terminal_neighbors a b s i k hik v

theorem actual_center_neighbors {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (v : Vertex) :
    IsEdge H (a,b,s) v ↔ ∃ k : Fin 3, v=terminal a b s k := by
  rw [sector_edge_cover p]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨k,_,hk⟩ := (actual_sector_center_neigh p i v).mp hi
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    obtain ⟨j,hjk⟩ := exists_ne k
    exact ⟨j,(actual_sector_center_neigh p j v).mpr ⟨k,hjk,hk⟩⟩

theorem actual_sector_terminal_next_mem {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k∈verts (p.part i) := by
  obtain ⟨_,_,⟨c,hc,hci⟩⟩ := (actual_sector_terminal_neigh p i k hik _).mpr (Or.inr rfl)
  exact (vert_iff _ _).mpr ⟨c,hci,(Finset.mem_inter.mp hc).2⟩

/-- After removal of the shared center and all three terminals, there is no
    cross-sector vertex overlap. -/
theorem sector_interior_unique {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (i j : Fin 3) (hi : u∈verts (p.part i)) (hj : u∈verts (p.part j)) : i=j := by
  by_contra hne
  obtain ⟨k,hik,hjk⟩ := exists_third_sector i j hne
  have hc : u∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hne,core_corners_inter a b s i j k hne hik hjk] at hc
  rcases Finset.mem_insert.mp hc with he|he
  · exact hu he
  · exact ht k (Finset.mem_singleton.mp he)

theorem no_cross_sector_internal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u v : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (hv : v≠(a,b,s)) (hs : ∀ k, v≠terminal a b s k)
    (i j : Fin 3) (hne : i≠j) (hi : u∈verts (p.part i)) (hj : v∈verts (p.part j)) :
    ¬ IsEdge H u v := by
  intro he
  obtain ⟨k,_,_,⟨c,hc,hck⟩⟩ := (sector_edge_cover p u v).mp he
  have huk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).1⟩
  have hvk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).2⟩
  exact hne ((sector_interior_unique p u hu ht i k hi huk).trans
    (sector_interior_unique p v hv hs k j hvk hj))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorPeelBranchV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1 b540d9a71fb2b9aaa3d3b605247a41570285f85e; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

lemma grafted_core_subset {core S : Finset Cell} (h : GraftedCells core S) :
    core⊆S := by
  induction h with
  | base => exact Finset.Subset.rfl
  | add S c h hc hneighbor ih => exact ih.trans (Finset.subset_insert c S)

/-- Strip all grafts of one branch while retaining its root and any other
    disjoint physical cells meeting that branch only through the root. -/
theorem peel_graft_branch (r : Cell) (A E : Finset Cell)
    (hg : GraftedCells {r} A)
    (hdisj : Disjoint A E)
    (hcross : ∀ c∈A, c≠r → ∀ e∈E, ¬cellGraph.Adj c e)
    (hB : IsBenzenoid (A∪E)) :
    IsBenzenoid (insert r E) := by
  classical
  induction hg with
  | base => simpa [Finset.singleton_union] using hB
  | add S c hg hc hneighbor ih =>
    have hroot : r∈S := grafted_core_subset hg (by simp)
    have hcr : c≠r := by
      intro e
      exact hc (by simpa [e] using hroot)
    have hcE : c∉E := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : c∈insert c S) h
    let H := insert c S ∪ E
    let u : ↑(H : Set Cell) := ⟨c,by simp [H]⟩
    obtain ⟨d,hd,hunique⟩ := hneighbor
    let d' : ↑(H : Set Cell) := ⟨d,by simp [H,hd.1]⟩
    have hdeg : (cellGraph.induce (H:Set Cell)).degree u=1 := by
      apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨d',hd.2,?_⟩
      intro e he
      have heAdj : cellGraph.Adj c e.val := he
      have heE : e.val∉E := fun h =>
        hcross c (by simp) hcr e.val h heAdj
      have hne : e.val≠c := fun eq => he.ne (Subtype.ext eq.symm)
      have heS : e.val∈S := by
        have hmem : e.val∈H := e.property
        simpa [H,heE,hne] using hmem
      exact Subtype.ext (hunique e.val ⟨heS,heAdj⟩)
    have hs := benzenoid_erase_dual_leaf H hB u hdeg
    have heq : H.erase u.val=S∪E := by
      ext w
      change w∈(insert c S∪E).erase c ↔ w∈S∪E
      by_cases hw : w=c
      · subst w; simp [hc,hcE]
      · simp [hw]
    rw [heq] at hs
    have ds : Disjoint S E :=
      Finset.disjoint_left.mpr fun w hw he =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hw) he
    have crossS : ∀ c∈S, c≠r → ∀ e∈E, ¬cellGraph.Adj c e :=
      fun w hw hwr e he => hcross w (Finset.mem_insert_of_mem hw) hwr e he
    exact ih ds crossS hs


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorEraseTipV1GeometryOnlyV1EraseRepairV1 7467a8ac0f16ac28edf96eeaa574ea0fbd361bc8; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

lemma erase_if_conn_and_outside (H : Finset Cell) (hB : IsBenzenoid H)
    (u : Cell) (hConn : (cellGraph.induce (H.erase u : Set Cell)).Connected)
    (houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u c) :
    IsBenzenoid (H.erase u) := by
  classical
  obtain ⟨c,hc,huc⟩ := houtside
  have he : (H.erase u : Set Cell)ᶜ = (H : Set Cell)ᶜ ∪ {u} := by
    ext d
    change d∉H.erase u ↔ d∉H ∨ d=u
    simp only [Finset.mem_erase]
    tauto
  have hsingle : (cellGraph.induce ({u}:Set Cell)).Preconnected :=
    SimpleGraph.Preconnected.of_subsingleton
  have hC : (cellGraph.induce (H.erase u:Set Cell)ᶜ).Connected := by
    rw [he]
    exact SimpleGraph.connected_induce_union hB.2.2.preconnected hsingle hc
      (Set.mem_singleton _) huc.symm
  obtain ⟨v⟩ := hConn.nonempty
  exact ⟨⟨v.val,v.property⟩,hConn,hC⟩

/-- A triangle tip with exactly the two other triangle vertices as its cell
    neighbors can be removed, retaining the registered physical benzenoid. -/
theorem benzenoid_erase_triangle_tip (H : Finset Cell) (hB : IsBenzenoid H)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj]
    (u v w : ↑(H : Set Cell))
    (huv : (cellGraph.induce (H : Set Cell)).Adj u v)
    (hvw : (cellGraph.induce (H : Set Cell)).Adj v w)
    (hwu : (cellGraph.induce (H : Set Cell)).Adj w u)
    (honly : ∀ j, (cellGraph.induce (H : Set Cell)).Adj u j → j=v ∨ j=w) :
    IsBenzenoid (H.erase u.val) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let K := G.deleteEdges {s(u,v)}
  have hle : K≤G := SimpleGraph.deleteEdges_le _
  have huwK : K.Adj u w := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hwu.symm,?_⟩
    simp [Sym2.eq_iff,huv.ne,hvw.ne.symm]
  have hwvK : K.Adj w v := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hvw.symm,?_⟩
    simp [Sym2.eq_iff,hwu.ne,hvw.ne.symm]
  have hnbr : ¬ G.IsBridge s(u,v) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact huwK.reachable.trans hwvK.reachable
  have hK : K.Connected := hB.2.1.connected_delete_edge_of_not_isBridge hnbr
  have hdK : K.degree u=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨w,huwK,?_⟩
    intro j hj
    rcases honly j (hle hj) with e|e
    · exfalso
      subst j
      exact (SimpleGraph.deleteEdges_adj.mp hj).2 (Set.mem_singleton _)
    · exact e
  let T := H.erase u.val
  have hTsub : (T : Set Cell)⊆(H:Set Cell) := by
    intro x hx
    exact Finset.mem_of_mem_erase hx
  let f : K.induce ({u}ᶜ : Set ↑(H:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
    ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
      ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>hle h⟩
  have hsurj : Function.Surjective f := by
    intro x
    let y : ↑(H:Set Cell) := ⟨x.val,hTsub x.property⟩
    have hy : y∈({u}ᶜ:Set ↑(H:Set Cell)) := by
      intro e
      exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
    refine ⟨⟨y,hy⟩,?_⟩
    exact Subtype.ext rfl
  have hConnT : (cellGraph.induce (T:Set Cell)).Connected :=
    (hK.induce_compl_singleton_of_degree_eq_one hdK).map f hsurj
  let r : Cell := (u.val.1+1,u.val.2)
  let l : Cell := (u.val.1-1,u.val.2)
  let p : Cell := (u.val.1,u.val.2+1)
  have hr : cellGraph.Adj u.val r := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1+1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inl rfl)
  have hl : cellGraph.Adj u.val l := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1-1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inl rfl))
  have hp : cellGraph.Adj u.val p := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1,u.val.2+1)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hrl : r≠l := by simp [r,l,Prod.mk.injEq]; omega
  have hrp : r≠p := by simp [r,p,Prod.mk.injEq]
  have hlp : l≠p := by simp [l,p,Prod.mk.injEq]
  have houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u.val c := by
    by_cases hR : r∈H
    · by_cases hL : l∈H
      · by_cases hP : p∈H
        · let r' : ↑(H:Set Cell) := ⟨r,hR⟩
          let l' : ↑(H:Set Cell) := ⟨l,hL⟩
          let p' : ↑(H:Set Cell) := ⟨p,hP⟩
          have hrl' : r'≠l' := fun e => hrl (congrArg Subtype.val e)
          have hrp' : r'≠p' := fun e => hrp (congrArg Subtype.val e)
          have hlp' : l'≠p' := fun e => hlp (congrArg Subtype.val e)
          have eR := honly r' hr
          have eL := honly l' hl
          have eP := honly p' hp
          grind
        · exact ⟨p,hP,hp⟩
      · exact ⟨l,hL,hl⟩
    · exact ⟨r,hR,hr⟩
  exact erase_if_conn_and_outside H hB u.val hConnT houtside


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorSectorBenzenoidV3GeometryOnlyV1PhysicalRepairV1EraseRepairV1 0c5399ff48ebff72e9a07b32ddf7cc85e20e1bc7; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- An entire physical branch in the three-sector decomposition is a
    connected hole-free benzenoid in its own right. -/
theorem one_sector_benzenoid (A B C : Finset Cell) (r s t : Cell)
    (hr : r∈A) (hs : s∈B) (ht : t∈C)
    (gB : GraftedCells {s} B) (gC : GraftedCells {t} C)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (cAB : ∀ u∈A, ∀ v∈B, cellGraph.Adj u v → u=r ∧ v=s)
    (cAC : ∀ u∈A, ∀ v∈C, cellGraph.Adj u v → u=r ∧ v=t)
    (cBC : ∀ u∈B, ∀ v∈C, cellGraph.Adj u v → u=s ∧ v=t)
    (hrs : cellGraph.Adj r s) (hst : cellGraph.Adj s t) (htr : cellGraph.Adj t r)
    (hH : IsBenzenoid (A∪B∪C)) :
    IsBenzenoid A := by
  classical
  have hsA : s∉A := fun h => Finset.disjoint_left.mp dAB h hs
  have htA : t∉A := fun h => Finset.disjoint_left.mp dAC h ht
  have hst' : s≠t := hst.ne
  have bdisj : Disjoint B (A∪C) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_union.mp he with h|h
    · exact Finset.disjoint_left.mp dAB h hw
    · exact Finset.disjoint_left.mp dBC hw h
  have bx : ∀ u∈B, u≠s → ∀ e∈A∪C, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_union.mp he with h|h
    · exact hne (cAB e h u hu ha.symm).2
    · exact hne (cBC u hu e h ha).1
  have hH₁ : IsBenzenoid (B∪(A∪C)) := by
    simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hH
  have cutB := peel_graft_branch s B (A∪C) gB bdisj bx hH₁
  have cdisj : Disjoint C (insert s A) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_insert.mp he with rfl|h
    · exact Finset.disjoint_left.mp dBC hs hw
    · exact Finset.disjoint_left.mp dAC h hw
  have cx : ∀ u∈C, u≠t → ∀ e∈insert s A, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_insert.mp he with heq|h
    · rw [heq] at ha
      exact hne (cBC s hs u hu ha.symm).2
    · exact hne (cAC e h u hu ha.symm).2
  have hH₂ : IsBenzenoid (C∪insert s A) := by
    simpa [Finset.union_insert,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using cutB
  have cutC := peel_graft_branch t C (insert s A) gC cdisj cx hH₂
  let T := insert t (insert s A)
  let u : ↑(T:Set Cell) := ⟨t,by simp [T]⟩
  let v : ↑(T:Set Cell) := ⟨r,by simp [T,hr]⟩
  let w : ↑(T:Set Cell) := ⟨s,by simp [T]⟩
  have honly : ∀ j, (cellGraph.induce (T:Set Cell)).Adj u j → j=v ∨ j=w := by
    intro j hj
    have hAdj : cellGraph.Adj t j.val := hj
    have hjm : j.val=t ∨ j.val=s ∨ j.val∈A := by simpa [T] using j.property
    rcases hjm with h|h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Or.inr (Subtype.ext h)
    · have he := (cAC j.val h t ht hAdj.symm).1
      exact Or.inl (Subtype.ext he)
  have cutTip := benzenoid_erase_triangle_tip T cutC u v w htr hrs hst honly
  have heq : T.erase u.val=insert s A := by
    ext d
    change d∈(insert t (insert s A)).erase t ↔ d∈insert s A
    by_cases h : d=t
    · subst d; simp [htA,hst'.symm]
    · simp [h]
  rw [heq] at cutTip
  let U := insert s A
  let u' : ↑(U:Set Cell) := ⟨s,by simp [U]⟩
  let v' : ↑(U:Set Cell) := ⟨r,by simp [U,hr]⟩
  have hdegree : (cellGraph.induce (U:Set Cell)).degree u'=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v',hrs.symm,?_⟩
    intro j hj
    have hAdj : cellGraph.Adj s j.val := hj
    have hjm : j.val=s ∨ j.val∈A := by simpa [U] using j.property
    rcases hjm with h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Subtype.ext (cAB j.val h s hs hAdj.symm).1
  have cutLast := benzenoid_erase_dual_leaf U cutTip u' hdegree
  have heq' : U.erase u'.val=A := by
    ext d
    change d∈(insert s A).erase s ↔ d∈A
    by_cases h : d=s
    · subst d; simp [hsA]
    · simp [h]
  rwa [heq'] at cutLast

/-- The three rooted physical sectors are each benzenoid. -/
theorem partition_sectors_benzenoid (core : Fin 3 → Cell) (H : Finset Cell)
    (p : SectorPartition core H) (hB : IsBenzenoid H)
    (ht : ∀ i j, i≠j → cellGraph.Adj (core i) (core j)) :
    ∀ i, IsBenzenoid (p.part i) := by
  classical
  have hroot (i : Fin 3) : core i∈p.part i :=
    core_subset_of_grafted (p.graft i) (by simp)
  have hU : p.part 0∪p.part 1∪p.part 2=H := by
    ext c
    simp only [Finset.mem_union,p.cover]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  intro i
  fin_cases i
  · exact one_sector_benzenoid _ _ _ _ _ _ (hroot 0) (hroot 1) (hroot 2)
      (p.graft 1) (p.graft 2) (p.disj 0 1 (by decide)) (p.disj 0 2 (by decide))
      (p.disj 1 2 (by decide)) (p.cross 0 1 (by decide)) (p.cross 0 2 (by decide))
      (p.cross 1 2 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide)) (ht 2 0 (by decide)) (by change IsBenzenoid (p.part 0∪p.part 1∪p.part 2); rw [hU]; exact hB)
  · apply one_sector_benzenoid (p.part 1) (p.part 2) (p.part 0) (core 1) (core 2) (core 0)
      (hroot 1) (hroot 2) (hroot 0) (p.graft 2) (p.graft 0)
      (p.disj 1 2 (by decide)) (p.disj 1 0 (by decide)) (p.disj 2 0 (by decide))
      (p.cross 1 2 (by decide)) (p.cross 1 0 (by decide)) (p.cross 2 0 (by decide))
      (ht 1 2 (by decide)) (ht 2 0 (by decide)) (ht 0 1 (by decide))
    rw [show p.part 1∪p.part 2∪p.part 0=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB
  · apply one_sector_benzenoid (p.part 2) (p.part 0) (p.part 1) (core 2) (core 0) (core 1)
      (hroot 2) (hroot 0) (hroot 1) (p.graft 0) (p.graft 1)
      (p.disj 2 0 (by decide)) (p.disj 2 1 (by decide)) (p.disj 0 1 (by decide))
      (p.cross 2 0 (by decide)) (p.cross 2 1 (by decide)) (p.cross 0 1 (by decide))
      (ht 2 0 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide))
    rw [show p.part 2∪p.part 0∪p.part 1=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorCataAcycV1GeometryOnlyV1 3c6259b81a1d24ba3efebb6f3e6e03eed1b4b630; mathematical declarations retained. -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity FluxCycle
theorem no_even_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    (∀ a b, h a b=0) ∧ (∀ a b, v a b=0) ∧ (∀ a b, d a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have AU (a b : ℤ) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp (no_triple H hcata (a,b,true))
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have AD (a b : ℤ) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp (no_triple H hcata (a,b,false))
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨fun a b => by simpa only [AU,AD,add_zero] using (eH a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eV a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eD a b).symm⟩

theorem dual_acyclic (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) :
    (cellGraph.induce (H : Set Cell)).IsAcyclic := by
  classical
  intro u c hc
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  have allzero := no_even_flags H hB hcata h v d
    (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
    (fun a b => flagH (a+1,b) (a,b+1)) heven
  have hadj := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,b,ha⟩ : ∃ a b, φ u=(a,b) := ⟨(φ u).1,(φ u).2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, p.snd=(i,j) := ⟨p.snd.1,p.snd.2,rfl⟩
  have hadj' : p.toSubgraph.Adj (a,b) (i,j) := by simpa only [ha,hb] using hadj
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hadj'
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hadj') with e|e|e|e|e|e
  · rw [e] at H0
    exact H0 (allzero.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [h,sub_add_cancel] using allzero.1 (a-1) b)
  · rw [e] at H0
    exact H0 (allzero.2.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [v,sub_add_cancel] using allzero.2.1 a (b-1))
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 a (b-1))
  · rw [e] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 (a-1) b)

end FluxHex


end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorCataTreeCardV1GeometryOnlyV1 774af4c3f083c589d1753d4eb4ef33d884eb7bac; mathematical declarations retained. -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
lemma cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v) (hd : d∈cellsOf v)
    (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega


lemma corners_card (c : Cell) : (corners c).card=6 := by
  rcases c with ⟨a,b⟩
  unfold corners
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.card_insert_of_notMem,Finset.card_singleton]
  <;> decide


lemma corner_inter_right (a b : ℤ) :
    corners (a,b) ∩ corners (a+1,b) = {(a,b,true),(a,b-1,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma corner_inter_up (a b : ℤ) :
    corners (a,b) ∩ corners (a,b+1) = {(a,b,true),(a-1,b,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma corner_inter_diag (a b : ℤ) :
    corners (a,b) ∩ corners (a+1,b-1) = {(a,b-1,true),(a,b-1,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma overlap_card (c d : Cell) (h : cellGraph.Adj c d) :
    (corners c ∩ corners d).card=2 := by
  rcases c with ⟨a,b⟩
  rcases d with ⟨i,j⟩
  have H := (grid_neighbors a b i j).mp h
  have right (a b : ℤ) : (corners (a,b) ∩ corners (a+1,b)).card=2 := by
    rw [corner_inter_right,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  have up (a b : ℤ) : (corners (a,b) ∩ corners (a,b+1)).card=2 := by
    rw [corner_inter_up,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  have diag (a b : ℤ) : (corners (a,b) ∩ corners (a+1,b-1)).card=2 := by
    rw [corner_inter_diag,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  rcases H with h|h|h|h|h|h <;> rw [h]
  · exact right a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel] using right (a-1) b
  · exact up a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel] using up a (b-1)
  · exact diag a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel,add_sub_cancel_right] using diag (a-1) (b+1)


end FluxHex

end

section
namespace FluxHex
theorem verts_card_tree_core
    (cellsAdj : ∀ {v : Vertex} {c d : Cell}, c∈cellsOf v → d∈cellsOf v → c≠d → cellGraph.Adj c d)
    (cornersCard : ∀ c : Cell, (corners c).card=6)
    (overlapCard : ∀ c d : Cell, cellGraph.Adj c d → (corners c ∩ corners d).card=2)
    (S : Finset Cell) :
    (cellGraph.induce (S : Set Cell)).IsTree → (verts S).card=4*S.card+2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hT
    have hnon : S.Nonempty := by
      obtain ⟨u⟩ := hT.connected.nonempty
      exact ⟨u.val,u.property⟩
    by_cases h1 : S.card=1
    · obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp h1
      simp [verts,cornersCard]
    have htwo : 1<S.card := by have := Finset.card_pos.mpr hnon; omega
    let G := cellGraph.induce (S:Set Cell)
    haveI : Nontrivial ↑(S:Set Cell) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using htwo)
    obtain ⟨u,hu⟩ := hT.exists_vert_degree_one_of_nontrivial
    change (G.neighborFinset u).card=1 at hu
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hu
    have huw : G.Adj u w := by
      rw [←SimpleGraph.mem_neighborFinset,hw]
      simp
    let T := S.erase u.val
    have hwT : w.val∈T := by
      refine Finset.mem_erase.mpr ⟨?_,w.property⟩
      intro e
      exact huw.ne (Subtype.ext e.symm)
    have hTsub : (T : Set Cell)⊆(S:Set Cell) := by
      intro x hx
      exact Finset.mem_of_mem_erase hx
    let f : G.induce ({u}ᶜ : Set ↑(S:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
      ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
        ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>h⟩
    have hsurj : Function.Surjective f := by
      intro x
      let y : ↑(S:Set Cell) := ⟨x.val,hTsub x.property⟩
      have hy : y∈({u}ᶜ:Set ↑(S:Set Cell)) := by
        intro e
        exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
      refine ⟨⟨y,hy⟩,?_⟩
      exact Subtype.ext rfl
    have hu' : G.degree u=1 := by exact hu
    have connT : (cellGraph.induce (T:Set Cell)).Connected :=
      (hT.connected.induce_compl_singleton_of_degree_eq_one hu').map f hsurj
    have acT : (cellGraph.induce (T:Set Cell)).IsAcyclic :=
      hT.isAcyclic.embedding (cellGraph.induceHomOfLE hTsub)
    have hcard := ih T (Finset.erase_ssubset u.property) ⟨connT,acT⟩
    have eq1 : corners u.val ∩ verts T = corners u.val ∩ corners w.val := by
      ext v
      simp only [Finset.mem_inter,vert_iff]
      constructor
      · rintro ⟨hvu,⟨x,hx,hvx⟩⟩
        have hn : x≠u.val := (Finset.mem_erase.mp hx).1
        have adj := cellsAdj ((corner_iff _ _).mp hvu) hvx hn.symm
        let x' : ↑(S:Set Cell) := ⟨x,hTsub hx⟩
        have ha : G.Adj u x' := adj
        have hm : x'∈G.neighborFinset u := by
          rw [SimpleGraph.mem_neighborFinset]
          exact ha
        rw [hw,Finset.mem_singleton] at hm
        have he : x=w.val := congrArg Subtype.val hm
        exact ⟨hvu,(corner_iff _ _).mpr (he ▸ hvx)⟩
      · rintro ⟨hvu,hvw⟩
        exact ⟨hvu,⟨w.val,hwT,(corner_iff _ _).mp hvw⟩⟩
    have eUnion : verts S=corners u.val ∪ verts T := by
      unfold verts
      rw [← Finset.biUnion_insert,Finset.insert_erase u.property]
    have e := Finset.card_union_add_card_inter (corners u.val) (verts T)
    have ee : (corners u.val ∩ corners w.val).card=2 := overlapCard u.val w.val huw
    rw [←eUnion,eq1,cornersCard,ee,hcard] at e
    have ht : T.card+1=S.card := by
      rw [Finset.card_erase_of_mem u.property]
      omega
    omega



end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorCataPrimalPotentialV1GeometryOnlyV1 2551d59e2191b83116d6614c360e6c37e5efd1c3; mathematical declarations retained. -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
open FluxCycle FluxParity
open scoped BigOperators

-- Symmetry of the authentic edge relation, as in @SirMacke's public alternate R1.
lemma isEdge_symm {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : IsEdge H v u := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1.symm, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm]⟩

def primalGraph (H : Finset Cell) : SimpleGraph Vertex := SimpleGraph.fromRel (IsEdge H)

lemma primal_adj (H : Finset Cell) (u v : Vertex) :
    (primalGraph H).Adj u v ↔ IsEdge H u v := by
  constructor
  · intro h
    rcases h.2 with e|e
    · exact e
    · exact isEdge_symm e
  · intro h
    exact ⟨h.1,Or.inl h⟩

lemma primal_lace (H : Finset Cell) {u v : Vertex} (h : (primalGraph H).Adj u v) :
    lace u v := ⟨((primal_adj H u v).mp h).1,((primal_adj H u v).mp h).2.1⟩

noncomputable def ph {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a,b-1,false)
noncomputable def pv {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a-1,b,false)
noncomputable def pd {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a,b,false)

lemma ph_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : ph p a b≠0) : (a,b)∈H ∨ (a+1,b)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_horizontal] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]
lemma pv_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : pv p a b≠0) : (a,b)∈H ∨ (a,b+1)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_vertical] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]
lemma pd_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : pd p a b≠0) : (a+1,b)∈H ∨ (a,b+1)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_diag] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]

lemma up_flag_even {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle) (a b : ℤ) :
    ph p a b+pv p a b+pd p a b=0 := by
  let N : Finset Vertex := {(a,b-1,false),(a-1,b,false),(a,b,false)}
  have hN (y : Vertex) (hy : (primalGraph H).Adj (a,b,true) y) : y∈N := by
    rcases (lace_up a b y).mp (primal_lace H hy) with rfl|rfl|rfl <;> simp [N]
  have e := cycle_neighbor_parity p hp (a,b,true) N hN
  change (∑ y ∈ ({(a,b-1,false),(a-1,b,false),(a,b,false)} : Finset Vertex), flag p (a,b,true) y)=0 at e
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] at e
  unfold ph pv pd
  simpa only [add_assoc] using e

lemma down_flag_even {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle) (a b : ℤ) :
    ph p a (b+1)+pv p (a+1) b+pd p a b=0 := by
  let N : Finset Vertex := {(a,b+1,true),(a+1,b,true),(a,b,true)}
  have hN (y : Vertex) (hy : (primalGraph H).Adj (a,b,false) y) : y∈N := by
    rcases (lace_down a b y).mp (primal_lace H hy) with rfl|rfl|rfl <;> simp [N]
  have e := cycle_neighbor_parity p hp (a,b,false) N hN
  change (∑ y ∈ ({(a,b+1,true),(a+1,b,true),(a,b,true)} : Finset Vertex), flag p (a,b,false) y)=0 at e
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] at e
  unfold ph pv pd
  simp only [add_sub_cancel_right]
  rw [flag_symm p (a,b+1,true) (a,b,false),flag_symm p (a+1,b,true) (a,b,false),
    flag_symm p (a,b,true) (a,b,false)]
  simpa only [add_assoc] using e

theorem primal_potential {H : Finset Cell} (hB : IsBenzenoid H)
    {u : Vertex} (p : (primalGraph H).Walk u u) (hp : p.IsCycle) :
    ∃ P : ℤ→ℤ→ FluxParity.F₂,
      (∀ a b, (a,b)∉H → P a b=0) ∧
      (∀ a b, P (a+1) b+P a b=ph p a b) ∧
      (∀ a b, P a (b+1)+P a b=pv p a b) ∧
      (∀ a b, P (a+1) b+P a (b+1)=pd p a b) := by
  obtain ⟨L,hL⟩ := (H.image Prod.fst).bddBelow
  have lo (a b:ℤ) (ha:a<L) : (a,b)∉H := by
    intro hm
    exact (not_le_of_gt ha) (hL (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hm)))
  have hz : ∀ a<L-1, ∀ b, ph p a b=0 := by
    intro a ha b
    by_contra hn
    rcases ph_mem p a b hn with h|h
    · exact lo a b (by omega) h
    · exact lo (a+1) b (by omega) h
  have vz : ∀ a≤L-1, ∀ b, pv p a b=0 := by
    intro a ha b
    by_contra hn
    rcases pv_mem p a b hn with h|h
    · exact lo a b (by omega) h
    · exact lo a (b+1) (by omega) h
  obtain ⟨P,far,eH,eV,eD⟩ := triangle_potential (L-1) (ph p) (pv p) (pd p) hz vz
    (up_flag_even p hp) (down_flag_even p hp)
  have hcH (a b : ℤ) (h1:(a,b)∉H) (h2:(a+1,b)∉H) : P (a+1) b=P a b := by
    apply eq_of_sum_zero
    rw [eH]
    by_contra hn
    rcases ph_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have hcV (a b : ℤ) (h1:(a,b)∉H) (h2:(a,b+1)∉H) : P a (b+1)=P a b := by
    apply eq_of_sum_zero
    rw [eV]
    by_contra hn
    rcases pv_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have hcD (a b : ℤ) (h1:(a+1,b)∉H) (h2:(a,b+1)∉H) : P (a+1) b=P a (b+1) := by
    apply eq_of_sum_zero
    rw [eD]
    by_contra hn
    rcases pd_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell))
      (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      P c.1.1 c.1.2=P e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change P a b=P i j
    rcases (grid_neighbors a b i j).mp ha with e|e|e|e|e|e
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      exact (hcH a b hc he).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcH (a-1) b he (by simpa only [sub_add_cancel] using hc)
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      exact (hcV a b hc he).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcV a (b-1) he (by simpa only [sub_add_cancel] using hc)
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using (hcD a (b-1) he (by simpa only [sub_add_cancel] using hc)).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcD (a-1) b (by simpa only [sub_add_cancel] using hc) he
  refine ⟨P,?_,eH,eV,eD⟩
  intro a b hc
  have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => P c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(L-1,0),lo _ _ (by omega)⟩
  exact e.trans (far (L-1) le_rfl 0)

end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorCataSupportV1GeometryOnlyV1 102aa1b3da3e057fc521d9db8a5d019c8aa9142f; mathematical declarations retained. -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
open FluxParity FluxCycle
noncomputable def selected (H:Finset Cell) (P : ℤ→ℤ→FluxParity.F₂) : Finset Cell := by
  classical
  exact H.filter (fun c=>P c.1 c.2≠0)

lemma selected_iff (H : Finset Cell) (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0) (c:Cell) :
    c∈selected H P ↔ P c.1 c.2≠0 := by
  classical
  unfold selected
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  · intro h
    have hm : c∈H := by
      by_contra hn
      exact h (Pzero c.1 c.2 (by simpa using hn))
    exact Finset.mem_filter.mpr ⟨hm,h⟩

lemma flag0_outside {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (w x : Vertex) (hn : w∉p.support) : flag p w x=0 := by
  by_contra h
  exact hn (p.mem_support_of_adj_toSubgraph ((flag_nonzero p w x).mp h))

lemma uniform_outside {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (P : ℤ→ℤ→FluxParity.F₂)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (w : Vertex) (hn : w∉p.support) (c d : Cell)
    (hc : c∈cellsOf w) (hd : d∈cellsOf w) : P c.1 c.2=P d.1 d.2 := by
  rcases w with ⟨a,b,t⟩
  cases t
  · have h1 : P (a+1) (b+1)=P a (b+1) := by
      apply eq_of_sum_zero
      rw [eH,ph,add_sub_cancel_right,flag_symm]
      exact flag0_outside p _ _ hn
    have h2 : P (a+1) (b+1)=P (a+1) b := by
      apply eq_of_sum_zero
      rw [eV,pv,add_sub_cancel_right,flag_symm]
      exact flag0_outside p _ _ hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> simp [←h1,←h2]
  · have h1 : P (a+1) b=P a b := by
      apply eq_of_sum_zero
      rw [eH,ph]
      exact flag0_outside p _ _ hn
    have h2 : P a (b+1)=P a b := by
      apply eq_of_sum_zero
      rw [eV,pv]
      exact flag0_outside p _ _ hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> simp [h1,h2]


lemma up_common_selected {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (laceU : ∀ a b (w : Vertex), lace (a,b,true) w ↔
      w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false))
    (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (eD : ∀ a b, P (a+1) b+P a (b+1)=pd p a b)
    (a b : ℤ) (y : Vertex) (hadj : p.toSubgraph.Adj (a,b,true) y) :
    ∃ c ∈ cellsOf (a,b,true) ∩ cellsOf y, c∈selected H P := by
  have nz := (flag_nonzero p _ _).mpr hadj
  rcases (laceU a b y).mp (primal_lace H (p.toSubgraph.adj_sub hadj)) with rfl|rfl|rfl
  · have hn : P (a+1) b+P a (b+1)≠0 := by rw [eD,pd]; exact nz
    rw [inter_diag]
    by_cases h : P (a+1) b=0
    · exact ⟨(a,b+1),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a+1,b),by simp,(selected_iff H P Pzero _).mpr h⟩
  · have hn : P (a+1) b+P a b≠0 := by rw [eH,ph]; exact nz
    rw [inter_horizontal]
    by_cases h : P (a+1) b=0
    · exact ⟨(a,b),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a+1,b),by simp,(selected_iff H P Pzero _).mpr h⟩
  · have hn : P a (b+1)+P a b≠0 := by rw [eV,pv]; exact nz
    rw [inter_vertical]
    by_cases h : P a (b+1)=0
    · exact ⟨(a,b),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a,b+1),by simp,(selected_iff H P Pzero _).mpr h⟩

lemma common_selected {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (laceU : ∀ a b (w : Vertex), lace (a,b,true) w ↔
      w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false))
    (laceD : ∀ a b (w : Vertex), lace (a,b,false) w ↔
      w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true))
    (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (eD : ∀ a b, P (a+1) b+P a (b+1)=pd p a b)
    (x y : Vertex) (hadj : p.toSubgraph.Adj x y) :
    ∃ c ∈ cellsOf x ∩ cellsOf y, c∈selected H P := by
  rcases x with ⟨a,b,t⟩
  cases t
  · rcases (laceD a b y).mp (primal_lace H (p.toSubgraph.adj_sub hadj)) with rfl|rfl|rfl
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD a b _ hadj.symm
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD a (b+1) _ hadj.symm
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD (a+1) b _ hadj.symm
  · exact up_common_selected p laceU P Pzero eH eV eD a b y hadj

theorem selected_support_core {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (P : ℤ→ℤ→ZMod 2) (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (uniform : ∀ (w:Vertex), w∉p.support → ∀ c d : Cell,
      c∈cellsOf w → d∈cellsOf w → P c.1 c.2=P d.1 d.2)
    (common : ∀ x y : Vertex, p.toSubgraph.Adj x y →
      ∃ c ∈ cellsOf x ∩ cellsOf y, c∈selected H P)
    (w : Vertex) : w∈verts (selected H P) ↔ w∈p.support := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c,hc,hcv⟩ := (vert_iff _ w).mp h
    have hnz := (selected_iff H P Pzero c).mp hc
    apply no_triple H hcata w
    intro d hd
    by_contra hd0
    exact hnz ((uniform w hn c d hcv hd).trans
      (Pzero d.1 d.2 (by simpa using hd0)))
  · intro h
    have hn := hp.ncard_neighborSet_toSubgraph_eq_two h
    have he : 0<(p.toSubgraph.neighborSet w).ncard := by rw [hn]; decide
    obtain ⟨y,hy⟩ := (Set.ncard_pos (p.finite_neighborSet_toSubgraph (w:=w))).mp he
    obtain ⟨c,hc,hs⟩ := common w y hy
    exact (vert_iff _ w).mpr ⟨c,hs,(Finset.mem_inter.mp hc).1⟩

end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorCataPermV1GeometryOnlyV1 f7337fb54fcec3792613703abf3c1e50c4188245; mathematical declarations retained. -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxConnected
theorem connected_colors {V C : Type*} (G : SimpleGraph C) {J : SimpleGraph V} {u : V}
    (p : J.Walk u u) (S : Set C) (incident : V→C→Prop)
    (hsup : ∀ w∈p.support, ∃ c∈S, incident w c)
    (hcover : ∀ c∈S, ∃ w∈p.support, incident w c)
    (hpair : ∀ w c d, incident w c → incident w d → c≠d → G.Adj c d)
    (hcommon : ∀ x y, p.toSubgraph.Adj x y → ∃ c∈S, incident x c ∧ incident y c) :
    (G.induce S).Connected := by
  classical
  let K := G.induce S
  have existsPick (w : p.toSubgraph.verts) : ∃ c∈S,incident w.val c :=
    hsup w.val (p.mem_verts_toSubgraph.mp w.property)
  let pick (w : p.toSubgraph.verts) : S :=
    ⟨Classical.choose (existsPick w),(Classical.choose_spec (existsPick w)).1⟩
  have pick_mem (w : p.toSubgraph.verts) : incident w.val (pick w).val :=
    (Classical.choose_spec (existsPick w)).2
  have reach_at (w : p.toSubgraph.verts) (c : S)
      (hc:incident w.val c.val) : K.Reachable (pick w) c := by
    by_cases h : pick w=c
    · rw [h]
    · apply SimpleGraph.Adj.reachable
      exact hpair w.val (pick w).val c.val (pick_mem w) hc (fun e=>h (Subtype.ext e))
  have picked_edge (x y : p.toSubgraph.verts) (e : p.toSubgraph.coe.Adj x y) :
      K.Reachable (pick x) (pick y) := by
    obtain ⟨c,hs,hcx,hcy⟩ := hcommon x.val y.val e
    let c' : S := ⟨c,hs⟩
    exact (reach_at x c' hcx).trans (reach_at y c' hcy).symm
  have reach_pick (x y : p.toSubgraph.verts) : K.Reachable (pick x) (pick y) := by
    obtain ⟨q⟩ := p.toSubgraph_connected x y
    induction q with
    | nil => rfl
    | cons h q ih => exact (picked_edge _ _ h).trans ih
  rw [SimpleGraph.connected_iff]
  constructor
  · intro c d
    obtain ⟨x,hx,hxc⟩ := hcover c.val c.property
    obtain ⟨y,hy,hyd⟩ := hcover d.val d.property
    let x' : p.toSubgraph.verts := ⟨x,p.mem_verts_toSubgraph.mpr hx⟩
    let y' : p.toSubgraph.verts := ⟨y,p.mem_verts_toSubgraph.mpr hy⟩
    exact (reach_at x' c hxc).symm.trans ((reach_pick x' y').trans (reach_at y' d hyd))
  · exact ⟨pick ⟨u,p.start_mem_verts_toSubgraph⟩⟩
end FluxConnected

end

section

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph
namespace FluxPermCycle

theorem cycleType_mod_of_graph {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hcyc : ∀ (u : α) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (σ : Perm α) (hσ : ∀ i, σ i≠i→G.Adj (σ i) i) :
    ∀ n∈σ.cycleType, n%4=2 := by
  classical
  intro n hn
  have hn2 := Equiv.Perm.two_le_of_mem_cycleType hn
  by_cases h2 : n=2
  · simp [h2]
  have h3 : 2<n := by omega
  obtain ⟨c,τ,heq,hd,hc,hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hn
  obtain ⟨x,hx⟩ := hc.nonempty_support
  have hcOn : c.IsCycleOn (c.support:Set α) := by
    have e : (c.support:Set α)={i|c i≠i} := by ext i; simp [Equiv.Perm.mem_support]
    rw [e]
    exact hc.isCycleOn
  haveI : NeZero n := ⟨by omega⟩
  let f (i : Fin n) : α := (c^i.val) x
  have hinj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    have hh := (hcOn.pow_apply_eq_pow_apply hx).mp e
    rw [hcard, Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hh
    exact hh
  have hmov (i : Fin n) : c (f i)≠ f i :=
    Equiv.Perm.mem_support.mp (Equiv.Perm.pow_apply_mem_support.mpr hx)
  have hsame (i : Fin n) : σ (f i)=c (f i) := by
    rw [heq,Equiv.Perm.mul_apply, (hd (f i)).resolve_left (hmov i)]
  have hone : (1:Fin n).val=1 := by simp [Fin.val_one, Nat.mod_eq_of_lt (show 1<n by omega)]
  have step (i : Fin n) : f (i+1)=c (f i) := by
    unfold f
    rw [←Equiv.Perm.mul_apply, ←pow_succ']
    apply (hcOn.pow_apply_eq_pow_apply hx).mpr
    rw [hcard, Nat.ModEq, Fin.val_add, hone, Nat.mod_mod]
  have edge_step (i : Fin n) : G.Adj (f (i+1)) (f i) := by
    rw [step, ←hsame]
    exact hσ (f i) (by rw [hsame]; exact hmov i)
  let g : cycleGraph n →g G :=
    ⟨f, fun {a b} h => by
      rcases cycleGraph_adj'.mp h with h|h
      · have e : a-b=(1:Fin n) := Fin.ext (h.trans hone.symm)
        have e' : a=b+1 := by
          have hh := sub_eq_iff_eq_add.mp e
          simpa [add_comm] using hh
        rw [e']
        exact edge_step b
      · have e : b-a=(1:Fin n) := Fin.ext (h.trans hone.symm)
        have e' : b=a+1 := by
          have hh := sub_eq_iff_eq_add.mp e
          simpa [add_comm] using hh
        rw [e']
        exact (edge_step a).symm⟩
  have contains : cycleGraph n ⊑ G := ⟨⟨g,hinj⟩⟩
  obtain ⟨y,p,hp,hlen⟩ := (cycleGraph_isContained_iff h3).mp contains
  simpa only [hlen] using hcyc y p hp

lemma cycle_support_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) : p.support.toFinset.card=p.length := by
  have E : p.support.toFinset=p.dropLast.support.toFinset := by
    rw [←p.support_dropLast_concat hp.not_nil]
    ext x
    simp only [List.mem_toFinset,List.mem_append,List.mem_singleton]
    exact ⟨fun h=>h.elim id (fun e=>e ▸ p.dropLast.start_mem_support),Or.inl⟩
  have hn : p.dropLast.support.Nodup := by
    rw [p.support_dropLast hp.not_nil]
    exact hp.nodup_dropLast_support
  rw [E,List.toFinset_card_of_nodup hn,SimpleGraph.Walk.length_support,p.length_dropLast_add_one hp.not_nil]

end FluxPermCycle

end


end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorCataCycleV1GeometryOnlyV1 c0baab0b0ed2dc6b6db9efd52b6725d4fbc77cce; mathematical declarations retained. -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
theorem primal_cycle_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    {u : Vertex} (p : (primalGraph H).Walk u u) (hp : p.IsCycle) :
    p.length%4=2 := by
  obtain ⟨P,hzero,eH,eV,eD⟩ := primal_potential hB p hp
  classical
  let S := selected H P
  have hsub : S⊆H := fun x hx => (Finset.mem_filter.mp hx).1
  have hverts : ∀ w : Vertex, w∈verts S ↔ w∈p.support :=
    selected_support_core p hp hcata P hzero (uniform_outside p P eH eV)
      (common_selected p lace_up lace_down P hzero eH eV eD)
  have hconn : (cellGraph.induce (S : Set Cell)).Connected :=
    FluxConnected.connected_colors cellGraph p (S : Set Cell)
      (fun w c => c ∈ cellsOf w)
      (fun w hw => (vert_iff S w).mp ((hverts w).mpr hw))
      (fun c hc => by
        let w : Vertex := (c.1,c.2,true)
        have he : c ∈ cellsOf w := by simp [w,cellsOf]
        exact ⟨w,(hverts w).mp ((vert_iff S w).mpr ⟨c,hc,he⟩),he⟩)
      (fun _ _ _ h1 h2 hn => cells_adj h1 h2 hn)
      (fun x y h => by
        obtain ⟨c,hc,hs⟩ := common_selected p lace_up lace_down P hzero eH eV eD x y h
        exact ⟨c,hs,(Finset.mem_inter.mp hc).1,(Finset.mem_inter.mp hc).2⟩)
  have hsub' : (S : Set Cell) ⊆ (H : Set Cell) := hsub
  have hacyc : (cellGraph.induce (S:Set Cell)).IsAcyclic :=
    (dual_acyclic H hB hcata).embedding (cellGraph.induceHomOfLE hsub')
  have hc := verts_card_tree_core cells_adj corners_card overlap_card S ⟨hconn,hacyc⟩
  have e : verts S=p.support.toFinset := by
    classical
    ext w
    simpa only [List.mem_toFinset] using hverts w
  rw [e, FluxPermCycle.cycle_support_card p hp] at hc
  omega

theorem finite_primal_cycle_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (u : verts H) (p : ((primalGraph H).induce (verts H:Set Vertex)).Walk u u)
    (hp : p.IsCycle) : p.length%4=2 := by
  classical
  let φ : (primalGraph H).induce (verts H:Set Vertex) →g primalGraph H :=
    ⟨Subtype.val, fun {_ _} h=>h⟩
  let q := p.map φ
  have hq : q.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hp
  simpa only [q,SimpleGraph.Walk.length_map] using primal_cycle_mod H hB hcata q hq

theorem actual_cycleType_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v ∩ H).card≤2)
    (σ : Equiv.Perm (verts H))
    (hσ : ∀ i, σ i≠i → IsEdge H (σ i).val i.val) :
    ∀ n∈σ.cycleType,n%4=2 := by
  classical
  let G := (primalGraph H).induce (verts H:Set Vertex)
  exact FluxPermCycle.cycleType_mod_of_graph G (finite_primal_cycle_mod H hB hcata) σ
    (fun i hi => (primal_adj H (σ i).val i.val).mpr (hσ i hi))

end FluxHex


end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorArtificialCycleV3GeometryOnlyV1 20b0381f819b446cd41feeec4d1238b02ec23632; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxPermCycle

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph

/-- A directed nonphysical arc between two distinct terminal vertices may be
    replaced by the two actual spokes through a new central vertex. Therefore
    its augmented cycle has length 2 mod 4, and the original cycle length is
    1 mod 4, without assuming that all other cycles are simple face boundaries. -/
theorem one_artificial_cycle_mod {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o : β) (ho : ∀ x, f x≠o)
    (a b : α) (hab : a≠b) (hoa : G.Adj o (f a)) (hob : G.Adj (f b) o)
    (c : Perm α) (hc : c.IsCycle) (hca : c a=b)
    (hedge : ∀ i, c i≠i → i≠a → G.Adj (f (c i)) (f i)) :
    c.support.card % 4=1 := by
  classical
  let n := c.support.card
  have ha : a∈c.support := Equiv.Perm.mem_support.mpr (by rw [hca]; exact hab.symm)
  have hcOn : c.IsCycleOn (c.support : Set α) := by
    have e : (c.support : Set α)={i|c i≠i} := by ext i; simp [Equiv.Perm.mem_support]
    rw [e]
    exact hc.isCycleOn
  have hn : 2≤n := by
    change 2≤c.support.card
    apply Finset.one_lt_card.mpr
    exact ⟨a,ha,b,by rw [←hca]; exact Equiv.Perm.apply_mem_support.mpr ha,hab⟩
  haveI : NeZero (n+1) := ⟨by omega⟩
  let e (i : Fin (n+1)) : ℕ := if i.val=0 then 0 else i.val-1
  let F (i : Fin (n+1)) : β := if i.val=1 then o else f ((c^(e i)) a)
  have he (i : Fin (n+1)) : e i<n := by
    unfold e
    split <;> omega
  have hinj : Function.Injective F := by
    intro i j h
    apply Fin.ext
    by_cases hi : i.val=1
    · by_cases hj : j.val=1
      · omega
      · exact False.elim (ho _ (by simpa [F,hi,hj] using h.symm))
    · by_cases hj : j.val=1
      · exact False.elim (ho _ (by simpa [F,hi,hj] using h))
      · have hh : (c^(e i)) a=(c^(e j)) a := f.injective (by simpa [F,hi,hj] using h)
        have hmod := (hcOn.pow_apply_eq_pow_apply ha).mp hh
        change e i % n = e j % n at hmod
        rw [Nat.mod_eq_of_lt (he i),Nat.mod_eq_of_lt (he j)] at hmod
        unfold e at hmod
        split at hmod <;> split at hmod <;> omega
  have h0 : F (0 : Fin (n+1)) = f a := by
    simp [F,e]
  have h1 : F (1 : Fin (n+1)) = o := by
    simp [F,Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
  have hone : (1:Fin (n+1)).val=1 := by simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
  have hp0 (r : ℕ) (hr : 0<r) (hrn : r<n) : (c^r) a≠a := by
    intro h
    have hh := (hcOn.pow_apply_eq_pow_apply ha).mp (show (c^r) a=(c^0) a by simpa using h)
    change r % n=0 % n at hh
    rw [Nat.mod_eq_of_lt hrn,Nat.zero_mod] at hh
    omega
  have hcycle : (c^n) a=a := by
    have hh : n % n = 0 % n := by simp
    have hh' : (c^n) a=(c^0) a := (hcOn.pow_apply_eq_pow_apply ha).mpr hh
    simpa using hh'
  have edge_step (i : Fin (n+1)) : G.Adj (F (i+1)) (F i) := by
    by_cases hi0 : i.val=0
    · have h : i=0 := Fin.ext hi0
      subst i
      simpa only [zero_add,h0,h1] using hoa
    by_cases hi1 : i.val=1
    · have hh : i=1 := Fin.ext (hi1.trans hone.symm)
      have hi2 : (i+1).val=2 := by
        rw [Fin.val_add,hi1,hone,Nat.mod_eq_of_lt (show 2<n+1 by omega)]
      have hF2 : F (i+1)=f b := by
        unfold F e
        rw [hi2]
        norm_num
        exact hca
      rw [hF2,hh,h1]
      exact hob
    have hprev : 0 < i.val-1 ∧ i.val-1 < n := by omega
    let x := (c^(i.val-1)) a
    have hmove : c x≠x := Equiv.Perm.mem_support.mp (Equiv.Perm.pow_apply_mem_support.mpr ha)
    have hxa : x≠a := hp0 _ hprev.1 hprev.2
    have hFi : F i=f x := by
      unfold F e x
      rw [if_neg hi1,if_neg hi0]
    have hsucc : F (i+1)=f (c x) := by
      by_cases hil : i.val=n
      · have he' : (i+1).val=0 := by rw [Fin.val_add,hil,hone,Nat.mod_self]
        have e0 : i+1=0 := Fin.ext he'
        rw [e0,h0]
        congr 1
        rw [show c x=(c^n) a by
          unfold x
          rw [←Perm.mul_apply,←pow_succ',show i.val-1+1=n by omega],hcycle]
      · have he' : (i+1).val=i.val+1 := by
          rw [Fin.val_add,hone,Nat.mod_eq_of_lt (by omega)]
        simp only [F,he',show i.val+1≠1 by omega,if_false,e,show i.val+1≠0 by omega,
          Nat.add_sub_cancel]
        congr 1
        unfold x
        rw [←Perm.mul_apply,←pow_succ',show i.val-1+1=i.val by omega]
    rw [hsucc,hFi]
    exact hedge x hmove hxa
  let g : cycleGraph (n+1) →g G :=
    ⟨F,fun {i j} h => by
      rcases cycleGraph_adj'.mp h with h|h
      · have h' : i-j=(1:Fin (n+1)) := Fin.ext (h.trans hone.symm)
        have e' : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact edge_step j
      · have h' : j-i=(1:Fin (n+1)) := Fin.ext (h.trans hone.symm)
        have e' : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact (edge_step i).symm⟩
  have hcont : cycleGraph (n+1) ⊑ G := ⟨⟨g,hinj⟩⟩
  obtain ⟨y,p,hp,hlen⟩ := (cycleGraph_isContained_iff (show 2<n+1 by omega)).mp hcont
  have hp' := hcyc y p hp
  rw [hlen] at hp'
  change n%4=1
  omega

theorem one_artificial_cycleType {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o : β) (ho : ∀ x, f x≠o)
    (a b : α) (hab : a≠b) (hoa : G.Adj o (f a)) (hob : G.Adj (f b) o)
    (σ : Perm α) (hσ : σ a=b)
    (hedge : ∀ i, σ i≠i → i≠a → G.Adj (f (σ i)) (f i)) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ l∈rest,l%4=2 := by
  classical
  let c := σ.cycleOf a
  have ha : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [hσ]; exact hab.symm)
  have hc : c∈σ.cycleFactorsFinset := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
  have hcc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hsame := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  have hca : c a=b := by rw [show c a=σ a from Equiv.Perm.cycleOf_apply_self _ _,hσ]
  have Lpar := one_artificial_cycle_mod G hcyc f o ho a b hab hoa hob c hcc hca
    (fun i hi hia => by rw [hsame i (Equiv.Perm.mem_support.mpr hi)]; exact hedge i (by rwa [←hsame i (Equiv.Perm.mem_support.mpr hi)]) hia)
  let τ := σ*c⁻¹
  have hd : Equiv.Perm.Disjoint τ c := Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  have hs : σ=τ*c := by simp [τ]
  refine ⟨c.support.card,τ.cycleType,?_,Lpar,?_⟩
  · rw [hs,hd.cycleType_mul,hcc.cycleType]
    rw [add_comm,Multiset.singleton_add]
  · let J := G.comap f
    have hJ (u : α) (p : J.Walk u u) (hp : p.IsCycle) : p.length%4=2 := by
      let g : J →g G := ⟨f,fun {_ _} h=>h⟩
      have h := hcyc (f u) (p.map g) ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hp)
      simpa only [SimpleGraph.Walk.length_map] using h
    apply cycleType_mod_of_graph J hJ τ
    intro i hi
    have hci : c i=i := (hd i).resolve_left hi
    have hia : i≠a := by intro e; subst i; rw [hca] at hci; exact hab hci.symm
    have hi' : σ i=τ i := by rw [hs,Perm.mul_apply,hci]
    change G.Adj (f (τ i)) (f i)
    rw [←hi']
    exact hedge i (by rwa [hi']) hia


end Astra2.BenzenoidOneInterior.Geometry.FluxPermCycle

end
/- Exact own role source BenzenoidOneInteriorSectorParityV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1 48644c7e5186a12be88f19edfa3d52ea18597623; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset Equiv

def sectorWithoutCenter {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (verts (p.part i)).erase (a,b,s)

def terminalInSector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    sectorWithoutCenter p i :=
  ⟨terminal a b s k,Finset.mem_erase.mpr ⟨terminal_ne_center a b s k,
    (actual_terminal_in_sector_iff p i k).mpr hik⟩⟩

theorem sector_all_cycle_parity {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {u : Vertex} (q : (primalGraph (p.part i)).Walk u u) (hq : q.IsCycle) :
    q.length%4=2 := by
  exact primal_cycle_mod (p.part i)
    (partition_sectors_benzenoid _ H p hB (coreCells_adj a b s) i)
    (actual_sector_no_triple H a b s huniq p i) q hq

/-- All principal induced subgraphs of a physical sector inherit ordinary
    permutation cycle parity. -/
theorem sector_principal_cycleType {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (U : Finset Vertex) (σ : Perm U)
    (hσ : ∀ x, σ x≠x → IsEdge (p.part i) (σ x).val x.val) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.induce (U : Set Vertex)
  have hc (u : U) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    let f : J →g G := ⟨Subtype.val,fun {_ _} h=>h⟩
    have hh := sector_all_cycle_parity hB huniq p i (q.map f)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=f) Subtype.val_injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx => (primal_adj (p.part i) (σ x).val x.val).mpr (hσ x hx))

/-- The selected cofactor permutations of the true physical center-deleted
    sector have one length 1 mod 4 cycle and ordinary other cycles. -/
theorem sector_special_cycleType {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l)
    (σ : Perm (sectorWithoutCenter p i))
    (hσ : σ (terminalInSector p i k hik)=terminalInSector p i l hil)
    (hedge : ∀ x, σ x≠x → x≠terminalInSector p i k hik →
      IsEdge (p.part i) (σ x).val x.val) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ n∈rest,n%4=2 := by
  let G := primalGraph (p.part i)
  let f : sectorWithoutCenter p i ↪ Vertex := ⟨Subtype.val,Subtype.val_injective⟩
  let u := terminalInSector p i k hik
  let v := terminalInSector p i l hil
  have huv : u≠v := fun h => hkl (terminal_injective a b s (congrArg Subtype.val h))
  have ho : ∀ x, f x≠(a,b,s) := fun x => (Finset.mem_erase.mp x.property).1
  have hua : G.Adj (a,b,s) (f u) := (primal_adj _ _ _).mpr
    ((actual_sector_center_neigh p i _).mpr ⟨k,hik,rfl⟩)
  have hva : G.Adj (f v) (a,b,s) := ((primal_adj (p.part i) (a,b,s) (f v)).mpr
    ((actual_sector_center_neigh p i _).mpr ⟨l,hil,rfl⟩)).symm
  exact FluxPermCycle.one_artificial_cycleType G
    (fun _ q hq => sector_all_cycle_parity hB huniq p i q hq)
    f (a,b,s) ho u v huv hua hva σ hσ
    (fun x hx hxu => (primal_adj _ _ _).mpr (hedge x hx hxu))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorVertexEquivV3GeometryOnlyV1PhysicalRepairV1EraseRepairV1 44b9cc6ed9df4c100d299bfddb1fba018b07fe46; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

noncomputable def sectorInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (sectorWithoutCenter p i).filter (fun v => ∀ k : Fin 3, v≠terminal a b s k)

lemma sectorInterior_mem_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    v∈sectorInterior p i ↔ v∈verts (p.part i) ∧ v≠(a,b,s) ∧ ∀ k, v≠terminal a b s k := by
  classical
  simp only [sectorInterior,sectorWithoutCenter,Finset.mem_filter,Finset.mem_erase]
  tauto

def sectorEnds (i : Fin 3) : Fin 2 → Fin 3 := ![i+1,i+2]

lemma sectorEnds_ne (i : Fin 3) (k : Fin 2) : i≠sectorEnds i k := by
  fin_cases i <;> fin_cases k <;> decide

lemma sectorEnds_injective (i : Fin 3) : Function.Injective (sectorEnds i) := by
  fin_cases i <;> decide

lemma sectorEnds_cover (i k : Fin 3) (h : i≠k) : ∃ j : Fin 2, sectorEnds i j=k := by
  fin_cases i <;> fin_cases k <;> simp_all <;> decide

noncomputable def nextInInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    sectorInterior p i :=
  ⟨terminalNext a b s i (sectorEnds i j),(sectorInterior_mem_iff p i _).mpr
    ⟨actual_sector_terminal_next_mem p i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_center a b s i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_terminal a b s i (sectorEnds i j)⟩⟩

lemma nextInInterior_injective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextInInterior p i) := by
  intro j k h
  by_contra hne
  exact terminalNext_inj_offdiag a b s i (sectorEnds i j) (sectorEnds i k)
    (sectorEnds_ne i j) (sectorEnds_ne i k) (fun h => hne (sectorEnds_injective i h))
    (congrArg Subtype.val h)

noncomputable def localSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) → sectorWithoutCenter p i
  | Sum.inl v => ⟨v.val,Finset.mem_filter.mp v.property |>.1⟩
  | Sum.inr j => terminalInSector p i (sectorEnds i j) (sectorEnds_ne i j)

theorem localSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Bijective (localSectorVertex p i) := by
  classical
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · have h' : j.val=k.val := congrArg (fun w : sectorWithoutCenter p i => w.val) h
      exact congrArg Sum.inl (Subtype.ext h')
    · exact False.elim ((sectorInterior_mem_iff p i j.val).mp j.property |>.2.2 _ (congrArg Subtype.val h))
    · exact False.elim ((sectorInterior_mem_iff p i k.val).mp k.property |>.2.2 _ (congrArg Subtype.val h.symm))
    · congr 1
      exact sectorEnds_injective i (terminal_injective a b s (congrArg Subtype.val h))
  · intro v
    by_cases h : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h
      have hk' : i≠k := (actual_terminal_in_sector_iff p i k).mp
        (hk ▸ (Finset.mem_erase.mp v.property).2)
      obtain ⟨j,hj⟩ := sectorEnds_cover i k hk'
      refine ⟨Sum.inr j,Subtype.ext ?_⟩
      change terminal a b s (sectorEnds i j)=v.val
      rw [hj,hk]
    · have h' : v.val∈sectorInterior p i := Finset.mem_filter.mpr ⟨v.property,fun k e=>h ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨v.val,h'⟩,Subtype.ext rfl⟩

noncomputable def localSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ≃ sectorWithoutCenter p i :=
  Equiv.ofBijective _ (localSectorVertex_bijective p i)

abbrev ThreeSectorIndex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :=
  (Σ i : Fin 3, sectorInterior p i) ⊕ (Fin 3 ⊕ Unit)

noncomputable def globalSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    ThreeSectorIndex p → verts H
  | Sum.inl ⟨i,v⟩ => ⟨v.val,(sector_vertex_cover p _).mpr
      ⟨i,((sectorInterior_mem_iff p i v.val).mp v.property).1⟩⟩
  | Sum.inr (Sum.inl k) => ⟨terminal a b s k,by
      obtain ⟨i,hik⟩ := exists_ne k
      exact (sector_vertex_cover p _).mpr ⟨i,(actual_terminal_in_sector_iff p i k).mpr hik⟩⟩
  | Sum.inr (Sum.inr _) => ⟨(a,b,s),(sector_vertex_cover p _).mpr ⟨0,actual_center_in_sector p 0⟩⟩

theorem globalSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    Function.Bijective (globalSectorVertex p) := by
  classical
  have int_m (i : Fin 3) (v : sectorInterior p i) := (sectorInterior_mem_iff p i v.val).mp v.property
  constructor
  · intro x y he
    have e := congrArg Subtype.val he
    rcases x with ⟨i,u⟩|x <;> rcases y with ⟨j,v⟩|y
    · change u.val=v.val at e
      have hj := (int_m j v).1
      rw [←e] at hj
      have hij := sector_interior_unique p u.val (int_m i u).2.1 (int_m i u).2.2 i j (int_m i u).1 hj
      subst j
      have e' : u=v := Subtype.ext e
      subst v
      rfl
    · rcases y with k|_
      · exact False.elim ((int_m i u).2.2 k e)
      · exact False.elim ((int_m i u).2.1 e)
    · rcases x with k|_
      · exact False.elim ((int_m j v).2.2 k e.symm)
      · exact False.elim ((int_m j v).2.1 e.symm)
    · rcases x with k|x <;> rcases y with l|y
      · change terminal a b s k=terminal a b s l at e
        have hkl := terminal_injective a b s e
        subst l; rfl
      · exact False.elim (terminal_ne_center a b s k e)
      · exact False.elim (terminal_ne_center a b s l e.symm)
      · cases x; cases y; rfl
  · intro v
    by_cases h : v.val=(a,b,s)
    · exact ⟨Sum.inr (Sum.inr ()),Subtype.ext h.symm⟩
    by_cases h' : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h'
      exact ⟨Sum.inr (Sum.inl k),Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (sector_vertex_cover p v.val).mp v.property
      have hm := (sectorInterior_mem_iff p i v.val).mpr ⟨hi,h,fun k e=>h' ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨i,⟨v.val,hm⟩⟩,Subtype.ext rfl⟩

noncomputable def globalSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ≃ verts H :=
  Equiv.ofBijective _ (globalSectorVertex_bijective p)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorWeightedDetV2NarrowV2 2e5649afe62a3a0cf7bfbb61e2e35c25b80694a7; mathematical declarations retained. -/
section
/- Adapted signed permutation cycle identities from merged public catacondensed
proof da5a685f45c503ac9cbaecb17279c101bb1cbfee. This generalized determinant bound
allows arbitrary nonnegative real amplitudes and zero diagonal entries. -/
open Matrix Complex Finset
open Equiv
open scoped BigOperators
namespace Astra2.BenzenoidOneInterior.WeightedDet
lemma phase_power (n : ℕ) (hn : n % 4 = 2) :
    (Complex.I : ℂ)^n = -1 := by
  rw [show n=4*(n/4)+2 by omega, pow_add, pow_mul]
  simp [Complex.I_pow_four, Complex.I_sq]

lemma even_sign_power (n : ℕ) (hn : n % 4 = 2) :
    (-1 : ℂ)^n = 1 := by
  rw [show n=4*(n/4)+2 by omega, pow_add, pow_mul]
  norm_num

lemma sign_times_I (s : Multiset ℕ) (hs : ∀ n ∈ s, n%4=2) :
    (-1:ℂ)^(s.sum+s.card)*Complex.I^s.sum=1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    have hn := hs n (by simp)
    have hrest := ih (fun m hm => hs m (by simp [hm]))
    simp only [Multiset.sum_cons, Multiset.card_cons]
    rw [show n+s.sum+(s.card+1)=n+1+(s.sum+s.card) by omega,
      pow_add (-1:ℂ) (n+1) (s.sum+s.card),pow_succ (-1:ℂ) n,
      even_sign_power n hn,one_mul,pow_add Complex.I n s.sum,phase_power n hn]
    rw [show (-1:ℂ)*(-1)^(s.sum+s.card)*(-1*Complex.I^s.sum)=
      (-1)^(s.sum+s.card)*Complex.I^s.sum by ring,hrest]

lemma perm_sign_I {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
    (hs : ∀ n ∈ σ.cycleType, n%4=2) :
    (((Equiv.Perm.sign σ : ℤ) : ℂ)) * Complex.I ^ σ.support.card = 1 := by
  rw [← σ.sum_cycleType, Equiv.Perm.sign_of_cycleType]
  norm_num only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  exact sign_times_I _ hs


noncomputable def weightedPhaseMatrix {ι : Type*} [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ) : Matrix ι ι ℂ := by
  classical
  exact fun i j => if i=j then (amp i j : ℂ)
    else if R i j then Complex.I*(amp i j:ℂ)*z i j else 0

noncomputable def signedTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (σ : Perm ι) :=
  (((Equiv.Perm.sign σ : ℤ):ℂ)) * ∏ i, M (σ i) i

theorem weighted_determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hz : ∀ i j, R i j → ‖z i j‖=1)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    ‖(weightedPhaseMatrix R amp z).det‖ ≤
      ‖(weightedPhaseMatrix R amp (fun _ _=>1)).det‖ := by
  classical
  let M := weightedPhaseMatrix R amp z
  let N := weightedPhaseMatrix R amp (fun _ _=>1)
  let w (σ : Perm ι) : ℝ :=
    if ∀ i, σ i≠i→R (σ i) i then ∏ i, amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · exact Finset.prod_nonneg fun i _ => ha _ _
    · norm_num
  have hnorm (σ : Perm ι) : ‖signedTerm M σ‖ = ‖signedTerm N σ‖ := by
    unfold signedTerm
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_prod, Complex.norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : σ i=i
    · simp [M,N,weightedPhaseMatrix,h]
    by_cases hr : R (σ i) i
    · simp [M,N,weightedPhaseMatrix,h,hr,Complex.norm_mul,hz _ _ hr]
    · simp [M,N,weightedPhaseMatrix,h,hr]
  have hzero (σ : Perm ι) : signedTerm N σ = (w σ:ℂ) := by
    by_cases H : ∀ i, σ i≠i→R (σ i) i
    · have hprod : (∏ i, N (σ i) i) =
          Complex.I^σ.support.card * ∏ i, (amp (σ i) i:ℂ) := by
        have hI : (∏ i : ι, if σ i=i then (1:ℂ) else Complex.I) =
            Complex.I^σ.support.card := by
          calc
            _ = ∏ i ∈ σ.support, (if σ i=i then (1:ℂ) else Complex.I) := by
              symm
              apply Finset.prod_subset (Finset.subset_univ _)
              intro i _ hi
              have he : σ i=i := by simpa [Equiv.Perm.mem_support] using hi
              simp [he]
            _ = _ := by
              rw [← Finset.prod_const]
              apply Finset.prod_congr rfl
              intro i hi
              have he : σ i≠i := Equiv.Perm.mem_support.mp hi
              simp [he]
        calc
          _ = ∏ i : ι, (if σ i=i then (1:ℂ) else Complex.I) * (amp (σ i) i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i hi
            by_cases h : σ i=i
            · simp [N,weightedPhaseMatrix,h]
            · simp [N,weightedPhaseMatrix,h,H i h]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I σ (hcyc σ H),one_mul]
      rw [show w σ = ∏ i, amp (σ i) i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→R (σ i) i := fun e => hr (e i hi)
      have e : N (σ i) i=0 := by simp [N,weightedPhaseMatrix,hi,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  rw [show (weightedPhaseMatrix R amp z)=M by rfl,
      show (weightedPhaseMatrix R amp (fun _ _=>1))=N by rfl]
  rw [Matrix.det_apply', Matrix.det_apply']
  change ‖∑ σ, signedTerm M σ‖ ≤ ‖∑ σ, signedTerm N σ‖
  calc
    _ ≤ ∑ σ, ‖signedTerm M σ‖ := norm_sum_le _ _
    _ = ∑ σ, w σ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [hnorm,hzero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw σ)]
    _ = _ := by
      simp_rw [hzero]
      rw [← Complex.ofReal_sum,Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun σ _=>hw σ)).symm

end Astra2.BenzenoidOneInterior.WeightedDet

end
/- Exact own role source BenzenoidOneInteriorPhysicalPhaseV3NarrowActual 3c8277aa4f4584e0e1361ab458311235e25a0f5a; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix
open Matrix

lemma physical_edge_symm {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : IsEdge H v u := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1.symm,by simpa [Finset.inter_comm] using h2,by simpa [Finset.inter_comm] using h3⟩

lemma physical_edge_opposite {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) :
    u.2.2≠v.2.2 := by
  rcases u with ⟨a,b,t⟩
  have hl : lace (a,b,t) v := ⟨h.1,h.2.1⟩
  cases t
  · rcases (lace_down a b v).mp hl with rfl|rfl|rfl <;> simp
  · rcases (lace_up a b v).mp hl with rfl|rfl|rfl <;> simp

lemma next_color (a b : ℤ) (s : Bool) (i : Fin 3) (j : Fin 2) :
    (terminalNext a b s i (sectorEnds i j)).2.2=s := by
  fin_cases i <;> fin_cases j <;> cases s <;> rfl

noncomputable def phaseZ (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ℂ :=
  Complex.exp (Complex.I*(θ u v : ℂ))

lemma phaseZ_norm (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ‖phaseZ θ u v‖=1 := by
  simp [phaseZ,Complex.norm_exp,Complex.mul_re]

lemma phaseZ_star (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v)
    (u v : Vertex) : star (phaseZ θ u v)=phaseZ θ v u := by
  rw [phaseZ,phaseZ,Complex.star_def,←Complex.exp_conj,hθ]
  congr 1
  simp [Complex.conj_I]

noncomputable def physicalAdj {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ := by
  classical
  exact fun i j=>if IsEdge H (f i) (f j) then phaseZ θ (f i) (f j) else 0

lemma physicalAdj_hermitian {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (f : ι → Vertex) :
    Matrix.IsHermitian (physicalAdj H θ f) := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply,physicalAdj]
  by_cases h : IsEdge H (f i) (f j)
  · rw [if_pos h,if_pos (physical_edge_symm h),phaseZ_star θ hθ]
  · have hh : ¬ IsEdge H (f j) (f i) := fun he=>h (physical_edge_symm he)
    rw [if_neg h,if_neg hh,star_zero]

lemma physicalAdj_same_color {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (i j : ι)
    (hc : (f i).2.2=(f j).2.2) : physicalAdj H θ f i j=0 := by
  classical
  exact if_neg (fun h=>physical_edge_opposite h hc)

noncomputable def physicalShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  1+(Complex.I*(t:ℂ)) • physicalAdj H θ f

lemma physicalShift_weighted {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    physicalShift H θ f t = WeightedDet.weightedPhaseMatrix (fun i j=>IsEdge H (f i) (f j))
      (fun i j=>if i=j then 1 else t) (fun i j=>phaseZ θ (f i) (f j)) := by
  classical
  ext i j
  by_cases h : i=j
  · subst j
    simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,IsEdge,Matrix.one_apply,
      Matrix.add_apply,Matrix.smul_apply]
  · by_cases he : IsEdge H (f i) (f j)
    · simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply]
    · simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply]

noncomputable def zeroSpokePhase (θ : Vertex → Vertex → ℝ) (o : Vertex) :
    Vertex → Vertex → ℝ := fun u v=>θ u v-θ u o+θ v o

lemma zeroSpokePhase_antisymm (θ : Vertex → Vertex → ℝ) (o : Vertex)
    (hθ : ∀ u v,θ v u = -θ u v) : ∀ u v,zeroSpokePhase θ o v u = -zeroSpokePhase θ o u v := by
  intro u v
  unfold zeroSpokePhase
  rw [hθ u v]
  ring

lemma zeroSpokePhase_spoke (θ : Vertex → Vertex → ℝ) (o v : Vertex)
    (hθ : ∀ u v,θ v u = -θ u v) : zeroSpokePhase θ o o v=0 := by
  have h0 : θ o o=0 := by linarith only [hθ o o]
  unfold zeroSpokePhase
  rw [hθ o v,h0]
  ring

lemma phaseZ_gauge (θ : Vertex → Vertex → ℝ) (o u v : Vertex) :
    phaseZ (zeroSpokePhase θ o) u v=
      (phaseZ θ u o)⁻¹ * phaseZ θ u v * phaseZ θ v o := by
  unfold phaseZ zeroSpokePhase
  push_cast
  rw [show Complex.I*((θ u v : ℂ)-(θ u o : ℂ)+(θ v o : ℂ)) =
    -(Complex.I*(θ u o : ℂ)) + Complex.I*(θ u v : ℂ) + Complex.I*(θ v o : ℂ) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]

theorem physicalShift_gauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (o : Vertex) (f : ι → Vertex) (t : ℝ) :
    (physicalShift H (zeroSpokePhase θ o) f t).det=(physicalShift H θ f t).det := by
  classical
  let d : ι → ℂ := fun i=>phaseZ θ (f i) o
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : physicalShift H (zeroSpokePhase θ o) f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*physicalShift H θ f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : i=j
    · subst j
      simp [physicalShift,physicalAdj,IsEdge,Matrix.one_apply,Matrix.add_apply,
        Matrix.smul_apply,hd]
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,
          Matrix.smul_apply,h,hr,phaseZ_gauge,d]
        ring
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(physicalShift H θ f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(physicalShift H θ f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorActualSectorDataV3GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1 cc72143d8ce3c56b1247b321cee43ab88c8da064; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix

noncomputable def sectorInternalAdj {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  physicalAdj (p.part i) θ Subtype.val

noncomputable def sectorD {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  physicalShift (p.part i) θ Subtype.val t

noncomputable def sectorZ {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (j : Fin 2) : ℂ :=
  phaseZ θ (nextInInterior p i j).val (terminal a b s (sectorEnds i j))

noncomputable def sectorB {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (Fin 2) ℂ :=
  terminalCouplingB (nextInInterior p i) (sectorZ p i θ) t

noncomputable def sectorC {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (sectorInterior p i) ℂ :=
  terminalCouplingC (nextInInterior p i) (sectorZ p i θ) t

noncomputable def sectorS {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (nextInInterior p i) (sectorZ p i θ) (sectorD p i θ t) t

lemma sectorS_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    sectorS p i θ t= -sectorC p i θ t*(sectorD p i θ t)⁻¹*sectorB p i θ t := by
  simp [sectorS,effectiveSector,sectorC,sectorB,Matrix.neg_mul]

lemma sectorInternalAdj_hermitian {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) : (sectorInternalAdj p i θ).IsHermitian :=
  physicalAdj_hermitian _ _ hθ _

lemma sectorInternalAdj_same {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u v : sectorInterior p i) (h : u.val.2.2=v.val.2.2) : sectorInternalAdj p i θ u v=0 :=
  physicalAdj_same_color _ _ _ _ _ h

theorem sectorD_pos {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) : 0 < (sectorD p i θ t).det :=
  bipartite_det_positive (sectorInternalAdj p i θ) (fun u=>u.val.2.2) s
    (sectorInternalAdj_hermitian p i θ hθ) (sectorInternalAdj_same p i θ) t

noncomputable def nextSameColor {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    {u : sectorInterior p i // ¬u.val.2.2≠s} :=
  ⟨nextInInterior p i j,not_not.mpr (next_color a b s i j)⟩

lemma nextSameColor_inj {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextSameColor p i) :=
  fun _ _ h=>nextInInterior_injective p i (congrArg Subtype.val h)

noncomputable def sectorP {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let E := bipartiteBlock (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj p i θ)
  ((1+t^2 • (Eᴴ*E))⁻¹).submatrix (nextSameColor p i) (nextSameColor p i)

theorem sectorP_contraction {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    (sectorP p i θ t).PosSemidef ∧ (1-sectorP p i θ t).PosSemidef := by
  classical
  let E := bipartiteBlock (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj p i θ)
  have hc := gram_inverse_contraction E (t^2) (sq_nonneg t)
  let e := nextSameColor p i
  have he : Function.Injective e := nextSameColor_inj p i
  refine ⟨hc.1.submatrix e,?_⟩
  have hh := hc.2.submatrix e
  have hform : ((1-(1+t^2 • (Eᴴ*E))⁻¹).submatrix e e) =
      (1-sectorP p i θ t) := by
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,sectorP]
    rw [Matrix.one_apply,Matrix.one_apply]
    have h : e j=e k ↔ j=k := he.eq_iff
    simp only [h]
    rfl
  rwa [hform] at hh

theorem sectorS_is_gram {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    sectorS p i θ t=gramSector (sectorP p i θ t) (sectorZ p i θ) (t^2) := by
  ext j k
  unfold sectorS
  rw [effectiveSector_apply]
  have h := bipartite_same_color_inverse (sectorInternalAdj p i θ)
    (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj_hermitian p i θ hθ)
    (sectorInternalAdj_same p i θ) t (nextSameColor p i j) (nextSameColor p i k)
  change (sectorD p i θ t)⁻¹ (nextInInterior p i j) (nextInInterior p i k) = _ at h
  rw [h]
  rfl

theorem sectorS_psd_valid {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    (sectorS p i θ t).PosSemidef ∧
      (dataOf (sectorD p i θ t).det.re (sectorS p i θ t)).Valid (t^2) := by
  have hP := sectorP_contraction p i θ t
  have hD : 0 < (sectorD p i θ t).det.re :=
    (RCLike.pos_iff.mp (sectorD_pos p i θ hθ t)).1
  have hz : ∀ j,‖sectorZ p i θ j‖=1 := fun j=>phaseZ_norm θ _ _
  rw [sectorS_is_gram p i θ hθ t]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) hD hz hP.1 hP.2⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorPhysicalIncidenceV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1 b3540b8c5f608fee77897a394ca89ed4e89273b0; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma edge_left_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : u∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).1⟩

lemma edge_right_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : v∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).2⟩

theorem internal_edge_iff_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
    obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
    have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (sector_edge_cover p _ _).mpr ⟨i,h⟩

theorem sector_internal_terminal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  have hs : IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := (sector_edge_cover p _ _).mp h
      obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
      have e := sector_interior_unique p u.val hcenter hterm i k hi (edge_right_vertex hk)
      exact e ▸ hk
    · intro h
      exact (sector_edge_cover p _ _).mpr ⟨i,h⟩
  rw [hs,actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

theorem sector_internal_missing_terminal_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (terminal a b s i) u.val := by
  intro h
  obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
  obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_right_vertex hj)
  subst j
  exact (actual_terminal_in_sector_iff p i i).mp (edge_left_vertex hj) rfl

theorem sector_internal_not_center_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (a,b,s) u.val := by
  intro h
  obtain ⟨k,hk⟩ := (actual_center_neighbors p u.val).mp h
  exact ((sectorInterior_mem_iff p i u.val).mp u.property).2.2 k hk

theorem sector_internal_cross_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i j : Fin 3) (hne : i≠j)
    (u : sectorInterior p i) (v : sectorInterior p j) : ¬ IsEdge H u.val v.val := by
  obtain ⟨hi,huc,hut⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  obtain ⟨hj,hvc,hvt⟩ := (sectorInterior_mem_iff p j v.val).mp v.property
  exact no_cross_sector_internal_edge p u.val v.val huc hut hvc hvt i j hne hi hj


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorLocalMatrixV4GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1 e888f62d28998cc4b2980ceb8e3dd9a2e02a6e84; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix

noncomputable def localPhysicalEmbedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ↪ Vertex :=
  ⟨fun j=>(localSectorVertex p i j).val,
    fun _ _ h=>(localSectorVertex_bijective p i).1 (Subtype.ext h)⟩

lemma localPhysicalEmbedding_inl {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : sectorInterior p i) :
    localPhysicalEmbedding p i (.inl u)=u.val := rfl

lemma localPhysicalEmbedding_inr {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    localPhysicalEmbedding p i (.inr j)=terminal a b s (sectorEnds i j) := rfl

lemma sector_terminal_edge_local {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  rw [actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

lemma sector_B_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u : sectorInterior p i) (j : Fin 2) (t : ℝ) :
    sectorB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (terminal a b s (sectorEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (terminal a b s (sectorEnds i j)) else 0) := by
  classical
  have he : IsEdge (p.part i) u.val (terminal a b s (sectorEnds i j)) ↔
      u=nextInInterior p i j :=
    ⟨fun h=>(sector_terminal_edge_local p i j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((sector_terminal_edge_local p i j u).mpr h)⟩
  rw [he]
  by_cases h : u=nextInInterior p i j
  · subst u; simp [sectorB,terminalCouplingB,sectorZ]
  · simp [sectorB,terminalCouplingB,h]

lemma sector_C_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : sectorInterior p i) (j : Fin 2) (t : ℝ) :
    sectorC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (terminal a b s (sectorEnds i j)) u.val else 0) := by
  classical
  rw [sector_terminal_edge_local p i j u]
  by_cases h : u=nextInInterior p i j
  · subst u; simp [sectorC,terminalCouplingC,sectorZ,phaseZ_star θ hθ]
  · simp [sectorC,terminalCouplingC,h]

noncomputable def localAmp {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (t : ℝ) (u v : ι ⊕ κ) : ℝ :=
  if u=v then (match u with | .inl _=>1 | .inr _=>0) else t

lemma localAmp_nonneg {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (t : ℝ)
    (ht : 0≤t) (u v : ι ⊕ κ) : 0≤localAmp t u v := by
  unfold localAmp
  split
  · cases u <;> norm_num
  · exact ht

theorem local_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v))
      (localAmp t) (fun u v=>phaseZ θ (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [sectorD,localAmp,WeightedDet.weightedPhaseMatrix,localPhysicalEmbedding_inl] using
      congrFun (congrFun (physicalShift_weighted (p.part i) θ (Subtype.val : sectorInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,sector_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr]
  · rw [Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr]
  · have hno : ¬ IsEdge (p.part i) (terminal a b s (sectorEnds i u)) (terminal a b s (sectorEnds i v)) := by
      intro h
      exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inr,hno,h]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorInterfaceDetV3PhysicalRepairV1 fd95e62b52c4f867145e8aa435179ad6f02c12eb; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators

lemma special_phase_power (L : ℕ) (hL : L%4=1) :
    (Complex.I : ℂ)^(L-1)=1 := by
  rw [show L-1=4*(L/4) by omega,pow_mul,Complex.I_pow_four,one_pow]

lemma special_sign_power (L : ℕ) (hL : L%4=1) :
    (-1:ℂ)^(L+1)=1 := by
  rw [show L+1=4*(L/4)+2 by omega,pow_add,pow_mul]
  norm_num

/-- All ordinary permutation cycles have length 2 mod 4, while the artificial
    edge closes one terminal path into a cycle of length 1 mod 4. Only that one
    artificial edge contributes no factor I. -/
lemma perm_sign_I_special {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
    (L : ℕ) (rest : Multiset ℕ)
    (ht : σ.cycleType = L ::ₘ rest) (hL : L%4=1)
    (hrest : ∀ n∈rest,n%4=2) :
    ((Equiv.Perm.sign σ : ℤ):ℂ)*Complex.I^(σ.support.card-1)=1 := by
  rw [← σ.sum_cycleType, Equiv.Perm.sign_of_cycleType,ht]
  norm_num only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  simp only [Multiset.sum_cons,Multiset.card_cons]
  rw [show L+rest.sum+(rest.card+1)=L+1+(rest.sum+rest.card) by omega,
    show L+rest.sum-1=(L-1)+rest.sum by omega,pow_add (-1:ℂ) (L+1) (rest.sum+rest.card),
    pow_add Complex.I (L-1) rest.sum,special_phase_power L hL,special_sign_power L hL,one_mul,one_mul]
  exact sign_times_I rest hrest

noncomputable def addArc {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ)
    (a b : ι) : Matrix ι ι ℂ :=
  fun i j => if i=b ∧ j=a then 1 else M i j

/-- The selected permutation sum is exactly the coefficient of a directed
    artificial entry at (b,a), when that original entry is zero. -/
theorem det_arc_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (a b : ι) (hzero : M b a=0) :
    (addArc M a b).det-M.det =
      ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b), signedTerm (addArc M a b) σ := by
  classical
  rw [Matrix.det_apply',Matrix.det_apply',←Finset.sum_sub_distrib,Finset.sum_filter]
  change ∑ σ : Perm ι, (signedTerm (addArc M a b) σ-signedTerm M σ) =
    ∑ σ : Perm ι, if σ a=b then signedTerm (addArc M a b) σ else 0
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ a=b
  · have hp : (∏ i, M (σ i) i)=0 := Finset.prod_eq_zero (Finset.mem_univ a) (by rw [h,hzero])
    have hh : signedTerm M σ=0 := by rw [signedTerm,hp,mul_zero]
    rw [if_pos h,hh,sub_zero]
  · have he : signedTerm (addArc M a b) σ=signedTerm M σ := by
      unfold signedTerm
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hn : ¬ (σ i=b ∧ i=a) := by
        rintro ⟨h₁,rfl⟩; exact h h₁
      simp only [addArc,if_neg hn]
    rw [if_neg h,he,sub_self]

theorem weighted_interface_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hz : ∀ i j, R i j → ‖z i j‖=1)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) :
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp z) a b) σ‖ ≤
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ‖ := by
  classical
  let M := addArc (weightedPhaseMatrix R amp z) a b
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · apply Finset.prod_nonneg
      intro i _
      split
      · norm_num
      · exact ha _ _
    · norm_num
  have hnorm (σ : Perm ι) : ‖signedTerm M σ‖=‖signedTerm N σ‖ := by
    unfold signedTerm
    rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_prod,Complex.norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : σ i=b ∧ i=a
    · obtain ⟨hb,rfl⟩ := h
      simp [M,N,addArc,hb]
    by_cases he : σ i=i
    · simp [M,N,addArc,h,weightedPhaseMatrix,he]
    by_cases hr : R (σ i) i
    · simp [M,N,addArc,h,weightedPhaseMatrix,he,hr,Complex.norm_mul,hz _ _ hr]
    · simp [M,N,addArc,h,weightedPhaseMatrix,he,hr]
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_special σ L rest ht hL hrest,one_mul]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  change ‖∑ σ ∈ S, signedTerm M σ‖ ≤ ‖∑ σ ∈ S, signedTerm N σ‖
  calc
    _ ≤ ∑ σ ∈ S, ‖signedTerm M σ‖ := norm_sum_le _ _
    _ = ∑ σ ∈ S, w σ := by
      apply Finset.sum_congr rfl
      intro σ hs
      rw [hnorm,hzero σ hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw σ)]
    _ = _ := by
      have he : ∑ σ ∈ S, signedTerm N σ = ∑ σ ∈ S, (w σ:ℂ) :=
        Finset.sum_congr rfl hzero
      rw [he,← Complex.ofReal_sum,Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun σ _=>hw σ)).symm


end Astra2.BenzenoidOneInterior.WeightedDet

end
/- Exact own role source BenzenoidOneInteriorInterfaceSignV2NarrowActual f66e6486429b585870c0895d51ef8432b6387d85; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder

/-- At zero phase every contributing artificial-arc permutation term has
    positive sign. The entire actual coefficient is nonnegative real. -/
theorem weighted_interface_zero_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) :
    0 ≤ ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ := by
  classical
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · apply Finset.prod_nonneg
      intro i _
      split
      · norm_num
      · exact ha _ _
    · norm_num
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_special σ L rest ht hL hrest,one_mul]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  change 0 ≤ ∑ σ ∈ S, signedTerm N σ
  have he : ∑ σ ∈ S, signedTerm N σ = (∑ σ ∈ S,w σ : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun σ hσ=>hzero σ hσ
  rw [he]
  exact_mod_cast Finset.sum_nonneg (fun σ _=>hw σ)


end Astra2.BenzenoidOneInterior.WeightedDet

end
/- Exact own role source BenzenoidOneInteriorPhysicalDetBoundsV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1SignRepairV1 c12a12e572ba354a697ed50244183b58b545cb92; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix Equiv

lemma sector_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (σ : Perm ι) (hσ : ∀ x,σ x≠x → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.comap f
  let g : J →g G := ⟨f,fun {_ _} h=>h⟩
  have hc (u : ι) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    have hh := sector_all_cycle_parity hB huniq p i (q.map g)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx=>(primal_adj _ _ _).mpr (hσ x hx))

theorem sector_weighted_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))).det‖ ≤
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)).det‖ := by
  exact WeightedDet.weighted_determinant_bound _ _ _ ha
    (fun x y _ => phaseZ_norm θ (f x) (f y))
    (fun σ hσ=>sector_cycleType_any_embedding hB huniq p i f σ hσ)

theorem sector_artificial_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (σ : Perm ι) (hσ : σ u=v)
    (hedge : ∀ x,σ x≠x → x≠u → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∃ L rest,σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ n∈rest,n%4=2 := by
  let G := primalGraph (p.part i)
  exact FluxPermCycle.one_artificial_cycleType G
    (fun _ q hq=>sector_all_cycle_parity hB huniq p i q hq) f (a,b,s) ho u v huv
    ((primal_adj _ _ _).mpr hu) ((primal_adj _ _ _).mpr hv).symm σ hσ
    (fun x hx hxu=>(primal_adj _ _ _).mpr (hedge x hx hxu))

theorem sector_directed_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    let M := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    ‖(WeightedDet.addArc M u v).det-M.det‖≤‖(WeightedDet.addArc N u v).det-N.det‖ := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v,WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.weighted_interface_norm_bound _ _ _ _ _ huv ha
      (fun x y _=>phaseZ_norm θ (f x) (f y))
      (sector_artificial_cycleType_any_embedding hB huniq p i f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]

theorem sector_directed_zero_nonneg {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) :
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    0≤(WeightedDet.addArc N u v).det-N.det := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.weighted_interface_zero_nonneg _ _ _ _ huv ha
      (sector_artificial_cycleType_any_embedding hB huniq p i f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorSectorInvariantsV1PhysicalRepairV1 afcf503d277b33b535241aafbb8f0f88bb427652; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix

/-- The diagonal cofactor invariant is exactly the determinant with its one
    terminal retained but its diagonal set to zero. -/
theorem one_terminal_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) (k : Fin 2) :
    (Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1 => k))
      (C.submatrix (fun _ : Fin 1 => k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det =
      D.det * (-C*D⁻¹*B) k k := by
  rw [det_sector_schur _ _ _ _ hD,Matrix.det_fin_one]
  congr 1
  simp [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.neg_apply,Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- The determinant with both terminal diagonals zero is the two-terminal
    Schur minor, multiplied by the physical internal determinant. -/
theorem two_terminal_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      D.det * (-C*D⁻¹*B).det := by
  rw [det_sector_schur _ _ _ _ hD,zero_sub,Matrix.neg_mul,Matrix.neg_mul]

/-- A directed unit arc from terminal zero to one modifies precisely entry
    (1,0) of the terminal block, not any physical edge or diagonal. -/
lemma directed_arc_block {ι : Type*} [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) :
    WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1) =
      Matrix.fromBlocks D B C (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp [WeightedDet.addArc]
  · simp [WeightedDet.addArc]
  · simp [WeightedDet.addArc]
  · fin_cases i <;> fin_cases j <;> simp [WeightedDet.addArc]

/-- Exact modulus of the interface coefficient, via a genuine directed
    determinant perturbation (not a two-terminal path count surrogate). -/
theorem interface_det_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    ‖(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
      (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ =
      ‖D.det‖*‖(-C*D⁻¹*B) 0 1‖ := by
  rw [directed_arc_block,det_sector_schur _ _ _ _ hD,two_terminal_det D B C hD]
  let S := -C*D⁻¹*B
  have he : (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)-C*D⁻¹*B =
      (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S := by
    simp [S,sub_eq_add_neg,Matrix.neg_mul]
  rw [he,show -C*D⁻¹*B=S from rfl,←mul_sub,Matrix.det_fin_two,Matrix.det_fin_two]
  have h : ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 0 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 1 -
      ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 1 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 0 -
      (S 0 0*S 1 1-S 0 1*S 1 0) = -S 0 1 := by
    simp [Matrix.add_apply]
    ring
  rw [h,norm_mul,norm_neg]


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorInvariantComparisonV1PhysicalRepairV1 5c3bf56178414a896af5d41566160f5dbca3f611; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

lemma complex_norm_eq_re_of_nonneg (z : ℂ) (hz : 0 ≤ z) : ‖z‖=z.re := by
  have h := congrArg Complex.re (Complex.norm_of_nonneg' hz)
  simpa using h

lemma real_of_complex_nonneg (z : ℂ) (hz : 0 ≤ z) : z=(z.re:ℂ) := by
  apply Complex.ext
  · simp
  · exact (RCLike.nonneg_iff.mp hz).2.trans (by simp)

lemma psd_two_det_re (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    S.det.re=(S 0 0).re*(S 1 1).re-‖S 0 1‖^2 := by
  have h0 := (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ S 0 0)).2
  have h1 := (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ S 1 1)).2
  change (S 0 0).im=0 at h0
  change (S 1 1).im=0 at h1
  rw [Matrix.det_fin_two,←hS.isHermitian.apply 1 0]
  simp only [Complex.sub_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    h0,h1,mul_zero,sub_zero]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Each of the four ordinary physical determinant norms and the genuine
    directed arc coefficient norm is exactly its scalar sector invariant.
    Thus their separate bounds give the five comparisons used by gluing. -/
theorem invariant_comparison_from_norms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D' : Matrix ι ι ℂ) (B B' : Matrix ι (Fin 2) ℂ) (C C' : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) (hD' : IsUnit D') (hpos : 0≤D.det) (hpos' : 0≤D'.det)
    (hS : (-C*D⁻¹*B).PosSemidef) (hS' : (-C'*D'⁻¹*B').PosSemidef)
    (h0 : ‖D.det‖≤‖D'.det‖)
    (h1 : ∀ k : Fin 2,
      ‖(Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1=>k))
        (C.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' (B'.submatrix id (fun _ : Fin 1=>k))
        (C'.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖)
    (h2 : ‖(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖)
    (h3 : ‖(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖) :
    (dataOf D.det.re (-C*D⁻¹*B)).InvariantsLE (dataOf D'.det.re (-C'*D'⁻¹*B')) := by
  rw [complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h0
  have h1' (k : Fin 2) := h1 k
  have hone (k : Fin 2) : D.det.re*((-C*D⁻¹*B) k k).re ≤
      D'.det.re*((-C'*D'⁻¹*B') k k).re := by
    have hh := h1' k
    rw [one_terminal_det _ _ _ hD,one_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ (hS.diag_nonneg (i:=k)),
      complex_norm_eq_re_of_nonneg _ (hS'.diag_nonneg (i:=k))] at hh
    exact hh
  have htwo : D.det.re*(((-C*D⁻¹*B) 0 0).re*((-C*D⁻¹*B) 1 1).re-‖(-C*D⁻¹*B) 0 1‖^2) ≤
      D'.det.re*(((-C'*D'⁻¹*B') 0 0).re*((-C'*D'⁻¹*B') 1 1).re-‖(-C'*D'⁻¹*B') 0 1‖^2) := by
    rw [two_terminal_det _ _ _ hD,two_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ hS.det_nonneg,
      complex_norm_eq_re_of_nonneg _ hS'.det_nonneg,psd_two_det_re _ hS,psd_two_det_re _ hS'] at h2
    exact h2
  rw [interface_det_norm _ _ _ hD,interface_det_norm _ _ _ hD',
    complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h3
  exact ⟨h0,hone 0,hone 1,htwo,h3⟩


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorSignedInterfaceV1PhysicalRepairV1SignRepairV1 16fbba3618f9be1817383b4893e8aaad9cb52e68; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

theorem interface_det_signed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    (WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
      (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      -(D.det * (-C*D⁻¹*B) 0 1) := by
  rw [directed_arc_block,det_sector_schur _ _ _ _ hD,two_terminal_det D B C hD]
  let S := -C*D⁻¹*B
  have he : (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)-C*D⁻¹*B =
      (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S := by
    simp [S,sub_eq_add_neg,Matrix.neg_mul]
  rw [he,show -C*D⁻¹*B=S from rfl,←mul_sub,Matrix.det_fin_two,Matrix.det_fin_two]
  have h : ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 0 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 1 -
      ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 1 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 0 -
      (S 0 0*S 1 1-S 0 1*S 1 0) = -S 0 1 := by
    simp [Matrix.add_apply]
    ring
  rw [h]
  ring



end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorPhysicalInvariantV4GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1SignRepairV1 cec8f9a6120c1df9c3bd8e4fec6a8403ded98982; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix

def oneTerminalEmbedding {ι : Type*} (k : Fin 2) : (ι ⊕ Fin 1) ↪ (ι ⊕ Fin 2) where
  toFun := fun u=>match u with | .inl v=>.inl v | .inr _=>.inr k
  inj' := by
    intro u v h
    rcases u with u|u <;> rcases v with v|v
    · have he : u=v := Sum.inl.inj (show (Sum.inl u : ι ⊕ Fin 2)=Sum.inl v from h)
      subst v; rfl
    · contradiction
    · contradiction
    · have he : u=v := Subsingleton.elim _ _
      subst v; rfl

lemma fromBlocks_one_terminal_submatrix {ι : Type*}
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (k : Fin 2) :
    Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1=>k))
      (C.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ) =
    (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
      (oneTerminalEmbedding k) (oneTerminalEmbedding k) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;> rfl

lemma weightedPhase_submatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : κ ↪ ι) (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ) :
    (WeightedDet.weightedPhaseMatrix R amp z).submatrix e e =
    WeightedDet.weightedPhaseMatrix (fun u v=>R (e u) (e v)) (fun u v=>amp (e u) (e v))
      (fun u v=>z (e u) (e v)) := by
  classical
  ext u v
  simp [WeightedDet.weightedPhaseMatrix,Matrix.submatrix_apply,e.injective.eq_iff]

lemma phaseZ_zero (u v : Vertex) : phaseZ (fun _ _=>0) u v=1 := by simp [phaseZ]

theorem sector_invariants_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) (ht : 0≤t) :
    (dataOf (sectorD p i θ t).det.re (sectorS p i θ t)).InvariantsLE
    (dataOf (sectorD p i (fun _ _=>0) t).det.re (sectorS p i (fun _ _=>0) t)) := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  let D := sectorD p i θ t
  let D' := sectorD p i θ₀ t
  let B := sectorB p i θ t
  let B' := sectorB p i θ₀ t
  let C := sectorC p i θ t
  let C' := sectorC p i θ₀ t
  have hdpos : 0<D.det := sectorD_pos p i θ hθ t
  have hdpos' : 0<D'.det := sectorD_pos p i θ₀ hθ₀ t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have hD' : IsUnit D' := (Matrix.isUnit_iff_isUnit_det D').mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos'))
  have hS : (-C*D⁻¹*B).PosSemidef := by
    change (-sectorC p i θ t*(sectorD p i θ t)⁻¹*sectorB p i θ t).PosSemidef
    rw [←sectorS_eq]
    exact (sectorS_psd_valid p i θ hθ t).1
  have hS' : (-C'*D'⁻¹*B').PosSemidef := by
    change (-sectorC p i θ₀ t*(sectorD p i θ₀ t)⁻¹*sectorB p i θ₀ t).PosSemidef
    rw [←sectorS_eq]
    exact (sectorS_psd_valid p i θ₀ hθ₀ t).1
  change (dataOf D.det.re (sectorS p i θ t)).InvariantsLE
    (dataOf D'.det.re (sectorS p i θ₀ t))
  rw [sectorS_eq,sectorS_eq]
  apply invariant_comparison_from_norms D D' B B' C C' hD hD' hdpos.le hdpos'.le hS hS'
  · change ‖(sectorD p i θ t).det‖≤‖(sectorD p i θ₀ t).det‖
    unfold sectorD
    rw [physicalShift_weighted,physicalShift_weighted]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ⟨Subtype.val,Subtype.val_injective⟩ _ (fun u v=>by split <;> positivity) θ
  · intro k
    change ‖(Matrix.fromBlocks (sectorD p i θ t)
      ((sectorB p i θ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖≤
      ‖(Matrix.fromBlocks (sectorD p i θ₀ t)
      ((sectorB p i θ₀ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ₀ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖
    rw [fromBlocks_one_terminal_submatrix,fromBlocks_one_terminal_submatrix,
      local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀,
      weightedPhase_submatrix,weightedPhase_submatrix]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ((oneTerminalEmbedding k).trans (localPhysicalEmbedding p i)) _
      (fun u v=>localAmp_nonneg t ht _ _) θ
  · change ‖(Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i (localPhysicalEmbedding p i) _
      (localAmp_nonneg t ht) θ
  · change ‖(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
      (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t)
      (sectorC p i θ₀ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
      (Finset.mem_erase.mp (localSectorVertex p i u).property).1
    have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
        (localPhysicalEmbedding p i (.inr j)) :=
      (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
    have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
      intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
    exact sector_directed_norm_bound hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht) θ

theorem sector_zero_sign {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (t : ℝ) (ht : 0≤t) :
    sectorS p i (fun _ _=>0) t 0 1 ≤ 0 := by
  classical
  let θ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ : ∀ u v,θ v u = -θ u v := by simp [θ]
  let D := sectorD p i θ t
  let B := sectorB p i θ t
  let C := sectorC p i θ t
  have hdpos : 0<D.det := sectorD_pos p i θ hθ t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
    (Finset.mem_erase.mp (localSectorVertex p i u).property).1
  have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
      (localPhysicalEmbedding p i (.inr j)) :=
    (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
  have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
    intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
  have hh : 0≤(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
      (Sum.inr 0) (Sum.inr 1)).det-(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det := by
    change 0≤(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
        (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det
    rw [local_sector_matrix_eq _ _ _ hθ]
    simp only [θ,phaseZ_zero]
    exact sector_directed_zero_nonneg hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht)
  rw [interface_det_signed _ _ _ hD] at hh
  have hs : sectorS p i θ t= -C*D⁻¹*B := sectorS_eq p i θ t
  rw [←hs,real_of_complex_nonneg D.det hdpos.le] at hh
  have hd : 0<D.det.re := (RCLike.pos_iff.mp hdpos).1
  let z := sectorS p i θ t 0 1
  have hr := (RCLike.nonneg_iff.mp hh).1
  have hi := (RCLike.nonneg_iff.mp hh).2
  change 0≤(-((D.det.re:ℂ)*z)).re at hr
  change (-((D.det.re:ℂ)*z)).im=0 at hi
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,neg_eq_zero] at hi
  have hz1 : z.re≤0 := by
    by_contra hn
    have hh := mul_pos hd (lt_of_not_ge hn)
    linarith only [hr,hh]
  have hz2 : z.im=0 := (mul_eq_zero.mp hi).resolve_left (ne_of_gt hd)
  apply neg_nonneg.mp
  apply RCLike.nonneg_iff.mpr
  change 0 ≤ -z.re ∧ -z.im=0
  exact ⟨neg_nonneg.mpr hz1,by simp [hz2]⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidWeightedPhysicalPhaseV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1SignRepairV1 cc02f70a0c96e46049dd3e54ca800515de5fe3c5; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix

/-- Physical matrix with arbitrary internal edge amplitudes and positive
diagonal loads, as produced by Schur elimination of another region. -/
noncomputable def loadedAdj {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ :=
  fun i j=>(w (f i) (f j):ℂ)*physicalAdj H θ f i j

lemma loadedAdj_hermitian {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (f : ι → Vertex) : (loadedAdj H θ w f).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,loadedAdj,star_mul,Complex.star_def,Complex.conj_ofReal,hw]
  rw [←Complex.star_def,(physicalAdj_hermitian H θ hθ f).apply i j]
  ring

lemma loadedAdj_same_color {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) (i j : ι)
    (hc : (f i).2.2=(f j).2.2) : loadedAdj H θ w f i j=0 := by
  simp [loadedAdj,physicalAdj_same_color H θ f i j hc]

noncomputable def loadedShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  weightedShift (loadedAdj H θ w f) (r ∘ f) t

lemma loadedShift_as_weighted {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) :
    loadedShift H θ w r f t =
      WeightedDet.weightedPhaseMatrix (fun i j=>IsEdge H (f i) (f j))
        (fun i j=>if i=j then (r (f i))^2 else t*w (f i) (f j))
        (fun i j=>phaseZ θ (f i) (f j)) := by
  classical
  ext i j
  by_cases h : i=j
  · subst j
    simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,IsEdge,
      Matrix.add_apply,Matrix.smul_apply]
  · by_cases he : IsEdge H (f i) (f j)
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]
      ring
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]

theorem loadedShift_gauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (o : Vertex) (f : ι → Vertex) (t : ℝ) :
    (loadedShift H (zeroSpokePhase θ o) w r f t).det=(loadedShift H θ w r f t).det := by
  classical
  let d : ι → ℂ := fun i=>phaseZ θ (f i) o
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : loadedShift H (zeroSpokePhase θ o) w r f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*loadedShift H θ w r f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,if_true]
      calc
        _ = ((d i)⁻¹*d i)*((r (f i))^2:ℝ) := by rw [inv_mul_cancel₀ (hd i),one_mul]
        _ = _ := by ring
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [WeightedDet.weightedPhaseMatrix,h,hr,phaseZ_gauge,d]
        ring
      · simp [WeightedDet.weightedPhaseMatrix,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(loadedShift H θ w r f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(loadedShift H θ w r f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidWeightedPhysicalSectorV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1SignRepairV1 329f531a9b0985db48b276c60427ffb6d143754d; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix

noncomputable def loadedSectorD {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  loadedShift (p.part i) θ w r Subtype.val t

noncomputable def loadedSectorS {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (nextInInterior p i) (sectorZ p i θ) (loadedSectorD p i θ w r t) t

lemma loadedSectorS_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    loadedSectorS p i θ w r t= -sectorC p i θ t*(loadedSectorD p i θ w r t)⁻¹*sectorB p i θ t := by
  simp [loadedSectorS,effectiveSector,sectorC,sectorB,Matrix.neg_mul]

theorem loadedSectorD_pos {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    0<(loadedSectorD p i θ w r t).det :=
  weightedShift_det_positive (loadedAdj (p.part i) θ w Subtype.val) _
    (fun u=>by dsimp; linarith [hr u.val]) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t

theorem loadedSector_valid {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    (loadedSectorS p i θ w r t).PosSemidef ∧
      (dataOf (loadedSectorD p i θ w r t).det.re (loadedSectorS p i θ w r t)).Valid (t^2) :=
  weighted_sector_valid (loadedAdj (p.part i) θ w Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t
    (nextSameColor p i) (nextSameColor_inj p i) (sectorZ p i θ) (fun j=>phaseZ_norm θ _ _)

noncomputable def loadedLocalAmp {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ)
    (u v : sectorInterior p i ⊕ Fin 2) : ℝ :=
  if u=v then (match u with | .inl z=>(r z.val)^2 | .inr _=>0)
  else t*w (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v)

lemma loadedLocalAmp_nonneg {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,0≤w u v) (r : Vertex → ℝ) (t : ℝ) (ht : 0≤t)
    (u v : sectorInterior p i ⊕ Fin 2) : 0≤loadedLocalAmp p i w r t u v := by
  unfold loadedLocalAmp
  split
  · cases u <;> positivity
  · exact mul_nonneg ht (hw _ _)

theorem loaded_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (hterm : ∀ j,w (nextInInterior p i j).val (terminal a b s (sectorEnds i j))=1)
    (r : Vertex → ℝ) (t : ℝ) :
    Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v))
      (loadedLocalAmp p i w r t) (fun u v=>phaseZ θ (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [loadedSectorD,loadedLocalAmp,WeightedDet.weightedPhaseMatrix,localPhysicalEmbedding_inl] using
      congrFun (congrFun (loadedShift_as_weighted (p.part i) θ w r
        (Subtype.val : sectorInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,sector_B_entry]
    have he : IsEdge (p.part i) u.val (terminal a b s (sectorEnds i v)) ↔ u=nextInInterior p i v :=
      ⟨fun h=>(sector_terminal_edge_local p i v u).mp (physical_edge_symm h),
        fun h=>physical_edge_symm ((sector_terminal_edge_local p i v u).mpr h)⟩
    rw [WeightedDet.weightedPhaseMatrix]
    simp only [Sum.inl_ne_inr,if_false,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr,he,loadedLocalAmp]
    by_cases h : u=nextInInterior p i v
    · subst u; simp [hterm]
    · simp [h]
  · rw [Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    rw [WeightedDet.weightedPhaseMatrix]
    simp only [Sum.inr_ne_inl,if_false,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr,
      sector_terminal_edge_local,loadedLocalAmp]
    by_cases h : v=nextInInterior p i u
    · subst v; simp [hw _ _,hterm]
    · simp [h]
  · have hno : ¬ IsEdge (p.part i) (terminal a b s (sectorEnds i u)) (terminal a b s (sectorEnds i v)) := by
      intro h; exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,loadedLocalAmp,localPhysicalEmbedding_inr,hno,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorBlockDiagonalV2 d715a07060a024abe3ec8269582dfcc987ffded8; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix Finset
open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {S : ι → Type*} [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]

def sigmaFiberEquiv (i : ι) : {v : Σ j,S j // v.1=i} ≃ S i where
  toFun v := cast (congrArg S v.property) v.val.2
  invFun v := ⟨⟨i,v⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨j,v⟩,h⟩
    change j=i at h
    subst j
    rfl
  right_inv := fun _=>rfl

theorem det_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ) :
    (Matrix.blockDiagonal' D).det = ∏ i,(D i).det := by
  classical
  have ht : (Matrix.blockDiagonal' D).BlockTriangular (fun v => v.1) := by
    intro u v h
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    exact Matrix.blockDiagonal'_apply_ne D u v (ne_of_gt h)
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Matrix.det_reindex_self (sigmaFiberEquiv (S:=S) i)]
  congr 1
  ext u v
  change Matrix.blockDiagonal' D ⟨i,u⟩ ⟨i,v⟩=D i u v
  exact Matrix.blockDiagonal'_apply_eq D i u v

lemma block_diagonal_isUnit (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) : IsUnit (Matrix.blockDiagonal' D) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det,det_dependent_block_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun i => (Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i)

theorem inverse_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    (Matrix.blockDiagonal' D)⁻¹=Matrix.blockDiagonal' (fun i=>(D i)⁻¹) := by
  classical
  let M := Matrix.blockDiagonal' D
  let N := Matrix.blockDiagonal' (fun i=>(D i)⁻¹)
  have he : M*N=1 := by
    rw [show M*N=Matrix.blockDiagonal' (fun i=>D i*(D i)⁻¹) from
      (Matrix.blockDiagonal'_mul _ _).symm]
    have h : (fun i=>D i*(D i)⁻¹)=(1 : ∀ i,Matrix (S i) (S i) ℂ) := by
      funext i
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i))
    rw [h,Matrix.blockDiagonal'_one]
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (block_diagonal_isUnit D hD)
  calc
    M⁻¹=M⁻¹*1 := by simp
    _=M⁻¹*(M*N) := by rw [he]
    _=N := Matrix.nonsing_inv_mul_cancel_left _ _ hM

variable {γ : Type*} [Fintype γ]

def rowBlock (B : Matrix (Σ i,S i) γ ℂ) (i : ι) : Matrix (S i) γ ℂ :=
  fun u k=>B ⟨i,u⟩ k

def colBlock (C : Matrix γ (Σ i,S i) ℂ) (i : ι) : Matrix γ (S i) ℂ :=
  fun j u=>C j ⟨i,u⟩

lemma col_mul_dependent_diagonal (C : Matrix γ (Σ i,S i) ℂ)
    (D : ∀ i,Matrix (S i) (S i) ℂ) (j : γ) (i : ι) (v : S i) :
    (C*Matrix.blockDiagonal' D) j ⟨i,v⟩=(colBlock C i*D i) j v := by
  classical
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · intro j' _ hne
    apply Finset.sum_eq_zero
    intro u _
    rw [Matrix.blockDiagonal'_apply_ne D u v hne,mul_zero]
  · simp

theorem schur_dependent_block_sum (D : ∀ i,Matrix (S i) (S i) ℂ)
    (C : Matrix γ (Σ i,S i) ℂ) (B : Matrix (Σ i,S i) γ ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    C*(Matrix.blockDiagonal' D)⁻¹*B=
      ∑ i, colBlock C i*(D i)⁻¹*rowBlock B i := by
  classical
  rw [inverse_dependent_block_diagonal D hD]
  ext j k
  simp only [Matrix.mul_apply,Matrix.sum_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  have hh := col_mul_dependent_diagonal C (fun i=>(D i)⁻¹) j i v
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma] at hh
  rw [hh]
  rfl


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorGlobalBlocksV4GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1 5e8512e662f505bc7aa8db2712dc3817b704395d; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix

noncomputable def globalPhysicalEmbedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ↪ Vertex :=
  ⟨fun u=>(globalSectorVertex p u).val,fun _ _ h=>(globalSectorVertex_bijective p).1 (Subtype.ext h)⟩

lemma globalPhysicalEmbedding_internal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : sectorInterior p i) :
    globalPhysicalEmbedding p (.inl ⟨i,u⟩)=u.val := rfl

lemma globalPhysicalEmbedding_terminal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (k : Fin 3) :
    globalPhysicalEmbedding p (.inr (.inl k))=terminal a b s k := rfl

lemma globalPhysicalEmbedding_center {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (u : Unit) :
    globalPhysicalEmbedding p (.inr (.inr u))=(a,b,s) := rfl

noncomputable def globalShift {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (ThreeSectorIndex p) (ThreeSectorIndex p) ℂ :=
  physicalShift H θ (globalPhysicalEmbedding p) t

noncomputable def globalB {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 3,sectorInterior p i) (Fin 3 ⊕ Unit) ℂ := fun u v=>
      globalShift p θ t (.inl u) (.inr v)

noncomputable def globalC {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 3 ⊕ Unit) (Σ i : Fin 3,sectorInterior p i) ℂ := fun u v=>
      globalShift p θ t (.inr u) (.inl v)

noncomputable def centralBlock (t : ℝ) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ)
    (fun _ _=>Complex.I*(t:ℂ)) (fun _ _=>Complex.I*(t:ℂ)) (1 : Matrix Unit Unit ℂ)

theorem globalShift_fromBlocks {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    globalShift p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>sectorD p i θ t))
      (globalB p θ t) (globalC p θ t) (centralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold globalShift sectorD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,globalPhysicalEmbedding_internal,internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 3=>sectorD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := sector_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,he,hh]
  · rfl
  · rfl
  · rcases u with u|u <;> rcases v with v|v
    · have hno : ¬IsEdge H (terminal a b s u) (terminal a b s v) := by
        intro h; exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,centralBlock,hno,Matrix.one_apply]
      change (if u=v then (1:ℂ) else 0)=(1:Matrix (Fin 3) (Fin 3) ℂ) u v
      rw [Matrix.one_apply]
    · have he : IsEdge H (terminal a b s u) (a,b,s) :=
        physical_edge_symm ((actual_center_neighbors p _).mpr ⟨u,rfl⟩)
      have hz : θ (terminal a b s u) (a,b,s)=0 := by rw [hθ,hg,neg_zero]
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hz]
      rfl
    · have he : IsEdge H (a,b,s) (terminal a b s v) :=
        (actual_center_neighbors p _).mpr ⟨v,rfl⟩
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hg]
      rfl
    · cases u; cases v
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_center,centralBlock,IsEdge]
      change (1:ℂ)=(1:Matrix Unit Unit ℂ) () ()
      simp

noncomputable def extendB {ι : Type*} (i : Fin 3) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 3 ⊕ Unit) ℂ := fun u v=>match v with
    | .inl k=>if k=i+1 then B u 0 else if k=i+2 then B u 1 else 0
    | .inr _=>0

noncomputable def extendC {ι : Type*} (i : Fin 3) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 3 ⊕ Unit) ι ℂ := fun u v=>match u with
    | .inl k=>if k=i+1 then C 0 v else if k=i+2 then C 1 v else 0
    | .inr _=>0

lemma globalB_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i k))=sectorB p i θ t u k := by
  classical
  rw [sector_B_entry]
  simp [globalB,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,
    globalPhysicalEmbedding_terminal,internal_edge_iff_sector p i u]

lemma globalC_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalC p θ t (.inl (sectorEnds i k)) ⟨i,u⟩=sectorC p i θ t k u := by
  classical
  rw [sector_C_entry _ _ _ hθ]
  have h : IsEdge H (terminal a b s (sectorEnds i k)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mpr (physical_edge_symm he))⟩
  simp [globalC,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,h]

theorem globalB_rowBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (globalB p θ t) i=extendB i (sectorB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno : ¬IsEdge H u.val (terminal a b s i) :=
        fun h=>sector_internal_missing_terminal_noedge p i u (physical_edge_symm h)
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i j))=_
      rw [globalB_terminal_entry]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendB,sectorEnds,hneq]
  · have hno : ¬IsEdge H u.val (a,b,s) := fun h=>sector_internal_not_center_edge p i u (physical_edge_symm h)
    simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]

theorem globalC_colBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (globalC p θ t) i=extendC i (sectorC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno := sector_internal_missing_terminal_noedge p i u
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalC p θ t (.inl (sectorEnds i j)) ⟨i,u⟩=_
      rw [globalC_terminal_entry _ _ _ hθ]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendC,sectorEnds,hneq]
  · have hno := sector_internal_not_center_edge p i u
    simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorComplexV1 a90e699c26ec8bfbd0a4812a600eaa93781d7e79; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

/-- An explicitly phased complex effective off-diagonal. -/
noncomputable def coreQ (x b φ : ℝ) : ℂ :=
  ⟨x-b*Real.cos φ, -(b*Real.sin φ)⟩

lemma coreQ_sq (x b φ : ℝ) :
    (coreQ x b φ).re^2 + (coreQ x b φ).im^2 =
    x^2+b^2-2*x*b*Real.cos φ := by
  calc
    _ = x^2-2*x*b*Real.cos φ + b^2 * (Real.sin φ^2+Real.cos φ^2) := by
      simp only [coreQ]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

lemma coreQ_triple (x b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    (coreQ x b₁ φ₁ * coreQ x b₂ φ₂ * coreQ x b₃ φ₃).re =
    x^3 - x^2*(b₁*Real.cos φ₁+b₂*Real.cos φ₂+b₃*Real.cos φ₃) +
    x*(b₁*b₂*Real.cos (φ₁+φ₂)+b₂*b₃*Real.cos (φ₂+φ₃)+
      b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)) := by
  simp only [coreQ, Complex.mul_re, Complex.mul_im, Real.cos_add, Real.sin_add]
  ring

lemma hermitian_three_det_re (d₁ d₂ d₃ : ℝ) (z₁ z₂ z₃ : ℂ) :
    (Matrix.det
      (!![(d₁ : ℂ),z₁,star z₃; star z₁,(d₂ : ℂ),z₂;
          z₃,star z₂,(d₃ : ℂ)] : Matrix (Fin 3) (Fin 3) ℂ)).re =
    d₁*d₂*d₃ - d₃*(z₁.re^2+z₁.im^2) -
    d₁*(z₂.re^2+z₂.im^2) - d₂*(z₃.re^2+z₃.im^2) +
      2*(z₁*z₂*z₃).re := by
  simp [Matrix.det_fin_three, Complex.star_def, Complex.mul_re, Complex.mul_im]
  ring

noncomputable def coreMat (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![(d₁ : ℂ),coreQ x b₁ φ₁,star (coreQ x b₃ φ₃);
     star (coreQ x b₁ φ₁),(d₂ : ℂ),coreQ x b₂ φ₂;
     coreQ x b₃ φ₃,star (coreQ x b₂ φ₂),(d₃ : ℂ)]

lemma coreMat_det_re (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃)).re =
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  unfold coreMat coreDet
  rw [hermitian_three_det_re, coreQ_sq, coreQ_sq, coreQ_sq, coreQ_triple]

theorem actual_three_sector_alignment
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁+x*b₂*(d₁-x)*rgap φ₂+x*b₃*(d₂-x)*rgap φ₃) ≤
      (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0)).re -
      (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃)).re := by
  rw [coreMat_det_re,coreMat_det_re]
  exact core_align_quantitative x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃
    hx hb₁ hb₂ hb₃ hd₁ hd₂ hd₃ hhalf hcomp


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorComplexGlueV3PhysicalRepairV1 6a7f28fa7086654d5a647d339e66dc0b7503e7ae; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- The two terminal positions of sector i are i+1,i+2 modulo three. -/
def terminalBlockLift (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun k l => if k=i+1 then (if l=i+1 then S 0 0 else if l=i+2 then S 0 1 else 0)
     else if k=i+2 then (if l=i+1 then S 1 0 else if l=i+2 then S 1 1 else 0)
     else 0

noncomputable def gluedCore (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun k l=>(if k=l then 1 else 0)+(x:ℂ)+∑ i : Fin 3,terminalBlockLift i (S i) k l

lemma coreQ_arg (x : ℝ) (z : ℂ) : coreQ x ‖z‖ (-z).arg=(x:ℂ)+z := by
  have hr := Complex.norm_mul_cos_arg (-z)
  have hi := Complex.norm_mul_sin_arg (-z)
  rw [norm_neg,Complex.neg_re] at hr
  rw [norm_neg,Complex.neg_im] at hi
  apply Complex.ext
  · simp [coreQ,hr]
  · simp [coreQ,hi]

lemma coreQ_nonpos (x : ℝ) (z : ℂ) (hz : z≤0) :
    coreQ x ‖z‖ 0=(x:ℂ)+z := by
  have hn : 0≤-z := neg_nonneg.mpr hz
  have he := complex_norm_eq_re_of_nonneg (-z) hn
  rw [norm_neg,Complex.neg_re] at he
  have hi : z.im=0 := by
    have hh := (RCLike.nonneg_iff.mp hn).2
    simpa using hh
  apply Complex.ext <;> simp [coreQ,he,hi]

lemma gluedCore_eq_explicit (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    gluedCore x S =
      !![1+(x:ℂ)+S 2 0 0+S 1 1 1, (x:ℂ)+S 2 0 1, (x:ℂ)+S 1 1 0;
        (x:ℂ)+S 2 1 0,1+(x:ℂ)+S 2 1 1+S 0 0 0,(x:ℂ)+S 0 0 1;
        (x:ℂ)+S 1 0 1,(x:ℂ)+S 0 1 0,1+(x:ℂ)+S 0 1 1+S 1 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gluedCore,terminalBlockLift,Fin.sum_univ_three,Matrix.sum_apply,Matrix.add_apply] <;> ring

lemma gluedCore_phased (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,(S i).PosSemidef) :
    gluedCore x S =
      coreMat x (1+x+(S 2 0 0).re+(S 1 1 1).re)
        (1+x+(S 2 1 1).re+(S 0 0 0).re) (1+x+(S 0 1 1).re+(S 1 0 0).re)
        ‖S 2 0 1‖ ‖S 0 0 1‖ ‖S 1 0 1‖
        (-S 2 0 1).arg (-S 0 0 1).arg (-S 1 0 1).arg := by
  rw [gluedCore_eq_explicit]
  have hdiag (i : Fin 3) (j : Fin 2) : ((S i j j).re:ℂ)=S i j j :=
    (real_of_complex_nonneg _ ((hS i).diag_nonneg (i:=j))).symm
  have hs (i : Fin 3) : S i 1 0=star (S i 0 1) := ((hS i).isHermitian.apply 1 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreMat,coreQ_arg,hdiag,hs] <;> ring

lemma gluedCore_aligned (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,(S i).PosSemidef) (hsign : ∀ i,S i 0 1≤0) :
    gluedCore x S =
      coreMat x (1+x+(S 2 0 0).re+(S 1 1 1).re)
        (1+x+(S 2 1 1).re+(S 0 0 0).re) (1+x+(S 0 1 1).re+(S 1 0 0).re)
        ‖S 2 0 1‖ ‖S 0 0 1‖ ‖S 1 0 1‖ 0 0 0 := by
  rw [gluedCore_eq_explicit]
  have hdiag (i : Fin 3) (j : Fin 2) : ((S i j j).re:ℂ)=S i j j :=
    (real_of_complex_nonneg _ ((hS i).diag_nonneg (i:=j))).symm
  have hs (i : Fin 3) : S i 1 0=star (S i 0 1) := ((hS i).isHermitian.apply 1 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreMat,coreQ_nonpos,hsign,hdiag,hs] <;> ring

theorem glued_core_comparison (x : ℝ) (d d' : Fin 3 → ℝ)
    (S S' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hx : 0≤x)
    (hS : ∀ i,(S i).PosSemidef) (hS' : ∀ i,(S' i).PosSemidef)
    (hs : ∀ i,(dataOf (d i) (S i)).Valid x) (hs' : ∀ i,(dataOf (d' i) (S' i)).Valid x)
    (hsign : ∀ i,S' i 0 1≤0)
    (hle : ∀ i,(dataOf (d i) (S i)).InvariantsLE (dataOf (d' i) (S' i))) :
    (∏ i,d i)*(gluedCore x S).det.re≤(∏ i,d' i)*(gluedCore x S').det.re := by
  rw [gluedCore_phased x S hS,gluedCore_aligned x S' hS' hsign,
    coreMat_det_re,coreMat_det_re]
  simp only [Fin.prod_univ_three]
  have he := three_sector_invariant_comparison x
    (dataOf (d 2) (S 2)) (dataOf (d' 2) (S' 2))
    (dataOf (d 0) (S 0)) (dataOf (d' 0) (S' 0))
    (dataOf (d 1) (S 1)) (dataOf (d' 1) (S' 1))
    (-S 2 0 1).arg (-S 0 0 1).arg (-S 1 0 1).arg hx
    (hs 2) (hs 0) (hs 1) (hs' 2) (hs' 0) (hs' 1) (hle 2) (hle 0) (hle 1)
  unfold gluedScore dataOf at he
  convert he using 1 <;> ring


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOneInteriorGlobalSchurV3GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1SignRepairV1 d60bfa9d4b427c877f193fa092dff17efd278599; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix

def liftSector4 (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (terminalBlockLift i S) (0 : Matrix (Fin 3) Unit ℂ)
    (0 : Matrix Unit (Fin 3) ℂ) (0 : Matrix Unit Unit ℂ)

theorem extend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 3)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    extendC i C*P*extendB i B=liftSector4 i (C*P*B) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [extendC,extendB,liftSector4,terminalBlockLift,Matrix.mul_apply]
  · simp [extendB,Matrix.mul_apply,liftSector4]
  · simp [extendC,Matrix.mul_apply,liftSector4]
  · simp [extendC,extendB,Matrix.mul_apply,liftSector4]

lemma liftSector4_neg (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    liftSector4 i (-S) = -liftSector4 i S := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;> simp [liftSector4,terminalBlockLift,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]

theorem globalSchur_sum {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    globalC p θ t*(Matrix.blockDiagonal' (fun i=>sectorD p i θ t))⁻¹*globalB p θ t =
      -((∑ i : Fin 3,liftSector4 i (sectorS p i θ t)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) := by
  classical
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [globalC_colBlock p i θ hθ t,globalB_rowBlock p i θ t,extend_sector_mul]
  rw [←liftSector4_neg,sectorS_eq]
  congr 1
  simp [Matrix.neg_mul]

noncomputable def sectorTerminalSum (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := fun u v=>(if u=v then 1 else 0)+∑ i : Fin 3,terminalBlockLift i (S i) u v

lemma centralBlock_add_lifts (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) =
    Matrix.fromBlocks (sectorTerminalSum S)
      (Matrix.of (fun (_ : Fin 3) (_ : Unit)=>Complex.I*(t:ℂ)))
      (Matrix.of (fun (_ : Unit) (_ : Fin 3)=>Complex.I*(t:ℂ))) (1 : Matrix Unit Unit ℂ) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [centralBlock,liftSector4,Matrix.add_apply,Matrix.sum_apply]
  · change (1:Matrix (Fin 3) (Fin 3) ℂ) u v+∑ i : Fin 3,terminalBlockLift i (S i) u v =
      (sectorTerminalSum S) u v
    simp [sectorTerminalSum,Matrix.one_apply]
  all_goals rfl

lemma centralBlock_det_eliminate (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    (centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ)).det=(gluedCore (t^2) S).det := by
  rw [centralBlock_add_lifts]
  rw [Matrix.det_fromBlocks_one₂₂]
  congr 1
  ext u v
  simp [sectorTerminalSum,gluedCore,Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Genuine full physical determinant, indexed by all original vertices,
    decomposed into the three internal determinants and the three-terminal
    Hermitian Schur core. -/
theorem full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    (physicalShift H θ (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 3,(sectorD p i θ t).det)*(gluedCore (t^2) (fun i=>sectorS p i θ t)).det := by
  classical
  have hg' : (physicalShift H θ (Subtype.val : verts H→Vertex) t).submatrix
      (globalSectorEquiv p) (globalSectorEquiv p)=globalShift p θ t := by
    ext u v
    have hh : (globalSectorEquiv p u).val=globalPhysicalEmbedding p u := rfl
    have hh' : (globalSectorEquiv p v).val=globalPhysicalEmbedding p v := rfl
    simp [Matrix.submatrix_apply,physicalShift,physicalAdj,globalShift,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,hh,hh', (globalSectorEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (globalSectorEquiv p),hg',
    globalShift_fromBlocks p θ hθ hg t]
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,globalSchur_sum p θ hθ t,sub_neg_eq_add,centralBlock_det_eliminate]

/-- Every physical benzenoid with exactly one triply incident lattice vertex
    satisfies the shifted determinant comparison for all nonnegative shifts. -/
theorem actual_one_interior_det_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) (ht : 0≤t) :
    ‖(physicalShift H θ (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(physicalShift H (fun _ _=>0) (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let ψ := zeroSpokePhase θ (a,b,s)
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hψ := zeroSpokePhase_antisymm θ (a,b,s) hθ
  have hψg : ∀ v,ψ (a,b,s) v=0 := fun v=>zeroSpokePhase_spoke θ (a,b,s) v hθ
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  have hθ₀g : ∀ v,θ₀ (a,b,s) v=0 := by simp [θ₀]
  have hpos (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      0<(physicalShift H φ (Subtype.val : verts H→Vertex) t).det :=
    bipartite_det_positive (physicalAdj H φ Subtype.val) (fun u : verts H=>u.val.2.2) s
      (physicalAdj_hermitian H φ hφ Subtype.val) (physicalAdj_same_color H φ Subtype.val) t
  rw [←physicalShift_gauge_det H θ (a,b,s) Subtype.val t]
  change ‖(physicalShift H ψ Subtype.val t).det‖≤‖(physicalShift H θ₀ Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ).le,complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀).le,
    full_physical_det_factorization p ψ hψ hψg t,
    full_physical_det_factorization p θ₀ hθ₀ hθ₀g t]
  have hprod (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      ∏ i : Fin 3,(sectorD p i φ t).det = ((∏ i : Fin 3,(sectorD p i φ t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (sectorD_pos p i φ hφ t).le
  rw [hprod ψ hψ,hprod θ₀ hθ₀]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply glued_core_comparison (t^2) _ _ _ _ (sq_nonneg t)
  · intro i; exact (sectorS_psd_valid p i ψ hψ t).1
  · intro i; exact (sectorS_psd_valid p i θ₀ hθ₀ t).1
  · intro i; exact (sectorS_psd_valid p i ψ hψ t).2
  · intro i; exact (sectorS_psd_valid p i θ₀ hθ₀ t).2
  · intro i; exact sector_zero_sign hB huniq p i t ht
  · intro i; exact sector_invariants_compare hB huniq p i ψ hψ t ht


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidWeightedGlobalBlocksV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1SignRepairV1 3066d487e80eaeaab08c5d7f372db59c410ee0d8; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix

def unloadedAt (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (u : Vertex) : Prop :=
  r u=1 ∧ ∀ v,w u v=1 ∧ w v u=1

theorem loaded_unloaded_row {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f i)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f j)).1]

theorem loaded_unloaded_col {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f j)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f i)).2]

theorem loadedGlobal_fromBlocks {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hg : ∀ v,θ (a,b,s) v=0)
    (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (t : ℝ) :
    loadedShift H θ w r (globalPhysicalEmbedding p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>loadedSectorD p i θ w r t))
        (globalB p θ t) (globalC p θ t) (centralBlock t) := by
  classical
  have hcore (k : Fin 3 ⊕ Unit) : unloadedAt w r (globalPhysicalEmbedding p (.inr k)) := by
    rcases k with k|k
    · exact htm k
    · exact hc
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,loadedSectorD,
        loadedShift_as_weighted,loadedShift_as_weighted]
      simp only [WeightedDet.weightedPhaseMatrix,globalPhysicalEmbedding_internal,
        internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 3=>loadedSectorD p k θ w r t) u v h,loadedShift_as_weighted]
      have he : ¬IsEdge H u.val v.val := sector_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,globalPhysicalEmbedding_internal,he,hh]
  · rw [loaded_unloaded_col H θ w r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ w r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ w r _ t _ _ (hcore u)]
    have he := congrFun (congrFun (globalShift_fromBlocks p θ hθ hg t) (.inr u)) (.inr v)
    exact he

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidWeightedProtectedOriginalConditionalDataV1 72aaa22d16b7c02044cb9e1500e8cbe9ae95b22e; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix
open Matrix

/-- Keep the rows of each complete interior vertex and each of its three
genuine terminal vertices physically unweighted. All other amplitudes and
positive diagonal masses may already have absorbed several bridge bodies. -/
def coreProtected (H : Finset Cell) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    unloadedAt W r (a,b,s) ∧ ∀ k,unloadedAt W r (terminal a b s k)

def awayFromCores (H : Finset Cell) (u : Vertex) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    u≠(a,b,s) ∧ ∀ k,u≠terminal a b s k

/-- Strong physical determinant property, stable under successive
opposite-color Schur loads at edges away from every original core. -/
def GoodLoadedBody (H : Finset Cell) : Prop :=
  ∀ (θ : Vertex → Vertex → ℝ), (∀ u v,θ v u= -θ u v) →
  ∀ (W W' : Vertex → Vertex → ℝ),
    (∀ u v,W v u=W u v) → (∀ u v,W' v u=W' u v) →
    (∀ u v,0≤W u v) → (∀ u v,W u v≤W' u v) →
  ∀ (r r' : Vertex → ℝ), (∀ u,1≤r u) → (∀ u,r u≤r' u) →
    coreProtected H W r → coreProtected H W' r' →
  ∀ t : ℝ,0<t →
    ‖(loadedShift H θ W r (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(loadedShift H (fun _ _=>0) W' r' (Subtype.val : verts H→Vertex) t).det‖

lemma protected_restrict {H K : Finset Cell} (hle : K⊆H)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (hp : coreProtected H W r) :
    coreProtected K W r := by
  intro a b s h
  exact hp a b s (h.trans hle)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOneInteriorSpectrumScaledV1 5587ab3a46f0762f289f9da8a6020df211f86cd7; mathematical declarations retained. -/
section
open Matrix Polynomial Complex Finset
open scoped BigOperators
/- Exact prior public merged catacondensed proof da5a685f, original source credits retained. Narrow independent spectral statements, unchanged mathematical proof bodies. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxSpectrum
noncomputable def scaled {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ := 1 + (Complex.I / (t:ℂ)) • A

lemma scaled_charmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 < t) :
    scaled A t = (-Complex.I/(t:ℂ)) • (Matrix.scalar ι (Complex.I*(t:ℂ)) - A) := by
  ext i j
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  by_cases h : i=j
  · subst j
    simp [scaled, Matrix.one_apply, Matrix.scalar_apply]
    field_simp [ht0]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [scaled, Matrix.one_apply, Matrix.scalar_apply, h]
    ring


end FluxSpectrum
end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidOneInteriorActualScaledPhysicalDetBridgeV1 a965fa5089ce24ca2387a4f9beb8b4d5dcfeda1b; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix BigOperators
open Matrix
lemma hamiltonian_eq_physicalAdj (H : Finset Cell) (θ : Vertex → Vertex → ℝ) :
    hamiltonian H θ=physicalAdj H θ (Subtype.val : verts H→Vertex) := by
  classical
  ext u v
  simp [hamiltonian,physicalAdj,phaseZ]

lemma scaled_eq_physicalShift (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    FluxSpectrum.scaled (hamiltonian H θ) t = physicalShift H θ (Subtype.val : verts H→Vertex) (t⁻¹) := by
  rw [hamiltonian_eq_physicalAdj]
  simp [FluxSpectrum.scaled,physicalShift,div_eq_mul_inv]

/-- The actual one-interior arbitrary-size physical determinant comparison,
independent of the spectral integral and trace theorem. -/
theorem one_interior_scaled_det_compare (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool) (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t:ℝ)(ht:0<t) :
    ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖ := by
  classical
  obtain ⟨p⟩ := actual_one_interior_partition H hB a b s htri huniq
  rw [scaled_eq_physicalShift,scaled_eq_physicalShift]
  exact actual_one_interior_det_compare hB huniq p θ hθ _ (inv_nonneg.mpr ht.le)
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalClosedSixRingWeightedLiteralBridgeV3 bf7bcc92f29e816f356a33b2d42ad344175556d4; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingPhysicalWeightedSplit
open Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix

/-- The literal matrix uses only the genuine public Hamiltonian. This
is exactly the previously proved physical weighted shift, not a new
or approximate graph model. -/
theorem loaded_eq (H : Finset C) (θ : V→V→ℝ) (W : V→V→ℝ) (r : V→ℝ) (t : ℝ) :
    loaded H θ W r t=loadedShift H θ W r (Subtype.val : verts H→V) t := by
  unfold loaded loadedShift Astra2.BenzenoidOneInterior.weightedShift loadedAdj
  rw [hamiltonian_eq_physicalAdj]
  rfl

theorem protected_eq (H : Finset C) (W : V→V→ℝ) (r : V→ℝ) :
    isProtected H W r=coreProtected H W r := rfl

theorem good_eq (H : Finset C) : good H=GoodLoadedBody H := by
  unfold good GoodLoadedBody
  simp only [protected_eq,loaded_eq]

end Astra2.ClosedSixRingPhysicalWeightedSplit

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixDataV1 e5d7068af5712c3b34b6ceada62e4896102c5262; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix
noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
noncomputable def originalMatrix (v : Fin 19→ℝ) (θ : Fin 7→ℝ) : Matrix (Fin 12) (Fin 12) ℂ := fun i j=>
  match i.val,j.val with
  | 0,0 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 0,1 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 0,5 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (((-1:ℝ)*θ 0)))
  | 0,6 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 1,0 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 1,1 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 1,2 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 1,7 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 2,1 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 2,2 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 2,3 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 2,8 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 3,2 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 3,3 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 3,4 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 3,9 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 4,3 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 4,4 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 4,5 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 4,10 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 5,0 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (((1:ℝ)*θ 0)))
  | 5,4 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 5,5 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 5,11 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 6,0 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 6,6 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 17):ℝ):ℂ)*phase (0))
  | 6,7 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 3):ℝ):ℂ)*phase (((1:ℝ)*θ 1)))
  | 6,11 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 18):ℝ):ℂ)*phase (((-1:ℝ)*θ 6)))
  | 7,1 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 7,6 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 3):ℝ):ℂ)*phase (((-1:ℝ)*θ 1)))
  | 7,7 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 2):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 4):ℝ):ℂ)*phase (0))
  | 7,8 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 6):ℝ):ℂ)*phase (((1:ℝ)*θ 2)))
  | 8,2 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 8,7 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 6):ℝ):ℂ)*phase (((-1:ℝ)*θ 2)))
  | 8,8 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 5):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 7):ℝ):ℂ)*phase (0))
  | 8,9 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 9):ℝ):ℂ)*phase (((1:ℝ)*θ 3)))
  | 9,3 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 9,8 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 9):ℝ):ℂ)*phase (((-1:ℝ)*θ 3)))
  | 9,9 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 8):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 10):ℝ):ℂ)*phase (0))
  | 9,10 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 12):ℝ):ℂ)*phase (((1:ℝ)*θ 4)))
  | 10,4 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 10,9 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 12):ℝ):ℂ)*phase (((-1:ℝ)*θ 4)))
  | 10,10 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 11):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 13):ℝ):ℂ)*phase (0))
  | 10,11 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 15):ℝ):ℂ)*phase (((1:ℝ)*θ 5)))
  | 11,5 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 11,6 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 18):ℝ):ℂ)*phase (((1:ℝ)*θ 6)))
  | 11,10 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 15):ℝ):ℂ)*phase (((-1:ℝ)*θ 5)))
  | 11,11 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 14):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 16):ℝ):ℂ)*phase (0))
  | _,_ => 0

noncomputable def compactMatrix (v:Fin 19→ℝ)(θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ := (let I:=Complex.I;let C:ℂ:=1;let x:=I*(v 0:ℂ);let d (i:Fin 19):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7)(s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:= -(I*d i*E j s);let y j s:=x*E j s;!![C,x,0,0,0,y 0 (-1),x,0,0,0,0,0;x,C,x,0,0,0,0,x,0,0,0,0;0,x,C,x,0,0,0,0,x,0,0,0;0,0,x,C,x,0,0,0,0,x,0,0;0,0,0,x,C,x,0,0,0,0,x,0;y 0 1,0,0,0,x,C,0,0,0,0,0,x;x,0,0,0,0,0,C+d 1+d 17,p 3 1 1,0,0,0,p 18 6 (-1);0,x,0,0,0,0,p 3 1 (-1),C+d 2+d 4,p 6 2 1,0,0,0;0,0,x,0,0,0,0,p 6 2 (-1),C+d 5+d 7,p 9 3 1,0,0;0,0,0,x,0,0,0,0,p 9 3 (-1),C+d 8+d 10,p 12 4 1,0;0,0,0,0,x,0,0,0,0,p 12 4 (-1),C+d 11+d 13,p 15 5 1;0,0,0,0,0,x,p 18 6 1,0,0,0,p 15 5 (-1),C+d 14+d 16])


end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow00V1 38ffa58bfe6956aa51f31b82c88b1f1ff9085811; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow00 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 0 j = originalMatrix v θ 0 j := by
  fin_cases j
  · change (1:ℂ) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)*Complex.exp ((((((-1):ℤ):ℝ)*θ 0:ℝ):ℂ)*Complex.I)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (((-1:ℝ)*θ 0)))
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow01V1 30e4159770a1ed03cd901c232c5ebfa061749426; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow01 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 1 j = originalMatrix v θ 1 j := by
  fin_cases j
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (1:ℂ) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow02V1 1c7e666a0d438d2211bf18e119fad45c737dee94; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow02 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 2 j = originalMatrix v θ 2 j := by
  fin_cases j
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (1:ℂ) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow03V1 e583275583a187b2d341e729d410096f440c3279; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow03 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 3 j = originalMatrix v θ 3 j := by
  fin_cases j
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (1:ℂ) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow04V1 d398b75f19b877871b9bd1b61b607c5a557f66e4; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow04 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 4 j = originalMatrix v θ 4 j := by
  fin_cases j
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (1:ℂ) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow05V1 981809e460f7538a3c10effb92de3790e2e38651; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow05 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 5 j = originalMatrix v θ 5 j := by
  fin_cases j
  · change (Complex.I*(v 0:ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 0:ℝ):ℂ)*Complex.I)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (((1:ℝ)*θ 0)))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (1:ℂ) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow06V1 7f081e993b00a807eca5128ce5454c203072560f; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow06 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 6 j = originalMatrix v θ 6 j := by
  fin_cases j
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change ((1:ℂ)+(((v 0)^2*v 1:ℝ):ℂ)+(((v 0)^2*v 17:ℝ):ℂ)) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 17):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 3:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 1:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 3):ℝ):ℂ)*phase (((1:ℝ)*θ 1)))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 18:ℝ):ℂ)*Complex.exp ((((((-1):ℤ):ℝ)*θ 6:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 18):ℝ):ℂ)*phase (((-1:ℝ)*θ 6)))
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow07V1 46da79996a085a6bca3f744558816e67dbf159ff; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow07 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 7 j = originalMatrix v θ 7 j := by
  fin_cases j
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 3:ℝ):ℂ)*Complex.exp ((((((-1):ℤ):ℝ)*θ 1:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 3):ℝ):ℂ)*phase (((-1:ℝ)*θ 1)))
    simp [phase] <;> ring
  · change ((1:ℂ)+(((v 0)^2*v 2:ℝ):ℂ)+(((v 0)^2*v 4:ℝ):ℂ)) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 2):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 4):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 6:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 2:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 6):ℝ):ℂ)*phase (((1:ℝ)*θ 2)))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow08V1 72e2240d5adfe929065c7c20c2382888b749b8c8; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow08 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 8 j = originalMatrix v θ 8 j := by
  fin_cases j
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 6:ℝ):ℂ)*Complex.exp ((((((-1):ℤ):ℝ)*θ 2:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 6):ℝ):ℂ)*phase (((-1:ℝ)*θ 2)))
    simp [phase] <;> ring
  · change ((1:ℂ)+(((v 0)^2*v 5:ℝ):ℂ)+(((v 0)^2*v 7:ℝ):ℂ)) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 5):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 7):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 9:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 3:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 9):ℝ):ℂ)*phase (((1:ℝ)*θ 3)))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow09V1 bc5c71642a6f12eb5b4bdf004b438c943147e159; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow09 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 9 j = originalMatrix v θ 9 j := by
  fin_cases j
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 9:ℝ):ℂ)*Complex.exp ((((((-1):ℤ):ℝ)*θ 3:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 9):ℝ):ℂ)*phase (((-1:ℝ)*θ 3)))
    simp [phase] <;> ring
  · change ((1:ℂ)+(((v 0)^2*v 8:ℝ):ℂ)+(((v 0)^2*v 10:ℝ):ℂ)) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 8):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 10):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 12:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 4:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 12):ℝ):ℂ)*phase (((1:ℝ)*θ 4)))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow10V1 f29adf70afc50f58c0e41d9961209406e9068e56; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow10 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 10 j = originalMatrix v θ 10 j := by
  fin_cases j
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 12:ℝ):ℂ)*Complex.exp ((((((-1):ℤ):ℝ)*θ 4:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 12):ℝ):ℂ)*phase (((-1:ℝ)*θ 4)))
    simp [phase] <;> ring
  · change ((1:ℂ)+(((v 0)^2*v 11:ℝ):ℂ)+(((v 0)^2*v 13:ℝ):ℂ)) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 11):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 13):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 15:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 5:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 15):ℝ):ℂ)*phase (((1:ℝ)*θ 5)))
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixRow11V1 0e41899aefe86985cf9a8fa1858010e3a4d6605d; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix

theorem compactRow11 (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 12):
  compactMatrix v θ 11 j = originalMatrix v θ 11 j := by
  fin_cases j
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (Complex.I*(v 0:ℂ)) = (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 18:ℝ):ℂ)*Complex.exp (((((1:ℤ):ℝ)*θ 6:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 18):ℝ):ℂ)*phase (((1:ℝ)*θ 6)))
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (0:ℂ) = (0:ℂ)
    simp [phase] <;> ring
  · change (-(Complex.I*(((v 0)^2*v 15:ℝ):ℂ)*Complex.exp ((((((-1):ℤ):ℝ)*θ 5:ℝ):ℂ)*Complex.I))) = (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 15):ℝ):ℂ)*phase (((-1:ℝ)*θ 5)))
    simp [phase] <;> ring
  · change ((1:ℂ)+(((v 0)^2*v 14:ℝ):ℂ)+(((v 0)^2*v 16:ℝ):ℂ)) = (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 14):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 16):ℝ):ℂ)*phase (0))
    simp [phase] <;> ring
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalClosedSixCompactIndependentMatrixEqV1 a7d92174bb5123f551ff922a126e8f64fea23b5b; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingCompactIndependent
open Matrix
lemma compactMatrix_original (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
    compactMatrix v θ = originalMatrix v θ := by
  ext i j
  fin_cases i
  · exact compactRow00 v θ j
  · exact compactRow01 v θ j
  · exact compactRow02 v θ j
  · exact compactRow03 v θ j
  · exact compactRow04 v θ j
  · exact compactRow05 v θ j
  · exact compactRow06 v θ j
  · exact compactRow07 v θ j
  · exact compactRow08 v θ j
  · exact compactRow09 v θ j
  · exact compactRow10 v θ j
  · exact compactRow11 v θ j
end Astra2.ClosedSixRingCompactIndependent

end
/- Exact own role source BenzenoidOriginalSixRingPhysicalGeometryDataPureV1 6539fdd43ca1a641c001fb5b7d7166e3229817a7; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

def sixRingCenter (a b : ℤ) : Fin 6 → Vertex := ![(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)]
def sixRingPort (a b : ℤ) : Fin 6 → Vertex := ![(a,b,true),(a-1,b+1,false),(a,b+2,true),(a+1,b+1,false),(a+2,b,true),(a+1,b-1,false)]
def sixRingOuterRoot (a b : ℤ) : Fin 6 → Cell := ![(a,b+1),(a,b+2),(a+1,b+2),(a+2,b+1),(a+2,b),(a+1,b)]
def sixRingAllRoot (a b : ℤ) : Fin 7 → Cell := ![(a+1,b+1),(a,b+1),(a,b+2),(a+1,b+2),(a+2,b+1),(a+2,b),(a+1,b)]
def sixRingNext (a b : ℤ) : Fin 6 → Fin 2 → Vertex := ![![(a-1,b,false),(a-1,b+1,true)],![(a-1,b+2,true),(a-1,b+2,false)],![(a,b+2,false),(a+1,b+2,true)],![(a+2,b+1,true),(a+2,b,false)],![(a+2,b-1,false),(a+2,b-1,true)],![(a+1,b-1,true),(a,b-1,false)]]
def sixRingEnds (i : Fin 6) : Fin 2 → Fin 6 := ![![0,1],![1,2],![2,3],![3,4],![4,5],![5,0]] i
def sixRingVertex (a b : ℤ) : Fin 6 ⊕ Fin 6 → Vertex := Sum.elim (sixRingPort a b) (sixRingCenter a b)
def sixRingCluster (a b : ℤ) : Finset Vertex := Finset.univ.image (sixRingCenter a b)

lemma sixRingCluster_literal (a b:ℤ):
    sixRingCluster a b=({(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}:Finset Vertex) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    fin_cases i <;> simp [sixRingCenter]
  · intro hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
      | exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
      | exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩
      | exact Finset.mem_image.mpr ⟨3,Finset.mem_univ _,rfl⟩
      | exact Finset.mem_image.mpr ⟨4,Finset.mem_univ _,rfl⟩
      | exact Finset.mem_image.mpr ⟨5,Finset.mem_univ _,rfl⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalClosedFullClusterDefinitionPureV1 bec8c0858119597c23741f2994984cae73aab93d; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
/-- A set of full elementary triangles closed under adjacency across
a dual edge, regardless of component size or internal adjacency graph. -/
def closedFullCluster (H : Finset Cell) (C : Finset Vertex) : Prop :=
  (∀ v ∈ C,cellsOf v ⊆ H) ∧
  ∀ v ∈ C,∀ w : Vertex,cellsOf w ⊆ H → w ∉ C →
    (cellsOf v∩cellsOf w).card ≤ 1

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRootIncidenceV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectrumV1PureRingGeomV1 f4296f0017d6cc4c89b3eee2d77f05b3274b72c2; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRing_center_central_root (a b : ℤ) (i : Fin 6) :
    (a+1,b+1)∈cellsOf (sixRingCenter a b i) := by
  fin_cases i <;> simp [sixRingCenter,cellsOf,Prod.mk.injEq] <;> omega
lemma sixRing_center_outer_root_iff (a b : ℤ) (i j : Fin 6) :
    sixRingOuterRoot a b i∈cellsOf (sixRingCenter a b j) ↔
      j∈Finset.univ.image (sixRingEnds i) := by
  fin_cases i <;> fin_cases j <;> simp [sixRingOuterRoot,sixRingCenter,sixRingEnds,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
lemma sixRing_port_outer_root_iff (a b : ℤ) (i j : Fin 6) :
    sixRingOuterRoot a b i∈cellsOf (sixRingPort a b j) ↔
      j∈Finset.univ.image (sixRingEnds i) := by
  fin_cases i <;> fin_cases j <;> simp [sixRingOuterRoot,sixRingPort,sixRingEnds,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
lemma sixRing_port_not_central_root (a b : ℤ) (i : Fin 6) :
    (a+1,b+1)∉cellsOf (sixRingPort a b i) := by
  fin_cases i <;> simp [sixRingPort,cellsOf,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalSixRingPhysicalPortCenterLacesFusedV2 51a0ed1ac9b474b8fc484b2ebbd8dfc163532062; mathematical declarations retained. -/
section

/- Exact original source BenzenoidSixRingPhysicalPortLacesV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectrumV1PureRingGeomV1 cf0e26a04eeee5d0b8ef3821e039485101fa6f0e. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRing_port_center_lace_iff (a b : ℤ) (i j : Fin 6) :
    lace (sixRingCenter a b j) (sixRingPort a b i) ↔ i=j := by
  fin_cases i <;> fin_cases j <;> simp [sixRingCenter,sixRingPort,lace_up,lace_down,Prod.mk.injEq] <;> omega
lemma sixRing_port_lace_iff (a b : ℤ) (i j : Fin 6) :
    lace (sixRingPort a b i) (sixRingPort a b j) ↔ False := by
  fin_cases i <;> fin_cases j <;> simp [sixRingPort,lace_up,lace_down,Prod.mk.injEq] <;> omega
lemma sixRing_port_is_terminal (a b : ℤ) (i : Fin 6) :
    ∃ j : Fin 3,sixRingPort a b i=
      terminal (sixRingCenter a b i).1 (sixRingCenter a b i).2.1 (sixRingCenter a b i).2.2 j := by
  fin_cases i <;> simp [sixRingPort,sixRingCenter,terminal,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original source BenzenoidSixRingPhysicalCenterLacesV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectrumV1PureRingGeomV1 60cd2a6433ed8a7061ffc3391799b52435b45460. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRing_center_lace_iff (a b : ℤ) (i j : Fin 6) :
    lace (sixRingCenter a b i) (sixRingCenter a b j) ↔ (i=0∧j=1)∨(i=1∧j=0)∨(i=1∧j=2)∨(i=2∧j=1)∨(i=2∧j=3)∨(i=3∧j=2)∨(i=3∧j=4)∨(i=4∧j=3)∨(i=4∧j=5)∨(i=5∧j=4)∨(i=5∧j=0)∨(i=0∧j=5) := by
  fin_cases i <;> fin_cases j <;> simp [sixRingCenter,lace_up,lace_down,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentFillSupportV1GeometryOnlyV1 bdf98bede9ad245d4190d7a81370a023a35f08fb; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry
open Astra2.BenzenoidPhysicalModelNarrow
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

/-- The finite F₂ fill of every even edge flag vanishes on all elementary
triangles not actually contained in a hole-free physical cell set. -/
theorem finite_triangle_fill_support (H : Finset Cell) (hB : IsBenzenoid H)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → FluxParity.F₂,
      (∀ a b, U a b + D a (b-1) = h a b) ∧
      (∀ a b, U a b + D (a-1) b = v a b) ∧
      (∀ a b, U a b + D a b = d a b) ∧
      (∀ a b, ¬ cellsOf (a,b,true) ⊆ H → U a b=0) ∧
      (∀ a b, ¬ cellsOf (a,b,false) ⊆ H → D a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨U,D,eH,eV,eD,Uout,Dout⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidTwoAdjacentCycleSupportV1GeometryOnlyV1 05a6c3e2567632419c53e11e7fe3de27e4d4dec0; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open Finset FluxCycle
open scoped BigOperators

/-- Every cycle edge of an arbitrary physical hole-free cell set is incident
to a full elementary triangle on at least one side; in particular each
endpoint belongs to the union of complete triangular faces. -/
theorem dual_cycle_edges_in_complete_triangles (H C : Finset Cell) (hB : IsBenzenoid H)
    (hcore : ∀ w : Vertex, cellsOf w⊆H → cellsOf w⊆C)
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle)
    (x y : ↑(H : Set Cell)) (hadj : c.toSubgraph.Adj x y) :
    x.val∈C ∧ y.val∈C := by
  classical
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have HC (a b : ℤ) (hn : h a b≠0) : (a,b)∈C ∧ (a+1,b)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a,b-1,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eH,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have VC (a b : ℤ) (hn : v a b≠0) : (a,b)∈C ∧ (a,b+1)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a-1,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eV,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have DC (a b : ℤ) (hn : d a b≠0) : (a+1,b)∈C ∧ (a,b+1)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eD,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have hpAdj : p.toSubgraph.Adj x.val y.val := by
    change (c.map φ).toSubgraph.Adj (φ x) (φ y)
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    exact ⟨x,y,hadj,rfl,rfl⟩
  obtain ⟨a,b,ha⟩ : ∃ a b, x.val=(a,b) := ⟨x.val.1,x.val.2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, y.val=(i,j) := ⟨y.val.1,y.val.2,rfl⟩
  rw [ha,hb] at hpAdj ⊢
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hpAdj
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hpAdj) with E|E|E|E|E|E
  · rw [E] at H0 ⊢
    exact HC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using HC (a-1) b (by simpa only [h,sub_add_cancel] using H0)
  · rw [E] at H0 ⊢
    exact VC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using VC a (b-1) (by simpa only [v,sub_add_cancel] using H0)
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using DC a (b-1) (by simpa only [d,sub_add_cancel] using H0)
  · rw [E] at H0 ⊢
    simpa only [sub_add_cancel] using DC (a-1) b (by simpa only [d,sub_add_cancel] using H0)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidCoreCombinatoricsNarrowV4 cf27ee5a2b95cd2473009ae97f3d690d07ae35d0; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidCoreCombinatorics
open scoped SimpleGraph

/-- An induced complete triple cannot straddle a unique cross edge. -/
theorem three_clique_one_bridge_side {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (H L R T : Finset V) (hunion : L∪R=H)
    (hdisj : Disjoint L R) (hT : T⊆H) (hcard : T.card=3)
    (hadj : ∀ c∈T,∀ d∈T,c≠d→G.Adj c d)
    (x y : V) (hx : x∈L) (hy : y∈R)
    (hcross : ∀ c∈L,∀ d∈R,G.Adj c d→c=x∧d=y) :
    T⊆L∨T⊆R := by
  classical
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp hn
  obtain ⟨c,hcT,hcn⟩ := Finset.not_subset.mp hr
  obtain ⟨d,hdT,hdn⟩ := Finset.not_subset.mp hl
  have HC := hT hcT
  have HD := hT hdT
  rw [←hunion] at HC HD
  have hc : c∈L := (Finset.mem_union.mp HC).resolve_right hcn
  have hd : d∈R := (Finset.mem_union.mp HD).resolve_left hdn
  have hsub : T⊆({x,y}:Finset V) := by
    intro z hz
    have HZ := hT hz
    rw [←hunion] at HZ
    rcases Finset.mem_union.mp HZ with HZ|HZ
    · have hzd : z≠d := fun e=>Finset.disjoint_left.mp hdisj HZ (e.symm ▸ hd)
      have hz0 := (hcross z HZ d hd (hadj z hz d hdT hzd)).1
      simp [hz0]
    · have hcz : c≠z := fun e=>Finset.disjoint_left.mp hdisj hc (e.symm ▸ HZ)
      have hz0 := (hcross c hc z HZ (hadj c hcT z hz hcz)).2
      simp [hz0]
  have hle := Finset.card_le_card hsub
  have hxy : x≠y := fun e=>Finset.disjoint_left.mp hdisj hx (e.symm ▸ hy)
  rw [hcard,Finset.card_pair hxy] at hle
  omega

/-- The two two-cell intersections of a possible common physical
terminal cover its three cells whenever their original cores intersect
in at most one cell. This uses only finite set cardinalities. -/
theorem common_terminal_forces_full {V : Type*} [DecidableEq V]
    (H A B C : Finset V) (ha : A⊆H) (hb : B⊆H)
    (hA : (A∩C).card=2) (hB : (B∩C).card=2)
    (hAB : (A∩B).card≤1) (hC : C.card=3) : C⊆H := by
  have hi : (A∩C)∩(B∩C)⊆A∩B := by
    intro z hz
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
  have hile := Finset.card_le_card hi
  have hsub : (A∩C)∪(B∩C)⊆C := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h=>(Finset.mem_inter.mp h).2)
      (fun h=>(Finset.mem_inter.mp h).2)
  have hc := Finset.card_union_add_card_inter (A∩C) (B∩C)
  have hEq : (A∩C)∪(B∩C)=C := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [←hEq]
  intro z hz
  exact (Finset.mem_union.mp hz).elim (fun h=>ha (Finset.mem_inter.mp h).1)
    (fun h=>hb (Finset.mem_inter.mp h).1)

/-- If every point of the original set has an edge to its connected
outside, removing arbitrary additional points from the set cannot
disconnect the complement. This is the actual hole-free inheritance
used by edge-disjoint dual core subsets. -/
theorem complement_connected_of_external_neighbor {V : Type*}
    (G : SimpleGraph V) (H S : Set V) (hs : S⊆H)
    (hc : (G.induce Hᶜ).Connected)
    (hout : ∀ c∈H, ∃ d, d∉H ∧ G.Adj c d) :
    (G.induce Sᶜ).Connected := by
  classical
  let L := G.induce Sᶜ
  let K := G.induce Hᶜ
  let f : K →g L := ⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u : ↑Sᶜ) : ∃ v : ↑Hᶜ,L.Reachable u (f v) := by
    by_cases hu : u.val∈H
    · obtain ⟨d,hd,had⟩ := hout u.val hu
      let v : ↑Hᶜ := ⟨d,hd⟩
      have h : L.Adj u (f v) := had
      exact ⟨v,h.reachable⟩
    · let v : ↑Hᶜ := ⟨u.val,hu⟩
      have e : f v=u := Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI := hc.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩ := hreach u
  obtain ⟨y,hy⟩ := hreach v
  exact hx.trans (((hc x y).map f).trans hy.symm)

end Astra2.BenzenoidCoreCombinatorics

end
/- Exact own role source BenzenoidOriginalPureClosedClusterLaceCycleBaseV1 a7a45fb24110ebf29b96bbef2d1e1113acbb1d9c; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
theorem lace_shared_card_two {u v : Vertex} (h : lace u v) :
    (cellsOf u∩cellsOf v).card=2 := by
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,false)∩cellsOf (a,b,true)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a,b+1,true)={(a,b+1),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a+1,b,true)={(a+1,b),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
  · rcases (lace_up a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,true)∩cellsOf (a,b,false)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a,b-1,false)={(a,b),(a+1,b)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a-1,b,false)={(a,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]

lemma core_terminal_lace (a b : ℤ) (s : Bool) (k : Fin 3) : lace (a,b,s) (terminal a b s k) := by
  cases s <;> fin_cases k <;> simp [terminal,lace_up,lace_down]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalSixRingPhysicalClosedGeometryPureV1 da8f6ece9c4506ba6c922c32ea618494b4415200; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open FluxCycle Finset
open scoped SimpleGraph BigOperators

lemma sixRingVertex_injective (a b : ℤ) : Function.Injective (sixRingVertex a b) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp_all [sixRingVertex,sixRingPort,sixRingCenter,Prod.mk.injEq] <;> omega
lemma sixRingAllRoot_injective (a b : ℤ) : Function.Injective (sixRingAllRoot a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sixRingAllRoot,Prod.mk.injEq] <;> omega
lemma sixRing_center_full {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (sixRingCluster a b)) (j : Fin 6) :
    cellsOf (sixRingCenter a b j)⊆H :=
  hC.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
lemma sixRing_no_full_port {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (sixRingCluster a b)) (j : Fin 6) :
    ¬cellsOf (sixRingPort a b j)⊆H := by
  intro hf
  have hno : sixRingPort a b j ∉ sixRingCluster a b := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    have H := sixRingVertex_injective a b
      (show sixRingVertex a b (Sum.inr i)=sixRingVertex a b (Sum.inl j) from hi)
    cases H
  have hCk : sixRingCenter a b j∈sixRingCluster a b := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hl := (sixRing_port_center_lace_iff a b j j).mpr rfl
  have hcard := lace_shared_card_two hl
  have H := hC.2 _ hCk _ hf hno
  omega
lemma sixRing_ends_zero (i : Fin 6) : sixRingEnds i 0=i := by
  fin_cases i <;> rfl
lemma sixRing_outer_root_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (sixRingCluster a b)) (i : Fin 6) :
    sixRingOuterRoot a b i∈H := by
  have h := (sixRing_center_outer_root_iff a b i i).mpr (by
    simpa only [sixRing_ends_zero] using Finset.mem_image_of_mem (sixRingEnds i) (Finset.mem_univ (0:Fin 2)))
  exact sixRing_center_full hC i h
lemma sixRing_all_root_zero (a b : ℤ) : sixRingAllRoot a b 0=(a+1,b+1) := rfl
lemma sixRing_all_root_succ (a b : ℤ)(i:Fin 6) :
    sixRingAllRoot a b i.succ=sixRingOuterRoot a b i := by
  fin_cases i <;> rfl
lemma sixRing_all_root_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (sixRingCluster a b)) (i : Fin 7) :
    sixRingAllRoot a b i∈H := by
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [sixRing_all_root_zero]
    exact sixRing_center_full hC 0 (sixRing_center_central_root a b 0)
  · rw [sixRing_all_root_succ]
    exact sixRing_outer_root_mem hC j
lemma sixRing_outer_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (sixRingCluster a b)) (i : Fin 6) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (sixRingOuterRoot a b i) d := by
  have hi : sixRingOuterRoot a b i∈cellsOf (sixRingPort a b i) :=
    (sixRing_port_outer_root_iff a b i i).mpr (by simpa only [sixRing_ends_zero] using Finset.mem_image_of_mem (sixRingEnds i) (Finset.mem_univ (0:Fin 2)))
  obtain ⟨d,hd,hout⟩ := Finset.not_subset.mp (sixRing_no_full_port hC i)
  exact ⟨d,hout,sector_cells_adj hi hd (fun e=>hout (e ▸ sixRing_outer_root_mem hC i))⟩
lemma sixRing_core_to_outer_adj (a b : ℤ)(j:Fin 6) :
    cellGraph.Adj (sixRingAllRoot a b 0) (sixRingAllRoot a b j.succ) := by
  fin_cases j <;> simp [sixRingAllRoot,grid_neighbors,Prod.mk.injEq] <;> omega
lemma sixRing_root_path_adj (a b : ℤ)(j:Fin 6) :
    cellGraph.Adj (sixRingAllRoot a b j.castSucc) (sixRingAllRoot a b j.succ) := by
  fin_cases j <;> simp [sixRingAllRoot,grid_neighbors,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidAnyClosedClusterOriginalProtectedStarsPureScopeV1PureRingGeomV1NoOldFamilyV1PurePolarV1PureRootDataV1 470e8c03585fa24baa057fccee819bbf6505e523; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

/-- Every protected original star of a selected closed cluster is
disjoint from the protected star of an exterior full triangle.
A common terminal would be full itself, forcing an impossible
edge from the selected cluster to its complement. -/
theorem closed_cluster_one_star_disjoint (H : Finset Cell) (C : Finset Vertex)
    (hC : closedFullCluster H C)
    (a b c d : ℤ) (s t : Bool)
    (ha : (a,b,s) ∈ C) (hb : cellsOf (c,d,t) ⊆ H) (hbc : (c,d,t) ∉ C) :
    ((a,b,s)≠(c,d,t) ∧ ∀ j,(a,b,s)≠terminal c d t j) ∧
      ∀ i,terminal a b s i≠(c,d,t) ∧ ∀ j,terminal a b s i≠terminal c d t j := by
  have hna : (a,b,s)≠(c,d,t) := fun h=>hbc (h ▸ ha)
  have hbnd := hC.2 (a,b,s) ha (c,d,t) hb hbc
  have hno : ¬lace (a,b,s) (c,d,t) := by
    intro h
    have hc := lace_shared_card_two h
    omega
  have hcenter (i : Fin 3) : terminal a b s i≠(c,d,t) := by
    intro eq
    exact hno (eq ▸ core_terminal_lace a b s i)
  have hrev (j : Fin 3) : (a,b,s)≠terminal c d t j := by
    intro eq
    have h := core_terminal_lace c d t j
    rw [←eq] at h
    exact hno (lace_symm h)
  refine ⟨⟨hna,hrev⟩,fun i=>⟨hcenter i,?_⟩⟩
  intro j eq
  let w := terminal a b s i
  have hla : lace (a,b,s) w := core_terminal_lace a b s i
  have hlb : lace (c,d,t) w := by
    rw [show w=terminal c d t j from eq]
    exact core_terminal_lace c d t j
  let A := cellsOf (a,b,s)∩cellsOf w
  let B := cellsOf (c,d,t)∩cellsOf w
  have hA : A.card=2 := lace_shared_card_two hla
  have hB : B.card=2 := lace_shared_card_two hlb
  have hw : cellsOf w⊆H :=
    Astra2.BenzenoidCoreCombinatorics.common_terminal_forces_full
      H (cellsOf (a,b,s)) (cellsOf (c,d,t)) (cellsOf w)
      (hC.1 (a,b,s) ha) hb hA hB hbnd (cells_card w)
  by_cases hm : w ∈ C
  · have H := hC.2 w hm (c,d,t) hb hbc
    rw [Finset.inter_comm] at H
    change B.card≤1 at H
    omega
  · have H := hC.2 (a,b,s) ha w hw hm
    change A.card≤1 at H
    omega

/-- Any smaller physical region which contains no selected cluster
center as a full triangle makes every selected center and its actual
terminal vertices safe for arbitrary outside load realization.
No internal degree or cardinality bound on the selected cluster. -/
theorem closed_cluster_stars_away (H S : Finset Cell) (C : Finset Vertex)
    (hC : closedFullCluster H C) (hsub : S⊆H)
    (hno : ∀ v∈C, ¬cellsOf v⊆S) :
    ∀ a b s,(a,b,s)∈C →
      awayFromCores S (a,b,s) ∧ ∀ j,awayFromCores S (terminal a b s j) := by
  intro a b s ha
  have H (c d : ℤ) (t : Bool) (hw : cellsOf (c,d,t)⊆S) :=
    closed_cluster_one_star_disjoint H C hC a b c d s t ha (hw.trans hsub)
      (fun h => hno (c,d,t) h hw)
  exact ⟨fun c d t hw=>(H c d t hw).1,fun j c d t hw=>(H c d t hw).2 j⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidThreeAdjacentCenterPathV1NarrowImportsV1 1dd85ac5ed111a362930efce9a02e01214714c08; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix
open scoped Matrix BigOperators ComplexOrder

/-- The selected three actual adjacent full triangle centers form the
path endpoint–middle–endpoint, in that order. The original unloaded
physical center block retains the identity masses. -/
noncomputable def centerTripleMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,Complex.I*(t:ℂ),0;
    Complex.I*(t:ℂ),1,Complex.I*(t:ℂ);
    0,Complex.I*(t:ℂ),1]

noncomputable def centerTripleInverse (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1+2*(t:ℂ)^2)⁻¹ •
    !![1+(t:ℂ)^2,-Complex.I*(t:ℂ),-(t:ℂ)^2;
      -Complex.I*(t:ℂ),1,-Complex.I*(t:ℂ);
      -(t:ℂ)^2,-Complex.I*(t:ℂ),1+(t:ℂ)^2]

lemma centerTriple_denom_ne (t : ℝ) : (1+2*(t:ℂ)^2) ≠ 0 := by
  exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity)

theorem centerTriple_det (t : ℝ) :
    (centerTripleMatrix t).det = ((1+2*t^2:ℝ):ℂ) := by
  rw [centerTripleMatrix,Matrix.det_fin_three]
  simp
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem centerTriple_mul_inverse (t : ℝ) :
    centerTripleMatrix t*centerTripleInverse t=1 := by
  have hd' : (1+(t:ℂ)^2*2) ≠ 0 := by
    rw [mul_comm ((t:ℂ)^2) 2]
    exact centerTriple_denom_ne t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerTripleMatrix,centerTripleInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_three] <;>
    field_simp [centerTriple_denom_ne t] <;> ring_nf <;>
    simp [Complex.I_sq,Complex.I_pow_four] <;>
    field_simp [centerTriple_denom_ne t,hd'] <;> ring

theorem centerTriple_inv (t : ℝ) :
    (centerTripleMatrix t)⁻¹=centerTripleInverse t := by
  have H := centerTriple_mul_inverse t
  have hd : IsUnit (centerTripleMatrix t).det := by
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity))
  calc
    _=(centerTripleMatrix t)⁻¹*1 := by simp
    _=(centerTripleMatrix t)⁻¹*(centerTripleMatrix t*centerTripleInverse t) := by rw [H]
    _=_ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

/-- The four real outer ports incident to the two endpoints, followed
by the fifth outer port of the middle full triangle. -/
def triplePortCenterIndex (j : Fin 5) : Fin 3 := ![0,0,2,2,1] j

noncomputable def centerTripleTerminalB (t : ℝ) : Matrix (Fin 5) (Fin 3) ℂ :=
  fun i j => if triplePortCenterIndex i=j then Complex.I*(t:ℂ) else 0
noncomputable def centerTripleTerminalC (t : ℝ) : Matrix (Fin 3) (Fin 5) ℂ :=
  fun i j => if triplePortCenterIndex j=i then Complex.I*(t:ℂ) else 0

noncomputable def centerTripleContribution (t : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => (t:ℂ)^2*centerTripleInverse t (triplePortCenterIndex i) (triplePortCenterIndex j)

/-- Actual three-center Schur elimination, including the negative
same-colour cross-coupling between different endpoint centers. -/
theorem centerTriple_schur (t : ℝ) :
    -(centerTripleTerminalB t*(centerTripleMatrix t)⁻¹*centerTripleTerminalC t) =
      centerTripleContribution t := by
  rw [centerTriple_inv]
  ext i j
  simp only [Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_three,
    centerTripleTerminalB,centerTripleTerminalC,centerTripleContribution]
  fin_cases i <;> fin_cases j <;>
    simp [triplePortCenterIndex] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

noncomputable def tripleEndpointMass (t : ℝ) : ℝ :=
  t^2*(1+t^2)/(1+2*t^2)
noncomputable def tripleMiddleMass (t : ℝ) : ℝ :=
  t^2/(1+2*t^2)
noncomputable def tripleCrossEndpoints (t : ℝ) : ℝ :=
  t^4/(1+2*t^2)
noncomputable def tripleCrossMiddle (t : ℝ) : ℝ :=
  t^3/(1+2*t^2)

/-- The literal effective five-port coefficients of the full selected
path block; this is before any external-sector load or phase claim. -/
theorem centerTriple_contribution_entries (t : ℝ) (i j : Fin 5) :
    centerTripleContribution t i j =
      if triplePortCenterIndex i=triplePortCenterIndex j then
        if triplePortCenterIndex i=1 then (tripleMiddleMass t:ℂ) else (tripleEndpointMass t:ℂ)
      else if triplePortCenterIndex i=1 ∨ triplePortCenterIndex j=1 then
        -Complex.I*(tripleCrossMiddle t:ℂ)
      else -(tripleCrossEndpoints t:ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [centerTripleContribution,triplePortCenterIndex,centerTripleInverse,
      tripleEndpointMass,tripleMiddleMass,tripleCrossEndpoints,tripleCrossMiddle,
      Matrix.smul_apply] <;> push_cast <;> ring

/-- Exact determinant factor of the original three-center block for
any actual five-port matrix, without assuming PSD or flux alignment. -/
theorem centerTriple_eliminate (t : ℝ) (P : Matrix (Fin 5) (Fin 5) ℂ) :
    (Matrix.fromBlocks P (centerTripleTerminalB t) (centerTripleTerminalC t)
      (centerTripleMatrix t)).det =
      ((1+2*t^2:ℝ):ℂ)*(P+centerTripleContribution t).det := by
  have hd : IsUnit (centerTripleMatrix t).det := by
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity))
  letI : Invertible (centerTripleMatrix t) := Matrix.invertibleOfIsUnitDet _ hd
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerTriple_det,
    ←sub_neg_eq_add,←centerTriple_schur]
  ring

end Astra2.BenzenoidThreeAdjacent

end
/- Exact own role source BenzenoidThreeAdjacentPhysicalPathV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectPureRootDataV19a97d893d8TripleNarrowV1 9fe11f18b62c9c4b19d26efdf4ece79c4143e9ca; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidThreeAdjacent

/-- Canonical translated actual three-center path (up-down-up), with
two consecutive shared dual edges. The five root cells occur in the
order endpoint/special central root/endpoint/opposite/opposite. -/
def tripleRoot (a b : ℤ) : Fin 5 → Cell :=
  ![(a,b),(a+1,b),(a+2,b),(a+1,b+1),(a,b+1)]

def triplePhysicalCenter (a b : ℤ) : Fin 3 → Vertex :=
  ![(a,b,true),(a,b,false),(a+1,b,true)]

def triplePhysicalPort (a b : ℤ) : Fin 5 → Vertex :=
  ![(a,b-1,false),(a-1,b,false),(a+1,b-1,false),(a+1,b,false),(a,b+1,true)]

def tripleEnds (i : Fin 5) : Fin 2 → Fin 5 :=
  ![![0,1],![0,2],![2,3],![3,4],![1,4]] i

def triplePhysicalVertex (a b : ℤ) : Fin 5 ⊕ Fin 3 → Vertex :=
  Sum.elim (triplePhysicalPort a b) (triplePhysicalCenter a b)

lemma tripleRoot_image (a b : ℤ) :
    Finset.univ.image (tripleRoot a b) =
      cellsOf (a,b,true)∪cellsOf (a,b,false)∪cellsOf (a+1,b,true) := by
  ext z
  obtain ⟨i,j⟩ := z
  simp [tripleRoot,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma tripleRoot_injective (a b : ℤ) : Function.Injective (tripleRoot a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [tripleRoot,Prod.mk.injEq] <;> omega

lemma triplePhysicalVertex_injective (a b : ℤ) :
    Function.Injective (triplePhysicalVertex a b) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp_all [triplePhysicalVertex,triplePhysicalPort,triplePhysicalCenter,Prod.mk.injEq] <;> omega

lemma tripleEnds_injective (i : Fin 5) : Function.Injective (tripleEnds i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [tripleEnds]

/-- Every actual root cell has exactly the two ports listed by the
five-sector boundary order, including the middle positive-sign root. -/
lemma triplePort_root_iff (a b : ℤ) (i j : Fin 5) :
    tripleRoot a b i ∈ cellsOf (triplePhysicalPort a b j) ↔
      j ∈ Finset.univ.image (tripleEnds i) := by
  fin_cases i <;> fin_cases j <;>
    simp [tripleRoot,triplePhysicalPort,tripleEnds,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma triplePort_color (a b : ℤ) (j : Fin 5) :
    (triplePhysicalPort a b j).2.2 = decide (j=4) := by
  fin_cases j <;> rfl

/-- The selected original three centers have exactly their physical
two-edge path: no additional edge joins the same-colour endpoints. -/
lemma tripleCenter_lace_iff (a b : ℤ) (i j : Fin 3) :
    lace (triplePhysicalCenter a b i) (triplePhysicalCenter a b j) ↔
      (i=0∧j=1)∨(i=1∧j=0)∨(i=1∧j=2)∨(i=2∧j=1) := by
  fin_cases i <;> fin_cases j <;>
    simp [triplePhysicalCenter,lace_up,lace_down,Prod.mk.injEq] <;> omega

/-- Actual five ports attach to their stated centers, two at the first,
two at the last, and one at the middle. -/
lemma triplePort_center_lace_iff (a b : ℤ) (i : Fin 5) (j : Fin 3) :
    lace (triplePhysicalCenter a b j) (triplePhysicalPort a b i) ↔
      triplePortCenterIndex i=j := by
  fin_cases i <;> fin_cases j <;>
    simp [triplePhysicalCenter,triplePhysicalPort,triplePortCenterIndex,
      lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma triplePort_is_center_terminal (a b : ℤ) (i : Fin 5) :
    ∃ j : Fin 3, triplePhysicalPort a b i=
      terminal (triplePhysicalCenter a b (triplePortCenterIndex i)).1
        (triplePhysicalCenter a b (triplePortCenterIndex i)).2.1
        (triplePhysicalCenter a b (triplePortCenterIndex i)).2.2 j := by
  fin_cases i <;>
    simp [triplePhysicalPort,triplePhysicalCenter,triplePortCenterIndex,terminal,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidThreeAdjacentPhysicalRootSharedV2CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndePureRootDataV1d7c82c3fd8TripleNarrowV1 6d87eb32bf7d746196c1003a0561f967c4f89795; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma tripleCenter_root_iff (a b : ℤ) (i : Fin 5) (j : Fin 3) :
    tripleRoot a b i∈cellsOf (triplePhysicalCenter a b j) ↔
      i∈![({0,1,4}:Finset (Fin 5)),{1,3,4},{1,2,3}] j := by
  fin_cases i <;> fin_cases j <;>
    simp [tripleRoot,triplePhysicalCenter,cellsOf,Prod.mk.injEq] <;> omega

/-- The six genuine original corners of one literal cell. -/
def tripleListedCorner (c : Cell) (k : Fin 6) : Vertex :=
  ![(c.1,c.2,true),(c.1-1,c.2,true),(c.1,c.2-1,true),
    (c.1-1,c.2-1,false),(c.1-1,c.2,false),(c.1,c.2-1,false)] k

def tripleShiftVertex (a b : ℤ) (w : Vertex) : Vertex :=
  (a+w.1,b+w.2.1,w.2.2)

lemma tripleListedCorner_cover (c : Cell) (w : Vertex) (hw : c∈cellsOf w) :
    ∃ k : Fin 6,w=tripleListedCorner c k := by
  obtain ⟨x,y,s⟩:=w
  obtain ⟨i,j⟩:=c
  cases s <;> simp [cellsOf,Prod.mk.injEq] at hw
  · rcases hw with h|h|h
    · exact ⟨4,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨5,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨3,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
  · rcases hw with h|h|h
    · exact ⟨0,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨1,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨2,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩

lemma tripleRoot_translate (a b : ℤ) (i : Fin 5) :
    tripleRoot a b i = (a+(tripleRoot 0 0 i).1,b+(tripleRoot 0 0 i).2) := by
  fin_cases i <;> simp [tripleRoot]

lemma tripleListedCorner_translate (a b : ℤ) (i : Fin 5) (k : Fin 6) :
    tripleListedCorner (tripleRoot a b i) k =
      tripleShiftVertex a b (tripleListedCorner (tripleRoot 0 0 i) k) := by
  fin_cases i <;> fin_cases k <;> simp [tripleListedCorner,tripleRoot,tripleShiftVertex,Prod.mk.injEq] <;> omega

lemma triplePhysicalVertex_translate (a b : ℤ) (k : Fin 5⊕Fin 3) :
    triplePhysicalVertex a b k = tripleShiftVertex a b (triplePhysicalVertex 0 0 k) := by
  rcases k with k|k <;> fin_cases k <;>
    simp [triplePhysicalVertex,triplePhysicalPort,triplePhysicalCenter,tripleShiftVertex,Prod.mk.injEq] <;> omega

lemma tripleShiftVertex_injective (a b : ℤ) : Function.Injective (tripleShiftVertex a b) := by
  intro u v h
  obtain ⟨x,y,s⟩:=u
  obtain ⟨i,j,t⟩:=v
  simp [tripleShiftVertex,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega,h.2.2⟩

/-- This finite original-coordinate table contains all thirty real root corners.
A corner pair from different roots is shared only at the eight specified
physical vertices. The exact finite comparison has no geometric surrogate. -/
theorem triple_literal_corner_shared :
    ∀ (i j : Fin 5) (k l : Fin 6),i≠j →
      tripleListedCorner (tripleRoot 0 0 i) k = tripleListedCorner (tripleRoot 0 0 j) l →
      ∃ z : Fin 5⊕Fin 3,tripleListedCorner (tripleRoot 0 0 i) k=triplePhysicalVertex 0 0 z := by
  decide +kernel

/-- All shared actual vertices of the five-root cluster are among the
three protected centers and five protected physical outer ports. -/
theorem triple_root_shared_vertex (a b : ℤ) (i j : Fin 5) (hij : i≠j)
    (w : Vertex) (hi : tripleRoot a b i∈cellsOf w)
    (hj : tripleRoot a b j∈cellsOf w) :
    ∃ k : Fin 5⊕Fin 3,w=triplePhysicalVertex a b k := by
  obtain ⟨k,hk⟩:=tripleListedCorner_cover (tripleRoot a b i) w hi
  obtain ⟨l,hl⟩:=tripleListedCorner_cover (tripleRoot a b j) w hj
  rw [tripleListedCorner_translate] at hk hl
  have H := tripleShiftVertex_injective a b (hk.symm.trans hl)
  obtain ⟨z,hz⟩:=triple_literal_corner_shared i j k l hij H
  use z
  rw [hk,hz,←triplePhysicalVertex_translate]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRootSharedV2CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectActualRingGeomV1e8cfa70425TripleNarrowV1 5ffe7a6dfa71d6c62ce69d405f6ccc7f5ab48e5c; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRingAllRoot_translate (a b : ℤ) (i : Fin 7) :
    sixRingAllRoot a b i = (a+(sixRingAllRoot 0 0 i).1,b+(sixRingAllRoot 0 0 i).2) := by
  fin_cases i <;> simp [sixRingAllRoot]

lemma sixRingPhysicalListedCorner_translate (a b : ℤ) (i : Fin 7) (k : Fin 6) :
    tripleListedCorner (sixRingAllRoot a b i) k =
      tripleShiftVertex a b (tripleListedCorner (sixRingAllRoot 0 0 i) k) := by
  fin_cases i <;> fin_cases k <;> simp [tripleListedCorner,sixRingAllRoot,tripleShiftVertex,Prod.mk.injEq] <;> omega

lemma sixRingVertex_translate (a b : ℤ) (k : Fin 6⊕Fin 6) :
    sixRingVertex a b k = tripleShiftVertex a b (sixRingVertex 0 0 k) := by
  rcases k with k|k <;> fin_cases k <;>
    simp [sixRingVertex,sixRingPort,sixRingCenter,tripleShiftVertex,Prod.mk.injEq] <;> omega

/-- This finite original-coordinate table contains all forty-two real root corners.
A corner pair from different roots is shared only at the twelve specified
physical vertices. The exact finite comparison has no geometric surrogate. -/
theorem sixRingPhysical_literal_corner_shared :
    ∀ (i j : Fin 7) (k l : Fin 6),i≠j →
      tripleListedCorner (sixRingAllRoot 0 0 i) k = tripleListedCorner (sixRingAllRoot 0 0 j) l →
      ∃ z : Fin 6⊕Fin 6,tripleListedCorner (sixRingAllRoot 0 0 i) k=sixRingVertex 0 0 z := by
  decide +kernel

/-- All shared actual vertices of the seven-root cluster are among the
six protected centers and six protected physical outer ports. -/
theorem sixRingPhysical_root_shared_vertex (a b : ℤ) (i j : Fin 7) (hij : i≠j)
    (w : Vertex) (hi : sixRingAllRoot a b i∈cellsOf w)
    (hj : sixRingAllRoot a b j∈cellsOf w) :
    ∃ k : Fin 6⊕Fin 6,w=sixRingVertex a b k := by
  obtain ⟨k,hk⟩:=tripleListedCorner_cover (sixRingAllRoot a b i) w hi
  obtain ⟨l,hl⟩:=tripleListedCorner_cover (sixRingAllRoot a b j) w hj
  rw [sixRingPhysicalListedCorner_translate] at hk hl
  have H := tripleShiftVertex_injective a b (hk.symm.trans hl)
  obtain ⟨z,hz⟩:=sixRingPhysical_literal_corner_shared i j k l hij H
  use z
  rw [hk,hz,←sixRingVertex_translate]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalRingRootRosterDataV1 5ed6ddde3387df5d3e361608c408b53e6465e05f; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

def sixRingPortRoots (k:Fin 6) : Finset (Fin 7) :=
  ![({1,6}:Finset (Fin 7)),{1,2},{2,3},{3,4},{4,5},{5,6}] k
def sixRingCenterRoots (k:Fin 6) : Finset (Fin 7) :=
  insert 0 (sixRingPortRoots k)
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalRingRootRosterPortV1 dd48f98ccafec3c2d88b2ac56ad2579254fd36fa; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRing_full_port_root_iff (a b : ℤ)(i:Fin 7)(j:Fin 6) :
    sixRingAllRoot a b i∈cellsOf (sixRingPort a b j) ↔ i∈sixRingPortRoots j := by
  fin_cases i <;> fin_cases j <;> simp [sixRingAllRoot,sixRingPort,sixRingPortRoots,cellsOf,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalRingRootRosterCenterV1 5310d4181c3f7131ed79139d4660c24d4c51c87a; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRing_full_center_root_iff (a b : ℤ)(i:Fin 7)(j:Fin 6) :
    sixRingAllRoot a b i∈cellsOf (sixRingCenter a b j) ↔ i∈sixRingCenterRoots j := by
  fin_cases i <;> fin_cases j <;> simp [sixRingAllRoot,sixRingCenter,sixRingCenterRoots,sixRingPortRoots,cellsOf,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalRingRootRosterOtherV1 fe3b334779ea7623fc8472f24228b58bae909a8c; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRing_port_other_sector (i:Fin 7)(j:Fin 6) :
    ∃ k:Fin 7,k≠i ∧ k∈sixRingPortRoots j := by
  fin_cases i <;> fin_cases j <;> decide
lemma sixRing_center_other_sector (i:Fin 7)(j:Fin 6) :
    ∃ k:Fin 7,k≠i ∧ k∈sixRingCenterRoots j := by
  fin_cases i <;> fin_cases j <;> decide
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalRingRootRosterCompleteV1 2024b22fd9cc01af9f7aa8876c515c3510abf42c; mathematical declarations retained. -/
section


end
/- Exact own role source BenzenoidTwoAdjacentPartitionGeneralV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1 7d786c865d01509dfd67a075607a45eda6297489; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Partition the actual physical cell set by any finite root collection of its
    single-edge graft history. All inter-sector adjacencies are original core edges. -/
structure SectorPartitionGeneral {ι : Type*} (core : ι → Cell) (H : Finset Cell) where
  part : ι → Finset Cell
  graft : ∀ i, GraftedCells {core i} (part i)
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j

theorem sector_partition_of_graft_general {ι : Type*} [Fintype ι] (core : ι → Cell)
    (hc : Function.Injective core) (H : Finset Cell)
    (h : GraftedCells (Finset.univ.image core) H) :
    Nonempty (SectorPartitionGeneral core H) := by
  classical
  induction h with
  | base =>
    refine ⟨⟨(fun i => {core i}), (fun _ => GraftedCells.base), ?_, ?_, ?_⟩⟩
    · intro c
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
    · intro i j hij
      simp [hc.ne hij]
    · intro i j hij u hu v hv hadj
      simp only [Finset.mem_singleton] at hu hv
      exact ⟨hu,hv⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : ι → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : ι) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : ι) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : ι) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : ι) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentSectorVerticesV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1 a48e7629ee5e5d41d5368a185233786d1c504c2c; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

lemma sector_core_mem_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i : ι) : core i∈p.part i :=
  core_subset_of_grafted (p.graft i) (by simp)

theorem sector_vertex_shared_cell_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i j : ι) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1

theorem sector_vertices_inter_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i j : ι) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := sector_vertex_shared_cell_general p i j hne u hj c hc hcu
    have e2 := sector_vertex_shared_cell_general p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,sector_core_mem_general p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,sector_core_mem_general p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/
theorem sector_shared_vertex_edge_iff_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (i j : ι) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := sector_vertex_shared_cell_general p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,sector_core_mem_general p i⟩⟩

theorem sector_edge_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩

theorem sector_vertex_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : SectorPartitionGeneral core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalPureRootedSectorPartitionDataV2 d64e3322fc4c9489c497b5768f5a91ca549b6b93; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
structure RootedSectorPartitionAny {ι : Type*} (root : ι→Cell) (H : Finset Cell) where
  part : ι→Finset Cell
  root_mem : ∀ i,root i∈part i
  cover : ∀ c,c∈H↔∃ i,c∈part i
  disj : ∀ i j,i≠j→Disjoint (part i) (part j)
  cross : ∀ i j,i≠j→∀ u∈part i,∀ v∈part j,
    cellGraph.Adj u v → u=root i∧v=root j
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentCoreGeometryV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1CoreSplitV3Data f6496b46f6457169d7302e2c4876127655188890; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

/-- The up triangle is (a,b,true); orientation names its three possible
adjacent down triangles. Root order: upper tip, lower tip, shared x, shared y. -/
def pairLower (a b : ℤ) (o : Fin 3) : (ℤ×ℤ×Bool) :=
  ![(a,b,false),(a,b-1,false),(a-1,b,false)] o

def pairRoot (a b : ℤ) (o : Fin 3) : Fin 4 → (ℤ×ℤ) :=
  ![![(a,b),(a+1,b+1),(a+1,b),(a,b+1)],
    ![(a,b+1),(a+1,b-1),(a,b),(a+1,b)],
    ![(a+1,b),(a-1,b+1),(a,b),(a,b+1)]] o

/-- Terminal order: A1,A2,B1,B2, respectively the two spokes of each center. -/
def pairPort (a b : ℤ) (o : Fin 3) : Fin 4 → (ℤ×ℤ×Bool) :=
  ![![(a,b-1,false),(a-1,b,false),(a+1,b,true),(a,b+1,true)],
    ![(a-1,b,false),(a,b,false),(a,b-1,true),(a+1,b-1,true)],
    ![(a,b-1,false),(a,b,false),(a-1,b,true),(a-1,b+1,true)]] o

def pairEnds (i : Fin 4) : Fin 2 → Fin 4 :=
  ![![0,1],![2,3],![0,2],![1,3]] i

def pairCenter (a b : ℤ) (o : Fin 3) (j : Fin 2) : (ℤ×ℤ×Bool) :=
  ![(a,b,true),pairLower a b o] j

def pairGlobalVertex (a b : ℤ) (o : Fin 3) : Fin 4 ⊕ Fin 2 → (ℤ×ℤ×Bool) :=
  Sum.elim (pairPort a b o) (pairCenter a b o)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentCoreGeometryV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1CoreLiteralV6CellData b022ae7acf1c54911b45207f45f6d583e9e8327a; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

def pairLiteralCells : ℤ×ℤ×Bool→Finset (ℤ×ℤ)
  | (a,b,true)=>{(a,b),(a+1,b),(a,b+1)}
  | (a,b,false)=>{(a+1,b),(a,b+1),(a+1,b+1)}

def pairLiteralGridAdj (c d:ℤ×ℤ):Prop:=
      d=(c.1+1,c.2) ∨ d=(c.1-1,c.2) ∨ d=(c.1,c.2+1) ∨
      d=(c.1,c.2-1) ∨ d=(c.1+1,c.2-1) ∨ d=(c.1-1,c.2+1)
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentCoreGeometryV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1CoreLiteralV6Rootimage e73c35364cb7aa02b5443d812f043f6a685224ea; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Finset
lemma pairRoot_image_literal (a b : ℤ) (o : Fin 3) :
    Finset.univ.image (pairRoot a b o) = pairLiteralCells (a,b,true)∪pairLiteralCells (pairLower a b o) := by
  ext c
  obtain ⟨i,j⟩ := c
  fin_cases o <;>
    simp [pairRoot,pairLower,pairLiteralCells,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentCoreGeometryV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1CoreLiteralV8RootInjective 10d2f9abdd022154ce1286135d5eb4caab8867b0; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

lemma pairRoot_translate (a b:ℤ)(o:Fin 3)(i:Fin 4):
    pairRoot a b o i=(a+(pairRoot 0 0 o i).1,b+(pairRoot 0 0 o i).2):=by
  fin_cases o <;> fin_cases i <;> simp [pairRoot,sub_eq_add_neg]

lemma pairRoot_origin_injective (o:Fin 3):
    Function.Injective (pairRoot 0 0 o):=by
  have H:∀ (r:Fin 3)(i j:Fin 4),pairRoot 0 0 r i=pairRoot 0 0 r j→i=j:=by
    decide +kernel
  exact H o

lemma pairRoot_injective (a b : ℤ) (o : Fin 3) : Function.Injective (pairRoot a b o) := by
  intro i j h
  rw [pairRoot_translate a b o i,pairRoot_translate a b o j] at h
  apply pairRoot_origin_injective o
  apply Prod.ext
  · have h1:=congrArg Prod.fst h
    exact add_left_cancel h1
  · have h2:=congrArg Prod.snd h
    exact add_left_cancel h2

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentCoreGeometryV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1CoreLiteralV10RootAdj b1623d318c9d2a6ebcea4a38fba0551a1b8b1b4a; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

local instance (c d:ℤ×ℤ):Decidable (pairLiteralGridAdj c d):=by
  unfold pairLiteralGridAdj
  infer_instance

lemma pairLiteralGridAdj_translate (a b:ℤ)(c d:ℤ×ℤ):
    pairLiteralGridAdj (a+c.1,b+c.2) (a+d.1,b+d.2) ↔ pairLiteralGridAdj c d := by
  rcases c with ⟨x,y⟩
  rcases d with ⟨z,w⟩
  simp [pairLiteralGridAdj,Prod.mk.injEq,sub_eq_add_neg] <;> omega

lemma pairRoot_origin_adj_literal :
    ∀ (o:Fin 3)(i j:Fin 4),
      pairLiteralGridAdj (pairRoot 0 0 o i) (pairRoot 0 0 o j) ↔
      i≠j ∧ ¬(i=0 ∧ j=1) ∧ ¬(i=1 ∧ j=0) := by decide +kernel

lemma pairRoot_adj_literal (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    pairLiteralGridAdj (pairRoot a b o i) (pairRoot a b o j) ↔
      i≠j ∧ ¬(i=0 ∧ j=1) ∧ ¬(i=1 ∧ j=0) := by
  rw [pairRoot_translate a b o i,pairRoot_translate a b o j,pairLiteralGridAdj_translate]
  exact pairRoot_origin_adj_literal o i j

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentCoreGeometryV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1CoreLiteralV9GlobalInjective fa3f73b1448b6b4eff7c64110bc38e35c5e344dd; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

lemma pairGlobalVertex_translate (a b:ℤ)(o:Fin 3)(i:Fin 4⊕Fin 2):
    pairGlobalVertex a b o i=(a+(pairGlobalVertex 0 0 o i).1,b+(pairGlobalVertex 0 0 o i).2.1,(pairGlobalVertex 0 0 o i).2.2):=by
  rcases i with i|i <;> fin_cases o <;> fin_cases i <;>
    simp [pairGlobalVertex,pairPort,pairCenter,pairLower,sub_eq_add_neg]

lemma pairGlobalVertex_origin_injective (o:Fin 3):
    Function.Injective (pairGlobalVertex 0 0 o):=by
  have H:∀ (r:Fin 3)(i j:Fin 4⊕Fin 2),pairGlobalVertex 0 0 r i=pairGlobalVertex 0 0 r j→i=j:=by
    decide +kernel
  exact H o

lemma pairGlobalVertex_injective (a b : ℤ) (o : Fin 3) :
    Function.Injective (pairGlobalVertex a b o) := by
  intro i j h
  rw [pairGlobalVertex_translate a b o i,pairGlobalVertex_translate a b o j] at h
  apply pairGlobalVertex_origin_injective o
  apply Prod.ext
  · have h1:=congrArg Prod.fst h
    exact add_left_cancel h1
  · apply Prod.ext
    · have h2:=congrArg (fun w:ℤ×ℤ×Bool=>w.2.1) h
      exact add_left_cancel h2
    · have h3:=congrArg (fun w:ℤ×ℤ×Bool=>w.2.2) h
      exact h3

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentCoreGeometryV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1CoreLiteralV11PortCenter b8d742c59d133b0753d4418faddd91f1066b7990; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Finset

lemma pairLiteralCells_translate_mem (a b:ℤ)(c:ℤ×ℤ)(v:ℤ×ℤ×Bool):
    (a+c.1,b+c.2)∈pairLiteralCells (a+v.1,b+v.2.1,v.2.2) ↔ c∈pairLiteralCells v := by
  rcases c with ⟨x,y⟩
  rcases v with ⟨u,w,s⟩
  cases s <;> simp [pairLiteralCells,Prod.mk.injEq,sub_eq_add_neg] <;> omega

lemma pairPort_translate (a b:ℤ)(o:Fin 3)(j:Fin 4):
    pairPort a b o j=(a+(pairPort 0 0 o j).1,b+(pairPort 0 0 o j).2.1,(pairPort 0 0 o j).2.2) := by
  exact pairGlobalVertex_translate a b o (Sum.inl j)

lemma pairCenter_translate (a b:ℤ)(o:Fin 3)(j:Fin 2):
    pairCenter a b o j=(a+(pairCenter 0 0 o j).1,b+(pairCenter 0 0 o j).2.1,(pairCenter 0 0 o j).2.2) := by
  exact pairGlobalVertex_translate a b o (Sum.inr j)

lemma pairPort_root_origin :
  ∀ (o:Fin 3)(i j:Fin 4),
    pairRoot 0 0 o i∈pairLiteralCells (pairPort 0 0 o j) ↔ j∈Finset.univ.image (pairEnds i) := by decide +kernel

lemma pairCenter_root_origin :
  ∀ (o:Fin 3)(i:Fin 4)(j:Fin 2),
    pairRoot 0 0 o i∈pairLiteralCells (pairCenter 0 0 o j) ↔
      (i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ i=2 ∨ i=3 := by decide +kernel

lemma pairPort_root_iff_literal (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    pairRoot a b o i∈pairLiteralCells (pairPort a b o j) ↔ j∈Finset.univ.image (pairEnds i) := by
  rw [pairRoot_translate a b o i,pairPort_translate a b o j,pairLiteralCells_translate_mem]
  exact pairPort_root_origin o i j

lemma pairCenter_root_iff_literal (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    pairRoot a b o i∈pairLiteralCells (pairCenter a b o j) ↔
      (i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ i=2 ∨ i=3 := by
  rw [pairRoot_translate a b o i,pairCenter_translate a b o j,pairLiteralCells_translate_mem]
  exact pairCenter_root_origin o i j

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentCoreGeometryV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1CoreSplitV3Proof2PureV2 801b4cf8794c99fab1724847b0d36586259e93f6; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

lemma pairPort_color (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    (pairPort a b o i).2.2 = decide (2≤ i.val) := by
  fin_cases o <;> fin_cases i <;> rfl

lemma pairEnds_injective (i : Fin 4) : Function.Injective (pairEnds i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [pairEnds]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentCoreGeometryV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1CoreLiteralV11 d45f9dd59dc9dc238539184991b09567b3d6be58; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma pairLiteralCells_eq_cellsOf (v:Vertex):pairLiteralCells v=cellsOf v:=by
  rcases v with ⟨a,b,s⟩
  cases s <;> rfl

lemma pairRoot_image (a b : ℤ) (o : Fin 3) :
    Finset.univ.image (pairRoot a b o) = cellsOf (a,b,true)∪cellsOf (pairLower a b o) := by
  simpa only [pairLiteralCells_eq_cellsOf] using pairRoot_image_literal a b o

lemma pairRoot_adj (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    cellGraph.Adj (pairRoot a b o i) (pairRoot a b o j) ↔
      i≠j ∧ ¬(i=0 ∧ j=1) ∧ ¬(i=1 ∧ j=0) := by
  change cellGraph.Adj ((pairRoot a b o i).1,(pairRoot a b o i).2) ((pairRoot a b o j).1,(pairRoot a b o j).2) ↔ _
  rw [grid_neighbors]
  exact pairRoot_adj_literal a b o i j

lemma pairPort_root_iff (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    pairRoot a b o i∈cellsOf (pairPort a b o j) ↔ j∈Finset.univ.image (pairEnds i) := by
  simpa only [pairLiteralCells_eq_cellsOf] using pairPort_root_iff_literal a b o i j

lemma pairCenter_root_iff (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    pairRoot a b o i∈cellsOf (pairCenter a b o j) ↔
      (i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ i=2 ∨ i=3 := by
  simpa only [pairLiteralCells_eq_cellsOf] using pairCenter_root_iff_literal a b o i j

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentSharedPage0V1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PairLiteralV1 f64930b6bc474c48042c750f14113e2f100024dd; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset
/-- All shared actual vertices of the four-cell core are precisely among
the four physical terminals and the two adjacent interior centers. -/
theorem pair_root_shared_vertex_page0 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 0 i∈cellsOf w)
    (hj : pairRoot a b 0 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 0 k := by
  obtain ⟨x,y,t⟩ := w
  rw [Sum.exists]
  fin_cases i <;> fin_cases j <;> cases t <;>
    simp_all [pairRoot,pairGlobalVertex,pairPort,pairCenter,pairLower,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentSharedPage1V1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PairLiteralV1 d0a13236c1f273b8c2d74b53469a7f95c4580c57; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset
/-- All shared actual vertices of the four-cell core are precisely among
the four physical terminals and the two adjacent interior centers. -/
theorem pair_root_shared_vertex_page1 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 1 i∈cellsOf w)
    (hj : pairRoot a b 1 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 1 k := by
  obtain ⟨x,y,t⟩ := w
  rw [Sum.exists]
  fin_cases i <;> fin_cases j <;> cases t <;>
    simp_all [pairRoot,pairGlobalVertex,pairPort,pairCenter,pairLower,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentSharedPage2V1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PairLiteralV1OriginV1 0c4113cbc8e615dc442df9035a85a87c309b02c1; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma pairListedCorner_translate_page2 (a b:ℤ)(i:Fin 4)(k:Fin 6):
    tripleListedCorner (pairRoot a b 2 i) k =
      tripleShiftVertex a b (tripleListedCorner (pairRoot 0 0 2 i) k) := by
  rw [pairRoot_translate a b 2 i]
  fin_cases k <;> simp [tripleListedCorner,tripleShiftVertex,Prod.mk.injEq] <;> omega

/-- All 24 original orientation-two root corners, exact finite origin comparison. -/
theorem pair_literal_corner_shared_page2 :
    ∀ (i j:Fin 4)(k l:Fin 6),i≠j →
      tripleListedCorner (pairRoot 0 0 2 i) k=tripleListedCorner (pairRoot 0 0 2 j) l →
      ∃ z:Fin 4⊕Fin 2,tripleListedCorner (pairRoot 0 0 2 i) k=pairGlobalVertex 0 0 2 z := by
  decide +kernel

/-- All shared actual vertices of the original four-cell core are precisely among
the four physical terminals and the two adjacent interior centers. -/
theorem pair_root_shared_vertex_page2 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 2 i∈cellsOf w)
    (hj : pairRoot a b 2 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 2 k := by
  obtain ⟨k,hk⟩:=tripleListedCorner_cover (pairRoot a b 2 i) w hi
  obtain ⟨l,hl⟩:=tripleListedCorner_cover (pairRoot a b 2 j) w hj
  rw [pairListedCorner_translate_page2] at hk hl
  have H := tripleShiftVertex_injective a b (hk.symm.trans hl)
  obtain ⟨z,hz⟩:=pair_literal_corner_shared_page2 i j k l hij H
  use z
  have hz' : pairGlobalVertex a b 2 z=tripleShiftVertex a b (pairGlobalVertex 0 0 2 z) :=
    pairGlobalVertex_translate a b 2 z
  rw [hk,hz,←hz']

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentDiamondTreeV1GeometryOnlyV1 a1a87869fad544c68f6a1363b41d0c7fe03a8175; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators

/-- Two distinct edges on the exposed sides of a true diamond can be erased
to leave a spanning tree, when all cycles live in this original diamond. -/
theorem diamond_delete_two_tree {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) (x y z w : V)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hyz : G.Adj y z) (hyw : G.Adj y w) (hzw : z≠w) (hnzw : ¬ G.Adj z w)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle →
      ∀ a b, p.toSubgraph.Adj a b →
        a∈({x,y,z,w}:Set V) ∧ b∈({x,y,z,w}:Set V)) :
    ((G.deleteEdges {s(y,z)}).deleteEdges {s(y,w)}).IsTree := by
  classical
  let G1 := G.deleteEdges {s(y,z)}
  let G2 := G1.deleteEdges {s(y,w)}
  have hxy1 : G1.Adj x y := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
  have hxz1 : G1.Adj x z := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxz,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
  have hxw1 : G1.Adj x w := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxw,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxz.ne h.1)
  have hnb1 : ¬ G.IsBridge s(y,z) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact hxy1.symm.reachable.trans hxz1.reachable
  have hconn1 : G1.Connected := hconn.connected_delete_edge_of_not_isBridge hnb1
  have hxy2 : G2.Adj x y := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy1,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxw.ne h.1)
  have hxw2 : G2.Adj x w := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxw1,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hxy.ne h.1) (fun h => hxw.ne h.1)
  have hnb2 : ¬ G1.IsBridge s(y,w) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact hxy2.symm.reachable.trans hxw2.reachable
  refine ⟨hconn1.connected_delete_edge_of_not_isBridge hnb2,?_⟩
  intro u p hp
  have hle1 : G1≤G := SimpleGraph.deleteEdges_le _
  have hle2 : G2≤G1 := SimpleGraph.deleteEdges_le _
  have hle := hle2.trans hle1
  have hp' : (p.mapLe hle).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle)
      (fun a b h=>h)).mpr hp
  have inCore (a b : V) (hab : p.toSubgraph.Adj a b) :
      a∈({x,y,z,w}:Set V) ∧ b∈({x,y,z,w}:Set V) :=
    hcycle u (p.mapLe hle) hp' a b ((SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mpr hab)
  have noYZ : ¬ G2.Adj y z := fun H =>
    (SimpleGraph.deleteEdges_adj.mp (SimpleGraph.deleteEdges_adj.mp H).1).2 (Set.mem_singleton _)
  have noYW : ¬ G2.Adj y w := fun H =>
    (SimpleGraph.deleteEdges_adj.mp H).2 (Set.mem_singleton _)
  have noZW : ¬ G2.Adj z w := fun H => hnzw (hle H)
  have star (a b : V) (hab : p.toSubgraph.Adj a b) (ha : a≠x) : b=x := by
    obtain ⟨H,K⟩ := inCore a b hab
    have H' := p.toSubgraph.adj_sub hab
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at H K
    rcases H with rfl|rfl|rfl|rfl
    · exact False.elim (ha rfl)
    all_goals
      rcases K with rfl|rfl|rfl|rfl
      · rfl
      all_goals
        first
        | exact False.elim (H'.ne rfl)
        | exact False.elim (noYZ H')
        | exact False.elim (noYZ H'.symm)
        | exact False.elim (noYW H')
        | exact False.elim (noYW H'.symm)
        | exact False.elim (noZW H')
        | exact False.elim (noZW H'.symm)
  have hfirst := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,ha,hsup⟩ : ∃ a : V, a≠x ∧ a∈p.support := by
    by_cases h : u=x
    · exact ⟨p.snd,fun e=>hfirst.ne (h.trans e.symm),p.mem_support_of_adj_toSubgraph hfirst.symm⟩
    · exact ⟨u,h,p.mem_support_of_adj_toSubgraph hfirst⟩
  have hs : p.toSubgraph.neighborSet a⊆({x}:Set V) := by
    intro b hb
    exact Set.mem_singleton_iff.mpr (star a b hb ha)
  have hc := Set.ncard_le_ncard hs (Set.finite_singleton _)
  rw [hp.ncard_neighborSet_toSubgraph_eq_two hsup,Set.ncard_singleton] at hc
  omega

end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidTwoAdjacentDiamondLeafV1GeometryOnlyV1PhysicalRepairV1 d2fc2f07f08b3d435b880831ef58cb9fb63af2e5; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators
open Finset

/-- A connected finite bicyclic graph with a distinguished diamond has
a genuine leaf outside it, unless there is no vertex outside the diamond. -/
theorem diamond_outside_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card = Fintype.card V+1)
    (x y z w : V) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxw : G.Adj x w) (hyw : G.Adj y w) (hzw : z≠w)
    (hproper : ∃ v : V, v ∉ ({x,y,z,w} : Finset V)) :
    ∃ v : V, v ∉ ({x,y,z,w} : Finset V) ∧ G.degree v=1 := by
  classical
  letI : Nontrivial V := ⟨x,y,hxy.ne⟩
  let C : Finset V := {x,y,z,w}
  have two {u a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : a≠b) :
      2≤G.degree u := by
    have H : ({a,b}:Finset V)⊆G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> simpa
    simpa [hab,G.card_neighborFinset_eq_degree] using Finset.card_le_card H
  have three {u a b c : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
      (hab : a≠b) (hac : a≠c) (hbc : b≠c) : 3≤G.degree u := by
    have H : ({a,b,c}:Finset V)⊆G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> simpa
    simpa [hab,hac,hbc,G.card_neighborFinset_eq_degree] using Finset.card_le_card H
  have four {u a b c d : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) (hd : G.Adj u d)
      (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
      4≤G.degree u := by
    have H : ({a,b,c,d}:Finset V)⊆G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> simpa
    simpa [hab,hac,had,hbc,hbd,hcd,G.card_neighborFinset_eq_degree] using Finset.card_le_card H
  by_contra hn
  push_neg at hn
  let base (u : V) : ℕ := 2+if u=x then 1 else if u=y then 1 else 0
  have hbase (u : V) : base u≤G.degree u := by
    by_cases hux : u=x
    · subst u; simpa [base] using three hxy hxz hxw hyz.ne hyw.ne hzw
    by_cases huy : u=y
    · subst u; simpa [base,hxy.ne.symm] using three hxy.symm hyz hyw hxz.ne hxw.ne hzw
    have ht : base u=2 := by simp [base,hux,huy]
    rw [ht]
    by_cases huz : u=z
    · subst u; exact two hxz.symm hyz.symm hxy.ne
    by_cases huw : u=w
    · subst u; exact two hxw.symm hyw.symm hxy.ne
    have hnot : u∉C := by simp [C,hux,huy,huz,huw]
    have H := hconn.preconnected.degree_pos_of_nontrivial u
    have H' := hn u hnot
    omega
  have htotal : (∑ u : V, base u) = ∑ u : V, G.degree u := by
    rw [G.sum_degrees_eq_twice_card_edges,hcard]
    have he (u : V) : base u=2+(if u=x then 1 else 0)+(if u=y then 1 else 0) := by
      by_cases h : u=x
      · subst u; simp [base,hxy.ne]
      · simp [base,h]
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp
    omega
  have hdeg (u : V) : G.degree u=base u :=
    (((Finset.sum_eq_sum_iff_of_le fun v (_ : v∈Finset.univ) => hbase v).mp htotal) u (Finset.mem_univ _)).symm
  have stable (u v : V) (h : G.Adj u v) (hu : u∈C) : v∈C := by
    by_contra hv
    have hvx : v≠x := fun e => hv (by simp [C,e])
    have hvy : v≠y := fun e => hv (by simp [C,e])
    have hvz : v≠z := fun e => hv (by simp [C,e])
    have hvw : v≠w := fun e => hv (by simp [C,e])
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · have H := four hxy hxz hxw h hyz.ne hyw.ne hvy.symm hzw hvz.symm hvw.symm
      rw [hdeg] at H
      simp [base] at H
    · have H := four hxy.symm hyz hyw h hxz.ne hxw.ne hvx.symm hzw hvz.symm hvw.symm
      rw [hdeg] at H
      simp [base,hxy.ne.symm] at H
    · have H := three hxz.symm hyz.symm h hxy.ne hvx.symm hvy.symm
      rw [hdeg] at H
      simp [base,hxz.ne.symm,hyz.ne.symm] at H
    · have H := three hxw.symm hyw.symm h hxy.ne hvx.symm hvy.symm
      rw [hdeg] at H
      simp [base,hxw.ne.symm,hyw.ne.symm] at H
  obtain ⟨v,hv⟩ := hproper
  let f : V → Prop := fun u => u∈C
  have he := FluxHex.connected_constant G hconn f
    (fun u v h => propext ⟨stable u v h,stable v u h.symm⟩) x v
  have hfw : f v := he ▸ (show f x by simp [f,C])
  exact hv hfw

end Astra2.BenzenoidOneInterior.Geometry

end
/- Exact own role source BenzenoidTwoAdjacentPhysicalDiamondV3GeometryOnlyV1PhysicalRepairV1 5da2fa020c5f83bc58401a6b793fc3045b4ab0fd; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Two actually adjacent lattice vertices have four distinct incident cells
forming the original diamond: two shared cells, and the two separate tips. -/
theorem adjacent_vertices_diamond {u v : Vertex} (h : lace u v) :
    ∃ x y z w : Cell, cellsOf u={x,y,z} ∧ cellsOf v={x,y,w} ∧
      cellGraph.Adj x y ∧ cellGraph.Adj x z ∧ cellGraph.Adj x w ∧
      cellGraph.Adj y z ∧ cellGraph.Adj y w ∧ z≠w ∧ ¬ cellGraph.Adj z w := by
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp h with rfl|rfl|rfl
    · refine ⟨(a+1,b),(a,b+1),(a+1,b+1),(a,b),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a,b+1),(a+1,b+1),(a+1,b),(a,b+2),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a+1,b),(a+1,b+1),(a,b+1),(a+2,b),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
  · rcases (lace_up a b v).mp h with rfl|rfl|rfl
    · refine ⟨(a+1,b),(a,b+1),(a,b),(a+1,b+1),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a,b),(a+1,b),(a,b+1),(a+1,b-1),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)
    · refine ⟨(a,b),(a,b+1),(a+1,b),(a-1,b+1),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | rfl
        | (ext c <;> rcases c with ⟨i,j⟩ <;> simp [cellsOf,Prod.mk.injEq] <;> omega)
        | (simp [grid_neighbors,Prod.mk.injEq] <;> omega)

/-- The actual two-adjacent-interior cell set has an outside dual leaf
unless it consists exactly of the four-cell diamond. -/
theorem two_adjacent_physical_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (huv : lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=u ∨ w=v)
    (hproper : ∃ c∈H,c∉cellsOf u ∪ cellsOf v) :
    ∃ r : ↑(H : Set Cell),r.val∉cellsOf u ∪ cellsOf v ∧
      (cellGraph.induce (H : Set Cell)).degree r=1 := by
  classical
  obtain ⟨x,y,z,w,hex,hew,hxy,hxz,hxw,hyz,hyw,hzw,hnzw⟩ := adjacent_vertices_diamond huv
  let G := cellGraph.induce (H:Set Cell)
  let C := cellsOf u∪cellsOf v
  have HC : C={x,y,z,w} := by
    unfold C
    rw [hex,hew]
    ext c
    simp
  have hCsub : C⊆H := Finset.union_subset hu hv
  let x' : ↑(H:Set Cell) := ⟨x,hCsub (by rw [HC];simp)⟩
  let y' : ↑(H:Set Cell) := ⟨y,hCsub (by rw [HC];simp)⟩
  let z' : ↑(H:Set Cell) := ⟨z,hCsub (by rw [HC];simp)⟩
  let w' : ↑(H:Set Cell) := ⟨w,hCsub (by rw [HC];simp)⟩
  have hxy' : G.Adj x' y' := hxy
  have hxz' : G.Adj x' z' := hxz
  have hxw' : G.Adj x' w' := hxw
  have hyz' : G.Adj y' z' := hyz
  have hyw' : G.Adj y' w' := hyw
  have hzw' : z'≠w' := fun h=>hzw (congrArg Subtype.val h)
  have hnzw' : ¬ G.Adj z' w' := hnzw
  have hcore (r : ↑(H:Set Cell)) : r.val∈C ↔ r∈({x',y',z',w'}:Finset ↑(H:Set Cell)) := by
    rw [HC]
    simp [Subtype.ext_iff,x',y',z',w']
  have hcy (t : ↑(H:Set Cell)) (p : G.Walk t t) (hp : p.IsCycle)
      (a b : ↑(H:Set Cell)) (hab : p.toSubgraph.Adj a b) :
      a∈({x',y',z',w'}:Set ↑(H:Set Cell)) ∧ b∈({x',y',z',w'}:Set ↑(H:Set Cell)) := by
    have H := dual_cycle_edges_in_complete_triangles H C hB (fun r hr=>by
      rcases huniq r hr with rfl|rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right) p hp a b hab
    simpa using And.intro ((hcore a).mp H.1) ((hcore b).mp H.2)
  have tree := diamond_delete_two_tree G hB.2.1 x' y' z' w'
    hxy' hxz' hxw' hyz' hyw' hzw' hnzw' hcy
  let G1 := G.deleteEdges {s(y',z')}
  let G2 := G1.deleteEdges {s(y',w')}
  have hyw1 : G1.Adj y' w' := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hyw',?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    exact fun h => h.elim (fun h => hzw' h.2.symm) (fun h=>hyz'.ne h.1)
  have hcd := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  change G2.edgeSet.ncard+1=Nat.card ↑(H:Set Cell) at hcd
  have hcd1 := Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr hyz')
  have hcd2 := Set.ncard_sdiff_singleton_add_one (G1.mem_edgeSet.mpr hyw1)
  rw [←SimpleGraph.edgeSet_deleteEdges] at hcd1 hcd2
  change G1.edgeSet.ncard+1=G.edgeSet.ncard at hcd1
  change G2.edgeSet.ncard+1=G1.edgeSet.ncard at hcd2
  have hgcard : G.edgeFinset.card=Fintype.card ↑(H:Set Cell)+1 := by
    rw [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card]
    omega
  obtain ⟨r,hr,hrC⟩ := hproper
  let r' : ↑(H:Set Cell) := ⟨r,hr⟩
  obtain ⟨t,ht,hd⟩ := diamond_outside_leaf G hB.2.1 hgcard x' y' z' w'
    hxy' hxz' hyz' hxw' hyw' hzw' ⟨r',fun h=>hrC ((hcore r').mpr h)⟩
  exact ⟨t,fun h => ht ((hcore t).mp h),hd⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentGraftOrderV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1 f68997adb1d2661990e8a70bc1ecc3b8be048c92; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- The arbitrary-size physical two-adjacent-interior geometry is a genuine
    diamond core followed by successive single-edge grafts. -/
theorem two_adjacent_graft_order (H : Finset Cell) (u v : Vertex)
    (hB : IsBenzenoid H)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (huv : lace u v)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=u ∨ w=v) :
    GraftedCells ((cellsOf u ∪ cellsOf v)) H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : H=(cellsOf u ∪ cellsOf v)
    · rw [h]; exact GraftedCells.base
    · have hproper : ∃ w∈H, w∉(cellsOf u ∪ cellsOf v) := by
        by_contra hn
        push_neg at hn
        exact h (Finset.Subset.antisymm hn (Finset.union_subset hu hv))
      obtain ⟨r,hr,hdeg⟩ := two_adjacent_physical_leaf H hB u v hu hv huv huniq hproper
      let S := H.erase r.val
      have hBS : IsBenzenoid S := benzenoid_erase_dual_leaf H hB r hdeg
      have hs : S⊂H := Finset.erase_ssubset r.property
      have htriS : (cellsOf u ∪ cellsOf v)⊆S := by
        intro w hw
        apply Finset.mem_erase.mpr
        exact ⟨fun e => hr (e ▸ hw),(Finset.union_subset hu hv) hw⟩
      have huniqS (w : Vertex) (hw : cellsOf w⊆S) : w=u ∨ w=v :=
        huniq w (fun x hx => Finset.mem_of_mem_erase (hw hx))
      have below := ih S hs hBS (Finset.subset_union_left.trans htriS) (Finset.subset_union_right.trans htriS) huniqS
      have hnew : r.val∉S := by simp [S]
      obtain ⟨n,hn,hnuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hvS : n.val∈S := Finset.mem_erase.mpr
        ⟨fun e => hn.ne (Subtype.ext e.symm),n.property⟩
      have hneighbor : ∃! d : Cell, d∈S ∧ cellGraph.Adj r.val d := by
        refine ⟨n.val,⟨hvS,hn⟩,?_⟩
        rintro d ⟨hd,hud⟩
        let d' : ↑(H:Set Cell) := ⟨d,Finset.mem_of_mem_erase hd⟩
        have h : (cellGraph.induce (H:Set Cell)).Adj r d' := hud
        exact congrArg Subtype.val (hnuniq d' h)
      have out := GraftedCells.add _ _ below hnew hneighbor
      simpa only [S,Finset.insert_erase r.property] using out


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentSharedGeometryV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PairLiteralV1Page2OriginV1SectorImportsV1 b6befef6b873d4994cd06a226189a7b9743884fe; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Actual core intersection guarantee, assembled from the three separately
verified finite coordinate charts. -/
theorem pair_root_shared_vertex (a b : ℤ) (o : Fin 3) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b o i∈cellsOf w)
    (hj : pairRoot a b o j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b o k := by
  fin_cases o
  · exact pair_root_shared_vertex_page0 a b i j hij w hi hj
  · exact pair_root_shared_vertex_page1 a b i j hij w hi hj
  · exact pair_root_shared_vertex_page2 a b i j hij w hi hj

lemma pair_port_other_sector (i j : Fin 4) :
    ∃ k : Fin 4, k≠i ∧ j∈Finset.univ.image (pairEnds k) := by
  fin_cases i <;> fin_cases j <;> decide

lemma pair_center_other_sector (i : Fin 4) (j : Fin 2) :
    ∃ k : Fin 4, k≠i ∧ ((k=0 ∧ j=0) ∨ (k=1 ∧ j=1) ∨ k=2 ∨ k=3) := by
  fin_cases i <;> fin_cases j <;> decide

lemma pair_global_other_root (a b : ℤ) (o : Fin 3) (i : Fin 4) (k : Fin 4 ⊕ Fin 2) :
    ∃ j : Fin 4, j≠i ∧ pairRoot a b o j∈cellsOf (pairGlobalVertex a b o k) := by
  rcases k with k|k
  · obtain ⟨j,hji,hj⟩ := pair_port_other_sector i k
    exact ⟨j,hji,(pairPort_root_iff a b o j k).mpr hj⟩
  · obtain ⟨j,hji,hj⟩ := pair_center_other_sector i k
    exact ⟨j,hji,(pairCenter_root_iff a b o j k).mpr hj⟩

theorem pair_global_vertex_sector_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (k : Fin 4 ⊕ Fin 2) :
    pairGlobalVertex a b o k∈verts (p.part i) ↔
      pairRoot a b o i∈cellsOf (pairGlobalVertex a b o k) := by
  obtain ⟨j,hji,hj⟩ := pair_global_other_root a b o i k
  have H : pairGlobalVertex a b o k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,sector_core_mem_general p j,hj⟩
  constructor
  · intro h
    have e : pairGlobalVertex a b o k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H⟩
    rw [sector_vertices_inter_general p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,sector_core_mem_general p i,h⟩

theorem pair_sector_interior_unique {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (w : Vertex)
    (hw : ∀ k, w≠pairGlobalVertex a b o k)
    (i j : Fin 4) (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter_general p i j hn] at H
  obtain ⟨k,hk⟩ := pair_root_shared_vertex a b o i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H).1) ((corner_iff _ _).mp (Finset.mem_inter.mp H).2)
  exact hw k hk

theorem pair_partition {a b : ℤ} {o : Fin 3} (H : Finset Cell) (hB : IsBenzenoid H)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (huv : lace (a,b,true) (pairLower a b o))
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,true) ∨ w=pairLower a b o) :
    Nonempty (SectorPartitionGeneral (pairRoot a b o) H) := by
  have h := two_adjacent_graft_order H (a,b,true) (pairLower a b o) hB hu hv huv huniq
  rw [←pairRoot_image] at h
  exact sector_partition_of_graft_general _ (pairRoot_injective _ _ _) H h

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentNextGeometryV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PairLiteralV1OriginV1 06ce4afbff268cf282595abe79c786e90ebc20dd; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Unique inward neighbor of a terminal in its actual root sector. -/
def pairNext (a b : ℤ) (o : Fin 3) : Fin 4 → Fin 2 → Vertex :=
  ![![![(a,b-1,true), (a-1,b,true)], ![(a+1,b,false), (a,b+1,false)], ![(a+1,b-1,true), (a+1,b-1,false)], ![(a-1,b+1,true), (a-1,b+1,false)]],
    ![![(a-1,b+1,true), (a,b+1,true)], ![(a,b-2,false), (a+1,b-2,false)], ![(a-1,b,true), (a-1,b-1,false)], ![(a+1,b,true), (a+1,b-1,false)]],
    ![![(a+1,b-1,true), (a+1,b,true)], ![(a-2,b,false), (a-2,b+1,false)], ![(a,b-1,true), (a-1,b-1,false)], ![(a,b+1,true), (a-1,b+1,false)]]] o

def pairPortCenterIndex (j : Fin 4) : Fin 2 := ![0,0,1,1] j


lemma pairNext_translate (a b:ℤ)(o:Fin 3)(i:Fin 4)(j:Fin 2):
    pairNext a b o i j=tripleShiftVertex a b (pairNext 0 0 o i j) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;> simp [pairNext,tripleShiftVertex,sub_eq_add_neg]

lemma pairPortCenterIndex_color_origin :
    ∀ (o:Fin 3)(i:Fin 4),
      (pairCenter 0 0 o (pairPortCenterIndex i)).2.2 ≠ (pairPort 0 0 o i).2.2 := by decide +kernel

lemma pairPortCenterIndex_color (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    (pairCenter a b o (pairPortCenterIndex i)).2.2 ≠ (pairPort a b o i).2.2 := by
  rw [pairCenter_translate a b o (pairPortCenterIndex i),pairPort_translate a b o i]
  exact pairPortCenterIndex_color_origin o i

lemma pairNext_root_mem_origin :
    ∀ (o:Fin 3)(i:Fin 4)(j:Fin 2),
      pairRoot 0 0 o i∈pairLiteralCells (pairNext 0 0 o i j) := by decide +kernel

lemma pairNext_root_mem (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    pairRoot a b o i∈cellsOf (pairNext a b o i j) := by
  rw [←pairLiteralCells_eq_cellsOf,pairRoot_translate a b o i,pairNext_translate a b o i j]
  change (a+(pairRoot 0 0 o i).1,b+(pairRoot 0 0 o i).2)∈pairLiteralCells (a+(pairNext 0 0 o i j).1,b+(pairNext 0 0 o i j).2.1,(pairNext 0 0 o i j).2.2)
  rw [pairLiteralCells_translate_mem]
  exact pairNext_root_mem_origin o i j

lemma pairNext_injective_origin (o:Fin 3)(i:Fin 4):
    Function.Injective (pairNext 0 0 o i) := by
  have H:∀ (r:Fin 3)(x:Fin 4)(j k:Fin 2),pairNext 0 0 r x j=pairNext 0 0 r x k→j=k:=by decide +kernel
  exact H o i

lemma pairNext_injective (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    Function.Injective (pairNext a b o i) := by
  intro j k h
  rw [pairNext_translate a b o i j,pairNext_translate a b o i k] at h
  exact pairNext_injective_origin o i (tripleShiftVertex_injective a b h)

lemma pairNext_not_global_origin :
    ∀ (o:Fin 3)(i:Fin 4)(j:Fin 2)(k:Fin 4⊕Fin 2),pairNext 0 0 o i j ≠ pairGlobalVertex 0 0 o k := by decide +kernel

lemma pairNext_not_global (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) (k : Fin 4 ⊕ Fin 2) :
    pairNext a b o i j ≠ pairGlobalVertex a b o k := by
  intro h
  rw [pairNext_translate a b o i j,pairGlobalVertex_translate a b o k] at h
  have hh:tripleShiftVertex a b (pairNext 0 0 o i j)=tripleShiftVertex a b (pairGlobalVertex 0 0 o k):=h
  exact pairNext_not_global_origin o i j k (tripleShiftVertex_injective a b hh)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentActualSectorV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PairLiteralV1Page2OriginV1SectorImportsV1NextOriginV1 845f2a722430c9a4aa447a5209d569fabfb5c975; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

def pairGlobalSet (a b : ℤ) (o : Fin 3) : Finset Vertex :=
  Finset.univ.image (pairGlobalVertex a b o)

def pairInterior {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) : Finset Vertex :=
  verts (p.part i) \ pairGlobalSet a b o

lemma pairInterior_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (w : Vertex) :
    w∈pairInterior p i ↔ w∈verts (p.part i) ∧ ∀ k, w≠pairGlobalVertex a b o k := by
  simp only [pairInterior,pairGlobalSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k e=>hn ⟨k,e.symm⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨k,e⟩=>hn k e.symm⟩

def pairNextInside {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) : pairInterior p i :=
  ⟨pairNext a b o i j, (pairInterior_iff p i _).mpr
    ⟨(vert_iff _ _).mpr ⟨_,sector_core_mem_general p i,pairNext_root_mem a b o i j⟩,
      pairNext_not_global a b o i j⟩⟩

lemma pairNextInside_injective {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) :
    Function.Injective (pairNextInside p i) := by
  intro j k h
  exact pairNext_injective a b o i (congrArg Subtype.val h)

def pairLocalEmbedding {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) :
    (pairInterior p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>pairPort a b o (pairEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((pairInterior_iff p i x.val).mp x.property).2 (.inl (pairEnds i y)) h)
    · exact False.elim (((pairInterior_iff p i y.val).mp y.property).2 (.inl (pairEnds i x)) h.symm)
    · exact congrArg Sum.inr ((pairEnds_injective i) (Sum.inl.inj ((pairGlobalVertex_injective a b o)
        (show pairGlobalVertex a b o (.inl (pairEnds i x)) =
          pairGlobalVertex a b o (.inl (pairEnds i y)) from h))))

lemma pairLocalEmbedding_inl {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (u : pairInterior p i) :
    pairLocalEmbedding p i (.inl u)=u.val := rfl
lemma pairLocalEmbedding_inr {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) :
    pairLocalEmbedding p i (.inr j)=pairPort a b o (pairEnds i j) := rfl

lemma pairLocalEmbedding_no_center {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4)
    (u : pairInterior p i ⊕ Fin 2) (j : Fin 2) :
    pairLocalEmbedding p i u≠pairCenter a b o j := by
  cases u with
  | inl u => exact ((pairInterior_iff p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := pairGlobalVertex_injective a b o (show pairGlobalVertex a b o (.inl (pairEnds i k)) =
      pairGlobalVertex a b o (.inr j) from h)
    contradiction

/-- No sector contains a complete triple: any actual original triple is one
of the two centers, whose three root cells lie in different sectors. -/
theorem pair_actual_sector_no_triple {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=pairCenter a b o 0 ∨ w=pairCenter a b o 1)
    (i : Fin 4) :
    ∀ w∈verts (p.part i), (cellsOf w∩p.part i).card≤2 := by
  intro w hw
  by_contra hn
  have hc := Finset.card_le_card (Finset.inter_subset_left : cellsOf w∩p.part i⊆cellsOf w)
  rw [cells_card] at hc
  have hcard : (cellsOf w∩p.part i).card=3 := by omega
  have hsub : cellsOf w⊆p.part i := by
    apply Finset.inter_eq_left.mp
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hcard,cells_card]
  have h := huniq w (fun c hc => (p.cover c).mpr ⟨i,hsub hc⟩)
  obtain ⟨j,hj⟩ : ∃ j : Fin 2,w=pairCenter a b o j := h.elim (fun h=>⟨0,h⟩) (fun h=>⟨1,h⟩)
  obtain ⟨k,hki,hk⟩ := pair_global_other_root a b o i (.inr j)
  have he : pairRoot a b o k∈cellsOf w := hj.symm ▸ hk
  exact Finset.disjoint_left.mp (p.disj i k hki.symm) (hsub he) (sector_core_mem_general p k)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentTerminalEdgesV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PairLiteralV1NextOriginV1OriginTableV1Trans bfb3f44b3651a8297605a690d1b98da21219e8f6; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Exact translation of the original honeycomb lattice membership. -/
lemma pairCells_shift (a b:ℤ)(c:Cell)(w:Vertex):
    (a+c.1,b+c.2)∈cellsOf (tripleShiftVertex a b w) ↔ c∈cellsOf w := by
  rw [←pairLiteralCells_eq_cellsOf,←pairLiteralCells_eq_cellsOf]
  exact pairLiteralCells_translate_mem a b c w

lemma pairLace_shift (a b:ℤ)(u v:Vertex):
    lace (tripleShiftVertex a b u) (tripleShiftVertex a b v) ↔ lace u v := by
  rcases u with ⟨x,y,s⟩
  rcases v with ⟨u,w,t⟩
  cases s <;> cases t <;>
    simp [tripleShiftVertex,lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma pairEdgeSingleton_shift (a b:ℤ)(c:Cell)(u v:Vertex):
    IsEdge {(a+c.1,b+c.2)} (tripleShiftVertex a b u) (tripleShiftVertex a b v) ↔ IsEdge {c} u v := by
  rw [edge_singleton_lace_iff (a+c.1,b+c.2) (tripleShiftVertex a b u) (tripleShiftVertex a b v),
    edge_singleton_lace_iff c u v,pairLace_shift a b u v,pairCells_shift a b c u,pairCells_shift a b c v]

lemma pairShift_surjective (a b:ℤ)(w:Vertex):∃ v:Vertex,w=tripleShiftVertex a b v := by
  rcases w with ⟨x,y,s⟩
  exact ⟨(x-a,y-b,s),by simp [tripleShiftVertex,Prod.mk.injEq] <;> omega⟩

def pairLaceNeighbor (u:Vertex)(r:Fin 3):Vertex :=
  if u.2.2 then ![(u.1,u.2.1,false),(u.1,u.2.1-1,false),(u.1-1,u.2.1,false)] r
  else ![(u.1,u.2.1,true),(u.1,u.2.1+1,true),(u.1+1,u.2.1,true)] r

lemma pairLaceNeighbor_iff (u v:Vertex):lace u v ↔ ∃ r:Fin 3,v=pairLaceNeighbor u r := by
  rcases u with ⟨x,y,s⟩
  cases s <;> simp [pairLaceNeighbor,lace_up,lace_down,Fin.exists_fin_succ]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentTerminalEdgesV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PairLiteralV1NextOriginV1OriginTableV1Table 1fda38efba7306068a06c63f49d0035e17517350; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

local instance (u v:Vertex):Decidable (lace u v):=by unfold lace;infer_instance

/-- All actual origin-terminal neighbors are checked against the exact
original single-cell edge formula, with no arbitrary coordinate enumeration. -/
theorem pairPortOrigin_table :
    ∀ (o:Fin 3)(i:Fin 4)(j:Fin 2)(r:Fin 3),
      let u:=pairPort 0 0 o (pairEnds i j)
      let w:=pairLaceNeighbor u r
      (lace u w ∧ pairRoot 0 0 o i∈cellsOf u ∧ pairRoot 0 0 o i∈cellsOf w) ↔
      w=pairCenter 0 0 o (pairPortCenterIndex (pairEnds i j)) ∨ w=pairNext 0 0 o i j := by decide +kernel

theorem pairPortOrigin_center_good :
    ∀ (o:Fin 3)(i:Fin 4)(j:Fin 2),
      let u:=pairPort 0 0 o (pairEnds i j)
      let w:=pairCenter 0 0 o (pairPortCenterIndex (pairEnds i j))
      lace u w ∧ pairRoot 0 0 o i∈cellsOf u ∧ pairRoot 0 0 o i∈cellsOf w := by decide +kernel

theorem pairPortOrigin_next_good :
    ∀ (o:Fin 3)(i:Fin 4)(j:Fin 2),
      let u:=pairPort 0 0 o (pairEnds i j)
      let w:=pairNext 0 0 o i j
      lace u w ∧ pairRoot 0 0 o i∈cellsOf u ∧ pairRoot 0 0 o i∈cellsOf w := by decide +kernel

theorem pairPortsOrigin_no_lace :
    ∀ (o:Fin 3)(i j:Fin 4),¬lace (pairPort 0 0 o i) (pairPort 0 0 o j) := by decide +kernel

theorem pairCenterOrigin_table :
    ∀ (o:Fin 3)(j:Fin 2)(r:Fin 3),
      let w:=pairLaceNeighbor (pairCenter 0 0 o j) r
      w=pairCenter 0 0 o (1-j) ∨ ∃ k:Fin 4,pairPortCenterIndex k=j ∧ w=pairPort 0 0 o k := by decide +kernel

theorem pairCenterOrigin_center_good :
    ∀ (o:Fin 3)(j:Fin 2),lace (pairCenter 0 0 o j) (pairCenter 0 0 o (1-j)) := by decide +kernel

theorem pairCenterOrigin_port_good :
    ∀ (o:Fin 3)(j:Fin 2)(k:Fin 4),pairPortCenterIndex k=j → lace (pairCenter 0 0 o j) (pairPort 0 0 o k) := by decide +kernel

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentTerminalEdgesV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PairLiteralV1NextOriginV1OriginTableV1 d4ec63445ce59cb418b02de2947099f56b9b06a8; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

theorem pair_root_port_edges_origin (o:Fin 3)(i:Fin 4)(j:Fin 2)(w:Vertex):
    IsEdge {pairRoot 0 0 o i} (pairPort 0 0 o (pairEnds i j)) w ↔
      w=pairCenter 0 0 o (pairPortCenterIndex (pairEnds i j)) ∨ w=pairNext 0 0 o i j := by
  rw [edge_singleton_lace_iff]
  constructor
  · intro h
    obtain ⟨r,rfl⟩:=(pairLaceNeighbor_iff _ _).mp h.1
    exact (pairPortOrigin_table o i j r).mp h
  · rintro (rfl|rfl)
    · exact pairPortOrigin_center_good o i j
    · exact pairPortOrigin_next_good o i j

theorem pair_center_lace_origin (o:Fin 3)(j:Fin 2)(w:Vertex):
    lace (pairCenter 0 0 o j) w ↔
      w=pairCenter 0 0 o (1-j) ∨ ∃ k:Fin 4,pairPortCenterIndex k=j ∧ w=pairPort 0 0 o k := by
  constructor
  · intro h
    obtain ⟨r,rfl⟩:=(pairLaceNeighbor_iff _ _).mp h
    exact pairCenterOrigin_table o j r
  · rintro (rfl|⟨k,hk,rfl⟩)
    · exact pairCenterOrigin_center_good o j
    · exact pairCenterOrigin_port_good o j k hk

theorem pair_root_port_edges (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) (w : Vertex) :
    IsEdge {pairRoot a b o i} (pairPort a b o (pairEnds i j)) w ↔
      w=pairCenter a b o (pairPortCenterIndex (pairEnds i j)) ∨ w=pairNext a b o i j := by
  obtain ⟨v,rfl⟩:=pairShift_surjective a b w
  rw [pairRoot_translate a b o i,pairPort_translate a b o (pairEnds i j),
    pairCenter_translate a b o (pairPortCenterIndex (pairEnds i j)),pairNext_translate a b o i j]
  change IsEdge {(a+(pairRoot 0 0 o i).1,b+(pairRoot 0 0 o i).2)}
      (tripleShiftVertex a b (pairPort 0 0 o (pairEnds i j))) (tripleShiftVertex a b v) ↔
    tripleShiftVertex a b v=tripleShiftVertex a b (pairCenter 0 0 o (pairPortCenterIndex (pairEnds i j))) ∨
      tripleShiftVertex a b v=tripleShiftVertex a b (pairNext 0 0 o i j)
  rw [pairEdgeSingleton_shift a b]
  simpa only [(tripleShiftVertex_injective a b).eq_iff] using pair_root_port_edges_origin o i j v

theorem pair_ports_no_lace (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    ¬ lace (pairPort a b o i) (pairPort a b o j) := by
  rw [pairPort_translate a b o i,pairPort_translate a b o j]
  change ¬lace (tripleShiftVertex a b (pairPort 0 0 o i)) (tripleShiftVertex a b (pairPort 0 0 o j))
  rw [pairLace_shift a b]
  exact pairPortsOrigin_no_lace o i j

theorem pair_center_lace (a b : ℤ) (o : Fin 3) (j : Fin 2) (w : Vertex) :
    lace (pairCenter a b o j) w ↔
      w=pairCenter a b o (1-j) ∨ ∃ k : Fin 4, pairPortCenterIndex k=j ∧ w=pairPort a b o k := by
  obtain ⟨v,rfl⟩:=pairShift_surjective a b w
  rw [pairCenter_translate a b o j]
  change lace (tripleShiftVertex a b (pairCenter 0 0 o j)) (tripleShiftVertex a b v) ↔ _
  rw [pairLace_shift a b]
  constructor
  · intro h
    rcases (pair_center_lace_origin o j v).mp h with h|⟨k,hk,h⟩
    · left
      rw [pairCenter_translate a b o (1-j)]
      exact congrArg (tripleShiftVertex a b) h
    · right
      refine ⟨k,hk,?_⟩
      rw [pairPort_translate a b o k]
      exact congrArg (tripleShiftVertex a b) h
  · rintro (h|⟨k,hk,h⟩)
    · apply (pair_center_lace_origin o j v).mpr
      left
      rw [pairCenter_translate a b o (1-j)] at h
      exact tripleShiftVertex_injective a b h
    · apply (pair_center_lace_origin o j v).mpr
      right
      refine ⟨k,hk,?_⟩
      rw [pairPort_translate a b o k] at h
      exact tripleShiftVertex_injective a b h

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentPhysicalIncidenceV2GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PairLiteralV1Page2OriginV1SectorImportsV1NextOriginV1TerminalOriginV1 03f3920152dc9053b7c1232e407f8bafa1c7a6a2; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

theorem pair_actual_sector_port_edges {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (v : Vertex) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) v ↔
      v=pairCenter a b o (pairPortCenterIndex (pairEnds i j)) ∨ v=pairNext a b o i j := by
  obtain ⟨k,hki,hk⟩ := pair_global_other_root a b o i (.inl (pairEnds i j))
  have H : pairPort a b o (pairEnds i j)∈verts (p.part k) :=
    (pair_global_vertex_sector_iff p k (.inl (pairEnds i j))).mpr hk
  rw [sector_shared_vertex_edge_iff_general p i k hki.symm _ _ H]
  exact pair_root_port_edges a b o i j v

theorem pair_local_internal_port_edge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (u : pairInterior p i) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) u.val ↔ u=pairNextInside p i j := by
  rw [pair_actual_sector_port_edges p i j]
  have H := ((pairInterior_iff p i u.val).mp u.property).2 (.inr (pairPortCenterIndex (pairEnds i j)))
  simp only [pairGlobalVertex,Sum.elim_inr] at H
  simp only [H,false_or]
  exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩

lemma pair_lace_centers (a b : ℤ) (o : Fin 3) :
    lace (pairCenter a b o 0) (pairCenter a b o 1) := by
  fin_cases o <;> simp [pairCenter,pairLower,lace_up]

lemma pair_center_edge_in_cross {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (hi : i=2 ∨ i=3) :
    IsEdge (p.part i) (pairCenter a b o 0) (pairCenter a b o 1) := by
  have H0 : pairRoot a b o i∈cellsOf (pairCenter a b o 0) :=
    (pairCenter_root_iff a b o i 0).mpr (by tauto)
  have H1 : pairRoot a b o i∈cellsOf (pairCenter a b o 1) :=
    (pairCenter_root_iff a b o i 1).mpr (by tauto)
  exact ⟨(pair_lace_centers a b o).1,(pair_lace_centers a b o).2,
    ⟨_,Finset.mem_inter.mpr ⟨H0,H1⟩,sector_core_mem_general p i⟩⟩

lemma pair_root_sub_H {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) :
    Finset.univ.image (pairRoot a b o)⊆H := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact (p.cover _).mpr ⟨i,sector_core_mem_general p i⟩

theorem pair_actual_center_edges {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (j : Fin 2) (v : Vertex) :
    IsEdge H (pairCenter a b o j) v ↔
      v=pairCenter a b o (1-j) ∨ ∃ k : Fin 4, pairPortCenterIndex k=j ∧ v=pairPort a b o k := by
  have hs : cellsOf (pairCenter a b o j)⊆H := by
    have H := pair_root_sub_H p
    rw [pairRoot_image] at H
    fin_cases j
    · exact Finset.subset_union_left.trans H
    · exact Finset.subset_union_right.trans H
  rw [←pair_center_lace a b o j v]
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro h
    obtain ⟨c,hc⟩ : (cellsOf (pairCenter a b o j)∩cellsOf v).Nonempty :=
      Finset.card_pos.mp (by rw [h.2];decide)
    exact ⟨h.1,h.2,⟨c,hc,hs (Finset.mem_inter.mp hc).1⟩⟩

theorem pair_internal_edge_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (u : pairInterior p i)
    (v : Vertex) : IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (sector_edge_cover_general p _ _).mp h
    obtain ⟨hi,hnot⟩ := (pairInterior_iff p i u.val).mp u.property
    have e := pair_sector_interior_unique p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (sector_edge_cover_general p _ _).mpr ⟨i,h⟩

lemma pair_internal_port_missing {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i k : Fin 4)
    (hk : k∉Finset.univ.image (pairEnds i)) (u : pairInterior p i) :
    ¬ IsEdge H (pairPort a b o k) u.val := by
  intro h
  have he := (pair_internal_edge_iff p i u _).mp (physical_edge_symm h)
  have hv := (pair_global_vertex_sector_iff p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((pairPort_root_iff a b o i k).mp hv)

lemma pair_internal_center_noedge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i : Fin 4) (u : pairInterior p i)
    (j : Fin 2) : ¬ IsEdge H (pairCenter a b o j) u.val := by
  intro h
  have hnot := ((pairInterior_iff p i u.val).mp u.property).2
  rcases (pair_actual_center_edges p j _).mp h with he|⟨k,hk,hv⟩
  · exact hnot (.inr (1-j)) he
  · exact hnot (.inl k) hv

lemma pair_internal_cross_noedge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : SectorPartitionGeneral (pairRoot a b o) H) (i j : Fin 4)
    (hij : i≠j) (u : pairInterior p i) (v : pairInterior p j) : ¬ IsEdge H u.val v.val := by
  intro h
  have he := (pair_internal_edge_iff p i u _).mp h
  obtain ⟨hj,hnot⟩ := (pairInterior_iff p j v.val).mp v.property
  exact hij ((pair_sector_interior_unique p v.val hnot j i hj (edge_right_vertex he)).symm)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidRootAnyPhysicalFusedAV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectrumVPureSectorsV2b5NextOriginV173a5d48196TerminalOriginV1 9f0e456ec050de51a130a90de2e6f74c95e5fa42; mathematical declarations retained. -/
section

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter00V1.lean 46e635bd5e53c83dd3b09b1fc93f5ef4913beb9e -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

lemma rootAny_sector_core_mem_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i : ι) : core i∈p.part i :=
  p.root_mem i


theorem rootAny_sector_vertex_shared_cell_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1


theorem rootAny_sector_vertices_inter_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := rootAny_sector_vertex_shared_cell_general p i j hne u hj c hc hcu
    have e2 := rootAny_sector_vertex_shared_cell_general p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,rootAny_sector_core_mem_general p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,rootAny_sector_core_mem_general p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/

theorem rootAny_sector_shared_vertex_edge_iff_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := rootAny_sector_vertex_shared_cell_general p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,rootAny_sector_core_mem_general p i⟩⟩


theorem rootAny_sector_edge_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩


theorem rootAny_sector_vertex_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩



end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter01V1.lean 9fbc034fb8fce82b258cff64d59649a1c3821c3c -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

/-- Actual core intersection guarantee, assembled from the three separately
verified finite coordinate charts. -/
theorem rootAny_pair_global_vertex_sector_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (k : Fin 4 ⊕ Fin 2) :
    pairGlobalVertex a b o k∈verts (p.part i) ↔
      pairRoot a b o i∈cellsOf (pairGlobalVertex a b o k) := by
  obtain ⟨j,hji,hj⟩ := pair_global_other_root a b o i k
  have H : pairGlobalVertex a b o k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,rootAny_sector_core_mem_general p j,hj⟩
  constructor
  · intro h
    have e : pairGlobalVertex a b o k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H⟩
    rw [rootAny_sector_vertices_inter_general p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,rootAny_sector_core_mem_general p i,h⟩


theorem rootAny_pair_sector_interior_unique {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (w : Vertex)
    (hw : ∀ k, w≠pairGlobalVertex a b o k)
    (i j : Fin 4) (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [rootAny_sector_vertices_inter_general p i j hn] at H
  obtain ⟨k,hk⟩ := pair_root_shared_vertex a b o i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H).1) ((corner_iff _ _).mp (Finset.mem_inter.mp H).2)
  exact hw k hk



end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter02V1.lean 3872bf64725ea1f963ef885643dd1075e7322bbc -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

def rootAny_pairInterior {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) : Finset Vertex :=
  verts (p.part i) \ pairGlobalSet a b o


lemma rootAny_pairInterior_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (w : Vertex) :
    w∈rootAny_pairInterior p i ↔ w∈verts (p.part i) ∧ ∀ k, w≠pairGlobalVertex a b o k := by
  simp only [rootAny_pairInterior,pairGlobalSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k e=>hn ⟨k,e.symm⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨k,e⟩=>hn k e.symm⟩


def rootAny_pairNextInside {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) : rootAny_pairInterior p i :=
  ⟨pairNext a b o i j, (rootAny_pairInterior_iff p i _).mpr
    ⟨(vert_iff _ _).mpr ⟨_,rootAny_sector_core_mem_general p i,pairNext_root_mem a b o i j⟩,
      pairNext_not_global a b o i j⟩⟩


lemma rootAny_pairNextInside_injective {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) :
    Function.Injective (rootAny_pairNextInside p i) := by
  intro j k h
  exact pairNext_injective a b o i (congrArg Subtype.val h)


def rootAny_pairLocalEmbedding {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) :
    (rootAny_pairInterior p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>pairPort a b o (pairEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((rootAny_pairInterior_iff p i x.val).mp x.property).2 (.inl (pairEnds i y)) h)
    · exact False.elim (((rootAny_pairInterior_iff p i y.val).mp y.property).2 (.inl (pairEnds i x)) h.symm)
    · exact congrArg Sum.inr ((pairEnds_injective i) (Sum.inl.inj ((pairGlobalVertex_injective a b o)
        (show pairGlobalVertex a b o (.inl (pairEnds i x)) =
          pairGlobalVertex a b o (.inl (pairEnds i y)) from h))))


lemma rootAny_pairLocalEmbedding_inl {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (u : rootAny_pairInterior p i) :
    rootAny_pairLocalEmbedding p i (.inl u)=u.val := rfl

lemma rootAny_pairLocalEmbedding_inr {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) :
    rootAny_pairLocalEmbedding p i (.inr j)=pairPort a b o (pairEnds i j) := rfl


lemma rootAny_pairLocalEmbedding_no_center {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4)
    (u : rootAny_pairInterior p i ⊕ Fin 2) (j : Fin 2) :
    rootAny_pairLocalEmbedding p i u≠pairCenter a b o j := by
  cases u with
  | inl u => exact ((rootAny_pairInterior_iff p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := pairGlobalVertex_injective a b o (show pairGlobalVertex a b o (.inl (pairEnds i k)) =
      pairGlobalVertex a b o (.inr j) from h)
    contradiction

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original local source component BenzenoidRootAnyPhysicalAdapter03V1.lean 5579a11c73753ffacc083774285f7b62a519defd -/

/-! Rebound original physical pair declarations; only actual root/cover/disjoint/cross data used. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
open Finset

theorem rootAny_pair_actual_sector_port_edges {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (v : Vertex) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) v ↔
      v=pairCenter a b o (pairPortCenterIndex (pairEnds i j)) ∨ v=pairNext a b o i j := by
  obtain ⟨k,hki,hk⟩ := pair_global_other_root a b o i (.inl (pairEnds i j))
  have H : pairPort a b o (pairEnds i j)∈verts (p.part k) :=
    (rootAny_pair_global_vertex_sector_iff p k (.inl (pairEnds i j))).mpr hk
  rw [rootAny_sector_shared_vertex_edge_iff_general p i k hki.symm _ _ H]
  exact pair_root_port_edges a b o i j v


theorem rootAny_pair_local_internal_port_edge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (j : Fin 2) (u : rootAny_pairInterior p i) :
    IsEdge (p.part i) (pairPort a b o (pairEnds i j)) u.val ↔ u=rootAny_pairNextInside p i j := by
  rw [rootAny_pair_actual_sector_port_edges p i j]
  have H := ((rootAny_pairInterior_iff p i u.val).mp u.property).2 (.inr (pairPortCenterIndex (pairEnds i j)))
  simp only [pairGlobalVertex,Sum.elim_inr] at H
  simp only [H,false_or]
  exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩


lemma rootAny_pair_center_edge_in_cross {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (hi : i=2 ∨ i=3) :
    IsEdge (p.part i) (pairCenter a b o 0) (pairCenter a b o 1) := by
  have H0 : pairRoot a b o i∈cellsOf (pairCenter a b o 0) :=
    (pairCenter_root_iff a b o i 0).mpr (by tauto)
  have H1 : pairRoot a b o i∈cellsOf (pairCenter a b o 1) :=
    (pairCenter_root_iff a b o i 1).mpr (by tauto)
  exact ⟨(pair_lace_centers a b o).1,(pair_lace_centers a b o).2,
    ⟨_,Finset.mem_inter.mpr ⟨H0,H1⟩,rootAny_sector_core_mem_general p i⟩⟩


lemma rootAny_pair_root_sub_H {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) :
    Finset.univ.image (pairRoot a b o)⊆H := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact (p.cover _).mpr ⟨i,rootAny_sector_core_mem_general p i⟩


theorem rootAny_pair_actual_center_edges {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (j : Fin 2) (v : Vertex) :
    IsEdge H (pairCenter a b o j) v ↔
      v=pairCenter a b o (1-j) ∨ ∃ k : Fin 4, pairPortCenterIndex k=j ∧ v=pairPort a b o k := by
  have hs : cellsOf (pairCenter a b o j)⊆H := by
    have H := rootAny_pair_root_sub_H p
    rw [pairRoot_image] at H
    fin_cases j
    · exact Finset.subset_union_left.trans H
    · exact Finset.subset_union_right.trans H
  rw [←pair_center_lace a b o j v]
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro h
    obtain ⟨c,hc⟩ : (cellsOf (pairCenter a b o j)∩cellsOf v).Nonempty :=
      Finset.card_pos.mp (by rw [h.2];decide)
    exact ⟨h.1,h.2,⟨c,hc,hs (Finset.mem_inter.mp hc).1⟩⟩


theorem rootAny_pair_internal_edge_iff {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (u : rootAny_pairInterior p i)
    (v : Vertex) : IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (rootAny_sector_edge_cover_general p _ _).mp h
    obtain ⟨hi,hnot⟩ := (rootAny_pairInterior_iff p i u.val).mp u.property
    have e := rootAny_pair_sector_interior_unique p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩


lemma rootAny_pair_internal_port_missing {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i k : Fin 4)
    (hk : k∉Finset.univ.image (pairEnds i)) (u : rootAny_pairInterior p i) :
    ¬ IsEdge H (pairPort a b o k) u.val := by
  intro h
  have he := (rootAny_pair_internal_edge_iff p i u _).mp (physical_edge_symm h)
  have hv := (rootAny_pair_global_vertex_sector_iff p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((pairPort_root_iff a b o i k).mp hv)


lemma rootAny_pair_internal_center_noedge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i : Fin 4) (u : rootAny_pairInterior p i)
    (j : Fin 2) : ¬ IsEdge H (pairCenter a b o j) u.val := by
  intro h
  have hnot := ((rootAny_pairInterior_iff p i u.val).mp u.property).2
  rcases (rootAny_pair_actual_center_edges p j _).mp h with he|⟨k,hk,hv⟩
  · exact hnot (.inr (1-j)) he
  · exact hnot (.inl k) hv


lemma rootAny_pair_internal_cross_noedge {a b : ℤ} {o : Fin 3} {H : Finset Cell}
    (p : RootedSectorPartitionAny (pairRoot a b o) H) (i j : Fin 4)
    (hij : i≠j) (u : rootAny_pairInterior p i) (v : rootAny_pairInterior p j) : ¬ IsEdge H u.val v.val := by
  intro h
  have he := (rootAny_pair_internal_edge_iff p i u _).mp h
  obtain ⟨hj,hnot⟩ := (rootAny_pairInterior_iff p j v.val).mp v.property
  exact hij ((rootAny_pair_sector_interior_unique p v.val hnot j i hj (edge_right_vertex he)).symm)



end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalSectorRootIncidenceV2CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IRosterSplitV196TerminalOriginV1b1db5cd499 b1ed6ee2e065a6bdb3d70f8d84a1264915c48574; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRingPhysical_global_other_root (a b : ℤ) (i : Fin 7) (k : Fin 6 ⊕ Fin 6) :
    ∃ j : Fin 7,j≠i ∧ sixRingAllRoot a b j∈cellsOf (sixRingVertex a b k) := by
  rcases k with k|k
  · obtain ⟨j,hji,hj⟩ := sixRing_port_other_sector i k
    exact ⟨j,hji,(sixRing_full_port_root_iff a b j k).mpr hj⟩
  · obtain ⟨j,hji,hj⟩ := sixRing_center_other_sector i k
    exact ⟨j,hji,(sixRing_full_center_root_iff a b j k).mpr hj⟩

theorem rootAny_sixRingPhysical_global_vertex_sector_iff {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (k : Fin 6 ⊕ Fin 6) :
    sixRingVertex a b k∈verts (p.part i) ↔
      sixRingAllRoot a b i∈cellsOf (sixRingVertex a b k) := by
  obtain ⟨j,hji,hj⟩ := sixRingPhysical_global_other_root a b i k
  have H' : sixRingVertex a b k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,p.root_mem j,hj⟩
  constructor
  · intro h
    have e : sixRingVertex a b k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H'⟩
    rw [rootAny_sector_vertices_inter_general p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,p.root_mem i,h⟩

theorem rootAny_sixRingPhysical_sector_interior_unique {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (w : Vertex)
    (hw : ∀ k,w≠sixRingVertex a b k) (i j : Fin 7)
    (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H' : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [rootAny_sector_vertices_inter_general p i j hn] at H'
  obtain ⟨k,hk⟩ := sixRingPhysical_root_shared_vertex a b i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H').1) ((corner_iff _ _).mp (Finset.mem_inter.mp H').2)
  exact hw k hk

/-- No selected full cluster triangle can lie wholly in one rooted
smaller sector. This invokes only the actual root membership and the
literal center incidence, not the desired energy theorem. -/
theorem sixRingPhysical_sector_selected_center_not_full {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (k : Fin 6) :
    ¬cellsOf (sixRingCenter a b k)⊆p.part i := by
  intro hfull
  obtain ⟨j,hji,hj⟩ := sixRing_center_other_sector i k
  have hr := (sixRing_full_center_root_iff a b j k).mpr hj
  exact Finset.disjoint_left.mp (p.disj j i hji) (p.root_mem j) (hfull hr)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalNextFullDataV3CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpeRosterSplitV1cdTerminalOriginV1902fbe55be cd128f9559aeb1a12211aa4d100d1b6fe9093e4d; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

def sixRingPhysicalGlobalSet (a b : ℤ) : Finset Vertex := Finset.univ.image (sixRingVertex a b)
def sixRingFullActive (i : Fin 7) : Prop := i≠0
def sixRingFullEnds : Fin 7→Fin 2→Fin 6 :=
  ![![0,1],![0,1],![1,2],![2,3],![3,4],![4,5],![5,0]]
def sixRingFullNext (a b : ℤ) : Fin 7→Fin 2→Vertex :=
  ![![sixRingCenter a b 0,sixRingCenter a b 1],
    sixRingNext a b 0,sixRingNext a b 1,sixRingNext a b 2,
    sixRingNext a b 3,sixRingNext a b 4,sixRingNext a b 5]
lemma sixRingFullEnds_ne (i:Fin 7) : sixRingFullEnds i 0≠sixRingFullEnds i 1 := by
  fin_cases i <;> decide
lemma sixRingFullPortRoot_iff (a b:ℤ)(i:Fin 7)(j:Fin 6):
    sixRingAllRoot a b i∈cellsOf (sixRingPort a b j) ↔
      sixRingFullActive i ∧ j∈Finset.univ.image (sixRingFullEnds i) := by
  fin_cases i <;> fin_cases j <;> simp [sixRingAllRoot,sixRingPort,cellsOf,sixRingFullActive,sixRingFullEnds,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalNextFullIncidenceV3CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndRosterSplitV187TerminalOriginV1f5dce30c17 f774ed52be5e96ab45a5d8d2a27b6e4768312d52; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
lemma sixRingFull_next_root_mem (a b:ℤ)(i:Fin 7)(hi:sixRingFullActive i)(j:Fin 2):
    sixRingAllRoot a b i∈cellsOf (sixRingFullNext a b i j) := by
  fin_cases i <;> fin_cases j <;> simp_all [sixRingFullActive,sixRingFullNext,sixRingNext,sixRingAllRoot,cellsOf,Prod.mk.injEq] <;> omega
lemma sixRingFull_next_injective (a b:ℤ)(i:Fin 7)(hi:sixRingFullActive i):
    Function.Injective (sixRingFullNext a b i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [sixRingFullActive,sixRingFullNext,sixRingNext,sixRingCenter,Prod.mk.injEq] <;> omega
lemma sixRingFull_next_colors (a b:ℤ)(i:Fin 7)(hi:sixRingFullActive i):
    (sixRingFullNext a b i 0).2.2≠(sixRingFullNext a b i 1).2.2 := by
  fin_cases i <;> simp_all [sixRingFullActive,sixRingFullNext,sixRingNext,sixRingCenter]
lemma sixRingFull_next_lace (a b:ℤ)(i:Fin 7)(hi:sixRingFullActive i)(j:Fin 2):
    lace (sixRingPort a b (sixRingFullEnds i j)) (sixRingFullNext a b i j) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [sixRingFullActive,sixRingFullNext,sixRingNext,sixRingCenter,sixRingPort,sixRingFullEnds,lace_up,lace_down,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalNextFullV3CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectruRosterSplitV160TerminalOriginV1746a2a43a1OriginV1V2 3947eb699fc291d951d0490a253ff497175c0f79; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRingFullNext_translate (a b : ℤ) (i : Fin 7) (j : Fin 2) :
    sixRingFullNext a b i j = tripleShiftVertex a b (sixRingFullNext 0 0 i j) := by
  fin_cases i <;> fin_cases j <;> simp [sixRingFullNext,sixRingNext,sixRingCenter,tripleShiftVertex,Prod.mk.injEq] <;> omega

/-- Literal finite original next-vertex exclusion at the common origin. -/
theorem sixRingFull_next_not_global_origin :
    ∀ (i : Fin 7), sixRingFullActive i → ∀ (j : Fin 2) (k : Fin 6⊕Fin 6),
      sixRingFullNext 0 0 i j ≠ sixRingVertex 0 0 k := by
  unfold sixRingFullActive
  decide +kernel

lemma sixRingFull_next_not_global (a b:ℤ)(i:Fin 7)(hi:sixRingFullActive i)(j:Fin 2)(k:Fin 6⊕Fin 6):
    sixRingFullNext a b i j≠sixRingVertex a b k := by
  intro h
  rw [sixRingFullNext_translate, sixRingVertex_translate] at h
  exact sixRingFull_next_not_global_origin i hi j k (tripleShiftVertex_injective a b h)
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalInteriorV4CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectruRosterSplitV162TerminalOriginV13a8ba901adFullNextOriginV1 a4d793c1f9e4434e9a7c0324ec30e69e3e73a689; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

def rootAny_sixRingPhysicalInterior {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) : Finset Vertex :=
  verts (p.part i) \ sixRingPhysicalGlobalSet a b
lemma rootAny_sixRingPhysicalInterior_iff {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (w : Vertex) :
    w∈rootAny_sixRingPhysicalInterior p i ↔ w∈verts (p.part i) ∧
      ∀ k,w≠sixRingVertex a b k := by
  simp only [rootAny_sixRingPhysicalInterior,sixRingPhysicalGlobalSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k e=>hn ⟨k,e.symm⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨k,e⟩=>hn k e.symm⟩
def rootAny_sixRingPhysicalNextInside {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (hi : sixRingFullActive i) (j : Fin 2) : rootAny_sixRingPhysicalInterior p i :=
  ⟨sixRingFullNext a b i j,(rootAny_sixRingPhysicalInterior_iff p i _).mpr
    ⟨(vert_iff _ _).mpr ⟨_,p.root_mem i,sixRingFull_next_root_mem a b i hi j⟩,
      sixRingFull_next_not_global a b i hi j⟩⟩
lemma rootAny_sixRingPhysicalNextInside_injective {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (hi : sixRingFullActive i) : Function.Injective (rootAny_sixRingPhysicalNextInside p i hi) := by
  intro j k h
  exact sixRingFull_next_injective a b i hi (congrArg Subtype.val h)
lemma sixRing_central_adj_iff (a b:ℤ)(d:Cell) :
    cellGraph.Adj (sixRingAllRoot a b 0) d ↔ ∃ j:Fin 6,d=sixRingAllRoot a b j.succ := by
  obtain ⟨x,y⟩:=d
  simp [sixRingAllRoot,grid_neighbors,Fin.exists_fin_succ,Prod.mk.injEq]
  omega
theorem sixRing_central_sector_singleton {a b:ℤ}{H:Finset Cell}
    (p:RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (hconn:(cellGraph.induce (p.part 0 : Set Cell)).Connected) :
    p.part 0={sixRingAllRoot a b 0} := by
  classical
  have hn (u:↑(p.part 0 : Set Cell)) :
      ¬cellGraph.Adj (sixRingAllRoot a b 0) u.val := by
    intro ha
    obtain ⟨j,hj⟩ := (sixRing_central_adj_iff a b u.val).mp ha
    have H := p.root_mem j.succ
    have H' : sixRingAllRoot a b j.succ∈p.part 0 := hj ▸ u.property
    exact (Finset.disjoint_left.mp (p.disj j.succ 0 (Fin.succ_ne_zero _))) H H'
  ext d
  constructor
  · intro hd
    let x : ↑(p.part 0 : Set Cell) := ⟨sixRingAllRoot a b 0,p.root_mem 0⟩
    let y : ↑(p.part 0 : Set Cell) := ⟨d,hd⟩
    have E : ∀ {z} (w : (cellGraph.induce (p.part 0 : Set Cell)).Walk x z),x=z := by
      intro z w
      cases w with
      | nil=>rfl
      | cons h q=>exact False.elim (hn _ h)
    obtain ⟨q⟩ := hconn x y
    exact Finset.mem_singleton.mpr (congrArg Subtype.val (E q).symm)
  · intro hd
    obtain rfl:=Finset.mem_singleton.mp hd
    exact p.root_mem 0
lemma sixRing_central_corner (a b:ℤ)(w:Vertex)
    (hw:sixRingAllRoot a b 0∈cellsOf w):
    ∃ k:Fin 6,w=sixRingCenter a b k := by
  obtain ⟨j,hj⟩:=tripleListedCorner_cover (sixRingAllRoot a b 0) w hw
  rw [hj]
  fin_cases j
  · exact ⟨3,rfl⟩
  · refine ⟨1,?_⟩; simp [tripleListedCorner,sixRingAllRoot,sixRingCenter]
  · refine ⟨5,?_⟩; simp [tripleListedCorner,sixRingAllRoot,sixRingCenter]
  · refine ⟨0,?_⟩; simp [tripleListedCorner,sixRingAllRoot,sixRingCenter]
  · refine ⟨2,?_⟩; simp [tripleListedCorner,sixRingAllRoot,sixRingCenter]
  · refine ⟨4,?_⟩; simp [tripleListedCorner,sixRingAllRoot,sixRingCenter]
theorem sixRing_central_interior_empty {a b:ℤ}{H:Finset Cell}
    (p:RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (hconn:(cellGraph.induce (p.part 0 : Set Cell)).Connected) :
    rootAny_sixRingPhysicalInterior p 0=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hv,hn⟩ := (rootAny_sixRingPhysicalInterior_iff p 0 w).mp hw
  rw [sixRing_central_sector_singleton p hconn] at hv
  obtain ⟨c,hc,hwc⟩ := (vert_iff _ _).mp hv
  obtain rfl := Finset.mem_singleton.mp hc
  obtain ⟨k,hk⟩ := sixRing_central_corner a b w hwc
  exact hn (.inr k) hk
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalSixRingPhysicalBlockDataPureV1NoOldFamilyV1PurePolarV1FusedLacesV1PureRootDataV1PureSectorsV2ActualRingGeomV1RosterSplitV134fdab58d2TripleNarrowV1PairLiteralV1Page2OriginV1SFullNextOriginV184912e223a 629a1b3473049ab9f0430bf98667fe487cf22fbf; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix Astra2.BenzenoidOneInterior
noncomputable def rootAny_sixRingPhysicalZ {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (hi : sixRingFullActive i) (θ : Vertex → Vertex → ℝ) (j : Fin 2) : ℂ :=
  phaseZ θ (rootAny_sixRingPhysicalNextInside p i hi j).val (sixRingPort a b (sixRingFullEnds i j))

noncomputable def rootAny_sixRingPhysicalB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_sixRingPhysicalInterior p i) (Fin 2) ℂ := by
  classical
  exact fun u j=>if IsEdge (p.part i) u.val (sixRingPort a b (sixRingFullEnds i j)) then
    Complex.I*(t:ℂ)*phaseZ θ u.val (sixRingPort a b (sixRingFullEnds i j)) else 0

noncomputable def rootAny_sixRingPhysicalC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (rootAny_sixRingPhysicalInterior p i) ℂ := by
  classical
  exact fun j u=>if IsEdge (p.part i) (sixRingPort a b (sixRingFullEnds i j)) u.val then
    Complex.I*(t:ℂ)*phaseZ θ (sixRingPort a b (sixRingFullEnds i j)) u.val else 0

noncomputable def rootAny_loadedSixRingPhysicalD {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_sixRingPhysicalInterior p i) (rootAny_sixRingPhysicalInterior p i) ℂ :=
  loadedShift (p.part i) θ W r Subtype.val t

noncomputable def rootAny_loadedSixRingPhysicalS {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -rootAny_sixRingPhysicalC p i θ t*(rootAny_loadedSixRingPhysicalD p i θ W r t)⁻¹*rootAny_sixRingPhysicalB p i θ t

lemma rootAny_loadedSixRingPhysicalS_eq {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedSixRingPhysicalS p i θ W r t= -rootAny_sixRingPhysicalC p i θ t*(rootAny_loadedSixRingPhysicalD p i θ W r t)⁻¹*rootAny_sixRingPhysicalB p i θ t := rfl
theorem rootAny_loadedSixRingPhysicalD_pos {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    0<(rootAny_loadedSixRingPhysicalD p i θ W r t).det :=
  weightedShift_det_positive (loadedAdj (p.part i) θ W Subtype.val) _
    (fun z=>zero_lt_one.trans_le (hr z.val)) (fun z : rootAny_sixRingPhysicalInterior p i=>z.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t



lemma rootAny_sixRingPhysical_B_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex → ℝ) (u : rootAny_sixRingPhysicalInterior p i)
    (j : Fin 2) (t : ℝ) :
    rootAny_sixRingPhysicalB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (sixRingPort a b (sixRingFullEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (sixRingPort a b (sixRingFullEnds i j)) else 0) := rfl
lemma rootAny_sixRingPhysical_C_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (u : rootAny_sixRingPhysicalInterior p i)
    (j : Fin 2) (t : ℝ) :
    rootAny_sixRingPhysicalC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (sixRingPort a b (sixRingFullEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (sixRingPort a b (sixRingFullEnds i j)) u.val else 0) := rfl

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalNextUniqueActualOriginV1 77e9421af60938a74948546d7275f3cc7304af99; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

local instance (u v:Vertex):Decidable (lace u v):=by unfold lace;infer_instance

/-- All six real corners of every original ring sector, at the common origin.
The central inactive sector is included, not omitted. -/
theorem sixRingFull_next_lace_unique_origin :
    ∀ (i : Fin 7) (j : Fin 2) (l : Fin 6),
      let w:=tripleListedCorner (sixRingAllRoot 0 0 i) l
      (∀ k : Fin 6⊕Fin 6,w≠sixRingVertex 0 0 k) →
      lace (sixRingPort 0 0 (sixRingFullEnds i j)) w →
      sixRingFullActive i ∧ w=sixRingFullNext 0 0 i j := by
  unfold sixRingFullActive
  decide +kernel

/-- Arbitrary-coordinate original next-vertex uniqueness from the finite corner
table by the actual injective vertex translation. -/
lemma sixRingFull_next_lace_unique (a b : ℤ) (i : Fin 7) (j : Fin 2) (w : Vertex)
    (hw : sixRingAllRoot a b i∈cellsOf w)
    (hnot : ∀ k : Fin 6⊕Fin 6,w≠sixRingVertex a b k)
    (hl : lace (sixRingPort a b (sixRingFullEnds i j)) w) :
    sixRingFullActive i ∧ w=sixRingFullNext a b i j := by
  obtain ⟨l,hc⟩:=tripleListedCorner_cover (sixRingAllRoot a b i) w hw
  rw [sixRingPhysicalListedCorner_translate] at hc
  have hp : sixRingPort a b (sixRingFullEnds i j) =
      tripleShiftVertex a b (sixRingPort 0 0 (sixRingFullEnds i j)) :=
    sixRingVertex_translate a b (.inl (sixRingFullEnds i j))
  have hn : ∀ k : Fin 6⊕Fin 6,tripleListedCorner (sixRingAllRoot 0 0 i) l≠sixRingVertex 0 0 k := by
    intro k h
    apply hnot k
    rw [hc,sixRingVertex_translate,h]
  rw [hp,hc,pairLace_shift] at hl
  obtain ⟨ha,he⟩:=sixRingFull_next_lace_unique_origin i j l hn hl
  refine ⟨ha,?_⟩
  rw [hc,sixRingFullNext_translate,he]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalEdgeCenterOriginV1 231766da7a267570687d2726aaa8cabd67a4fa1a; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

/-- Every actual center lace has an endpoint among the twelve original global
vertices, checked at the literal origin and transported injectively. -/
theorem sixRingPhysical_center_lace_origin_table :
    ∀ (j : Fin 6) (r : Fin 3),
      ∃ k : Fin 6⊕Fin 6,pairLaceNeighbor (sixRingCenter 0 0 j) r=sixRingVertex 0 0 k := by
  decide +kernel

lemma sixRingPhysical_center_lace_global (a b : ℤ) (j : Fin 6) (v : Vertex)
    (h : lace (sixRingCenter a b j) v) :
    ∃ k : Fin 6 ⊕ Fin 6,v=sixRingVertex a b k := by
  obtain ⟨w,hw⟩:=pairShift_surjective a b v
  have hc:sixRingCenter a b j=tripleShiftVertex a b (sixRingCenter 0 0 j):=
    sixRingVertex_translate a b (.inr j)
  rw [hc,hw,pairLace_shift] at h
  obtain ⟨r,hr⟩:=(pairLaceNeighbor_iff _ _).mp h
  obtain ⟨k,hk⟩:=sixRingPhysical_center_lace_origin_table j r
  exact ⟨k,by rw [hw,hr,hk,←sixRingVertex_translate]⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalEdgeLocalPortsV1 ae799c68226c5dab95fc042a1af02150e0bef5cf; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

lemma sixRingPhysical_ports_lace_iff (a b : ℤ) (i j : Fin 6) :
    lace (sixRingPort a b i) (sixRingPort a b j) ↔ False :=
  sixRing_port_lace_iff a b i j

/-- Real outside couplings have the exact native next endpoint in an
active sector. Inactive sectors have no such edge, but the original
retained block remains untouched. -/
theorem rootAny_sixRingPhysical_local_internal_port_edge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (i : Fin 7) (j : Fin 2) (u : rootAny_sixRingPhysicalInterior p i) :
    IsEdge (p.part i) (sixRingPort a b (sixRingFullEnds i j)) u.val ↔
      ∃ hi : sixRingFullActive i,u=rootAny_sixRingPhysicalNextInside p i hi j := by
  obtain ⟨k,hki,hk⟩ := sixRingPhysical_global_other_root a b i (.inl (sixRingFullEnds i j))
  have H' : sixRingPort a b (sixRingFullEnds i j)∈verts (p.part k) :=
    (rootAny_sixRingPhysical_global_vertex_sector_iff p k (.inl (sixRingFullEnds i j))).mpr hk
  rw [rootAny_sector_shared_vertex_edge_iff_general p i k hki.symm _ _ H']
  constructor
  · intro h
    obtain ⟨c,hc,hmem⟩ := h.2.2
    rw [Finset.mem_singleton.mp hmem] at hc
    obtain ⟨hi,he⟩ := sixRingFull_next_lace_unique a b i j u.val (Finset.mem_inter.mp hc).2
      ((rootAny_sixRingPhysicalInterior_iff p i u.val).mp u.property).2 ⟨h.1,h.2.1⟩
    exact ⟨hi,Subtype.ext he⟩
  · rintro ⟨hi,rfl⟩
    have hl := sixRingFull_next_lace a b i hi j
    have hport : sixRingAllRoot a b i∈cellsOf (sixRingPort a b (sixRingFullEnds i j)) :=
      (sixRingFullPortRoot_iff a b i _).mpr ⟨hi,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hport,sixRingFull_next_root_mem a b i hi j⟩,
      Finset.mem_singleton_self _⟩⟩

lemma rootAny_sixRingPhysical_local_internal_active {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (i : Fin 7) (hi : sixRingFullActive i) (j : Fin 2) (u : rootAny_sixRingPhysicalInterior p i) :
    IsEdge (p.part i) (sixRingPort a b (sixRingFullEnds i j)) u.val ↔
      u=rootAny_sixRingPhysicalNextInside p i hi j := by
  rw [rootAny_sixRingPhysical_local_internal_port_edge]
  constructor
  · rintro ⟨h,e⟩
    exact e
  · exact fun h=>⟨hi,h⟩

lemma rootAny_sixRingPhysical_local_internal_inactive {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (i : Fin 7) (hi : ¬sixRingFullActive i) (j : Fin 2) (u : rootAny_sixRingPhysicalInterior p i) :
    ¬IsEdge (p.part i) (sixRingPort a b (sixRingFullEnds i j)) u.val := by
  rw [rootAny_sixRingPhysical_local_internal_port_edge]
  exact fun ⟨h,_⟩=>hi h

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalEdgeIncidenceActualOriginV1 b55e18d3c35a20f11dce012b17fb388976f790f6; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

theorem rootAny_sixRingPhysical_internal_edge_iff {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (u : rootAny_sixRingPhysicalInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (rootAny_sector_edge_cover_general p _ _).mp h
    obtain ⟨hi,hnot⟩ := (rootAny_sixRingPhysicalInterior_iff p i u.val).mp u.property
    have e := rootAny_sixRingPhysical_sector_interior_unique p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩

lemma rootAny_sixRingPhysical_internal_port_missing {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (k : Fin 6)
    (hk : k∉Finset.univ.image (sixRingFullEnds i)) (u : rootAny_sixRingPhysicalInterior p i) :
    ¬IsEdge H (sixRingPort a b k) u.val := by
  intro h
  have he := (rootAny_sixRingPhysical_internal_edge_iff p i u _).mp (physical_edge_symm h)
  have hv := (rootAny_sixRingPhysical_global_vertex_sector_iff p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((sixRingFullPortRoot_iff a b i k).mp hv).2

lemma rootAny_sixRingPhysical_internal_center_noedge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (u : rootAny_sixRingPhysicalInterior p i) (j : Fin 6) :
    ¬IsEdge H (sixRingCenter a b j) u.val := by
  intro h
  obtain ⟨k,hk⟩ := sixRingPhysical_center_lace_global a b j u.val ⟨h.1,h.2.1⟩
  exact ((rootAny_sixRingPhysicalInterior_iff p i u.val).mp u.property).2 k hk

lemma rootAny_sixRingPhysical_internal_cross_noedge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i j : Fin 7)
    (hij : i≠j) (u : rootAny_sixRingPhysicalInterior p i) (v : rootAny_sixRingPhysicalInterior p j) :
    ¬IsEdge H u.val v.val := by
  intro h
  have he := (rootAny_sixRingPhysical_internal_edge_iff p i u _).mp h
  obtain ⟨hj,hnot⟩ := (rootAny_sixRingPhysicalInterior_iff p j v.val).mp v.property
  exact hij ((rootAny_sixRingPhysical_sector_interior_unique p v.val hnot j i hj (edge_right_vertex he)).symm)

/-- The protected physical global edges are exactly the twelve original
native five-center fork/spoke and retained chord edges. No assumption on any distant cluster is used. -/
theorem sixRingPhysical_global_edge_iff_lace {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (sixRingCluster a b)) (i j : Fin 6 ⊕ Fin 6) :
    IsEdge H (sixRingVertex a b i) (sixRingVertex a b j) ↔
      lace (sixRingVertex a b i) (sixRingVertex a b j) := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro hl
    have main (k : Fin 6) (v : Vertex) (h : lace (sixRingCenter a b k) v) :
      IsEdge H (sixRingCenter a b k) v := by
      obtain ⟨c,hc⟩ : (cellsOf (sixRingCenter a b k)∩cellsOf v).Nonempty :=
        Finset.card_pos.mp (by rw [h.2];decide)
      exact ⟨h.1,h.2,⟨c,hc,sixRing_center_full hC k (Finset.mem_inter.mp hc).1⟩⟩
    rcases i with i|i <;> rcases j with j|j
    · exact False.elim ((sixRingPhysical_ports_lace_iff a b i j).mp hl)
    · exact physical_edge_symm (main j _ (lace_symm hl))
    · exact main i _ hl
    · exact main i _ hl

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalBlockSectorActualOriginV1 384821bd548c6318e0feddf974d568b1b6fe3d5b; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidThreeAdjacent
lemma rootAny_sixRingPhysicalB_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (hi : sixRingFullActive i) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rootAny_sixRingPhysicalB p i θ t =
      terminalCouplingB (rootAny_sixRingPhysicalNextInside p i hi) (rootAny_sixRingPhysicalZ p i hi θ) t := by
  classical
  ext u j
  rw [rootAny_sixRingPhysical_B_entry]
  have he : IsEdge (p.part i) u.val (sixRingPort a b (sixRingFullEnds i j)) ↔
      u=rootAny_sixRingPhysicalNextInside p i hi j :=
    ⟨fun h=>(rootAny_sixRingPhysical_local_internal_active p i hi j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((rootAny_sixRingPhysical_local_internal_active p i hi j u).mpr h)⟩
  rw [he]
  by_cases h : u=rootAny_sixRingPhysicalNextInside p i hi j
  · subst u; simp [terminalCouplingB,rootAny_sixRingPhysicalZ]
  · simp [terminalCouplingB,h]

lemma rootAny_sixRingPhysicalC_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (hi : sixRingFullActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (t : ℝ) :
    rootAny_sixRingPhysicalC p i θ t =
      terminalCouplingC (rootAny_sixRingPhysicalNextInside p i hi) (rootAny_sixRingPhysicalZ p i hi θ) t := by
  classical
  ext j u
  rw [rootAny_sixRingPhysical_C_entry _ _ _ hθ,rootAny_sixRingPhysical_local_internal_active p i hi j u]
  by_cases h : u=rootAny_sixRingPhysicalNextInside p i hi j
  · subst u; simp [terminalCouplingC,rootAny_sixRingPhysicalZ,phaseZ_star θ hθ]
  · simp [terminalCouplingC,h]

theorem rootAny_loadedSixRingPhysicalS_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (hi : sixRingFullActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedSixRingPhysicalS p i θ W r t=
      effectiveSector (rootAny_sixRingPhysicalNextInside p i hi) (rootAny_sixRingPhysicalZ p i hi θ)
        (rootAny_loadedSixRingPhysicalD p i θ W r t) t := by
  simp [rootAny_loadedSixRingPhysicalS,rootAny_sixRingPhysicalB_active p i hi,
    rootAny_sixRingPhysicalC_active p i hi θ hθ,effectiveSector,Matrix.neg_mul]

theorem rootAny_loadedSixRingPhysicalS_inactive {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (hi : ¬sixRingFullActive i) (θ : Vertex → Vertex → ℝ)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedSixRingPhysicalS p i θ W r t=0 := by
  classical
  have B : rootAny_sixRingPhysicalB p i θ t=0 := by
    ext u j
    rw [rootAny_sixRingPhysical_B_entry,if_neg]
    · rfl
    · exact fun h=>rootAny_sixRingPhysical_local_internal_inactive p i hi j u (physical_edge_symm h)
  simp [rootAny_loadedSixRingPhysicalS,B]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentCrossInverseV1 7530525c45b554798fe828149b5dc4f046cc5fd5; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- Resolvent of a skew-Hermitian shift has both row and column Gram
 matrices equal to its Hermitian real part.  This is the exact estimate
 needed for opposite-colour terminal neighbors; they need not be distinct. -/
theorem inverse_gram_both {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) :
    D⁻¹+(D⁻¹)ᴴ=D⁻¹*(D⁻¹)ᴴ+D⁻¹*(D⁻¹)ᴴ ∧
    D⁻¹+(D⁻¹)ᴴ=(D⁻¹)ᴴ*D⁻¹+(D⁻¹)ᴴ*D⁻¹ := by
  let R := D⁻¹
  have hRD : R*D=1 := Matrix.nonsing_inv_mul D hD
  have hDR : D*R=1 := Matrix.mul_nonsing_inv D hD
  have hDR' : Dᴴ*Rᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hRD
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  have hRD' : Rᴴ*Dᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hDR
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  change R+Rᴴ=R*Rᴴ+R*Rᴴ ∧ R+Rᴴ=Rᴴ*R+Rᴴ*R
  constructor
  · calc
      R+Rᴴ = R*(D+Dᴴ)*Rᴴ := by rw [mul_add,add_mul,hRD,one_mul,mul_assoc R Dᴴ Rᴴ,hDR',mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]
  · calc
      R+Rᴴ = Rᴴ*(D+Dᴴ)*R := by rw [mul_add,add_mul,hRD',one_mul,mul_assoc Rᴴ D R,hDR,mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]

lemma row_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((R*Rᴴ) i i).re = ∑ j, ‖R i j‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma col_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((Rᴴ*R) i i).re = ∑ j, ‖R j i‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem cross_inverse_entry_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) (i j : ι) :
    ‖D⁻¹ i j‖^2 ≤ (D⁻¹ i i).re ∧
      ‖D⁻¹ i j‖^2 ≤ (D⁻¹ j j).re := by
  let R := D⁻¹
  obtain ⟨hrow,hcol⟩ := inverse_gram_both D hD hreal
  have hr := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hrow
  have hc := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) hcol
  change (R i i + Rᴴ i i).re = ((R*Rᴴ) i i+(R*Rᴴ) i i).re at hr
  change (R j j + Rᴴ j j).re = ((Rᴴ*R) j j+(Rᴴ*R) j j).re at hc
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    row_gram_re] at hr
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    col_gram_re] at hc
  have Hi : ‖R i j‖^2 ≤ ∑ k, ‖R i k‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R i k‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ j)
  have Hj : ‖R i j‖^2 ≤ ∑ k, ‖R k j‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R k j‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ i)
  exact ⟨by linarith only [Hi,hr],by linarith only [Hj,hc]⟩

end Astra2.BenzenoidTwoAdjacent

end
/- Exact own role source BenzenoidTwoAdjacentInverseParityV2 f83a59b8fbd4f338797e4f885ccf1d60e22c0207; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- The diagonal colour signature turns the Hermitian adjoint of a
bipartite imaginary shift back into itself. Its inverse is therefore
Hermitian within a colour, and skew-Hermitian across the two colours. -/
theorem inverse_colour_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) (i j : ι) :
    let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
    star (D⁻¹ j i) = if color i=color j then D⁻¹ i j else -D⁻¹ i j := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  let eps (i : ι) : ℂ := if color i then 1 else -1
  let J := Matrix.diagonal eps
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr
    (ne_of_gt (bipartite_det_positive A color false hA hz t))
  have hDstar : IsUnit Dᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hD.star
  have hJJ : J*J=1 := by
    ext i j
    by_cases h : i=j
    · subst j
      simp only [J,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
      cases he : color i <;> simp [eps,he]
    · simp [J,Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  have hform : Dᴴ=J*D*J := by
    ext i j
    simp only [D,J,Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hA.eq,Matrix.add_apply,Matrix.smul_apply,
      Matrix.diagonal_mul,Matrix.mul_diagonal]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI]
    by_cases h : color i=color j
    · rw [hz i j h]
      by_cases hij : i=j
      · subst j; cases he : color i <;> simp [eps,he,Matrix.one_apply]
      · simp [Matrix.one_apply,hij]
    · have hne : i≠j := fun e=>h (congrArg color e)
      rw [Matrix.one_apply_ne hne]
      cases hi : color i <;> cases hj : color j <;> simp_all [eps]
      all_goals ring
  have hDinv := Matrix.mul_nonsing_inv D hD
  have hInv : Dᴴ⁻¹=J*D⁻¹*J := by
    have H : Dᴴ*(J*D⁻¹*J)=1 := by
      rw [hform]
      calc
        _ = J*D*(J*J)*D⁻¹*J := by noncomm_ring
        _ = _ := by rw [hJJ,mul_one,mul_assoc J D D⁻¹,hDinv,mul_one,hJJ]
    exact ((Matrix.nonsing_inv_mul_cancel_left Dᴴ (J*D⁻¹*J) hDstar).symm.trans (by rw [H,mul_one])).symm
  have H := congrArg (fun M : Matrix ι ι ℂ => M i j) hInv
  rw [← Matrix.conjTranspose_nonsing_inv] at H
  simp only [Matrix.conjTranspose_apply,J,Matrix.diagonal_mul,Matrix.mul_diagonal] at H
  change star (D⁻¹ j i)=_
  rw [H]
  cases hi : color i <;> cases hj : color j <;> simp [eps,hi,hj] <;> ring

end Astra2.BenzenoidTwoAdjacent

end
/- Exact own role source BenzenoidWeightedInverseEntryV2 145316c0a3dd3096644cdd67eab4c5d5d75945c2; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

lemma weighted_inverse_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    (weightedShift A r t)⁻¹ i j =
      ((r i)⁻¹:ℝ)*((1+(Complex.I*(t:ℂ)) • fluxNormalize A r)⁻¹ i j)*((r j)⁻¹:ℝ) := by
  rw [weightedShift_inverse A r hr color s hA hz t]
  simp [fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]

lemma weighted_inverse_colour_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    star ((weightedShift A r t)⁻¹ j i)=
      if color i=color j then (weightedShift A r t)⁻¹ i j else -((weightedShift A r t)⁻¹ i j) := by
  have H := inverse_colour_parity (fluxNormalize A r) color
    (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t i j
  dsimp only at H
  rw [weighted_inverse_entry A r hr color s hA hz t j i,
    weighted_inverse_entry A r hr color s hA hz t i j]
  have hi : star (((r i)⁻¹:ℝ):ℂ)=(((r i)⁻¹:ℝ):ℂ) := by simp [Complex.star_def]
  have hj : star (((r j)⁻¹:ℝ):ℂ)=(((r j)⁻¹:ℝ):ℂ) := by simp [Complex.star_def]
  simp only [star_mul,hi,hj,H]
  split_ifs <;> ring

lemma weighted_inverse_diagonal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i : ι) :
    0≤(weightedShift A r t)⁻¹ i i := by
  let M := fluxNormalize A r
  let N : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • M
  have hM : M.IsHermitian := fluxNormalize_hermitian A r hA
  have hM0 : ∀ i j,color i=color j→M i j=0 := fluxNormalize_same_color A r color hz
  have hN : 0<N.det := bipartite_det_positive M color s hM hM0 t
  have hreal : N+Nᴴ=1+1 := by
    unfold N
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hM.eq]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI,neg_smul]
    abel
  have H := cross_inverse_entry_bounds N (isUnit_iff_ne_zero.mpr (ne_of_gt hN)) hreal i i
  have Hr : 0≤(N⁻¹ i i).re := (sq_nonneg _).trans H.1
  have H' := inverse_colour_parity M color hM hM0 t i i
  change star (N⁻¹ i i)=if color i=color i then N⁻¹ i i else -(N⁻¹ i i) at H'
  rw [if_pos rfl] at H'
  have Hi := congrArg Complex.im H'
  simp only [Complex.star_def,Complex.conj_im] at Hi
  have hnon : 0≤N⁻¹ i i := RCLike.nonneg_iff.mpr ⟨Hr,by change (N⁻¹ i i).im=0; linarith only [Hi]⟩
  have hrinv : 0≤(((r i)⁻¹:ℝ):ℂ) := by exact_mod_cast inv_nonneg.mpr (hr i).le
  rw [weighted_inverse_entry A r hr color s hA hz t i i]
  exact mul_nonneg (mul_nonneg hrinv hnon) hrinv


end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOriginalPureCrossSectorDataPredicatesV1 3e7c940ef6e5b54c0f038d7b7517f2a6f40c6133; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

/-- Opposite-colour sectors need both diagonal contraction estimates but
not a same-colour Hermitian determinant bound. -/
def CrossValid (x : ℝ) (s : SectorData) : Prop :=
  0<s.D ∧ 0≤ s.α ∧ 0≤ s.β ∧ 0≤ s.b ∧
  s.b^2≤x*s.α ∧ s.b^2≤x*s.β

def CrossInvLE (s t : SectorData) : Prop :=
  s.D≤ t.D ∧ s.D*s.α≤ t.D*t.α ∧ s.D*s.β≤ t.D*t.β ∧
  s.D*(s.α*s.β+s.b^2)≤ t.D*(t.α*t.β+t.b^2) ∧ s.D*s.b≤ t.D*t.b

end Astra2.BenzenoidTwoAdjacent

end
/- Exact own role source BenzenoidTwoAdjacentCrossSectorValidityV2CurrentCommonCoreV1PurePolarV1 eeb2b27f45f700989d68f920683d8edc5d6e7596; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- Exact opposite-colour effective sector. Every cross modulus has the
two required diagonal contraction bounds; the off-diagonal entries are
skew-Hermitian rather than a positive contraction. -/
theorem effective_cross_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : 0<D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ))
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ)
    (hz : ∀ i,‖z i‖=1)
    (hRdiag : ∀ i, star (D⁻¹ (e i) (e i))=D⁻¹ (e i) (e i))
    (hRcross : star (D⁻¹ (e 1) (e 0))= -D⁻¹ (e 0) (e 1)) :
    (∀ i,0≤effectiveSector e z D t i i) ∧
    star (effectiveSector e z D t 1 0) = -effectiveSector e z D t 0 1 ∧
    CrossValid (t^2) (dataOf D.det.re (effectiveSector e z D t)) := by
  let R : Matrix (Fin 2) (Fin 2) ℂ := D⁻¹.submatrix e e
  have hD' : IsUnit D.det := isUnit_iff_ne_zero.mpr (ne_of_gt hD)
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j
    rw [effectiveSector_apply]
    rfl
  have hDiag (i : Fin 2) : 0≤R i i := by
    have H := cross_inverse_entry_bounds D hD' hreal (e i) (e i)
    have Hr : 0≤(R i i).re := (sq_nonneg _).trans H.1
    have Hi := congrArg Complex.im (hRdiag i)
    change (star (R i i)).im=(R i i).im at Hi
    simp only [Complex.star_def,Complex.conj_im] at Hi
    exact RCLike.nonneg_iff.mpr ⟨Hr,by change (R i i).im=0; linarith only [Hi]⟩
  have hdpos : 0<D.det.re := (RCLike.pos_iff.mp hD).1
  have hSdiag (i : Fin 2) : 0≤gramSector R z (t^2) i i := by
    rw [gramSector_diag R z (t^2) hz]
    exact mul_nonneg (by exact_mod_cast sq_nonneg t) (hDiag i)
  have hSkew : star (gramSector R z (t^2) 1 0) = -gramSector R z (t^2) 0 1 := by
    unfold gramSector
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
    have H : (starRingEnd ℂ) (R 1 0) = -R 0 1 := hRcross
    rw [H]
    ring
  obtain ⟨h0,h1⟩ := cross_inverse_entry_bounds D hD' hreal (e 0) (e 1)
  have hA : ‖R 0 1‖^2≤(R 0 0).re := h0
  have hB : ‖R 0 1‖^2≤(R 1 1).re := h1
  rw [hS]
  refine ⟨hSdiag,hSkew,hdpos,(RCLike.nonneg_iff.mp (hSdiag 0)).1,
    (RCLike.nonneg_iff.mp (hSdiag 1)).1,norm_nonneg _,?_,?_⟩
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 0 0).re
    rw [gramSector_norm R z _ (sq_nonneg t) hz,gramSector_diag R z _ hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg (t^2))]
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 1 1).re
    rw [gramSector_norm R z _ (sq_nonneg t) hz,gramSector_diag R z _ hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hB (sq_nonneg (t^2))]

end Astra2.BenzenoidTwoAdjacent

end
/- Exact own role source BenzenoidWeightedCrossContractionV1UnifiedV1CurrentCommonCoreV1PurePolarV1 13300d0fe22b6d2b84b54c0f00cdc52c00c5cd07; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- An added real diagonal load of at least one preserves both
opposite-colour resolvent entry contraction inequalities. This follows
by normalization to the unit diagonal and contraction at both physical
coordinates, not by assuming the weighted inverse is unit-diagonal. -/
theorem weighted_cross_inverse_entry_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    ‖(weightedShift A r t)⁻¹ i j‖^2≤((weightedShift A r t)⁻¹ i i).re ∧
      ‖(weightedShift A r t)⁻¹ i j‖^2≤((weightedShift A r t)⁻¹ j j).re := by
  let M := fluxNormalize A r
  let N : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • M
  have hrp (u : ι) : 0<r u := zero_lt_one.trans_le (hr u)
  have hM : M.IsHermitian := fluxNormalize_hermitian A r hA
  have hM0 : ∀ i j,color i=color j→M i j=0 := fluxNormalize_same_color A r color hz
  have hN : 0<N.det := bipartite_det_positive M color s hM hM0 t
  have hreal : N+Nᴴ=1+1 := by
    unfold N
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hM.eq]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI,neg_smul]
    abel
  obtain ⟨h0,h1⟩ := cross_inverse_entry_bounds N (isUnit_iff_ne_zero.mpr (ne_of_gt hN)) hreal i j
  have hinv (u : ι) : 0≤(r u)⁻¹ ∧ (r u)⁻¹≤1 :=
    ⟨inv_nonneg.mpr (hrp u).le,(inv_le_one₀ (hrp u)).mpr (hr u)⟩
  have H (u v : ι) : (weightedShift A r t)⁻¹ u v=
      (((r u)⁻¹:ℝ):ℂ)*N⁻¹ u v*(((r v)⁻¹:ℝ):ℂ) :=
    weighted_inverse_entry A r hrp color s hA hz t u v
  have Hnorm : ‖(weightedShift A r t)⁻¹ i j‖^2=
      (r i)⁻¹^2*(r j)⁻¹^2*‖N⁻¹ i j‖^2 := by
    rw [H,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hinv i).1,abs_of_nonneg (hinv j).1]
    ring
  have Hdiag (u : ι) : ((weightedShift A r t)⁻¹ u u).re=(r u)⁻¹^2*(N⁻¹ u u).re := by
    rw [H]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
      sub_zero,zero_add,add_zero]
    ring
  have hsqle (u : ι) : (r u)⁻¹^2≤1 := by
    have H := pow_le_pow_left₀ (hinv u).1 (hinv u).2 2
    simpa using H
  rw [Hnorm,Hdiag,Hdiag]
  constructor
  · have H := mul_le_mul_of_nonneg_right (hsqle j) (sq_nonneg ‖N⁻¹ i j‖)
    have H' := mul_le_mul_of_nonneg_left (H.trans_eq (one_mul _)) (sq_nonneg (r i)⁻¹)
    have H'' := mul_le_mul_of_nonneg_left h0 (sq_nonneg (r i)⁻¹)
    calc
      _=(r i)⁻¹^2*((r j)⁻¹^2*‖N⁻¹ i j‖^2) := by ring
      _≤(r i)⁻¹^2*‖N⁻¹ i j‖^2 := H'
      _≤_ := H''
  · have H := mul_le_mul_of_nonneg_right (hsqle i) (sq_nonneg ‖N⁻¹ i j‖)
    have H' := mul_le_mul_of_nonneg_left (H.trans_eq (one_mul _)) (sq_nonneg (r j)⁻¹)
    have H'' := mul_le_mul_of_nonneg_left h1 (sq_nonneg (r j)⁻¹)
    calc
      _=(r j)⁻¹^2*((r i)⁻¹^2*‖N⁻¹ i j‖^2) := by ring
      _≤(r j)⁻¹^2*‖N⁻¹ i j‖^2 := H'
      _≤_ := H''

/-- The actual weighted opposite-colour effective sector retains the
same quantitative cone as the original unweighted diamond sector,
provided its physical interface edges remain unit-weighted. -/
theorem weighted_cross_sector_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (hm : ∀ j,‖z j‖=1)
    (hc : color (e 0)≠color (e 1)) :
    let D := weightedShift A r t
    let S := effectiveSector e z D t
    (∀ i,0≤S i i) ∧ star (S 1 0)= -S 0 1 ∧ CrossValid (t^2) (dataOf D.det.re S) := by
  classical
  dsimp only
  let D := weightedShift A r t
  let R : Matrix (Fin 2) (Fin 2) ℂ := D⁻¹.submatrix e e
  have hrp (u : ι) : 0<r u := zero_lt_one.trans_le (hr u)
  have hD : 0<D.det := weightedShift_det_positive A r hrp color s hA hz t
  have he : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j;rw [effectiveSector_apply];rfl
  have hDiag (i : Fin 2) : 0≤R i i :=
    weighted_inverse_diagonal_nonneg A r hrp color s hA hz t _
  have hx : star (R 1 0)= -R 0 1 := by
    have H := weighted_inverse_colour_parity A r hrp color s hA hz t (e 0) (e 1)
    simpa [R,D,hc] using H
  have hdpos : 0<D.det.re := (RCLike.pos_iff.mp hD).1
  have hSdiag (i : Fin 2) : 0≤gramSector R z (t^2) i i := by
    rw [gramSector_diag R z (t^2) hm]
    exact mul_nonneg (by exact_mod_cast sq_nonneg t) (hDiag i)
  have hSkew : star (gramSector R z (t^2) 1 0) = -gramSector R z (t^2) 0 1 := by
    unfold gramSector
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
    have H : (starRingEnd ℂ) (R 1 0) = -R 0 1 := hx
    rw [H]
    ring
  obtain ⟨hA,hB⟩ := weighted_cross_inverse_entry_bounds A r hr color s hA hz t (e 0) (e 1)
  rw [he]
  refine ⟨hSdiag,hSkew,hdpos,(RCLike.nonneg_iff.mp (hSdiag 0)).1,
    (RCLike.nonneg_iff.mp (hSdiag 1)).1,norm_nonneg _,?_,?_⟩
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 0 0).re
    rw [gramSector_norm R z _ (sq_nonneg t) hm,gramSector_diag R z _ hm]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have H : ‖R 0 1‖^2≤(R 0 0).re := hA
    nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (t^2))]
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 1 1).re
    rw [gramSector_norm R z _ (sq_nonneg t) hm,gramSector_diag R z _ hm]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have H : ‖R 0 1‖^2≤(R 1 1).re := hB
    nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (t^2))]

end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidOriginalPureWeightedAllPortBoundV1PurePolarV1 afe7a11d8447e29214f55b3caa96af2a0b7e6b78; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- All entries of the actual weighted resolvent have magnitude at most
one, including the coincident outer neighbor of two physical ports. -/
theorem weighted_inverse_all_entry_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    ‖(weightedShift A r t)⁻¹ i j‖ ≤ 1 := by
  let R := (weightedShift A r t)⁻¹
  have H := (weighted_cross_inverse_entry_bounds A r hr color s hA hz t i i).1
  change ‖R i i‖^2 ≤ (R i i).re at H
  have Hre : (R i i).re ≤ ‖R i i‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have Hd : ‖R i i‖ ≤ 1 := by
    by_contra hn
    have Hlt := lt_of_not_ge hn
    have hpos := mul_pos (sub_pos.mpr Hlt) (show 0 < ‖R i i‖ by linarith only [Hlt])
    nlinarith only [H,Hre,hpos]
  have Hij := (weighted_cross_inverse_entry_bounds A r hr color s hA hz t i j).1
  change ‖R i j‖^2 ≤ (R i i).re at Hij
  have HH := Hij.trans (Hre.trans Hd)
  change ‖R i j‖ ≤ 1
  by_contra hn
  have Hlt := lt_of_not_ge hn
  have hpos := mul_pos (sub_pos.mpr Hlt) (show 0 < ‖R i j‖+1 by positivity)
  nlinarith only [HH,hpos]

/-- At every unit-weighted physical two-port exterior interface the
Schur off-diagonal amplitude cannot exceed t squared. This bound does
not assume distinct neighboring exterior vertices or same colour. -/
theorem weighted_effective_all_port_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (hm : ∀ j,‖z j‖=1) :
    (dataOf (weightedShift A r t).det.re
      (effectiveSector e z (weightedShift A r t) t)).b ≤ t^2 := by
  let D := weightedShift A r t
  let R := D⁻¹.submatrix e e
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j;rw [effectiveSector_apply];rfl
  change ‖effectiveSector e z D t 0 1‖ ≤ t^2
  rw [hS,gramSector_norm R z _ (sq_nonneg t) hm]
  have H := weighted_inverse_all_entry_norm_le_one A r hr color s hA hz t (e 0) (e 1)
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg t)
  simpa only [D,R,Matrix.submatrix_apply,mul_one] using H'

end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidSixRingPhysicalCrossValidityActualOriginV1 8540df807b9fc802282153ec47b3f37cc7e132e6; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent

theorem rootAny_loadedSixRingPhysicalCross_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (hi : sixRingFullActive i)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (∀ j,0≤rootAny_loadedSixRingPhysicalS p i θ W r t j j) ∧
    star (rootAny_loadedSixRingPhysicalS p i θ W r t 1 0)= -rootAny_loadedSixRingPhysicalS p i θ W r t 0 1 ∧
    CrossValid (t^2) (dataOf (rootAny_loadedSixRingPhysicalD p i θ W r t).det.re (rootAny_loadedSixRingPhysicalS p i θ W r t)) ∧
    (dataOf (rootAny_loadedSixRingPhysicalD p i θ W r t).det.re (rootAny_loadedSixRingPhysicalS p i θ W r t)).b≤t^2 := by
  have hc : (rootAny_sixRingPhysicalNextInside p i hi 0).val.2.2≠(rootAny_sixRingPhysicalNextInside p i hi 1).val.2.2 := by
    exact sixRingFull_next_colors a b i hi
  rw [rootAny_loadedSixRingPhysicalS_active p i hi θ hθ]
  obtain ⟨h0,h1,h2⟩ := weighted_cross_sector_valid (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_sixRingPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_sixRingPhysicalNextInside p i hi) (rootAny_sixRingPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _) hc
  refine ⟨h0,h1,h2,?_⟩
  exact weighted_effective_all_port_bound (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_sixRingPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_sixRingPhysicalNextInside p i hi) (rootAny_sixRingPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

/-- Genuine physical resolvent contraction bounds every active load
entry, including its diagonal, by t squared. -/
theorem rootAny_loadedSixRingPhysical_all_entry_bound {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (hi : sixRingFullActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) (j k : Fin 2) :
    ‖rootAny_loadedSixRingPhysicalS p i θ W r t j k‖≤t^2 := by
  rw [rootAny_loadedSixRingPhysicalS_active p i hi θ hθ]
  let e := rootAny_sixRingPhysicalNextInside p i hi
  let z := rootAny_sixRingPhysicalZ p i hi θ
  let D := rootAny_loadedSixRingPhysicalD p i θ W r t
  let R := D⁻¹.submatrix e e
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext a b;rw [effectiveSector_apply];rfl
  change ‖effectiveSector e z D t j k‖≤t^2
  rw [hS,gramSector_norm R z _ (sq_nonneg t) (fun l=>phaseZ_norm θ _ _) j k]
  have H := weighted_inverse_all_entry_norm_le_one (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_sixRingPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t (e j) (e k)
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg t)
  simpa only [D,R,Matrix.submatrix_apply,mul_one,rootAny_loadedSixRingPhysicalD,loadedShift] using H'
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalEmptySectorActualOriginV1 d97e3723e072b36ca2ed9b41cfc021c7c099ef03; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
theorem sixRing_empty_data {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (hB : IsBenzenoid (p.part 0))
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (t : ℝ) :
    (rootAny_loadedSixRingPhysicalD p 0 θ W r t).det=1 ∧ rootAny_loadedSixRingPhysicalS p 0 θ W r t=0 := by
  have h := sixRing_central_interior_empty p hB.2.1
  letI : IsEmpty (rootAny_sixRingPhysicalInterior p 0) := ⟨fun u=>by rcases u with ⟨v,hv⟩; rw [h] at hv; exact Finset.notMem_empty v hv⟩
  refine ⟨Matrix.det_isEmpty,?_⟩
  ext i j
  simp [rootAny_loadedSixRingPhysicalS,Matrix.mul_apply]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalLocalEmbeddingV2CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSRosterSplitV119TerminalOriginV122a4f05f53FullNextOriginV1 084b03974abe92de1f3c28c2213a9de45536a772; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
lemma sixRingFullEnds_injective (i:Fin 7) : Function.Injective (sixRingFullEnds i) := by
  intro j k h
  fin_cases j <;> fin_cases k
  · rfl
  · exact False.elim (sixRingFullEnds_ne i h)
  · exact False.elim (sixRingFullEnds_ne i h.symm)
  · rfl
def rootAny_sixRingPhysicalLocalEmbedding {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) :
    (rootAny_sixRingPhysicalInterior p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>sixRingPort a b (sixRingFullEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((rootAny_sixRingPhysicalInterior_iff p i x.val).mp x.property).2 (.inl (sixRingFullEnds i y)) h)
    · exact False.elim (((rootAny_sixRingPhysicalInterior_iff p i y.val).mp y.property).2 (.inl (sixRingFullEnds i x)) h.symm)
    · exact congrArg Sum.inr ((sixRingFullEnds_injective i) (Sum.inl.inj ((sixRingVertex_injective a b)
        (show sixRingVertex a b (.inl (sixRingFullEnds i x)) =
          sixRingVertex a b (.inl (sixRingFullEnds i y)) from h))))


lemma rootAny_sixRingPhysicalLocalEmbedding_inl {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (u : rootAny_sixRingPhysicalInterior p i) :
    rootAny_sixRingPhysicalLocalEmbedding p i (.inl u)=u.val := rfl

lemma rootAny_sixRingPhysicalLocalEmbedding_inr {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (j : Fin 2) :
    rootAny_sixRingPhysicalLocalEmbedding p i (.inr j)=sixRingPort a b (sixRingFullEnds i j) := rfl


lemma rootAny_sixRingPhysicalLocalEmbedding_no_center {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (u : rootAny_sixRingPhysicalInterior p i ⊕ Fin 2) (j : Fin 6) :
    rootAny_sixRingPhysicalLocalEmbedding p i u≠sixRingCenter a b j := by
  cases u with
  | inl u => exact ((rootAny_sixRingPhysicalInterior_iff p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := sixRingVertex_injective a b (show sixRingVertex a b (.inl (sixRingFullEnds i k)) =
      sixRingVertex a b (.inr j) from h)
    contradiction

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidThreeAdjacentPhysicalGlobalCouplingV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1PureRootDataV165ff7a4fa4TripleNarrowV1 3bb6eb1d25d97431c3e7ba201f382a2df2ba994e; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidThreeAdjacent

noncomputable def tripleExtendB {ι : Type*} (i : Fin 5) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 5 ⊕ Fin 3) ℂ := fun u v=>match v with
    | .inl k=>if k=tripleEnds i 0 then B u 0 else if k=tripleEnds i 1 then B u 1 else 0
    | .inr _=>0

noncomputable def tripleExtendC {ι : Type*} (i : Fin 5) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 5 ⊕ Fin 3) ι ℂ := fun u v=>match u with
    | .inl k=>if k=tripleEnds i 0 then C 0 v else if k=tripleEnds i 1 then C 1 v else 0
    | .inr _=>0

def tripleTerminalLift (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ := fun u v=>
      if u=tripleEnds i 0 then
        if v=tripleEnds i 0 then S 0 0 else if v=tripleEnds i 1 then S 0 1 else 0
      else if u=tripleEnds i 1 then
        if v=tripleEnds i 0 then S 1 0 else if v=tripleEnds i 1 then S 1 1 else 0
      else 0

def tripleLiftSector (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 5 ⊕ Fin 3) (Fin 5 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks (tripleTerminalLift i S) (0 : Matrix (Fin 5) (Fin 3) ℂ)
    (0 : Matrix (Fin 3) (Fin 5) ℂ) (0 : Matrix (Fin 3) (Fin 3) ℂ)

theorem tripleExtend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 5)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    tripleExtendC i C*P*tripleExtendB i B=tripleLiftSector i (C*P*B) := by
  have hne : tripleEnds i 1 ≠ tripleEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (tripleEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=tripleEnds i 0 <;> by_cases hu1 : u=tripleEnds i 1 <;>
      by_cases hv0 : v=tripleEnds i 0 <;> by_cases hv1 : v=tripleEnds i 1 <;>
      simp [tripleExtendC,tripleExtendB,tripleLiftSector,tripleTerminalLift,Matrix.mul_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [tripleExtendB,Matrix.mul_apply,tripleLiftSector]
  · simp [tripleExtendC,Matrix.mul_apply,tripleLiftSector]
  · simp [tripleExtendC,Matrix.mul_apply,tripleLiftSector]

lemma tripleLiftSector_neg (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleLiftSector i (-S) = -tripleLiftSector i S := by
  have hne : tripleEnds i 1 ≠ tripleEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (tripleEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=tripleEnds i 0 <;> by_cases hu1 : u=tripleEnds i 1 <;>
      by_cases hv0 : v=tripleEnds i 0 <;> by_cases hv1 : v=tripleEnds i 1 <;>
      simp [tripleLiftSector,tripleTerminalLift,Matrix.neg_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [tripleLiftSector,Matrix.neg_apply]
  · simp [tripleLiftSector,Matrix.neg_apply]
  · simp [tripleLiftSector,Matrix.neg_apply]


noncomputable def tripleTerminalSum (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ := 1+∑ i,tripleTerminalLift i (S i)

noncomputable def tripleCentralBlock (t : ℝ) : Matrix (Fin 5 ⊕ Fin 3) (Fin 5 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks (1:Matrix (Fin 5) (Fin 5) ℂ)
    (centerTripleTerminalB t) (centerTripleTerminalC t) (centerTripleMatrix t)

lemma tripleCentralBlock_add_lifts (t : ℝ) (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :
    tripleCentralBlock t+((∑ i : Fin 5,tripleLiftSector i (S i)) : Matrix (Fin 5 ⊕ Fin 3) (Fin 5 ⊕ Fin 3) ℂ) =
    Matrix.fromBlocks (tripleTerminalSum S) (centerTripleTerminalB t) (centerTripleTerminalC t) (centerTripleMatrix t) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [tripleCentralBlock,tripleLiftSector,tripleTerminalSum,Matrix.add_apply,Matrix.sum_apply]

lemma tripleCentralBlock_eliminate (t : ℝ) (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :
    (tripleCentralBlock t+((∑ i : Fin 5,tripleLiftSector i (S i)) : Matrix (Fin 5 ⊕ Fin 3) (Fin 5 ⊕ Fin 3) ℂ)).det =
      ((1+2*t^2:ℝ):ℂ)*(tripleTerminalSum S+centerTripleContribution t).det := by
  rw [tripleCentralBlock_add_lifts,centerTriple_eliminate]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidThreeAdjacentCorePSDV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectrumV1PureRootDataV150645966d0TripleNarrowV1 fd02e973c5de98647723a7315f5cb19e25a6a279; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Precisely the two physically different types of adjacent-pair sector
loads, excluding the stronger coefficient signs used only at final
phase alignment. -/
def TripleLoadValid (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  if i=0∨i=1∨i=2 then S.PosSemidef else
    (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1

theorem triple_load_hermitianPart_psd (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : TripleLoadValid i S) : (S+Sᴴ).PosSemidef := by
  classical
  by_cases hi : i=0∨i=1∨i=2
  · have H : S.PosSemidef := by simpa [TripleLoadValid,hi] using hS
    rw [H.isHermitian.eq]
    exact H.add H
  · have H : (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1 := by
      simpa [TripleLoadValid,hi] using hS
    have h01 : star (S 0 1)= -S 1 0 := by
      have hh := congrArg star H.2
      have hh' : S 1 0= -star (S 0 1) := by simpa only [star_star,star_neg] using hh
      rw [hh',neg_neg]
    have hdiag (j : Fin 2) : star (S j j)=S j j := by
      rw [real_of_complex_nonneg _ (H.1 j)]
      simp [Complex.star_def]
    have he : S+Sᴴ=Matrix.diagonal (fun j=>S j j+S j j) := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [Matrix.add_apply,Matrix.conjTranspose_apply,
        Matrix.diagonal_apply,hdiag,H.2,h01]
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun j=>add_nonneg (H.1 j) (H.1 j))

lemma triple_load_zero (i : Fin 5) : TripleLoadValid i 0 := by
  unfold TripleLoadValid
  split_ifs
  · exact Matrix.PosSemidef.zero
  · simp

def tripleTerminalSelector (i : Fin 5) : Matrix (Fin 2) (Fin 5) ℂ :=
  fun j k => if k=tripleEnds i j then 1 else 0

/-- A single genuine two-terminal Gram representation for every
sector. Injectivity of the actual port map makes only nine membership
cases necessary, instead of enumerating all sixty-four physical entries. -/
lemma triple_terminal_lift_gram (i : Fin 5) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleTerminalLift i T=(tripleTerminalSelector i)ᴴ*T*(tripleTerminalSelector i) := by
  have hF (j : Fin 5) (k : Fin 2) :
      (tripleTerminalSelector i)ᴴ j k=(if j=tripleEnds i k then 1 else 0) := by
    change star (if j=tripleEnds i k then (1:ℂ) else 0)=(if j=tripleEnds i k then 1 else 0)
    split_ifs <;> simp
  have hne : tripleEnds i 0 ≠ tripleEnds i 1 :=
    fun h => (by decide : (0:Fin 2) ≠ 1) (tripleEnds_injective i h)
  ext j k
  simp only [Matrix.mul_apply,Fin.sum_univ_two,hF]
  by_cases hj0 : j=tripleEnds i 0
  · have hj1 : j≠tripleEnds i 1 := fun h=>hne (hj0.symm.trans h)
    by_cases hk0 : k=tripleEnds i 0
    · have hk1 : k≠tripleEnds i 1 := fun h=>hne (hk0.symm.trans h)
      simp [tripleTerminalSelector,tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
    · by_cases hk1 : k=tripleEnds i 1 <;>
        simp [tripleTerminalSelector,tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
  · by_cases hj1 : j=tripleEnds i 1
    · by_cases hk0 : k=tripleEnds i 0
      · have hk1 : k≠tripleEnds i 1 := fun h=>hne (hk0.symm.trans h)
        simp [tripleTerminalSelector,tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
      · by_cases hk1 : k=tripleEnds i 1 <;>
          simp [tripleTerminalSelector,tripleTerminalLift,hj0,hj1,hk0,hk1,hne,Ne.symm hne]
    · simp [tripleTerminalSelector,tripleTerminalLift,hj0,hj1]

lemma triple_lift_hermitianPart (i : Fin 5) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleTerminalLift i T+(tripleTerminalLift i T)ᴴ=tripleTerminalLift i (T+Tᴴ) := by
  rw [triple_terminal_lift_gram i T,triple_terminal_lift_gram i (T+Tᴴ)]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

lemma triple_lift_psd (i : Fin 5) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (tripleTerminalLift i T).PosSemidef := by
  rw [triple_terminal_lift_gram]
  exact hT.conjTranspose_mul_mul_same (tripleTerminalSelector i)

/-- The selected two-center contribution's Hermitian part is the sum
of two actual rank-one positive terms. Its opposite-colour entries
are skew and cancel in the Hermitian part. -/
lemma triple_center_hermitianPart_psd (t : ℝ) :
    (centerTripleContribution t+(centerTripleContribution t)ᴴ).PosSemidef := by
  let D := centerTripleMatrix t
  let R := D⁻¹
  have hD : IsUnit D.det := by
    unfold D
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity))
  have hre : D+Dᴴ=(1:Matrix (Fin 3) (Fin 3) ℂ)+1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,centerTripleMatrix,Matrix.add_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
  have he := (inverse_gram_both D hD hre).1
  change R+Rᴴ = R*Rᴴ+R*Rᴴ at he
  have hP : (R+Rᴴ).PosSemidef := by
    rw [he]
    exact (Matrix.posSemidef_self_mul_conjTranspose R).add (Matrix.posSemidef_self_mul_conjTranspose R)
  have heq : centerTripleContribution t+(centerTripleContribution t)ᴴ =
      t^2 • (R+Rᴴ).submatrix triplePortCenterIndex triplePortCenterIndex := by
    ext i j
    change (t:ℂ)^2*centerTripleInverse t (triplePortCenterIndex i) (triplePortCenterIndex j) +
      star ((t:ℂ)^2*centerTripleInverse t (triplePortCenterIndex j) (triplePortCenterIndex i)) =
      (t^2:ℝ) • (R (triplePortCenterIndex i) (triplePortCenterIndex j) +
      star (R (triplePortCenterIndex j) (triplePortCenterIndex i)))
    change (t:ℂ)^2*centerTripleInverse t _ _ +
      star ((t:ℂ)^2*centerTripleInverse t _ _) =
      (t^2:ℝ) • ((centerTripleMatrix t)⁻¹ _ _ + star ((centerTripleMatrix t)⁻¹ _ _))
    rw [centerTriple_inv,star_mul,star_pow]
    simp only [Complex.star_def,Complex.conj_ofReal,Complex.real_smul,Complex.ofReal_pow]
    ring
  rw [heq]
  exact (hP.submatrix triplePortCenterIndex).smul (sq_nonneg t)

/-- Every mixed, successively replaced adjacent-pair core has a
positive semidefinite Hermitian load above its original identity.
No zero-flux sign or comparison invariant is assumed. -/
theorem triple_core_hermitianLoad_psd (t : ℝ)
    (S : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) (hS : ∀ i,TripleLoadValid i (S i)) :
    let O := tripleTerminalSum S+centerTripleContribution t
    (O+Oᴴ-(1+1)).PosSemidef := by
  dsimp only
  have H (i : Fin 5) : (tripleTerminalLift i (S i+(S i)ᴴ)).PosSemidef :=
    triple_lift_psd i _ (triple_load_hermitianPart_psd i _ (hS i))
  have hsum : (∑ i,tripleTerminalLift i (S i+(S i)ᴴ)).PosSemidef :=
    by
      rw [Fin.sum_univ_five]
      first
      | exact ((((H 0).add (H 1)).add (H 2)).add (H 3)).add (H 4)
      | exact (H 0).add ((H 1).add ((H 2).add ((H 3).add (H 4))))
  have he : tripleTerminalSum S+centerTripleContribution t+
      (tripleTerminalSum S+centerTripleContribution t)ᴴ-(1+1) =
      (∑ i,tripleTerminalLift i (S i+(S i)ᴴ))+
        (centerTripleContribution t+(centerTripleContribution t)ᴴ) := by
    simp only [tripleTerminalSum,Fin.sum_univ_five,Matrix.conjTranspose_add,
      Matrix.conjTranspose_one,←triple_lift_hermitianPart]
    abel
  rw [he]
  exact hsum.add (triple_center_hermitianPart_psd t)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalGlobalCouplingV2CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSRosterSplitV1d2TerminalOriginV132fad98a17FullNextOriginV1 ba30102aa29d0116afb28521876cfd74aaa1c4a1; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix
noncomputable def sixRingPhysicalExtendB {ι : Type*} (i : Fin 7) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 6 ⊕ Fin 6) ℂ := fun u v=>match v with
    | .inl k=>if k=sixRingFullEnds i 0 then B u 0 else if k=sixRingFullEnds i 1 then B u 1 else 0
    | .inr _=>0

noncomputable def sixRingPhysicalExtendC {ι : Type*} (i : Fin 7) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 6 ⊕ Fin 6) ι ℂ := fun u v=>match u with
    | .inl k=>if k=sixRingFullEnds i 0 then C 0 v else if k=sixRingFullEnds i 1 then C 1 v else 0
    | .inr _=>0

def sixRingPhysicalTerminalLift (i : Fin 7) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ := fun u v=>
      if u=sixRingFullEnds i 0 then
        if v=sixRingFullEnds i 0 then S 0 0 else if v=sixRingFullEnds i 1 then S 0 1 else 0
      else if u=sixRingFullEnds i 1 then
        if v=sixRingFullEnds i 0 then S 1 0 else if v=sixRingFullEnds i 1 then S 1 1 else 0
      else 0

def sixRingPhysicalLiftSector (i : Fin 7) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℂ :=
  Matrix.fromBlocks (sixRingPhysicalTerminalLift i S) (0 : Matrix (Fin 6) (Fin 6) ℂ)
    (0 : Matrix (Fin 6) (Fin 6) ℂ) (0 : Matrix (Fin 6) (Fin 6) ℂ)

theorem sixRingPhysicalExtend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 7)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    sixRingPhysicalExtendC i C*P*sixRingPhysicalExtendB i B=sixRingPhysicalLiftSector i (C*P*B) := by
  have hne : sixRingFullEnds i 1 ≠ sixRingFullEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (sixRingFullEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=sixRingFullEnds i 0 <;> by_cases hu1 : u=sixRingFullEnds i 1 <;>
      by_cases hv0 : v=sixRingFullEnds i 0 <;> by_cases hv1 : v=sixRingFullEnds i 1 <;>
      simp [sixRingPhysicalExtendC,sixRingPhysicalExtendB,sixRingPhysicalLiftSector,sixRingPhysicalTerminalLift,Matrix.mul_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [sixRingPhysicalExtendB,Matrix.mul_apply,sixRingPhysicalLiftSector]
  · simp [sixRingPhysicalExtendC,Matrix.mul_apply,sixRingPhysicalLiftSector]
  · simp [sixRingPhysicalExtendC,Matrix.mul_apply,sixRingPhysicalLiftSector]

lemma sixRingPhysicalLiftSector_neg (i : Fin 7) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    sixRingPhysicalLiftSector i (-S) = -sixRingPhysicalLiftSector i S := by
  have hne : sixRingFullEnds i 1 ≠ sixRingFullEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (sixRingFullEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=sixRingFullEnds i 0 <;> by_cases hu1 : u=sixRingFullEnds i 1 <;>
      by_cases hv0 : v=sixRingFullEnds i 0 <;> by_cases hv1 : v=sixRingFullEnds i 1 <;>
      simp [sixRingPhysicalLiftSector,sixRingPhysicalTerminalLift,Matrix.neg_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [sixRingPhysicalLiftSector,Matrix.neg_apply]
  · simp [sixRingPhysicalLiftSector,Matrix.neg_apply]
  · simp [sixRingPhysicalLiftSector,Matrix.neg_apply]


noncomputable def sixRingPhysicalTerminalSum (S : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ := 1+∑ i,sixRingPhysicalTerminalLift i (S i)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentGaugeV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PairLiteralV1NextOriginV1 02e3a156b9142dfcc65c744afd2bb6d8abdaee6c; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairGauge (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) :
    Vertex → Vertex → ℝ := fun u v=>θ u v-g u+g v

lemma pairGauge_antisymm (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) : ∀ u v,pairGauge θ g v u= -pairGauge θ g u v := by
  intro u v
  unfold pairGauge
  rw [hθ]
  ring

lemma pairGauge_phase (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) (u v : Vertex) :
    phaseZ (pairGauge θ g) u v =
      (Complex.exp (Complex.I*(g u:ℂ)))⁻¹ * phaseZ θ u v * Complex.exp (Complex.I*(g v:ℂ)) := by
  unfold pairGauge phaseZ
  push_cast
  rw [show Complex.I*((θ u v:ℂ)-(g u:ℂ)+(g v:ℂ)) =
    -(Complex.I*(g u:ℂ))+Complex.I*(θ u v:ℂ)+Complex.I*(g v:ℂ) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]

theorem pairGauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    (physicalShift H (pairGauge θ g) f t).det=(physicalShift H θ f t).det := by
  classical
  let d : ι → ℂ := fun i=>Complex.exp (Complex.I*(g (f i):ℂ))
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : physicalShift H (pairGauge θ g) f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*physicalShift H θ f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : i=j
    · subst j
      simp [physicalShift,physicalAdj,IsEdge,Matrix.one_apply,Matrix.add_apply,
        Matrix.smul_apply,hd]
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,
          Matrix.smul_apply,h,hr,pairGauge_phase,d]
        ring
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(physicalShift H θ f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(physicalShift H θ f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]

/-- Normalize the original five physical center/terminal spokes, which
form a tree. No noncentral phase is assumed or altered outside a gauge. -/
noncomputable def pairTreePotential (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) (w : Vertex) : ℝ :=
  if w∈({pairCenter a b o 1,pairPort a b o 2,pairPort a b o 3}:Finset Vertex)
  then -θ (pairCenter a b o 0) (pairCenter a b o 1)-θ (pairCenter a b o 1) w
  else -θ (pairCenter a b o 0) w

noncomputable def pairTreePhase (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) :=
  pairGauge θ (pairTreePotential a b o θ)

lemma pairTreePotential_centers (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    pairTreePotential a b o θ (pairCenter a b o 0)=0 ∧
    pairTreePotential a b o θ (pairCenter a b o 1)= -θ (pairCenter a b o 0) (pairCenter a b o 1) := by
  have H (j : Fin 2) : θ (pairCenter a b o j) (pairCenter a b o j)=0 := by
    linarith only [hθ (pairCenter a b o j) (pairCenter a b o j)]
  have he (k l : Fin 4 ⊕ Fin 2) (h : k≠l) : pairGlobalVertex a b o k≠pairGlobalVertex a b o l :=
    (pairGlobalVertex_injective a b o).ne h
  have hn1 : pairCenter a b o 0≠pairCenter a b o 1 := he (.inr 0) (.inr 1) (by decide)
  have hn2 : pairCenter a b o 0≠pairPort a b o 2 := he (.inr 0) (.inl 2) (by decide)
  have hn3 : pairCenter a b o 0≠pairPort a b o 3 := he (.inr 0) (.inl 3) (by decide)
  simp [pairTreePotential,hn1,hn2,hn3,H]

lemma pairTreePotential_ports (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) (k : Fin 4) :
    pairTreePotential a b o θ (pairPort a b o k) =
      if k.val<2 then -θ (pairCenter a b o 0) (pairPort a b o k)
      else -θ (pairCenter a b o 0) (pairCenter a b o 1)-θ (pairCenter a b o 1) (pairPort a b o k) := by
  have hc : pairPort a b o k≠pairCenter a b o 1 :=
    (pairGlobalVertex_injective a b o).ne (show (Sum.inl k : Fin 4⊕Fin 2)≠Sum.inr 1 by simp)
  have hp (j : Fin 4) : pairPort a b o k=pairPort a b o j ↔ k=j := by
    constructor
    · intro h
      exact Sum.inl.inj ((pairGlobalVertex_injective a b o) h)
    · rintro rfl; rfl
  unfold pairTreePotential
  simp only [Finset.mem_insert,Finset.mem_singleton,hc,false_or,hp]
  fin_cases k <;> simp

theorem pairTreePhase_zero (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    pairTreePhase a b o θ (pairCenter a b o 0) (pairCenter a b o 1)=0 ∧
    ∀ k : Fin 4, pairTreePhase a b o θ (pairCenter a b o (pairPortCenterIndex k))
      (pairPort a b o k)=0 := by
  obtain ⟨h0,h1⟩ := pairTreePotential_centers a b o θ hθ
  constructor
  · simp [pairTreePhase,pairGauge,h0,h1]
  · intro k
    unfold pairTreePhase pairGauge
    rw [pairTreePotential_ports]
    fin_cases k <;> simp [pairPortCenterIndex,h0,h1] <;> ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidWeightedPairGaugeV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1SignRepairV1PairLiteralV1NextOriginV1 7677cd60df61431178ed511c84b4b07f8a78502c; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix
theorem loadedShift_pairGauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (g : Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    (loadedShift H (pairGauge θ g) w r f t).det=(loadedShift H θ w r f t).det := by
  classical
  let d : ι → ℂ := fun i=>Complex.exp (Complex.I*(g (f i):ℂ))
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : loadedShift H (pairGauge θ g) w r f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*loadedShift H θ w r f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,if_true]
      calc
        _ = ((d i)⁻¹*d i)*((r (f i))^2:ℝ) := by rw [inv_mul_cancel₀ (hd i),one_mul]
        _ = _ := by ring
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [WeightedDet.weightedPhaseMatrix,h,hr,pairGauge_phase,d]
        ring
      · simp [WeightedDet.weightedPhaseMatrix,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(loadedShift H θ w r f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(loadedShift H θ w r f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalGaugeActualOriginV1 85d791ee014fdc90748a3baeb2b8ffdb911b170a; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators

/-- Keep the physical inner ring's one true flux; straighten exactly
its five path laces and all six center-to-port tree laces. -/
noncomputable def sixRingPathPotential (a b : ℤ)
    (θ : Vertex → Vertex → ℝ) : Fin 6→ℝ :=
  ![0,
    -θ (sixRingCenter a b 0) (sixRingCenter a b 1),
    -θ (sixRingCenter a b 0) (sixRingCenter a b 1)-θ (sixRingCenter a b 1) (sixRingCenter a b 2),
    -θ (sixRingCenter a b 0) (sixRingCenter a b 1)-θ (sixRingCenter a b 1) (sixRingCenter a b 2)-θ (sixRingCenter a b 2) (sixRingCenter a b 3),
    -θ (sixRingCenter a b 0) (sixRingCenter a b 1)-θ (sixRingCenter a b 1) (sixRingCenter a b 2)-θ (sixRingCenter a b 2) (sixRingCenter a b 3)-θ (sixRingCenter a b 3) (sixRingCenter a b 4),
    -θ (sixRingCenter a b 0) (sixRingCenter a b 1)-θ (sixRingCenter a b 1) (sixRingCenter a b 2)-θ (sixRingCenter a b 2) (sixRingCenter a b 3)-θ (sixRingCenter a b 3) (sixRingCenter a b 4)-θ (sixRingCenter a b 4) (sixRingCenter a b 5)]
noncomputable def sixRingTreePotential (a b : ℤ)
    (θ : Vertex → Vertex → ℝ) (w : Vertex) : ℝ :=
  if w∈({sixRingCenter a b 1,sixRingPort a b 1}:Finset Vertex)
  then sixRingPathPotential a b θ 1-θ (sixRingCenter a b 1) w
  else if w∈({sixRingCenter a b 2,sixRingPort a b 2}:Finset Vertex)
  then sixRingPathPotential a b θ 2-θ (sixRingCenter a b 2) w
  else if w∈({sixRingCenter a b 3,sixRingPort a b 3}:Finset Vertex)
  then sixRingPathPotential a b θ 3-θ (sixRingCenter a b 3) w
  else if w∈({sixRingCenter a b 4,sixRingPort a b 4}:Finset Vertex)
  then sixRingPathPotential a b θ 4-θ (sixRingCenter a b 4) w
  else if w∈({sixRingCenter a b 5,sixRingPort a b 5}:Finset Vertex)
  then sixRingPathPotential a b θ 5-θ (sixRingCenter a b 5) w
  else sixRingPathPotential a b θ 0-θ (sixRingCenter a b 0) w
noncomputable def sixRingTreePhase (a b : ℤ) (θ : Vertex→Vertex→ℝ) :=
  pairGauge θ (sixRingTreePotential a b θ)
lemma sixRingCenter_eq_iff (a b:ℤ)(i j:Fin 6):
    sixRingCenter a b i=sixRingCenter a b j↔i=j :=
  ⟨fun h=>Sum.inr.inj (sixRingVertex_injective a b h),fun h=>h ▸ rfl⟩
lemma sixRingPort_eq_iff (a b:ℤ)(i j:Fin 6):
    sixRingPort a b i=sixRingPort a b j↔i=j :=
  ⟨fun h=>Sum.inl.inj (sixRingVertex_injective a b h),fun h=>h ▸ rfl⟩
lemma sixRingCenter_ne_port (a b:ℤ)(i j:Fin 6):
    sixRingCenter a b i≠sixRingPort a b j := by
  intro h
  have H := sixRingVertex_injective a b (show sixRingVertex a b (.inr i)=sixRingVertex a b (.inl j) from h)
  cases H
lemma sixRingTreePotential_center (a b:ℤ)(θ:Vertex→Vertex→ℝ)
    (hθ:∀ u v,θ v u= -θ u v)(i:Fin 6):
    sixRingTreePotential a b θ (sixRingCenter a b i)=sixRingPathPotential a b θ i := by
  have hd (j:Fin 6):θ (sixRingCenter a b j) (sixRingCenter a b j)=0 := by
    linarith only [hθ (sixRingCenter a b j) (sixRingCenter a b j)]
  fin_cases i <;> simp [sixRingTreePotential,sixRingCenter_eq_iff,sixRingCenter_ne_port,hd]
lemma sixRingTreePotential_port (a b:ℤ)(θ:Vertex→Vertex→ℝ)(i:Fin 6):
    sixRingTreePotential a b θ (sixRingPort a b i)=
      sixRingPathPotential a b θ i-θ (sixRingCenter a b i) (sixRingPort a b i) := by
  have H (j k:Fin 6):sixRingPort a b j≠sixRingCenter a b k :=
    (sixRingCenter_ne_port a b k j).symm
  fin_cases i <;> simp [sixRingTreePotential,sixRingPort_eq_iff,H]
theorem sixRingTreePhase_path_zero (a b:ℤ)(θ:Vertex→Vertex→ℝ)
    (hθ:∀ u v,θ v u= -θ u v)(i:Fin 5):
    sixRingTreePhase a b θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0 := by
  rw [sixRingTreePhase,pairGauge,sixRingTreePotential_center a b θ hθ,
    sixRingTreePotential_center a b θ hθ]
  fin_cases i <;> simp [sixRingPathPotential] <;> ring
theorem sixRingTreePhase_port_zero (a b:ℤ)(θ:Vertex→Vertex→ℝ)
    (hθ:∀ u v,θ v u= -θ u v)(i:Fin 6):
    sixRingTreePhase a b θ (sixRingCenter a b i) (sixRingPort a b i)=0 := by
  rw [sixRingTreePhase,pairGauge,sixRingTreePotential_port,sixRingTreePotential_center a b θ hθ]
  ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidTwoAdjacentBudgetV2 a8216c59c07080946ad9e1581e6b7c7cfd78768a; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidTwoAdjacent

open Astra2.BenzenoidOneInterior

lemma rgap_neg (φ : ℝ) : rgap (-φ)=rgap φ := by simp [rgap]

lemma weighted_square_le (k l A B : ℝ) (hk : 1<k) (hl : (k-1)*(l-1)=1) :
    (A+B)^2≤k*A^2+l*B^2 := by
  have hh : 0≤(k-1)*(k*A^2+l*B^2-(A+B)^2) := by
    calc
      _ = ((k-1)*A-B)^2 + ((k-1)*(l-1)-1)*B^2 := by ring
      _ ≥ 0 := by rw [hl,sub_self,zero_mul,add_zero]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))

lemma rgap_weighted_add (k l u v : ℝ) (hk : 1<k) (hl : 1<l)
    (hrel : (k-1)*(l-1)=1) :
    rgap (u+v)≤k*rgap u+l*rgap v := by
  have h (x : ℝ) : rgap x=2*Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul (x/2)
    have hs := Real.sin_sq_add_cos_sq (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    unfold rgap
    linarith
  rw [h,h,h,show (u+v)/2=u/2+v/2 by ring,Real.sin_add]
  have hw := weighted_square_le k l
      (Real.sin (u/2)*Real.cos (v/2)) (Real.cos (u/2)*Real.sin (v/2)) hk hrel
  have h₁ : (Real.sin (u/2)*Real.cos (v/2))^2≤Real.sin (u/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (v/2)) (sq_nonneg (Real.sin (u/2)))
  have h₂ : (Real.cos (u/2)*Real.sin (v/2))^2≤Real.sin (v/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (u/2)) (sq_nonneg (Real.sin (v/2)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0≤l)
  linarith

noncomputable def centerA (x : ℝ) : ℝ := x/(1+x)
noncomputable def weightK (x : ℝ) : ℝ := max 2 (1+4/(1+x))
noncomputable def weightL (x : ℝ) : ℝ := weightK x/(weightK x-1)

lemma pair_budget_corner (x a l b e : ℝ) (hx : 0<x) (ha : 0≤a) (hl : 0≤l)
    (hl2 : l≤2) (hcorner : l*a*x≤a*x+x^2/4)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2) :
    l*a*(b+e)≤a*x+b*e := by
  let G (u v : ℝ) := a*x-l*a*(u+v)+u*v
  have g00 : 0≤G 0 0 := by unfold G; simp; positivity
  have g10 : 0≤G (x/2) 0 := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g01 : 0≤G 0 (x/2) := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g11 : 0≤G (x/2) (x/2) := by unfold G; nlinarith only [hcorner]
  have hform : (x/2)^2*G b e =
      (x/2-b)*(x/2-e)*G 0 0 + b*(x/2-e)*G (x/2) 0 +
      (x/2-b)*e*G 0 (x/2) + b*e*G (x/2) (x/2) := by unfold G; ring
  have hh : 0≤(x/2)^2*G b e := by
    rw [hform]
    have h₁ := sub_nonneg.mpr hbb
    have h₂ := sub_nonneg.mpr hee
    positivity
  have hg := nonneg_of_mul_nonneg_right hh (by positivity : 0<(x/2)^2)
  unfold G at hg
  linarith

theorem weight_properties (x : ℝ) (hx : 0<x) :
    1<weightK x ∧ 1<weightL x ∧ weightL x≤2 ∧
    (weightK x-1)*(weightL x-1)=1 ∧ centerA x*weightK x≤2 ∧
    weightL x*centerA x*x≤centerA x*x+x^2/4 := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  have hden : 0<1+x := by linarith
  have hk2 : 2≤k := le_max_left _ _
  have hk : 1<k := by linarith
  have hkm : 0<k-1 := by linarith
  have hrel : (k-1)*(l-1)=1 := by
    change (k-1)*(k/(k-1)-1)=1
    field_simp [ne_of_gt hkm] <;> ring
  have hl : 1<l := by
    unfold l weightL
    exact (lt_div_iff₀ hkm).mpr (by linarith)
  have hl2 : l≤2 := by
    unfold l weightL
    exact (div_le_iff₀ hkm).mpr (by linarith)
  have ha0 : 0≤a := div_nonneg hx.le hden.le
  have ha1 : a≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hak : a*k≤2 := by
    by_cases h : 1+4/(1+x)≤2
    · have h' : k=2 := max_eq_left h
      rw [h']; linarith
    · have h' : k=1+4/(1+x) := max_eq_right (le_of_not_ge h)
      rw [h']; unfold a centerA
      -- Clear the positive denominator after combining fractions.
      field_simp [ne_of_gt hden]
      nlinarith only [sq_nonneg (x-1/2)]
  have hc : l*a*x≤a*x+x^2/4 := by
    by_cases h : 3≤x
    · have hk' : k=2 := by
        unfold k weightK
        apply max_eq_left
        have hh : 4/(1+x)≤1 := (div_le_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=2 := by unfold l weightL; rw [show weightK x=2 from hk']; norm_num
      rw [hl']
      have hax : a≤x/4 := by
        unfold a centerA
        apply (div_le_iff₀ hden).mpr
        have hp := mul_nonneg hx.le (sub_nonneg.mpr h)
        nlinarith only [hp]
      have hmul := mul_le_mul_of_nonneg_right hax hx.le
      linarith
    · have hk' : k=1+4/(1+x) := by
        unfold k weightK
        apply max_eq_right
        have hh : 1≤4/(1+x) := (le_div_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=(5+x)/4 := by
        unfold l weightL
        rw [show weightK x=1+4/(1+x) from hk']
        field_simp [ne_of_gt hden]
        ring
      rw [hl']
      unfold a centerA
      field_simp [ne_of_gt hden]
      ring_nf
      linarith
  exact ⟨hk,hl,hl2,hrel,hak,hc⟩

/-- Entire compensation budget with exactly the two negative Fourier pairs.
The balanced rerouting produces the same single-angle coefficients on both
terminal pairs, independent of how much phase difference is reallocated. -/
theorem adjacent_negative_budget (x b e f g φ ψ η ξ : ℝ)
    (hx : 0<x) (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hf : 0≤f) (hg : 0≤g) :
    centerA x*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ + 2*e*f*g*rgap ψ +
      centerA x*x*f*g*rgap (η-ξ) + b*e*f*g*rgap (φ-ψ-η+ξ) := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  let δ := η-ξ
  let ε := φ-ψ-δ
  obtain ⟨hk,hl,hl2,hrel,hak,hcorner⟩ := weight_properties x hx
  have ha : 0≤a := div_nonneg hx.le (by linarith)
  have hl0 : 0<l := by linarith
  have hcapacity := pair_budget_corner x a l b e hx ha hl0.le hl2 hcorner hb hbb he hee
  let h := max 0 (b+e-x/l)
  have hh0 : 0≤h := le_max_left _ _
  have hxl : x/2≤x/l := by
    apply (le_div_iff₀ hl0).mpr
    have hh := mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤x/2)
    linarith
  have hhb : h≤b := max_le hb (by linarith)
  have hhe : h≤e := max_le he (by linarith)
  have hδ : l*(b+e-h)≤x := by
    have hh : b+e-h≤x/l := by have := le_max_right 0 (b+e-x/l); linarith
    have h' := (le_div_iff₀ hl0).mp hh
    simpa [mul_comm] using h'
  have hε : l*a*h≤b*e := by
    by_cases hz : b+e-x/l≤0
    · have hz' : h=0 := max_eq_left hz
      rw [hz',mul_zero]; positivity
    · have hz' : h=b+e-x/l := max_eq_right (le_of_not_ge hz)
      rw [hz']
      have hh : l*a*(b+e-x/l)=l*a*(b+e)-a*x := by
        field_simp [ne_of_gt hl0]
      rw [hh]
      linarith only [hcapacity]
  have haδ : rgap (φ-η+ξ)≤k*rgap φ+l*rgap δ := by
    rw [show φ-η+ξ=φ+(-δ) by unfold δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-δ) hk hl hrel
  have heδ : rgap (ψ+η-ξ)≤k*rgap ψ+l*rgap δ := by
    rw [show ψ+η-ξ=ψ+δ by unfold δ; ring]
    exact rgap_weighted_add k l ψ δ hk hl hrel
  have haε : rgap (φ-η+ξ)≤k*rgap ψ+l*rgap ε := by
    rw [show φ-η+ξ=ψ+ε by unfold ε δ; ring]
    exact rgap_weighted_add k l ψ ε hk hl hrel
  have heε : rgap (ψ+η-ξ)≤k*rgap φ+l*rgap ε := by
    rw [show ψ+η-ξ=φ+(-ε) by unfold ε δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-ε) hk hl hrel
  have ha₁ := mul_le_mul_of_nonneg_left haδ (show 0≤b-h/2 by linarith)
  have he₁ := mul_le_mul_of_nonneg_left heδ (show 0≤e-h/2 by linarith)
  have ha₂ := mul_le_mul_of_nonneg_left haε (show 0≤h/2 by linarith)
  have he₂ := mul_le_mul_of_nonneg_left heε (show 0≤h/2 by linarith)
  have hcombined : b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ) ≤
      k*(b*rgap φ+e*rgap ψ)+l*(b+e-h)*rgap δ+l*h*rgap ε := by
    linarith only [ha₁,he₁,ha₂,he₂]
  have hh := mul_le_mul_of_nonneg_left hcombined (mul_nonneg (mul_nonneg ha hf) hg)
  have hpφ := rgap_nonneg φ
  have hpψ := rgap_nonneg ψ
  have hpδ := rgap_nonneg δ
  have hpε := rgap_nonneg ε
  have hφ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤b*f*g*rgap φ)
  have hψ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤e*f*g*rgap ψ)
  have hδ' := mul_le_mul_of_nonneg_right hδ (by positivity : 0≤a*f*g*rgap δ)
  have hε' := mul_le_mul_of_nonneg_right hε (by positivity : 0≤f*g*rgap ε)
  change a*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ+2*e*f*g*rgap ψ+a*x*f*g*rgap (η-ξ)+b*e*f*g*rgap (φ-ψ-η+ξ)
  rw [show η-ξ=δ from rfl,show φ-ψ-η+ξ=ε by unfold ε δ; ring]
  linarith only [hh,hφ,hψ,hδ',hε']


end Astra2.BenzenoidTwoAdjacent

end
/- Exact own role source BenzenoidTwoAdjacentPhaseCoreOnlyV1 a2bb6899c28258f4b7256ab907ebfa061566cf54; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
lemma phase_im (u : ℝ) : (phase u).im=Real.sin u := by simp [phase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
lemma phase_gap (u : ℝ) : (2:ℂ)-phase u-phase (-u)=((2*rgap u:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.re_ofNat,phase_re,Real.cos_neg,Complex.ofReal_re,rgap]
    ring
  · simp only [Complex.sub_im,Complex.im_ofNat,phase_im,Real.sin_neg,Complex.ofReal_im]
    ring
end Astra2.BenzenoidTwoAdjacent

end
/- Exact own role source BenzenoidGenericExponentRatioV1ExplicitImportsV2 0832b6ad7eefd5243504840cffa499c97eef2404; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidScalarCertificate
open scoped BigOperators

/-- Monomials represented by genuine finite exponent vectors, avoiding
the repeated long factor lists of earlier finite four-core certificates. -/
noncomputable def expMono {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ) : ℝ :=
  ∏ i, v i^(k i)

def expSingle {n : ℕ} (i : Fin n) (d : ℕ) : Fin n→ℕ := fun j=>if j=i then d else 0

lemma expMono_nonneg {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ)
    (h : ∀ i,0≤v i) : 0≤expMono v k :=
  Finset.prod_nonneg (fun i _=>pow_nonneg (h i) _)

lemma expMono_add {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ) :
    expMono v (fun i=>k i+l i)=expMono v k*expMono v l := by
  simp [expMono,pow_add,Finset.prod_mul_distrib]

lemma expMono_single {n : ℕ} (v : Fin n→ℝ) (i : Fin n) (d : ℕ) :
    expMono v (expSingle i d)=v i^d := by
  classical
  unfold expMono expSingle
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji; simp [hji]
  · simp

/-- Replace only the excess donor power at a diagonal by twice its
power at the phase modulus, using the true local m²≤a inequality. -/
def expLowerStep {n : ℕ} (k l : Fin n→ℕ) (a m : Fin n) : Fin n→ℕ :=
  let d := l a-k a
  fun i=>l i-expSingle a d i+expSingle m (2*d) i

lemma expLowerStep_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ) (a m : Fin n)
    (hn : ∀ i,0≤v i) (h : (v m)^2≤v a) :
    expMono v (expLowerStep k l a m)≤expMono v l := by
  let d := l a-k a
  let base : Fin n→ℕ := fun i=>l i-expSingle a d i
  have he : l=(fun i=>base i+expSingle a d i) := by
    funext i
    by_cases hi : i=a
    · subst i
      simp [base,expSingle,d]
    · simp [base,expSingle,hi]
  change expMono v (fun i=>base i+expSingle m (2*d) i)≤_
  calc
    _ = expMono v base*(v m)^(2*d) := by rw [expMono_add,expMono_single]
    _ = expMono v base*((v m)^2)^d := by rw [pow_mul]
    _ ≤ expMono v base*(v a)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h _) (expMono_nonneg v _ hn)
    _ = expMono v l := by rw [he,expMono_add,expMono_single]

def expLowerAll {n : ℕ} (k : Fin n→ℕ) : List (Fin n×Fin n)→(Fin n→ℕ)→Fin n→ℕ
  | [],l=>l
  | p::ps,l=>expLowerAll k ps (expLowerStep k l p.1 p.2)

lemma expLowerAll_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ)
    (R : List (Fin n×Fin n)) (hn : ∀ i,0≤v i)
    (h : ∀ p∈R,(v p.2)^2≤v p.1) :
    expMono v (expLowerAll k R l)≤expMono v l := by
  induction R generalizing l with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact (ih (expLowerStep k l p.1 p.2) (fun q hq=>h q (List.mem_cons_of_mem _ hq))).trans
      (expLowerStep_bound v k l p.1 p.2 hn (h p (by simp)))

/-- Universal exact normalized exponent-ratio certificate. The finite
arithmetic checks are dominance of transformed donor exponents and the
rational product of the unused unit/half factors. No division by a
possibly zero physical variable occurs. -/
theorem expRatio_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ)
    (R : List (Fin n×Fin n)) (cap : Fin n→ℚ)
    (hn : ∀ i,0≤v i) (hR : ∀ p∈R,(v p.2)^2≤v p.1)
    (hdom : ∀ i,expLowerAll k R l i≤k i)
    (hcap : ∀ i,k i-expLowerAll k R l i≠0→v i≤(cap i:ℝ)) :
    expMono v k≤((∏ i,cap i^(k i-expLowerAll k R l i):ℚ):ℝ)*expMono v l := by
  let m := expLowerAll k R l
  let extra : Fin n→ℕ := fun i=>k i-m i
  have hm : expMono v m≤expMono v l := expLowerAll_bound v k l R hn hR
  have he : k=(fun i=>m i+extra i) := by
    funext i
    change k i=m i+(k i-m i)
    exact (Nat.add_sub_of_le (hdom i)).symm
  have hx : expMono v extra≤((∏ i,cap i^(extra i):ℚ):ℝ) := by
    unfold expMono
    push_cast
    apply Finset.prod_le_prod
    · intro i hi; exact pow_nonneg (hn i) _
    · intro i hi
      by_cases h0 : extra i=0
      · simp [h0]
      · exact pow_le_pow_left₀ (hn i) (hcap i h0) _
  change expMono v k≤((∏ i,cap i^(extra i):ℚ):ℝ)*expMono v l
  calc
    _ = expMono v m*expMono v extra := by rw [he,expMono_add]
    _ ≤ expMono v m*((∏ i,cap i^(extra i):ℚ):ℝ) :=
      mul_le_mul_of_nonneg_left hx (expMono_nonneg v m hn)
    _ ≤ expMono v l*((∏ i,cap i^(extra i):ℚ):ℝ) :=
      mul_le_mul_of_nonneg_right hm ((expMono_nonneg v extra hn).trans hx)
    _ = _ := mul_comm _ _

end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidFourAdjacentStarAnglesV1 9432107de73952aa56c09b275e8bb6e9f8c644da; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Weighted angular triangle bound; the exact coefficient is the sum
of positive weights divided by the particular weight. -/
lemma star_gap_two (a b u v : ℝ) (ha : 0<a) (hb : 0<b) :
    rgap (u+v)≤((a+b)/a)*rgap u+((a+b)/b)*rgap v := by
  apply rgap_weighted_add
  · exact (lt_div_iff₀ ha).mpr (by linarith)
  · exact (lt_div_iff₀ hb).mpr (by linarith)
  · field_simp [ha.ne', hb.ne'] <;> ring

/-- Genuine signed three-angle compensation uses the same weighted
Cauchy inequality, not an unweighted replacement. -/
lemma star_gap_three (a b c u v w : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    rgap (u+v+w)≤((a+b+c)/a)*rgap u+((a+b+c)/b)*rgap v+((a+b+c)/c)*rgap w := by
  have H := star_gap_two (a+b) c (u+v) w (by positivity) hc
  have G := star_gap_two a b u v ha hb
  have hp : 0≤(a+b+c)/(a+b) := by positivity
  calc
    _ ≤ _ := H
    _ ≤ ((a+b+c)/(a+b))*(((a+b)/a)*rgap u+((a+b)/b)*rgap v)+((a+b+c)/c)*rgap w :=
      add_le_add (mul_le_mul_of_nonneg_left G hp) le_rfl
    _ = _ := by
      have hab : a+b ≠ 0 := by positivity
      field_simp [ha.ne',hb.ne',hc.ne',hab] <;> ring

/-- Scale a donor with an exact real capacity and nonnegative gap. -/
lemma star_scaled_charge (n p c w z : ℝ) (hn : 0≤n) (hp : 0≤p) (hc : 0≤c)
    (hw : 0≤w) (h : n≤c*p) :
    w*n*rgap z ≤ (w*c)*p*rgap z := by
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) (rgap_nonneg z)
  simpa [mul_assoc] using g

end Astra2.BenzenoidFourAdjacent

end
/- Exact own role source BenzenoidGenericExponentAngleV1 82f283d188e8957a7b2ce03fe43f9f12474567b9; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
open scoped BigOperators

noncomputable def expAngle {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ) : ℝ :=
  ∑ i,(q i:ℝ)*θ i

lemma expAngle_add {n : ℕ} (θ : Fin n→ℝ) (q r : Fin n→ℤ) :
    expAngle θ (fun i=>q i+r i)=expAngle θ q+expAngle θ r := by
  simp [expAngle,Int.cast_add,add_mul,Finset.sum_add_distrib]

lemma expAngle_neg {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ) :
    expAngle θ (fun i=> -q i)= -expAngle θ q := by
  simp [expAngle,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

lemma expAngle_scale_sign {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ)
    (s : ℤ) (hs : s=1 ∨ s= -1) :
    rgap (expAngle θ (fun i=>s*q i))=rgap (expAngle θ q) := by
  rcases hs with rfl|rfl
  · simp
  · simp [expAngle_neg,rgap]

theorem expAngle_gap_two {n : ℕ} (θ : Fin n→ℝ) (q p r : Fin n→ℤ)
    (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (h : ∀ i,q i=s*p i+t*r i) :
    rgap (expAngle θ q)≤2*rgap (expAngle θ p)+2*rgap (expAngle θ r) := by
  have he : q=(fun i=>s*p i+t*r i) := funext h
  rw [he,expAngle_add]
  have H := star_gap_two 1 1 (expAngle θ (fun i=>s*p i)) (expAngle θ (fun i=>t*r i)) (by norm_num) (by norm_num)
  rw [expAngle_scale_sign θ p s hs,expAngle_scale_sign θ r t ht] at H
  norm_num at H
  exact H

theorem expAngle_gap_three {n : ℕ} (θ : Fin n→ℝ) (q p r u : Fin n→ℤ)
    (s t w : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hw : w=1 ∨ w= -1)
    (h : ∀ i,q i=s*p i+t*r i+w*u i) :
    rgap (expAngle θ q)≤3*rgap (expAngle θ p)+3*rgap (expAngle θ r)+3*rgap (expAngle θ u) := by
  have he : q=(fun i=>s*p i+t*r i+w*u i) := funext h
  rw [he,expAngle_add,expAngle_add]
  have H := star_gap_three 1 1 1 (expAngle θ (fun i=>s*p i)) (expAngle θ (fun i=>t*r i)) (expAngle θ (fun i=>w*u i)) (by norm_num) (by norm_num) (by norm_num)
  rw [expAngle_scale_sign θ p s hs,expAngle_scale_sign θ r t ht,expAngle_scale_sign θ u w hw] at H
  norm_num at H
  exact H

end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidFourAdjacentStraightScalarV1 840dfc41c2c5db845c106d5d60f6b5f4398e9583; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Precisely the normalized physical scalar cone for the straight
four-center path. T is unbounded, all other diagonal/mass/gap loads
are in [0,1], distinct endpoint moduli have the half bound, and the
four actual two-port contractions lower-bound both diagonal loads. -/
structure StraightScalarData where
  v : Fin 17 → ℝ
  nonneg : ∀ i,0≤v i
  unitBound : ∀ i, i≠0 → v i≤1
  hs0 : v 3≤1/2
  hs5 : v 14≤1/2
  h0a : (v 3)^2≤v 1
  h0b : (v 3)^2≤v 2
  h2a : (v 7)^2≤v 5
  h2b : (v 7)^2≤v 6
  h3a : (v 10)^2≤v 8
  h3b : (v 10)^2≤v 9
  h5a : (v 14)^2≤v 12
  h5b : (v 14)^2≤v 13

noncomputable def straightProd (v : Fin 17 → ℝ) : List (Fin 17) → ℝ
  | [] => 1
  | i::l => v i*straightProd v l

lemma straightProd_nonneg (d : StraightScalarData) (l : List (Fin 17)) : 0≤ straightProd d.v l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def straightCap (d : StraightScalarData) (i : Fin 17) : ℝ :=
  if i=3 ∨ i=14 then 1/2 else if i=0 then d.v i else 1

lemma straightCap_bound (d : StraightScalarData) (i : Fin 17) : d.v i≤ straightCap d i := by
  by_cases h : i=3 ∨ i=14
  · rw [straightCap,if_pos h]
    rcases h with rfl|rfl
    · exact d.hs0
    · exact d.hs5
  · rw [straightCap,if_neg h]
    split
    · exact le_rfl
    · exact d.unitBound i ‹i≠0›

lemma straightCap_nonneg (d : StraightScalarData) (i : Fin 17) : 0≤ straightCap d i :=
  (d.nonneg i).trans (straightCap_bound d i)

lemma straightProd_cap (d : StraightScalarData) (l : List (Fin 17)) :
    straightProd d.v l≤ straightProd (straightCap d) l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih =>
    exact mul_le_mul (straightCap_bound d i) ih (straightProd_nonneg d l) (straightCap_nonneg d i)

lemma straightProduct_drop (d : StraightScalarData) (l q e : List (Fin 17)) (c : ℝ)
    (h : straightProd d.v l=straightProd d.v q*straightProd d.v e)
    (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((straightProd_cap d e).trans hc) (straightProd_nonneg d q)

/-- Replacing one actual diagonal with the square of its physical
cross modulus preserves a lower bound on the donor monomial. -/
lemma straightProduct_lower_replace (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : straightProd d.v l=d.v a*straightProd d.v c)
    (hk : straightProd d.v k=(d.v m)^2*straightProd d.v c) :
    straightProd d.v k≤ straightProd d.v l := by
  rw [hl,hk]
  exact mul_le_mul_of_nonneg_right h (straightProd_nonneg d c)

/-- Exact weighted AM-GM scalar capacity used by the straight-path
angular certificate; the two donors carry the same physical angle.
It permits different T degrees and the true cross-contraction factors. -/
theorem straightAMGM_capacity (n p q r w : ℝ) (hn : 0≤n) (hp : 0≤p) (hq : 0≤q)
    (hr : 0≤r) (hw : 0<w) (h : n^2≤r*p*q) :
    n≤(w/2)*p+(r/(2*w))*q := by
  let A := (w/2)*p
  let B := (r/(2*w))*q
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  have hAB : 4*A*B=r*p*q := by
    unfold A B
    field_simp [hw.ne'] <;> ring
  have hsq : n^2≤(A+B)^2 := by
    nlinarith only [h,hAB,sq_nonneg (A-B)]
  by_contra hn'
  have hlt : A+B<n := lt_of_not_ge hn'
  have hpos := mul_pos (sub_pos.mpr hlt) (show 0<n+(A+B) by linarith)
  nlinarith only [hsq,hpos]

end Astra2.BenzenoidFourAdjacent

end
/- Exact own role source BenzenoidFourAdjacentStarTermV1 9399b72896de77fe95116998a41ec0f5260e3c36; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Exact normalized variables: X,a0,b0,a1,b1,a2,b2,s0,s1,s2,m0,m1,m2,p0,p1,p2.
p_i are nonnegative PSD gaps. Algebraic relation to a_i b_i-s_i² is
not required for this angular certificate; it is used separately. -/
structure StarScalarData where
  v : Fin 16 → ℝ
  nonneg : ∀ i, 0≤v i
  hs0 : v 7 ≤ 1/2
  hs1 : v 8 ≤ 1/2
  hs2 : v 9 ≤ 1/2
  hm0 : v 10 ≤ 1
  hm1 : v 11 ≤ 1
  hm2 : v 12 ≤ 1

noncomputable def starProd (v : Fin 16 → ℝ) : List (Fin 16) → ℝ
  | [] => 1
  | i::l => v i * starProd v l

lemma starProd_nonneg (d : StarScalarData) (l : List (Fin 16)) : 0≤ starProd d.v l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def starCap (d : StarScalarData) (i : Fin 16) : ℝ :=
  if 7 ≤ i.val ∧ i.val < 10 then 1/2 else if 10 ≤ i.val ∧ i.val < 13 then 1 else d.v i

lemma starCap_bound (d : StarScalarData) (i : Fin 16) : d.v i ≤ starCap d i := by
  fin_cases i <;> norm_num [starCap]
  all_goals first | exact d.hs0 | exact d.hs1 | exact d.hs2 | exact d.hm0 | exact d.hm1 | exact d.hm2

lemma starCap_nonneg (d : StarScalarData) (i : Fin 16) : 0≤ starCap d i :=
  (d.nonneg i).trans (starCap_bound d i)

lemma starProd_cap (d : StarScalarData) (l : List (Fin 16)) :
    starProd d.v l ≤ starProd (starCap d) l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih =>
    exact mul_le_mul (starCap_bound d i) ih (starProd_nonneg d l) (starCap_nonneg d i)

noncomputable def starAngle (θ : Fin 6 → ℝ) : List (Fin 6 × ℤ) → ℝ
  | [] => 0
  | (i,j)::l => (j:ℝ)*θ i + starAngle θ l

noncomputable def starTerm (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : ℝ :=
  starProd d.v l * rgap (starAngle θ q)

lemma starTerm_nonneg (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : 0≤ starTerm d θ l q :=
  mul_nonneg (starProd_nonneg d l) (rgap_nonneg _)

lemma starProduct_drop (d : StarScalarData) (l q e : List (Fin 16)) (c : ℝ)
    (h : starProd d.v l = starProd d.v q * starProd d.v e)
    (hc : starProd (starCap d) e ≤ c) :
    starProd d.v l ≤ c*starProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((starProd_cap d e).trans hc) (starProd_nonneg d q)

end Astra2.BenzenoidFourAdjacent

end
/- Exact own role source BenzenoidFourAdjacentStraightRatioV1 9cf398ec370ba89d02cad810fce365a4d98c175c; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

lemma straightProd_append (v : Fin 17 → ℝ) (l r : List (Fin 17)) :
    straightProd v (l++r)=straightProd v l*straightProd v r := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => simp [straightProd,ih,mul_assoc]

lemma straightProd_perm (v : Fin 17 → ℝ) {l r : List (Fin 17)} (h : l.Perm r) :
    straightProd v l=straightProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [straightProd,ih]
  | swap i j l => simp [straightProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

lemma straightProd_lower_perms (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : l.Perm (a::c)) (hk : k.Perm (m::m::c)) :
    straightProd d.v k≤ straightProd d.v l := by
  apply straightProduct_lower_replace d l k c a m h
  · simpa [straightProd] using straightProd_perm d.v hl
  · calc
      _ = straightProd d.v (m::m::c) := straightProd_perm d.v hk
      _ = _ := by simp [straightProd] <;> ring

lemma straightProd_drop_perm (d : StraightScalarData) (l q e : List (Fin 17))
    (c : ℝ) (h : l.Perm (q++e)) (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  exact straightProduct_drop d l q e c
    ((straightProd_perm _ h).trans (straightProd_append _ _ _)) hc

lemma straightProd_pair_perm (v : Fin 17 → ℝ) (p q r : List (Fin 17))
    (h : (p++q).Perm r) :
    straightProd v p*straightProd v q=straightProd v r := by
  rw [←straightProd_append,straightProd_perm _ h]

noncomputable def straightTerm (d : StraightScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 17)) (q : List (Fin 6 × ℤ)) : ℝ :=
  straightProd d.v l*rgap (starAngle θ q)

lemma straightTerm_nonneg (d : StraightScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 17)) (q : List (Fin 6 × ℤ)) : 0≤ straightTerm d θ l q :=
  mul_nonneg (straightProd_nonneg d l) (rgap_nonneg _)

lemma straight_scaled_AMGM_charge (n p q r u w z : ℝ)
    (hn : 0≤n) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (hu : 0<u) (hw : 0≤w)
    (h : n^2≤r*p*q) :
    w*n*rgap z≤(w*(u/2))*p*rgap z+(w*(r/(2*u)))*q*rgap z := by
  calc
    _ ≤ w*((u/2)*p+(r/(2*u))*q)*rgap z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (straightAMGM_capacity n p q r u hn hp hq hr hu h) hw)
        (rgap_nonneg z)
    _ = _ := by ring
end Astra2.BenzenoidFourAdjacent

end
/- Exact own role source BenzenoidGenericExponentPaymentV1ExplicitImportsV2 ed949fa7525815e96caebd6dcd02a35fea30dafc; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
open scoped BigOperators

structure ExpTerm (n m : ℕ) where
  power : Fin n→ℕ
  phase : Fin m→ℤ

noncomputable def expTermValue {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpTerm n m) : ℝ := expMono v p.power*rgap (expAngle θ p.phase)

lemma expTermValue_nonneg {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (hn : ∀ i,0≤v i) (p : ExpTerm n m) : 0≤expTermValue v θ p :=
  mul_nonneg (expMono_nonneg v _ hn) (rgap_nonneg _)

lemma expMono_double {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ) :
    expMono v (fun i=>2*k i)=(expMono v k)^2 := by
  have he : (fun i=>2*k i)=(fun i=>k i+k i) := by
    funext i; omega
  rw [he,expMono_add,pow_two]

/-- The rational limits apply to all bounded coordinates; one explicitly
unbounded coordinate (the physical imaginary spectral parameter) can
never have an unpaid residual exponent. -/
structure ExpCone (n : ℕ) where
  v : Fin n→ℝ
  lower : List (Fin n×Fin n)
  cap : Fin n→ℚ
  unbounded : Fin n
  nonnegative : ∀ i,0≤v i
  lower_valid : ∀ p∈lower,(v p.2)^2≤v p.1
  cap_valid : ∀ i,i≠unbounded→v i≤(cap i:ℝ)

def expRatioValid {n : ℕ} (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n)
    (k l : Fin n→ℕ) (r : ℚ) : Prop :=
  (∀ i,expLowerAll k R l i≤k i) ∧ k u=expLowerAll k R l u ∧
  (∏ i,c i^(k i-expLowerAll k R l i))≤r

instance {n : ℕ} (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n)
    (k l : Fin n→ℕ) (r : ℚ) : Decidable (expRatioValid R c u k l r) := by
  unfold expRatioValid
  infer_instance

lemma expRatioValid_bound {n : ℕ} (d : ExpCone n) (k l : Fin n→ℕ) (r : ℚ)
    (h : expRatioValid d.lower d.cap d.unbounded k l r) :
    expMono d.v k≤(r:ℝ)*expMono d.v l := by
  rcases h with ⟨hd,hu,hc⟩
  apply (expRatio_bound d.v k l d.lower d.cap d.nonnegative d.lower_valid hd ?_).trans
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (expMono_nonneg d.v _ d.nonnegative)
  · intro i hi
    apply d.cap_valid i
    intro he; subst i
    exact hi (by rw [hu,Nat.sub_self])

lemma expDirectPayment {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (k : Fin n→ℕ) (p : ExpTerm n m) (r w : ℚ)
    (hw : 0≤w) (h : expRatioValid d.lower d.cap d.unbounded k p.power r) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ p.phase)≤
      ((w*r:ℚ):ℝ)*expTermValue d.v θ p := by
  have H := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (expRatioValid_bound d k p.power r h) (show (0:ℝ)≤(w:ℝ) by exact_mod_cast hw))
    (rgap_nonneg (expAngle θ p.phase))
  push_cast
  unfold expTermValue
  calc
    _ ≤ _ := H
    _ = _ := by ring

lemma expAMGMPayment {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (k : Fin n→ℕ) (p q : ExpTerm n m) (r u w : ℚ)
    (hr : 0≤r) (hu : 0<u) (hw : 0≤w)
    (h : expRatioValid d.lower d.cap d.unbounded (fun i=>2*k i) (fun i=>p.power i+q.power i) r)
    (hphase : q.phase=p.phase) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ p.phase)≤
      ((w*(u/2):ℚ):ℝ)*expTermValue d.v θ p+
      ((w*(r/(2*u)):ℚ):ℝ)*expTermValue d.v θ q := by
  have H := expRatioValid_bound d (fun i=>2*k i) (fun i=>p.power i+q.power i) r h
  rw [expMono_double,expMono_add] at H
  have G := straight_scaled_AMGM_charge (expMono d.v k) (expMono d.v p.power) (expMono d.v q.power)
    (r:ℝ) (u:ℝ) (w:ℝ) (expAngle θ p.phase)
    (expMono_nonneg d.v _ d.nonnegative) (expMono_nonneg d.v _ d.nonnegative)
    (expMono_nonneg d.v _ d.nonnegative) (by exact_mod_cast hr) (by exact_mod_cast hu)
    (by exact_mod_cast hw) (by simpa [mul_assoc] using H)
  unfold expTermValue
  rw [hphase]
  push_cast
  calc
    _ ≤ _ := G
    _ = _ := by ring

end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidGenericExponentChargeV1ExplicitImportsV2 d60e638666cd364c132914cc9847c927668c3299; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent

/-- Finite receipts name either one donor or two literal AMGM donors. -/
inductive ExpRep where
  | direct (i : ℕ) (ratio : ℚ)
  | amgm (i j : ℕ) (ratio scale : ℚ)
  deriving DecidableEq

def expRepPhase {n m : ℕ} (p : ℕ→ExpTerm n m) (r : ExpRep) : Fin m→ℤ :=
  match r with
  | .direct i _ => (p i).phase
  | .amgm i _ _ _ => (p i).phase

def expRepValid {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : Fin n→ℕ)
    (r : ExpRep) : Prop :=
  match r with
  | .direct i a => 0≤a ∧ expRatioValid R c u k (p i).power a
  | .amgm i j a b => 0≤a ∧ 0<b ∧ (∀ t,(p j).phase t=(p i).phase t) ∧
    expRatioValid R c u (fun t=>2*k t) (fun t=>(p i).power t+(p j).power t) a

instance {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : Fin n→ℕ)
    (r : ExpRep) : Decidable (expRepValid p R c u k r) := by
  cases r <;> unfold expRepValid <;> infer_instance

abbrev ExpCosts := List (ℕ×ℚ)

def expRepCosts (w : ℚ) (r : ExpRep) : ExpCosts :=
  match r with
  | .direct i a => [(i,w*a)]
  | .amgm i j a b => [(i,w*(b/2)),(j,w*(a/(2*b)))]

noncomputable def expCostsValue (v : ℕ→ℝ) (r : ExpCosts) : ℝ :=
  (r.map (fun p=>(p.2:ℝ)*v p.1)).sum

lemma expCostsValue_nil (v : ℕ→ℝ) : expCostsValue v []=0 := rfl
lemma expCostsValue_cons (v : ℕ→ℝ) (p : ℕ×ℚ) (r : ExpCosts) :
    expCostsValue v (p::r)=(p.2:ℝ)*v p.1+expCostsValue v r := rfl
lemma expCostsValue_append (v : ℕ→ℝ) (p r : ExpCosts) :
    expCostsValue v (p++r)=expCostsValue v p+expCostsValue v r := by
  simp [expCostsValue]

lemma expCostsValue_nonneg (v : ℕ→ℝ) (r : ExpCosts) (hv : ∀ i,0≤v i)
    (hr : ∀ p∈r,0≤p.2) : 0≤expCostsValue v r := by
  induction r with
  | nil => simp [expCostsValue]
  | cons p r ih =>
    rw [expCostsValue_cons]
    exact add_nonneg (mul_nonneg (by exact_mod_cast hr p (by simp)) (hv p.1))
      (ih (fun q hq=>hr q (List.mem_cons_of_mem _ hq)))

theorem expRepValid_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : Fin n→ℕ) (r : ExpRep) (w : ℚ)
    (hw : 0≤w) (h : expRepValid p d.lower d.cap d.unbounded k r) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ (expRepPhase p r))≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (expRepCosts w r) := by
  cases r with
  | direct i a =>
    rcases h with ⟨ha,h⟩
    simpa [expRepPhase,expRepCosts,expCostsValue] using expDirectPayment d θ k (p i) a w hw h
  | amgm i j a b =>
    rcases h with ⟨ha,hb,hp,h⟩
    simpa [expRepPhase,expRepCosts,expCostsValue] using
      expAMGMPayment d θ k (p i) (p j) a b w ha hb hw h (funext hp)

inductive ExpCharge where
  | two (amount : ℚ) (s t : ℤ) (p q : ExpRep)
  | three (amount : ℚ) (s t u : ℤ) (p q r : ExpRep)
  deriving DecidableEq

def expChargeAmount : ExpCharge→ℚ
  | .two a _ _ _ _=>a
  | .three a _ _ _ _ _ _=>a

def expChargeCosts : ExpCharge→ExpCosts
  | .two a _ _ p q=>expRepCosts (2*a) p++expRepCosts (2*a) q
  | .three a _ _ _ p q r=>expRepCosts (3*a) p++expRepCosts (3*a) q++expRepCosts (3*a) r

def expChargeValid {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : ExpTerm n m) :
    ExpCharge→Prop
  | .two a s t x y=>0≤a ∧ (s=1∨s= -1) ∧ (t=1∨t= -1) ∧
     (∀ i,k.phase i=s*expRepPhase p x i+t*expRepPhase p y i) ∧
     expRepValid p R c u k.power x ∧ expRepValid p R c u k.power y
  | .three a s t z x y w=>0≤a ∧ (s=1∨s= -1) ∧ (t=1∨t= -1) ∧ (z=1∨z= -1) ∧
     (∀ i,k.phase i=s*expRepPhase p x i+t*expRepPhase p y i+z*expRepPhase p w i) ∧
     expRepValid p R c u k.power x ∧ expRepValid p R c u k.power y ∧
     expRepValid p R c u k.power w

instance {n m : ℕ} (p : ℕ→ExpTerm n m) (R : List (Fin n×Fin n))
    (c : Fin n→ℚ) (u : Fin n) (k : ExpTerm n m) (a : ExpCharge) :
    Decidable (expChargeValid p R c u k a) := by
  cases a <;> unfold expChargeValid <;> infer_instance

theorem expChargeValid_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : ExpTerm n m) (a : ExpCharge)
    (h : expChargeValid p d.lower d.cap d.unbounded k a) :
    (expChargeAmount a:ℝ)*expTermValue d.v θ k≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (expChargeCosts a) := by
  cases a with
  | two a s t x y =>
    rcases h with ⟨ha,hs,ht,hphase,hx,hy⟩
    have H := expAngle_gap_two θ k.phase (expRepPhase p x) (expRepPhase p y) s t hs ht hphase
    have ha0 : (0:ℝ)≤a := by exact_mod_cast ha
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg ha0 (expMono_nonneg d.v k.power d.nonnegative))
    have Gx := expRepValid_sound d θ p k.power x (2*a) (by positivity) hx
    have Gy := expRepValid_sound d θ p k.power y (2*a) (by positivity) hy
    simp only [expChargeAmount,expChargeCosts,expCostsValue_append]
    change (a:ℝ)*(expMono d.v k.power*rgap (expAngle θ k.phase))≤_
    push_cast at Gx Gy
    nlinarith only [H',Gx,Gy]
  | three a s t z x y w =>
    rcases h with ⟨ha,hs,ht,hz,hphase,hx,hy,hw⟩
    have H := expAngle_gap_three θ k.phase (expRepPhase p x) (expRepPhase p y) (expRepPhase p w) s t z hs ht hz hphase
    have ha0 : (0:ℝ)≤a := by exact_mod_cast ha
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg ha0 (expMono_nonneg d.v k.power d.nonnegative))
    have Gx := expRepValid_sound d θ p k.power x (3*a) (by positivity) hx
    have Gy := expRepValid_sound d θ p k.power y (3*a) (by positivity) hy
    have Gw := expRepValid_sound d θ p k.power w (3*a) (by positivity) hw
    simp only [expChargeAmount,expChargeCosts,expCostsValue_append]
    change (a:ℝ)*(expMono d.v k.power*rgap (expAngle θ k.phase))≤_
    push_cast at Gx Gy Gw
    nlinarith only [H',Gx,Gy,Gw]

end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidGenericExponentBudgetV1ExplicitImportsV2 2fbe59eaf3254b47059e2d2a6158ddaf62856f5b; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior

/-- Each physical debt is paid by a literal list of angular charges. -/
theorem expCharges_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : ExpTerm n m) (a : List ExpCharge)
    (h : ∀ x∈a,expChargeValid p d.lower d.cap d.unbounded k x) :
    (((a.map expChargeAmount).sum:ℚ):ℝ)*expTermValue d.v θ k≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (a.flatMap expChargeCosts) := by
  induction a with
  | nil => simp [expCostsValue]
  | cons x a ih =>
    have H := expChargeValid_sound d θ p k x (h x (by simp))
    have G := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,expCostsValue_append,Rat.cast_add]
    rw [add_mul]
    exact add_le_add H G

structure ExpDebt where
  index : ℕ
  charges : List ExpCharge

def expDebtAmount (a : ExpDebt) : ℚ := (a.charges.map expChargeAmount).sum
def expDebtCosts (a : ExpDebt) : ExpCosts := a.charges.flatMap expChargeCosts

/-- Independent debt pages may be joined without repeating any scalar
ratio or angle check. -/
theorem expDebtBook_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p k : ℕ→ExpTerm n m) (a : List ExpDebt)
    (h : ∀ e∈a,∀ x∈e.charges,expChargeValid p d.lower d.cap d.unbounded (k e.index) x) :
    expCostsValue (fun i=>expTermValue d.v θ (k i)) (a.map (fun e=>(e.index,expDebtAmount e)))≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (a.flatMap expDebtCosts) := by
  induction a with
  | nil => simp [expCostsValue]
  | cons e a ih =>
    simp only [List.map_cons,List.flatMap_cons,expCostsValue_cons,expCostsValue_append]
    exact add_le_add (expCharges_sound d θ p (k e.index) e.charges (h e (by simp)))
      (ih (fun f hf=>h f (List.mem_cons_of_mem _ hf)))

lemma expCostsValue_perm (v : ℕ→ℝ) {a b : ExpCosts} (h : a.Perm b) :
    expCostsValue v a=expCostsValue v b := by
  unfold expCostsValue
  exact (h.map _).sum_eq

/-- Collapse adjacent payments at the same actual donor, exactly over ℚ. -/
def expCostsCollapseAux (p : ℕ×ℚ) : ExpCosts→ExpCosts
  | []=>[p]
  | q::qs=>if p.1=q.1 then expCostsCollapseAux (p.1,p.2+q.2) qs
    else p::expCostsCollapseAux q qs

def expCostsCollapse : ExpCosts→ExpCosts
  | []=>[]
  | p::ps=>expCostsCollapseAux p ps

lemma expCostsCollapseAux_sound (v : ℕ→ℝ) (p : ℕ×ℚ) (a : ExpCosts) :
    expCostsValue v (expCostsCollapseAux p a)=expCostsValue v (p::a) := by
  induction a generalizing p with
  | nil => rfl
  | cons q a ih =>
    unfold expCostsCollapseAux
    by_cases h : p.1=q.1
    · rw [if_pos h,ih]
      simp only [expCostsValue_cons,Prod.fst,Prod.snd,Rat.cast_add,h]
      ring
    · rw [if_neg h,expCostsValue_cons,ih]
      rfl

lemma expCostsCollapse_sound (v : ℕ→ℝ) (a : ExpCosts) :
    expCostsValue v (expCostsCollapse a)=expCostsValue v a := by
  cases a with
  | nil => rfl
  | cons p a => exact expCostsCollapseAux_sound v p a

def expCostsSortedCompact (a : ExpCosts) : ExpCosts :=
  expCostsCollapse (a.mergeSort (fun p q=>p.1≤q.1))

lemma expCostsSortedCompact_sound (v : ℕ→ℝ) (a : ExpCosts) :
    expCostsValue v (expCostsSortedCompact a)=expCostsValue v a := by
  rw [expCostsSortedCompact,expCostsCollapse_sound]
  exact expCostsValue_perm v (List.mergeSort_perm _ _)

/-- Equality of an exact compact payment book plus nonnegative unused
capacity with the original coefficient list verifies no donor overspent. -/
theorem expCostsBudget_sound (v : ℕ→ℝ) (pay spare capacity : ExpCosts)
    (hv : ∀ i,0≤v i) (hs : ∀ p∈spare,0≤p.2)
    (h : expCostsSortedCompact (pay++spare)=capacity) :
    expCostsValue v pay≤expCostsValue v capacity := by
  have H := expCostsSortedCompact_sound v (pay++spare)
  rw [h,expCostsValue_append] at H
  rw [H]
  exact le_add_of_nonneg_right (expCostsValue_nonneg v spare hv hs)

end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidGenericExponentPolynomialKeyGaussianCoreOnlyV1ExplicitImportsV2 2ef56a68f4b6b1b9a41eb053370abafdf3b7447e; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

lemma ExpTerm.ext {n m : ℕ} {a b : ExpTerm n m}
    (hp : ∀ i,a.power i=b.power i) (hq : ∀ i,a.phase i=b.phase i) : a=b := by
  cases a; cases b
  congr
  · exact funext hp
  · exact funext hq

instance {n m : ℕ} : DecidableEq (ExpTerm n m) := fun a b =>
  if h : (∀ i,a.power i=b.power i)∧(∀ i,a.phase i=b.phase i) then
    isTrue (ExpTerm.ext h.1 h.2)
  else isFalse (fun e=>h (by subst b; exact ⟨fun _=>rfl,fun _=>rfl⟩))

def expKeyZero (n m : ℕ) : ExpTerm n m := ⟨fun _=>0,fun _=>0⟩
def expKeyAdd {n m : ℕ} (a b : ExpTerm n m) : ExpTerm n m :=
  ⟨fun i=>a.power i+b.power i,fun i=>a.phase i+b.phase i⟩

/-- Gaussian integer coefficients track the physical imaginary diagonal/bond
factors exactly, without assuming the real determinant property. -/
structure ExpGaussian where
  re : ℤ
  im : ℤ
  deriving DecidableEq

def expGAdd (a b : ExpGaussian) : ExpGaussian := ⟨a.re+b.re,a.im+b.im⟩
def expGMul (a b : ExpGaussian) : ExpGaussian :=
  ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def expGScale (a : ℤ) (b : ExpGaussian) : ExpGaussian := ⟨a*b.re,a*b.im⟩
def expGZero : ExpGaussian := ⟨0,0⟩

noncomputable def expGEval (a : ExpGaussian) : ℂ := (a.re:ℂ)+(a.im:ℂ)*Complex.I

lemma expGAdd_eval (a b : ExpGaussian) : expGEval (expGAdd a b)=expGEval a+expGEval b := by
  simp [expGEval,expGAdd]; ring
lemma expGMul_eval (a b : ExpGaussian) : expGEval (expGMul a b)=expGEval a*expGEval b := by
  simp [expGEval,expGMul]
  ring_nf
  rw [Complex.I_sq]
  ring
lemma expGScale_eval (a : ℤ) (b : ExpGaussian) : expGEval (expGScale a b)=(a:ℂ)*expGEval b := by
  simp [expGEval,expGScale]; ring


end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidGenericExponentPolynomialRawTermCoreOnlyV1ExplicitImportsV2 0529248621030c38db13fe57cd2b3fbc50af818a; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

structure ExpRawTerm (n m : ℕ) where
  coeff : ExpGaussian
  key : ExpTerm n m
  deriving DecidableEq

def expRawOne (n m : ℕ) : ExpRawTerm n m := ⟨⟨1,0⟩,expKeyZero n m⟩
def expRawMul {n m : ℕ} (a b : ExpRawTerm n m) : ExpRawTerm n m :=
  ⟨expGMul a.coeff b.coeff,expKeyAdd a.key b.key⟩
def expRawScale {n m : ℕ} (c : ℤ) (a : ExpRawTerm n m) : ExpRawTerm n m :=
  ⟨expGScale c a.coeff,a.key⟩

noncomputable def expRawEval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawTerm n m) : ℂ :=
  expGEval a.coeff*((expMono v a.key.power:ℝ):ℂ)*phase (expAngle θ a.key.phase)

lemma expRawOne_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) :
    expRawEval v θ (expRawOne n m)=1 := by
  simp [expRawEval,expRawOne,expGEval,expKeyZero,expMono,expAngle,phase_zero]

lemma expRawMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawTerm n m) :
    expRawEval v θ (expRawMul a b)=expRawEval v θ a*expRawEval v θ b := by
  simp only [expRawEval,expRawMul,expKeyAdd,expGMul_eval,expMono_add,expAngle_add,phase_add]
  push_cast
  ring

lemma expRawScale_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (c : ℤ) (a : ExpRawTerm n m) :
    expRawEval v θ (expRawScale c a)=(c:ℂ)*expRawEval v θ a := by
  simp only [expRawEval,expRawScale,expGScale_eval]
  ring


end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidGenericExponentPolynomialRawPolyCoreOnlyV1ExplicitImportsV2 3fe6cf7ba356a0d2d16901113ee2390f9c71df00; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

abbrev ExpRawPoly (n m : ℕ) := List (ExpRawTerm n m)

noncomputable def expRawSum {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawPoly n m) : ℂ := (a.map (expRawEval v θ)).sum

lemma expRawSum_append {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawPoly n m) :
    expRawSum v θ (a++b)=expRawSum v θ a+expRawSum v θ b := by simp [expRawSum]

lemma expRawSum_perm {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) {a b : ExpRawPoly n m}
    (h : a.Perm b) : expRawSum v θ a=expRawSum v θ b := (h.map _).sum_eq

def expRawPolyMul {n m : ℕ} (a b : ExpRawPoly n m) : ExpRawPoly n m :=
  a.flatMap fun p=>b.map (expRawMul p)

lemma expRawSum_map_mul {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawTerm n m) (b : ExpRawPoly n m) :
    expRawSum v θ (b.map (expRawMul a))=expRawEval v θ a*expRawSum v θ b := by
  induction b with
  | nil => simp [expRawSum]
  | cons p b ih =>
    change expRawEval v θ (expRawMul a p)+expRawSum v θ (b.map (expRawMul a))=
      expRawEval v θ a*(expRawEval v θ p+expRawSum v θ b)
    rw [expRawMul_eval,ih,mul_add]

lemma expRawPolyMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawPoly n m) :
    expRawSum v θ (expRawPolyMul a b)=expRawSum v θ a*expRawSum v θ b := by
  induction a with
  | nil => simp [expRawPolyMul,expRawSum]
  | cons p a ih =>
    change expRawSum v θ (b.map (expRawMul p)++expRawPolyMul a b)=_
    rw [expRawSum_append,expRawSum_map_mul,ih]
    simp [expRawSum,add_mul]

lemma expRawPolyScale_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (c : ℤ) (a : ExpRawPoly n m) :
    expRawSum v θ (a.map (expRawScale c))=(c:ℂ)*expRawSum v θ a := by
  induction a with
  | nil => simp [expRawSum]
  | cons p a ih =>
    change expRawEval v θ (expRawScale c p)+expRawSum v θ (a.map (expRawScale c))=
      (c:ℂ)*(expRawEval v θ p+expRawSum v θ a)
    rw [expRawScale_eval,ih,mul_add]

lemma expRawSum_flatten {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : List (ExpRawPoly n m)) :
    expRawSum v θ a.flatten=(a.map (expRawSum v θ)).sum := by
  induction a with
  | nil => rfl
  | cons p a ih => simp [List.flatten_cons,expRawSum_append,ih]


end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidFourAdjacentStarPolynomialBaseV1PhaseCoreOnlyV1 3d25e537ba0149fdc610dd1a2248f5729c1cb677; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

lemma starProd_append (v : Fin 16 → ℝ) (l r : List (Fin 16)) :
    starProd v (l++r)=starProd v l*starProd v r := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => simp [starProd,ih,mul_assoc]

lemma starProd_perm (v : Fin 16 → ℝ) {l r : List (Fin 16)} (h : l.Perm r) :
    starProd v l=starProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starProd,ih]
  | swap i j l => simp [starProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starPhaseCoeff (r : List (Fin 6 × ℤ)) (i : Fin 6) : ℤ :=
  ((r.filter fun p => p.1=i).map Prod.snd).sum

lemma starPhaseCoeff_append (l r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (l++r) i=starPhaseCoeff l i+starPhaseCoeff r i := by
  simp [starPhaseCoeff,List.filter_append,List.map_append,List.sum_append]

/-- Relation between literal signed angular words and their canonical
integer coefficient vector, useful as an independently checked
certificate normalization. -/
lemma starAngle_coeff_sum (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ r = ∑ i, (starPhaseCoeff r i:ℝ)*θ i := by
  induction r with
  | nil => simp [starAngle,starPhaseCoeff]
  | cons h r ih =>
    rcases h with ⟨j,k⟩
    have H (i : Fin 6) : starPhaseCoeff ((j,k)::r) i =
        (if j=i then k else 0)+starPhaseCoeff r i := by
      by_cases e : j=i <;> simp [starPhaseCoeff,e]
    rw [starAngle,ih]
    simp_rw [H,Int.cast_add,add_mul,Finset.sum_add_distrib]
    simp [Int.cast_ite,ite_mul,Finset.sum_ite_eq',eq_comm]

def starPhaseNorm (r : List (Fin 6 × ℤ)) : List (Fin 6 × ℤ) :=
  [(0,starPhaseCoeff r 0),(1,starPhaseCoeff r 1),(2,starPhaseCoeff r 2),
    (3,starPhaseCoeff r 3),(4,starPhaseCoeff r 4),(5,starPhaseCoeff r 5)]

lemma starPhaseNorm_coeff (r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (starPhaseNorm r) i=starPhaseCoeff r i := by
  fin_cases i <;> simp [starPhaseCoeff,starPhaseNorm]

lemma starAngle_norm (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ (starPhaseNorm r)=starAngle θ r := by
  rw [starAngle_coeff_sum,starAngle_coeff_sum]
  simp only [starPhaseNorm_coeff]

lemma starAngle_append (θ : Fin 6 → ℝ) (l r : List (Fin 6 × ℤ)) :
    starAngle θ (l++r)=starAngle θ l+starAngle θ r := by
  induction l with
  | nil => simp [starAngle]
  | cons h l ih =>
    rcases h with ⟨i,j⟩
    simp [starAngle,ih,add_assoc]

structure StarRawKey where
  scalar : List (Fin 16)
  angle : List (Fin 6 × ℤ)
  deriving DecidableEq

def starRawKeyCompare (a b : StarRawKey) : Ordering :=
  match compare a.scalar b.scalar with
  | .eq => compare (a.angle.map Prod.snd) (b.angle.map Prod.snd)
  | o => o

structure StarRawTerm where
  coeff : ℤ
  key : StarRawKey
  deriving DecidableEq

def starRawNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨t.key.scalar.mergeSort (fun a b => decide (a ≤ b)),starPhaseNorm t.key.angle⟩⟩

noncomputable def starRawEval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) : ℂ :=
  (t.coeff:ℂ)*((starProd v t.key.scalar:ℝ):ℂ)*phase (starAngle θ t.key.angle)

lemma starRawNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawNorm t)=starRawEval v θ t := by
  unfold starRawEval starRawNorm
  dsimp only
  rw [starProd_perm v (List.mergeSort_perm _ _),starAngle_norm]

def starRawMul (p q : StarRawTerm) : StarRawTerm :=
  ⟨p.coeff*q.coeff,⟨p.key.scalar++q.key.scalar,p.key.angle++q.key.angle⟩⟩

lemma starRawMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p q : StarRawTerm) :
    starRawEval v θ (starRawMul p q)=starRawEval v θ p*starRawEval v θ q := by
  unfold starRawEval starRawMul
  dsimp only
  rw [starProd_append,starAngle_append,phase_add]
  push_cast
  ring

end Astra2.BenzenoidFourAdjacent

end
/- Exact own role source BenzenoidFourAdjacentStarPolynomialSumV1PhaseCoreOnlyV1 bbc3928be0064d71298773bfc27743a20c59264f; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

noncomputable def starRawSum (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : List StarRawTerm → ℂ
  | [] => 0
  | a::r => starRawEval v θ a + starRawSum v θ r

lemma starRawSum_append (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (l r : List StarRawTerm) :
    starRawSum v θ (l++r)=starRawSum v θ l+starRawSum v θ r := by
  induction l with
  | nil => simp [starRawSum]
  | cons a l ih => simp [starRawSum,ih,add_assoc]

lemma starRawSum_perm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) {l r : List StarRawTerm}
    (h : l.Perm r) : starRawSum v θ l=starRawSum v θ r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starRawSum,ih]
  | swap i j l => simp [starRawSum]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starRawPolyMul (p q : List StarRawTerm) : List StarRawTerm :=
  p.flatMap fun a => q.map (starRawMul a)

lemma starRawSum_map_mul (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (a : StarRawTerm) (q : List StarRawTerm) :
    starRawSum v θ (q.map (starRawMul a))=starRawEval v θ a*starRawSum v θ q := by
  induction q with
  | nil => simp [starRawSum]
  | cons b q ih =>
    simp [starRawSum,starRawMul_eval,ih,mul_add]

lemma starRawPolyMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p q : List StarRawTerm) :
    starRawSum v θ (starRawPolyMul p q)=starRawSum v θ p*starRawSum v θ q := by
  induction p with
  | nil => simp [starRawPolyMul,starRawSum]
  | cons a p ih =>
    change starRawSum v θ (q.map (starRawMul a) ++ starRawPolyMul p q) = _
    rw [starRawSum_append,starRawSum_map_mul,ih,starRawSum,add_mul]

lemma starRawSum_map_norm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (p.map starRawNorm)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starRawNorm_eval,ih]

/-- Add adjacent equal normalized keys, after exact finite sorting. -/
def starRawCollect : List StarRawTerm → List StarRawTerm
  | [] => []
  | a::r =>
    match starRawCollect r with
    | [] => [a]
    | b::q =>
      if a.key=b.key then ⟨a.coeff+b.coeff,a.key⟩::q else a::b::q

lemma starRawEval_join (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (a b : StarRawTerm)
    (h : a.key=b.key) :
    starRawEval v θ ⟨a.coeff+b.coeff,a.key⟩=starRawEval v θ a+starRawEval v θ b := by
  unfold starRawEval
  dsimp only
  rw [←h]
  push_cast
  ring

lemma starRawCollect_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (starRawCollect p)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [starRawSum,←ih]
    simp only [starRawCollect]
    cases hp : starRawCollect p with
    | nil => simp [starRawSum]
    | cons b q =>
      by_cases h : a.key=b.key
      · simp only [if_pos h,starRawSum]
        rw [starRawEval_join v θ a b h,add_assoc]
      · simp [h,starRawSum]

lemma starRawSum_filter_nonzero (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (p.filter fun a => a.coeff≠0)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have I : starRawSum v θ (p.filter fun a => !decide (a.coeff=0))=starRawSum v θ p := by
      simpa only [decide_not] using ih
    by_cases h : a.coeff=0
    · simp [h,starRawSum,I,starRawEval]
    · simp [h,starRawSum,I]

def starRawNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect ((p.map starRawNorm).mergeSort fun a b => starRawKeyCompare a.key b.key != .gt)).filter
    (fun a => a.coeff≠0)

/-- Verified normalization of actual polynomial certificates; it is a
real algebraic theorem and the finite equality is checked separately
by kernel reduction. -/
theorem starRawNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (starRawNormalize p)=starRawSum v θ p := by
  unfold starRawNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (List.mergeSort_perm _ _),starRawSum_map_norm]

end Astra2.BenzenoidFourAdjacent

end
/- Exact own role source BenzenoidFourAdjacentStarTransparentSortV1PhaseCoreOnlyV1 78b602a91d37eef39f1d722f52ac44d9d1828bb8; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidFourAdjacent

/-- Structurally recursive merge with explicit fuel, preserving every
term even if fuel is exhausted. This uses transparent kernel recursion
rather than the library's optimized well-founded sort. -/
def starMergeFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α → List α
  | 0,l,r => l++r
  | _+1,[],r => r
  | _+1,l,[] => l
  | n+1,a::l,b::r =>
    if cmp a b then a::starMergeFuel cmp n l (b::r)
    else b::starMergeFuel cmp n (a::l) r

lemma starMergeFuel_perm {α : Type*} (cmp : α → α → Bool) (n : ℕ) (l r : List α) :
    (starMergeFuel cmp n l r).Perm (l++r) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => simp [starMergeFuel]
    | cons a l =>
      cases r with
      | nil => simp [starMergeFuel]
      | cons b r =>
        by_cases h : cmp a b
        · simp only [starMergeFuel,h,if_pos,List.cons_append]
          exact (ih l (b::r)).cons a
        · simp only [starMergeFuel,h,if_neg,List.cons_append]
          exact ((ih (a::l) r).cons b).trans List.perm_middle.symm

def starSortFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α
  | 0,l => l
  | n+1,l =>
    if l.length≤1 then l
    else starMergeFuel cmp l.length (starSortFuel cmp n (l.take (l.length/2)))
      (starSortFuel cmp n (l.drop (l.length/2)))

lemma starSortFuel_perm {α : Type*} (cmp : α → α → Bool) (n : ℕ) (l : List α) :
    (starSortFuel cmp n l).Perm l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    by_cases h : l.length≤1
    · simp [starSortFuel,h]
    · rw [starSortFuel,if_neg h]
      exact (starMergeFuel_perm cmp _ _ _).trans (((ih _).append (ih _)).trans (by rw [List.take_append_drop]))

/-- Transparent scalar word and signed-key sorting. The proof of
preserved evaluation requires permutation only, not a completeness
claim for unbounded list normalization. -/
def starRawTransparentNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨starSortFuel (fun a b=>decide (a≤b)) t.key.scalar.length t.key.scalar,
    starPhaseNorm t.key.angle⟩⟩

lemma starRawTransparentNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawTransparentNorm t)=starRawEval v θ t := by
  unfold starRawTransparentNorm starRawEval
  dsimp only
  rw [starProd_perm v (starSortFuel_perm _ _ _),starAngle_norm]

lemma starRawSum_map_transparentNorm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (p.map starRawTransparentNorm)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starRawTransparentNorm_eval,ih]

def starRawTransparentNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect (starSortFuel (fun a b=>starRawKeyCompare a.key b.key != .gt)
    p.length (p.map starRawTransparentNorm))).filter (fun a=>a.coeff≠0)

theorem starRawTransparentNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (starRawTransparentNormalize p)=starRawSum v θ p := by
  unfold starRawTransparentNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (starSortFuel_perm _ _ _),starRawSum_map_transparentNorm]

end Astra2.BenzenoidFourAdjacent

end
/- Exact own role source BenzenoidGenericExponentDeterminantV1PhaseCoreOnlyV1SplitAlgebraV2ExplicitImportsV2 15d287356a836f4dcdd8b524a376c98a5040fc2c; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidFourAdjacent
open scoped Matrix BigOperators

def expRawKeyCompare {n m : ℕ} (a b : ExpTerm n m) : Ordering :=
  match compare (List.ofFn a.power) (List.ofFn b.power) with
  | .eq => compare (List.ofFn a.phase) (List.ofFn b.phase)
  | o=>o

def expRawCollect {n m : ℕ} : ExpRawPoly n m→ExpRawPoly n m
  | []=>[]
  | a::r=>match expRawCollect r with
    | []=>[a]
    | b::q=>if a.key=b.key then ⟨expGAdd a.coeff b.coeff,a.key⟩::q else a::b::q

lemma expRawEval_coeff_add {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b : ExpRawTerm n m) (h : a.key=b.key) :
    expRawEval v θ ⟨expGAdd a.coeff b.coeff,a.key⟩=expRawEval v θ a+expRawEval v θ b := by
  simp only [expRawEval,expGAdd_eval]
  rw [h]
  ring

lemma expRawCollect_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (expRawCollect p)=expRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change expRawSum v θ (expRawCollect (a::p))=expRawEval v θ a+expRawSum v θ p
    rw [←ih]
    simp only [expRawCollect]
    cases hp : expRawCollect p with
    | nil => simp [expRawSum]
    | cons b q =>
      by_cases h : a.key=b.key
      · simp only [if_pos h,expRawSum,List.map_cons,List.sum_cons]
        rw [expRawEval_coeff_add v θ a b h,add_assoc]
      · simp [h,expRawSum]

lemma expRawSum_filter_nonzero {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (p.filter fun a=>a.coeff≠expGZero)=expRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have E : (a::p).filter (fun t=>t.coeff≠expGZero)=
      if a.coeff=expGZero then p.filter (fun t=>t.coeff≠expGZero)
      else a::p.filter (fun t=>t.coeff≠expGZero) := by
      by_cases h : a.coeff=expGZero <;> simp [h]
    rw [E]
    by_cases h : a.coeff=expGZero
    · rw [if_pos h,ih]
      change expRawSum v θ p=expRawEval v θ a+expRawSum v θ p
      have Z : expRawEval v θ a=0 := by simp [expRawEval,h,expGZero,expGEval]
      rw [Z,zero_add]
    · rw [if_neg h]
      change expRawEval v θ a+expRawSum v θ (p.filter (fun t=>t.coeff≠expGZero))=
        expRawEval v θ a+expRawSum v θ p
      rw [ih]

def expRawNormalize {n m : ℕ} (p : ExpRawPoly n m) : ExpRawPoly n m :=
  (expRawCollect (starSortFuel (fun a b=>expRawKeyCompare a.key b.key != .gt) p.length p)).filter
    (fun a=>a.coeff≠expGZero)

theorem expRawNormalize_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (expRawNormalize p)=expRawSum v θ p := by
  rw [expRawNormalize,expRawSum_filter_nonzero,expRawCollect_eval]
  exact expRawSum_perm v θ (starSortFuel_perm _ _ _)

/-- Genuine sparse row-zero Laplace expansion, now normalized at each
smaller minor. All complex coefficients and every physical monomial
have an exact arithmetic representation. -/
def expRawSparseDet {n m : ℕ} : (k : ℕ)→Matrix (Fin k) (Fin k) (ExpRawPoly n m)→ExpRawPoly n m
  | 0,_ => [expRawOne n m]
  | k+1,A=>expRawNormalize
      ((List.ofFn fun j : Fin (k+1)=>
        if A 0 j=[] then []
        else (expRawPolyMul (A 0 j) (expRawSparseDet k (A.submatrix Fin.succ j.succAbove))).map
          (expRawScale ((-1:ℤ)^j.val))).flatten)

noncomputable def expRawMatrixEval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin k) (Fin k) (ExpRawPoly n m)) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j=>expRawSum v θ (A i j)

theorem expRawSparseDet_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (k : ℕ) (A : Matrix (Fin k) (Fin k) (ExpRawPoly n m)) :
    expRawSum v θ (expRawSparseDet k A)=(expRawMatrixEval v θ A).det := by
  induction k with
  | zero => simp [expRawSparseDet,expRawSum,expRawOne_eval]
  | succ k ih =>
    unfold expRawSparseDet
    rw [expRawNormalize_eval,expRawSum_flatten]
    simp only [List.map_ofFn,List.sum_ofFn,id_eq]
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : A 0 j=[]
    · simp [h,expRawSum,expRawMatrixEval]
    · dsimp only [Function.comp_apply]
      rw [if_neg h,expRawPolyScale_eval,expRawPolyMul_eval,ih]
      have hM : expRawMatrixEval v θ (A.submatrix Fin.succ j.succAbove)=
        (expRawMatrixEval v θ A).submatrix Fin.succ j.succAbove := rfl
      rw [hM]
      change (((-1:ℤ)^j.val:ℤ):ℂ)*
          (expRawSum v θ (A 0 j)*((expRawMatrixEval v θ A).submatrix Fin.succ j.succAbove).det)=_
      push_cast
      simp only [expRawMatrixEval]
      ring

end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidGenericExponentPSDV1PhaseCoreOnlyV1SplitAlgebraV2ExplicitImportsV2 430d89f65e1d9fea363ea077f22ebed72e73c9eb; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

def expPSDBase {n : ℕ} (k : Fin n→ℕ) (a b : Fin n) : Fin n→ℕ :=
  fun i=>k i-expSingle a 1 i-expSingle b 1 i

def expPSDStep {n m : ℕ} (a b s p : Fin n) (r : ExpRawTerm n m) : ExpRawPoly n m :=
  if 0<r.key.power a ∧ 0<r.key.power b then
    let base := expPSDBase r.key.power a b
    [⟨r.coeff,⟨fun i=>base i+expSingle p 1 i,r.key.phase⟩⟩,
     ⟨r.coeff,⟨fun i=>base i+expSingle s 2 i,r.key.phase⟩⟩]
  else [r]

lemma expPSDBase_eq {n : ℕ} (k : Fin n→ℕ) (a b : Fin n)
    (hab : a≠b) (ha : 0<k a) (hb : 0<k b) :
    k=(fun i=>(expPSDBase k a b i+expSingle a 1 i)+expSingle b 1 i) := by
  funext i
  by_cases hia : i=a
  · subst i; simp [expPSDBase,expSingle,hab] <;> omega
  · by_cases hib : i=b
    · subst i; simp [expPSDBase,expSingle,hab.symm] <;> omega
    · simp [expPSDBase,expSingle,hia,hib]

lemma expPSDStep_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (h : v a*v b=v p+(v s)^2)
    (r : ExpRawTerm n m) : expRawSum v θ (expPSDStep a b s p r)=expRawEval v θ r := by
  by_cases H : 0<r.key.power a ∧ 0<r.key.power b
  · have E := expPSDBase_eq r.key.power a b hab H.1 H.2
    have G : expMono v r.key.power=expMono v (expPSDBase r.key.power a b)*(v p+(v s)^2) := by
      conv_lhs=>rw [E]
      rw [expMono_add,expMono_add,expMono_single,expMono_single,pow_one,pow_one,mul_assoc,h]
    rw [expPSDStep,if_pos H]
    simp only [expRawSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,expRawEval,
      expMono_add,expMono_single,pow_one,G]
    push_cast
    ring
  · simp [expPSDStep,H,expRawSum]

def expPSDPolyStep {n m : ℕ} (a b s p : Fin n) (r : ExpRawPoly n m) : ExpRawPoly n m :=
  r.flatMap (expPSDStep a b s p)

lemma expPSDPolyStep_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (h : v a*v b=v p+(v s)^2)
    (r : ExpRawPoly n m) : expRawSum v θ (expPSDPolyStep a b s p r)=expRawSum v θ r := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    change expRawSum v θ (expPSDStep a b s p t++expPSDPolyStep a b s p r)=_
    rw [expRawSum_append,expPSDStep_eval v θ a b s p hab h,ih]
    rfl

end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidGenericExponentRealGapV1PhaseCoreOnlyV1SplitAlgebraV2ExplicitImportsV2 589cefc1b8b612af057541531d5b235d037de753; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

noncomputable def expRawGap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) : ℂ :=
  expRawSum v 0 p-expRawSum v θ p

lemma expAngle_zero {m : ℕ} (q : Fin m→ℤ) : expAngle 0 q=0 := by simp [expAngle]

lemma expRawEval_re_pure {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m)
    (h : t.coeff.im=0) :
    (expRawEval v θ t).re=(t.coeff.re:ℝ)*expMono v t.key.power*Real.cos (expAngle θ t.key.phase) := by
  simp [expRawEval,expGEval,h,Complex.mul_re,Complex.mul_im,phase_re]

noncomputable def expRawGapTerm {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m) : ℝ :=
  (t.coeff.re:ℝ)*expTermValue v θ t.key

noncomputable def expRawGapSum {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) : ℝ :=
  (p.map (expRawGapTerm v θ)).sum

theorem expRawGap_re_eq {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m)
    (h : ∀ a∈p,a.coeff.im=0) :
    (expRawGap v θ p).re=expRawGapSum v θ p := by
  induction p with
  | nil => simp [expRawGap,expRawSum,expRawGapSum]
  | cons a p ih =>
    have H := h a (by simp)
    have G := ih (fun t ht=>h t (List.mem_cons_of_mem _ ht))
    simp only [expRawGap,expRawSum,expRawGapSum,List.map_cons,List.sum_cons,Complex.sub_re,
      Complex.add_re,expRawEval_re_pure v 0 a H,expRawEval_re_pure v θ a H,expAngle_zero,
      Real.cos_zero,mul_one,expRawGapTerm,expTermValue,rgap] at G ⊢
    linear_combination G

def expRawCanonical {n m : ℕ} (t : ExpRawTerm n m) : ExpRawTerm n m :=
  let q := t.key.phase
  let r := fun i=> -q i
  ⟨t.coeff,⟨t.key.power,if compare (List.ofFn q) (List.ofFn r)=.lt then r else q⟩⟩

lemma expRawCanonical_gap_term {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m) :
    expRawGapTerm v θ (expRawCanonical t)=expRawGapTerm v θ t := by
  unfold expRawCanonical expRawGapTerm expTermValue
  dsimp only
  split
  · rw [expAngle_neg,rgap_neg]
  · rfl

theorem expRawCanonical_gap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) :
    expRawGapSum v θ (p.map expRawCanonical)=expRawGapSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change expRawGapTerm v θ (expRawCanonical a)+expRawGapSum v θ (p.map expRawCanonical)=_
    rw [expRawCanonical_gap_term,ih]
    rfl

def expRawNonconstant {n m : ℕ} (t : ExpRawTerm n m) : Prop := ∃ i,t.key.phase i≠0
instance {n m : ℕ} (t : ExpRawTerm n m) : Decidable (expRawNonconstant t) := by
  unfold expRawNonconstant; infer_instance

def expRawNonconstantTerms {n m : ℕ} (p : ExpRawPoly n m) : ExpRawPoly n m :=
  p.filter fun t=>decide (expRawNonconstant t)

lemma expRawGapTerm_constant {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m)
    (h : ¬expRawNonconstant t) : expRawGapTerm v θ t=0 := by
  have H (i : Fin m) : t.key.phase i=0 := by
    by_contra hn
    exact h ⟨i,hn⟩
  have E : expAngle θ t.key.phase=0 := by simp [expAngle,H]
  simp [expRawGapTerm,expTermValue,E,rgap]

theorem expRawNonconstant_gap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) :
    expRawGapSum v θ (expRawNonconstantTerms p)=expRawGapSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : expRawNonconstant a
    · simp [expRawNonconstantTerms,expRawGapSum,h] at ih ⊢
      rw [ih]
    · simp [expRawNonconstantTerms,expRawGapSum,h,expRawGapTerm_constant v θ a h] at ih ⊢
      exact ih

end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidFivePathAPackedBasisV1CurrentCommonCoreV1 9b65ff3feeed2db18acc53d6d4124b5e91ad1957; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidScalarCertificate

abbrev PathAPackedTerm := ℕ×ℕ×ℕ
def pathAUnpack (r : PathAPackedTerm) : ExpTerm 19 7 :=
  ⟨fun i=>r.1 / 32^i.val % 32, fun i=>(Int.ofNat (r.2.1 / 3^i.val % 3))-1⟩
def pathALower : List (Fin 19×Fin 19) := [(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]
def pathACap (i : Fin 19) : ℚ := if i=3∨i=10 then 1/2 else 1
def pathAUnbounded : Fin 19 := 0

def pathACone (v : Fin 19→ℝ) (hn : ∀ i,0≤v i)
    (hl : ∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc : ∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)) : ExpCone 19 :=
  ⟨v,pathALower,pathACap,pathAUnbounded,hn,hl,hc⟩
end Astra2.BenzenoidScalarCertificate

end
/- Exact own role source BenzenoidSixRingOrbitRawMatrixDataV2CurrentCommonCoreV1 fe9a1dff9a3580592b7b096b9acb494cd5e004a7; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped BigOperators

def ringRawPacked (k q : ℕ) (a b : ℤ) : ExpRawTerm 19 7 :=
  ⟨⟨a,b⟩,pathAUnpack (k,q,0)⟩
def ringRaw (i j : Fin 12) : ExpRawPoly 19 7 :=
  match i.val,j.val with
  | 0,0 => [ringRawPacked 0 1093 (1) (0)]
  | 0,1 => [ringRawPacked 1 1093 (0) (1)]
  | 0,5 => [ringRawPacked 1 1092 (0) (1)]
  | 0,6 => [ringRawPacked 1 1093 (0) (1)]
  | 1,0 => [ringRawPacked 1 1093 (0) (1)]
  | 1,1 => [ringRawPacked 0 1093 (1) (0)]
  | 1,2 => [ringRawPacked 1 1093 (0) (1)]
  | 1,7 => [ringRawPacked 1 1093 (0) (1)]
  | 2,1 => [ringRawPacked 1 1093 (0) (1)]
  | 2,2 => [ringRawPacked 0 1093 (1) (0)]
  | 2,3 => [ringRawPacked 1 1093 (0) (1)]
  | 2,8 => [ringRawPacked 1 1093 (0) (1)]
  | 3,2 => [ringRawPacked 1 1093 (0) (1)]
  | 3,3 => [ringRawPacked 0 1093 (1) (0)]
  | 3,4 => [ringRawPacked 1 1093 (0) (1)]
  | 3,9 => [ringRawPacked 1 1093 (0) (1)]
  | 4,3 => [ringRawPacked 1 1093 (0) (1)]
  | 4,4 => [ringRawPacked 0 1093 (1) (0)]
  | 4,5 => [ringRawPacked 1 1093 (0) (1)]
  | 4,10 => [ringRawPacked 1 1093 (0) (1)]
  | 5,0 => [ringRawPacked 1 1094 (0) (1)]
  | 5,4 => [ringRawPacked 1 1093 (0) (1)]
  | 5,5 => [ringRawPacked 0 1093 (1) (0)]
  | 5,11 => [ringRawPacked 1 1093 (0) (1)]
  | 6,0 => [ringRawPacked 1 1093 (0) (1)]
  | 6,6 => [ringRawPacked 0 1093 (1) (0), ringRawPacked 34 1093 (1) (0), ringRawPacked 38685626227668133590597634 1093 (1) (0)]
  | 6,7 => [ringRawPacked 32770 1096 (0) (-1)]
  | 6,11 => [ringRawPacked 1237940039285380274899124226 364 (0) (-1)]
  | 7,1 => [ringRawPacked 1 1093 (0) (1)]
  | 7,6 => [ringRawPacked 32770 1090 (0) (-1)]
  | 7,7 => [ringRawPacked 0 1093 (1) (0), ringRawPacked 1026 1093 (1) (0), ringRawPacked 1048578 1093 (1) (0)]
  | 7,8 => [ringRawPacked 1073741826 1102 (0) (-1)]
  | 8,2 => [ringRawPacked 1 1093 (0) (1)]
  | 8,7 => [ringRawPacked 1073741826 1084 (0) (-1)]
  | 8,8 => [ringRawPacked 0 1093 (1) (0), ringRawPacked 33554434 1093 (1) (0), ringRawPacked 34359738370 1093 (1) (0)]
  | 8,9 => [ringRawPacked 35184372088834 1120 (0) (-1)]
  | 9,3 => [ringRawPacked 1 1093 (0) (1)]
  | 9,8 => [ringRawPacked 35184372088834 1066 (0) (-1)]
  | 9,9 => [ringRawPacked 0 1093 (1) (0), ringRawPacked 1099511627778 1093 (1) (0), ringRawPacked 1125899906842626 1093 (1) (0)]
  | 9,10 => [ringRawPacked 1152921504606846978 1174 (0) (-1)]
  | 10,4 => [ringRawPacked 1 1093 (0) (1)]
  | 10,9 => [ringRawPacked 1152921504606846978 1012 (0) (-1)]
  | 10,10 => [ringRawPacked 0 1093 (1) (0), ringRawPacked 36028797018963970 1093 (1) (0), ringRawPacked 36893488147419103234 1093 (1) (0)]
  | 10,11 => [ringRawPacked 37778931862957161709570 1336 (0) (-1)]
  | 11,5 => [ringRawPacked 1 1093 (0) (1)]
  | 11,6 => [ringRawPacked 1237940039285380274899124226 1822 (0) (-1)]
  | 11,10 => [ringRawPacked 37778931862957161709570 850 (0) (-1)]
  | 11,11 => [ringRawPacked 0 1093 (1) (0), ringRawPacked 1180591620717411303426 1093 (1) (0), ringRawPacked 1208925819614629174706178 1093 (1) (0)]
  | _,_ => []
noncomputable def ringMatrix (v : Fin 19→ℝ) (θ : Fin 7→ℝ) : Matrix (Fin 12) (Fin 12) ℂ := fun i j=>
  match i.val,j.val with
  | 0,0 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 0,1 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 0,5 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (((-1:ℝ)*θ 0)))
  | 0,6 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 1,0 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 1,1 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 1,2 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 1,7 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 2,1 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 2,2 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 2,3 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 2,8 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 3,2 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 3,3 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 3,4 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 3,9 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 4,3 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 4,4 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 4,5 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 4,10 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 5,0 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (((1:ℝ)*θ 0)))
  | 5,4 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 5,5 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))
  | 5,11 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 6,0 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 6,6 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 17):ℝ):ℂ)*phase (0))
  | 6,7 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 3):ℝ):ℂ)*phase (((1:ℝ)*θ 1)))
  | 6,11 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 18):ℝ):ℂ)*phase (((-1:ℝ)*θ 6)))
  | 7,1 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 7,6 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 3):ℝ):ℂ)*phase (((-1:ℝ)*θ 1)))
  | 7,7 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 2):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 4):ℝ):ℂ)*phase (0))
  | 7,8 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 6):ℝ):ℂ)*phase (((1:ℝ)*θ 2)))
  | 8,2 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 8,7 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 6):ℝ):ℂ)*phase (((-1:ℝ)*θ 2)))
  | 8,8 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 5):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 7):ℝ):ℂ)*phase (0))
  | 8,9 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 9):ℝ):ℂ)*phase (((1:ℝ)*θ 3)))
  | 9,3 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 9,8 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 9):ℝ):ℂ)*phase (((-1:ℝ)*θ 3)))
  | 9,9 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 8):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 10):ℝ):ℂ)*phase (0))
  | 9,10 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 12):ℝ):ℂ)*phase (((1:ℝ)*θ 4)))
  | 10,4 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 10,9 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 12):ℝ):ℂ)*phase (((-1:ℝ)*θ 4)))
  | 10,10 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 11):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 13):ℝ):ℂ)*phase (0))
  | 10,11 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 15):ℝ):ℂ)*phase (((1:ℝ)*θ 5)))
  | 11,5 => (((0:ℂ)+(1:ℂ)*Complex.I)*(((v 0):ℝ):ℂ)*phase (0))
  | 11,6 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 18):ℝ):ℂ)*phase (((1:ℝ)*θ 6)))
  | 11,10 => (((0:ℂ)+(-1:ℂ)*Complex.I)*(((v 0^2*v 15):ℝ):ℂ)*phase (((-1:ℝ)*θ 5)))
  | 11,11 => (((1:ℂ)+(0:ℂ)*Complex.I)*(((1):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 14):ℝ):ℂ)*phase (0))+(((1:ℂ)+(0:ℂ)*Complex.I)*(((v 0^2*v 16):ℝ):ℂ)*phase (0))
  | _,_ => 0

end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedModelDataV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndRosterSplitV116GaugeOriginV1148e42e2ba 41a39be4c31ecb24b5964dd528cc0f61e40eb089; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate

def sixRingPhysicalRetainedOrder : Fin 12→Fin 6⊕Fin 6 :=
  ![.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5]
lemma sixRingPhysicalRetainedOrder_bijective : Function.Bijective sixRingPhysicalRetainedOrder := by decide +kernel
noncomputable def sixRingPhysicalRetainedEquiv : Fin 12≃(Fin 6⊕Fin 6) :=
  Equiv.ofBijective _ sixRingPhysicalRetainedOrder_bijective

/-- All six real outside sectors are cross-color Schur blocks.
The central root has no eliminated vertices and contributes zero. -/
noncomputable def sixRingPhysicalScalarSector (v : Fin 19→ℝ)(φ : Fin 7→ℝ) :
    Fin 7→Matrix (Fin 2) (Fin 2) ℂ :=
  ![0,
    !![(((v 0)^2*v 1:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 3:ℝ):ℂ))*phase (φ 1);(-Complex.I*(((v 0)^2*v 3:ℝ):ℂ))*phase (-φ 1),(((v 0)^2*v 2:ℝ):ℂ)],
    !![(((v 0)^2*v 4:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 6:ℝ):ℂ))*phase (φ 2);(-Complex.I*(((v 0)^2*v 6:ℝ):ℂ))*phase (-φ 2),(((v 0)^2*v 5:ℝ):ℂ)],
    !![(((v 0)^2*v 7:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 9:ℝ):ℂ))*phase (φ 3);(-Complex.I*(((v 0)^2*v 9:ℝ):ℂ))*phase (-φ 3),(((v 0)^2*v 8:ℝ):ℂ)],
    !![(((v 0)^2*v 10:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 12:ℝ):ℂ))*phase (φ 4);(-Complex.I*(((v 0)^2*v 12:ℝ):ℂ))*phase (-φ 4),(((v 0)^2*v 11:ℝ):ℂ)],
    !![(((v 0)^2*v 13:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 15:ℝ):ℂ))*phase (φ 5);(-Complex.I*(((v 0)^2*v 15:ℝ):ℂ))*phase (-φ 5),(((v 0)^2*v 14:ℝ):ℂ)],
    !![(((v 0)^2*v 16:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 18:ℝ):ℂ))*phase (φ 6);(-Complex.I*(((v 0)^2*v 18:ℝ):ℂ))*phase (-φ 6),(((v 0)^2*v 17:ℝ):ℂ)]]

noncomputable def sixRingPhysicalLoadRetained (H:Finset Cell)(a b:ℤ)
    (θ:Vertex→Vertex→ℝ)(t:ℝ)(S:Fin 7→Matrix (Fin 2) (Fin 2) ℂ) :=
  physicalShift H θ (sixRingVertex a b) t+∑ i,sixRingPhysicalLiftSector i (S i)

lemma sixRingPhysicalLiftSector_center_left (i:Fin 7)(S:Matrix (Fin 2) (Fin 2) ℂ)(u:Fin 6)(w:Fin 6⊕Fin 6):
    sixRingPhysicalLiftSector i S (.inr u) w=0 := by
  rcases w with w|w <;> simp [sixRingPhysicalLiftSector]
lemma sixRingPhysicalLiftSector_center_right (i:Fin 7)(S:Matrix (Fin 2) (Fin 2) ℂ)(u:Fin 6⊕Fin 6)(w:Fin 6):
    sixRingPhysicalLiftSector i S u (.inr w)=0 := by
  rcases u with u|u <;> simp [sixRingPhysicalLiftSector]
lemma sixRingPhysicalRetainedSum_center_left (S:Fin 7→Matrix (Fin 2) (Fin 2) ℂ)(u:Fin 6)(w:Fin 6⊕Fin 6):
    (∑ i,sixRingPhysicalLiftSector i (S i):Matrix (Fin 6⊕Fin 6) (Fin 6⊕Fin 6) ℂ) (.inr u) w=0 := by
  simp [Matrix.sum_apply,sixRingPhysicalLiftSector_center_left]
lemma sixRingPhysicalRetainedSum_center_right (S:Fin 7→Matrix (Fin 2) (Fin 2) ℂ)(u:Fin 6⊕Fin 6)(w:Fin 6):
    (∑ i,sixRingPhysicalLiftSector i (S i):Matrix (Fin 6⊕Fin 6) (Fin 6⊕Fin 6) ℂ) u (.inr w)=0 := by
  simp [Matrix.sum_apply,sixRingPhysicalLiftSector_center_right]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidAnySchurGeneralFusedV1 f4db830f971b22463056b30e0d01a706ebe9b309; mathematical declarations retained. -/
section

/- Exact source component BenzenoidAnySchurColourParityV1 d82222cd09b48d02e736ef04f17ec76162601ec3 -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

noncomputable def colourSignature {ι : Type*} [DecidableEq ι] (c : ι→Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i=>if c i then 1 else -1)

lemma colourSignature_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι→Bool) :
    colourSignature c*colourSignature c=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    cases hc : c i <;> simp [colourSignature,Matrix.diagonal_mul,Matrix.one_apply,hc]
  · simp [colourSignature,Matrix.diagonal_mul,Matrix.one_apply,h]

lemma colour_signature_rect {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (cm : m→Bool) (cn : n→Bool) (B : Matrix m n ℂ) (i : m) (j : n) :
    (colourSignature cm*B*colourSignature cn) i j =
      if cm i=cn j then B i j else -B i j := by
  simp only [colourSignature,Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases hi : cm i <;> cases hj : cn j <;> simp [hi,hj] <;> ring

lemma colour_signature_adjoint_rect {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (cm : m→Bool) (cn : n→Bool) (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (hp : ∀ i j,star (C j i)=if cm i=cn j then B i j else -B i j) :
    Cᴴ=colourSignature cm*B*colourSignature cn := by
  ext i j
  exact (hp i j).trans (colour_signature_rect cm cn B i j).symm

lemma colour_signature_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (c : ι→Bool) (hD : IsUnit D.det)
    (hform : Dᴴ=colourSignature c*D*colourSignature c) :
    (D⁻¹)ᴴ=colourSignature c*D⁻¹*colourSignature c := by
  let J := colourSignature c
  have hJJ : J*J=1 := colourSignature_sq c
  have hDstar : IsUnit Dᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hD.star
  have hd := Matrix.mul_nonsing_inv D hD
  have hInv : Dᴴ⁻¹=J*D⁻¹*J := by
    have H : Dᴴ*(J*D⁻¹*J)=1 := by
      change Dᴴ=J*D*J at hform
      rw [hform]
      calc
        _ = J*D*(J*J)*D⁻¹*J := by noncomm_ring
        _ = _ := by rw [hJJ,mul_one,mul_assoc J D D⁻¹,hd,mul_one,hJJ]
    exact ((Matrix.nonsing_inv_mul_cancel_left Dᴴ (J*D⁻¹*J) hDstar).symm.trans (by rw [H,mul_one])).symm
  rw [Matrix.conjTranspose_nonsing_inv,hInv]

/-- Elimination of arbitrary accumulated physical outside Schur loads
preserves the two-colour adjoint parity at the retained ports. -/
theorem schur_colour_signature {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (cm : m→Bool) (cn : n→Bool) (hD : IsUnit D.det)
    (ha : Aᴴ=colourSignature cm*A*colourSignature cm)
    (hb : Bᴴ=colourSignature cn*C*colourSignature cm)
    (hc : Cᴴ=colourSignature cm*B*colourSignature cn)
    (hd : Dᴴ=colourSignature cn*D*colourSignature cn) :
    let T := A-B*D⁻¹*C
    Tᴴ=colourSignature cm*T*colourSignature cm := by
  dsimp only
  let J := colourSignature cm
  let K := colourSignature cn
  have hk : K*K=1 := colourSignature_sq cn
  have hi := colour_signature_inverse D cn hD hd
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,ha,hb,hc,hi]
  change J*A*J-(J*B*K)*(K*D⁻¹*K*(K*C*J))=J*(A-B*D⁻¹*C)*J
  have H : (J*B*K)*(K*D⁻¹*K*(K*C*J))=J*(B*(D⁻¹*C))*J := by
    calc
      _ = J*(B*((K*K)*D⁻¹*(K*K)*C))*J := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hk];simp [Matrix.mul_assoc]
  rw [H,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

end Astra2.BenzenoidOneInterior

/- Exact source component BenzenoidAnySchurAccretiveEliminationV1 6438b0e33f4ea18224868074ffaf91d9ada6dde5 -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

/-- Elimination preserves the positive semidefinite Hermitian part of
a block matrix, even with general non-Hermitian cross blocks. This is
the outside-load estimate when several genuinely adjacent physical
core sectors have already been Schur-eliminated. -/
theorem accretive_schur_hermitianPart {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (hD : IsUnit D.det)
    (hpos : (Matrix.fromBlocks A B C D+(Matrix.fromBlocks A B C D)ᴴ).PosSemidef) :
    let T := A-B*D⁻¹*C
    (T+Tᴴ).PosSemidef := by
  classical
  let M := Matrix.fromBlocks A B C D
  let T := A-B*D⁻¹*C
  let F : Matrix (m⊕n) (m⊕Fin 0) ℂ :=
    Matrix.fromBlocks (1:Matrix m m ℂ) 0 (-(D⁻¹*C)) 0
  let N : Matrix (m⊕Fin 0) (m⊕Fin 0) ℂ := Matrix.fromBlocks T 0 0 0
  have hInv : D*D⁻¹=1 := Matrix.mul_nonsing_inv D hD
  have hcan : D*(-(D⁻¹*C))= -C := by
    rw [Matrix.mul_neg,←Matrix.mul_assoc,hInv,Matrix.one_mul]
  have hMF : M*F=Matrix.fromBlocks T (0:Matrix m (Fin 0) ℂ)
        (0:Matrix n m ℂ) (0:Matrix n (Fin 0) ℂ) := by
    unfold M F T
    rw [Matrix.fromBlocks_multiply,hcan]
    simp [Matrix.mul_neg,Matrix.mul_assoc,sub_eq_add_neg]
  have hF : Fᴴ*M*F=N := by
    rw [Matrix.mul_assoc,hMF]
    unfold F N
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp
  have hF' : Fᴴ*Mᴴ*F=Nᴴ := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose hF
  have H := hpos.conjTranspose_mul_mul_same F
  change (Fᴴ*(M+Mᴴ)*F).PosSemidef at H
  rw [Matrix.mul_add,Matrix.add_mul,hF,hF'] at H
  have H' := H.submatrix (Sum.inl : m→m⊕Fin 0)
  have he : (N+Nᴴ).submatrix (Sum.inl : m→m⊕Fin 0) Sum.inl=T+Tᴴ := by
    ext i j
    rfl
  change (T+Tᴴ).PosSemidef
  rwa [he] at H'

end Astra2.BenzenoidOneInterior

/- Exact source component BenzenoidAdjacentImaginaryBlockPositiveV1 460155f4b53697a69b3e9d2b68e1b3e02717e892 -/

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- Fresh standalone proof of the positive determinant of the
imaginary-coupled positive definite colour blocks. This rederives a
needed dependency rather than claiming restoration of the unavailable
old source BenzenoidTwoAdjacentBlockPositiveV2. -/
theorem imaginary_block_det_positive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m m ℂ) (Q : Matrix n n ℂ) (K : Matrix m n ℂ)
    (hP : P.PosDef) (hQ : Q.PosDef) :
    0<(Matrix.fromBlocks P (-Complex.I • K) (-Complex.I • Kᴴ) Q).det := by
  rw [Astra2.BenzenoidOneInterior.det_sector_schur _ _ _ _ hP.isUnit]
  have hs : Q-(-Complex.I • Kᴴ)*P⁻¹*(-Complex.I • K)=Q+Kᴴ*P⁻¹*K := by
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have h : (-Complex.I)*(-Complex.I)=(-1:ℂ) := by
      calc
        _=Complex.I^2 := by ring
        _=_ := Complex.I_sq
    rw [h,neg_one_smul,sub_neg_eq_add,Matrix.mul_assoc]
  rw [hs]
  exact mul_pos hP.det_pos (hQ.add_posSemidef (hP.inv.posSemidef.conjTranspose_mul_mul_same K)).det_pos

end Astra2.BenzenoidTwoAdjacent

/- Exact source component BenzenoidAnyAccretiveColourDetPositiveV1 8e4565626c5753d6e12bece5e7c5059b4d09cbea -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

lemma accretive_half_posDef {κ : Type*} [Fintype κ]
    (R : Matrix κ κ ℂ) (hR : (R+R).PosDef) : R.PosDef := by
  have H := hR.smul (show 0<(1/2:ℝ) by norm_num)
  have he : (1/2:ℝ) • (R+R)=R := by
    ext i j
    simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul] <;> ring
  rwa [he] at H

/-- A matrix with strictly positive Hermitian part and the actual
same-colour Hermitian / opposite-colour skew-Hermitian parity has
strictly positive real determinant. Unlike the basic bipartite
resolvent, its same-colour blocks can contain arbitrary genuine
previous Schur loads. -/
theorem accretive_colour_det_positive {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (color : ι→Bool)
    (hacc : (M+Mᴴ).PosDef)
    (hp : ∀ i j,star (M j i)=if color i=color j then M i j else -M i j) :
    0<M.det := by
  classical
  let X := {i : ι // color i≠false}
  let Y := {i : ι // ¬color i≠false}
  let P : Matrix X X ℂ := M.submatrix Subtype.val Subtype.val
  let Q : Matrix Y Y ℂ := M.submatrix Subtype.val Subtype.val
  let K : Matrix X Y ℂ := fun i j=>Complex.I*M i.val j.val
  have hx (i : X) : color i.val=true := by
    have H := i.property
    cases he : color i.val <;> simp_all
  have hy (i : Y) : color i.val=false := not_not.mp i.property
  have hP : P.IsHermitian := by
    ext i j
    exact (hp i.val j.val).trans (if_pos ((hx i).trans (hx j).symm))
  have hQ : Q.IsHermitian := by
    ext i j
    exact (hp i.val j.val).trans (if_pos ((hy i).trans (hy j).symm))
  have hP2 : (P+P).PosDef := by
    have H := hacc.submatrix (e:=(Subtype.val : X→ι)) Subtype.val_injective
    have he : (M+Mᴴ).submatrix (Subtype.val : X→ι) Subtype.val=P+Pᴴ := by ext i j;rfl
    rwa [he,hP.eq] at H
  have hQ2 : (Q+Q).PosDef := by
    have H := hacc.submatrix (e:=(Subtype.val : Y→ι)) Subtype.val_injective
    have he : (M+Mᴴ).submatrix (Subtype.val : Y→ι) Subtype.val=Q+Qᴴ := by ext i j;rfl
    rwa [he,hQ.eq] at H
  have he : M.submatrix (splitColor color false) (splitColor color false)=
      Matrix.fromBlocks P (-Complex.I • K) (-Complex.I • Kᴴ) Q := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · change M i.val j.val= -Complex.I*(Complex.I*M i.val j.val)
      calc
        _ = -((Complex.I)^2)*M i.val j.val := by rw [Complex.I_sq];ring
        _ = _ := by ring
    · have hne : color j.val≠color i.val := by rw [hx,hy];decide
      have hh := hp j.val i.val
      rw [if_neg hne] at hh
      have hs := congrArg star hh
      have hm : M i.val j.val= -star (M j.val i.val) := by simpa only [star_star,star_neg] using hs
      change M i.val j.val= -Complex.I*star (Complex.I*M j.val i.val)
      rw [hm,star_mul,show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I]]
      calc
        _ = (Complex.I)^2*star (M j.val i.val) := by rw [Complex.I_sq];ring
        _ = _ := by ring
    · rfl
  rw [←Matrix.det_submatrix_equiv_self (splitColor color false) M,he]
  exact Astra2.BenzenoidTwoAdjacent.imaginary_block_det_positive P Q K (accretive_half_posDef P hP2) (accretive_half_posDef Q hQ2)

end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidFourAdjacentAnyRetainedOutsideV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepPureSectorsV22bf8dca0a3 ba94c0db47bcc4911588062f843b62ceb9f1cc13; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Eliminate an arbitrary finite genuine complement of two retained
vertices. Unlike the same-colour star special case, the original
retained block may contain mixed colours and angular retained edges. -/
def anyRetainedOutsideA {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inl j)) (fun j=>e (.inl j))
def anyRetainedOutsideB {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inl j)) (fun j=>e (.inr j))
def anyRetainedOutsideC {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inr j)) (fun j=>e (.inl j))
def anyRetainedOutsideD {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inr j)) (fun j=>e (.inr j))

noncomputable def anyRetainedOutsideLoad {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  anyRetainedOutsideA e O-1-anyRetainedOutsideB e O*(anyRetainedOutsideD e O)⁻¹*anyRetainedOutsideC e O

def anyRetainedLift {ι κ : Type*} (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix ι ι ℂ :=
  (Matrix.fromBlocks T (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) (0 : Matrix κ κ ℂ)).submatrix e.symm e.symm

lemma anyRetained_outside_reindex {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :
    O.submatrix e e=Matrix.fromBlocks (anyRetainedOutsideA e O) (anyRetainedOutsideB e O)
      (anyRetainedOutsideC e O) (anyRetainedOutsideD e O) := by
  ext j k
  rcases j with j|j <;> rcases k with k|k <;> rfl

lemma anyRetained_lift_reindex {ι κ : Type*} (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (anyRetainedLift e T).submatrix e e=
      Matrix.fromBlocks T (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) (0 : Matrix κ κ ℂ) := by
  ext j k
  simp [anyRetainedLift,Matrix.submatrix_apply]

theorem anyRetained_outside_det_factor {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ)
    (hd : IsUnit (anyRetainedOutsideD e O).det) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (O+anyRetainedLift e T).det=
      (anyRetainedOutsideD e O).det*(1+T+anyRetainedOutsideLoad e O).det := by
  letI : Invertible (anyRetainedOutsideD e O) := Matrix.invertibleOfIsUnitDet _ hd
  rw [←Matrix.det_submatrix_equiv_self e]
  have he : (O+anyRetainedLift e T).submatrix e e=
      O.submatrix e e+(anyRetainedLift e T).submatrix e e := by rfl
  rw [he,anyRetained_outside_reindex,anyRetained_lift_reindex,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv]
  congr 2
  unfold anyRetainedOutsideLoad
  abel

theorem anyRetained_outsideD_det_positive {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : Fin 2⊕κ≃ι) (c : ι→Bool)
    (O : Matrix ι ι ℂ) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if c j=c k then O j k else -O j k) :
    0<(anyRetainedOutsideD e O).det := by
  let f : κ→ι := fun j=>e (.inr j)
  let D := O.submatrix f f
  have H := ((Matrix.PosDef.one : (1:Matrix ι ι ℂ).PosDef).add_posSemidef
    Matrix.PosSemidef.one).add_posSemidef hacc
  rw [add_comm (1+1) _,sub_add_cancel] at H
  have hf : Function.Injective f := fun j k h=>Sum.inr.inj (e.injective h)
  have H' := H.submatrix (e:=f) hf
  have he : (O+Oᴴ).submatrix f f=D+Dᴴ := by ext j k;rfl
  rw [he] at H'
  exact accretive_colour_det_positive D (c ∘ f) H' (fun j k=>hcol (f j) (f k))

/-- The actual complementary Schur load retains its accretive Hermitian
part and bipartite signature, even if the complement has arbitrary
finite size, phases, and mixed original colours. -/
theorem anyRetained_outside_load_signature {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : Fin 2⊕κ≃ι) (c : ι→Bool)
    (O : Matrix ι ι ℂ) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if c j=c k then O j k else -O j k) :
    let T := anyRetainedOutsideLoad e O
    (T+Tᴴ).PosSemidef ∧
      ∀ j k : Fin 2, star (T k j)=
        if c (e (.inl j))=c (e (.inl k)) then T j k else -T j k := by
  classical
  let A := anyRetainedOutsideA e O
  let B := anyRetainedOutsideB e O
  let C := anyRetainedOutsideC e O
  let D := anyRetainedOutsideD e O
  let M := Matrix.fromBlocks A B C D
  let N := Matrix.fromBlocks (A-1) B C D
  let F : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ :=
    Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 1
  have he : (O+Oᴴ-(1+1)).submatrix e e=M+Mᴴ-(1+1) := by
    have H := anyRetained_outside_reindex e O
    change O.submatrix e e=M at H
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,e.injective.eq_iff]
    rw [←show M j k=O (e j) (e k) from congrFun (congrFun H.symm j) k,
      ←show M k j=O (e k) (e j) from congrFun (congrFun H.symm k) j]
  have hM : (M+Mᴴ-(1+1)).PosSemidef := by
    have H := hacc.submatrix e
    rwa [he] at H
  have hF : F.PosSemidef := by
    let L : (Fin 2⊕κ)→ℂ := Sum.elim (fun _=>0) (fun _=>1)
    have hL : F=Matrix.diagonal L := by
      ext j k
      rcases j with j|j <;> rcases k with k|k <;> simp [F,L,Matrix.diagonal_apply,Matrix.one_apply]
    rw [hL]
    exact Matrix.PosSemidef.diagonal (fun j=>by rcases j with j|j <;> simp [L])
  have hN : (N+Nᴴ).PosSemidef := by
    have H := hM.add (hF.add hF)
    have heN : M+Mᴴ-(1+1)+(F+F)=N+Nᴴ := by
      ext j k
      rcases j with j|j <;> rcases k with k|k
      · by_cases heq : j=k <;>
          simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply,heq,eq_comm] <;> ring
      · simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
      · simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
      · by_cases heq : j=k <;>
          simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply,heq,eq_comm] <;> ring
    rwa [heN] at H
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr (ne_of_gt (anyRetained_outsideD_det_positive e c O hacc hcol))
  let T := anyRetainedOutsideLoad e O
  have hT : (T+Tᴴ).PosSemidef :=
    accretive_schur_hermitianPart (A-1) B C D hD hN
  let cm : Fin 2→Bool := fun j=>c (e (.inl j))
  let cn : κ→Bool := fun j=>c (e (.inr j))
  have ha (j k : Fin 2) :
      star ((A-1) k j)=if cm j=cm k then (A-1) j k else -(A-1) j k := by
    have H := hcol (e (.inl j)) (e (.inl k))
    change star (A k j)=if cm j=cm k then A j k else -A j k at H
    by_cases h : j=k
    · subst k
      simp only [if_pos rfl] at H ⊢
      simp [Matrix.sub_apply,Matrix.one_apply,H,star_sub]
    · have h' : k≠j := Ne.symm h
      simp only [Matrix.sub_apply,Matrix.one_apply_ne h,Matrix.one_apply_ne h',sub_zero]
      exact H
  have hb (j : κ) (k : Fin 2) :
      star (B k j)=if cn j=cm k then C j k else -C j k :=
    hcol (e (.inr j)) (e (.inl k))
  have hc (j : Fin 2) (k : κ) :
      star (C k j)=if cm j=cn k then B j k else -B j k :=
    hcol (e (.inl j)) (e (.inr k))
  have hd (j k : κ) :
      star (D k j)=if cn j=cn k then D j k else -D j k :=
    hcol (e (.inr j)) (e (.inr k))
  have hform : Tᴴ=colourSignature cm*T*colourSignature cm :=
    schur_colour_signature (A-1) B C D cm cn hD
      (colour_signature_adjoint_rect cm cm _ _ ha)
      (colour_signature_adjoint_rect cn cm C B hb)
      (colour_signature_adjoint_rect cm cn B C hc)
      (colour_signature_adjoint_rect cn cn D D hd)
  refine ⟨hT,fun j k=>?_⟩
  change Tᴴ j k=_
  rw [hform,colour_signature_rect]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidFourAdjacentAnyRetainedLoadV2CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpePureSectorsV26b144231fe 5baa5fe07b28051b2945ea48d41e2fd1429f867d; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Precisely the accretive and bipartite signature assumptions
preserved by eliminating arbitrary original retained complements. -/
def AnyPhysicalLoadValid (c : Fin 2→Bool) (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (S+Sᴴ).PosSemidef ∧
    ∀ j k : Fin 2, star (S k j)=if c j=c k then S j k else -S j k

theorem anyPhysicalLoad_same_psd (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (hc : c 0=c 1) : T.PosSemidef := by
  have hHerm : T.IsHermitian := by
    ext j k
    have hh : c j=c k := by fin_cases j <;> fin_cases k <;> simp_all
    exact (hT.2 j k).trans (if_pos hh)
  have H := hT.1
  rw [hHerm.eq] at H
  have H' := H.smul (show 0≤(1/2:ℝ) by norm_num)
  have he : (1/2:ℝ) • (T+T)=T := by
    ext j k
    simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
    ring
  rwa [he] at H'

theorem anyPhysicalLoad_diagonal_nonneg (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (j : Fin 2) : 0≤T j j := by
  have H := hT.1.diag_nonneg (i:=j)
  have hh := hT.2 j j
  rw [if_pos rfl] at hh
  change 0 ≤ T j j+star (T j j) at H
  rw [hh] at H
  have Hre := (RCLike.nonneg_iff.mp H).1
  have Him := (RCLike.nonneg_iff.mp H).2
  change 0 ≤ (T j j+T j j).re at Hre
  change (T j j+T j j).im=0 at Him
  rw [Complex.add_re] at Hre
  rw [Complex.add_im] at Him
  apply RCLike.nonneg_iff.mpr
  constructor
  · change 0≤(T j j).re
    linarith only [Hre]
  · change (T j j).im=0
    linarith only [Him]

theorem anyPhysicalLoad_cross_skew (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (hc : c 0≠c 1) :
    (∀ j,0≤T j j) ∧ star (T 1 0)= -T 0 1 :=
  ⟨anyPhysicalLoad_diagonal_nonneg c T hT,(hT.2 0 1).trans (if_neg hc)⟩

lemma anyRetainedPhysicalShift_hermitianPart {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) :
    physicalShift H θ f t+(physicalShift H θ f t)ᴴ=(1+1 : Matrix ι ι ℂ) := by
  have hh := physicalAdj_hermitian H θ hθ f
  have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
    simp [Complex.star_def,Complex.conj_I]
  unfold physicalShift
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hh.eq,hI,neg_smul]
  simp only [Matrix.conjTranspose_one]
  abel

lemma anyRetainedPhysicalShift_colour {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (j k : ι) :
    star (physicalShift H θ f t k j)=if (f j).2.2=(f k).2.2
      then physicalShift H θ f t j k else -physicalShift H θ f t j k := by
  have h := (physicalAdj_hermitian H θ hθ f).apply j k
  by_cases hc : (f j).2.2=(f k).2.2
  · rw [if_pos hc]
    simp [physicalShift,physicalAdj_same_color H θ f _ _ hc,
      physicalAdj_same_color H θ f _ _ hc.symm,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,eq_comm]
  · rw [if_neg hc]
    have hn : j≠k := fun e=>hc (congrArg (fun x=>(f x).2.2) e)
    simp [physicalShift,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hn,Ne.symm hn,
      star_add,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal,h] <;> ring

noncomputable def anyRetainedSelector {ι κ : Type*} (e : Fin 2⊕κ≃ι) : Matrix (Fin 2) ι ℂ := by
  classical
  exact fun i j=>if e.symm j=Sum.inl i then 1 else 0

lemma anyRetained_lift_gram {ι κ : Type*}
    (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLift e T=(anyRetainedSelector e)ᴴ*T*(anyRetainedSelector e) := by
  classical
  ext i j
  have hF (i : ι) (k : Fin 2) :
      (anyRetainedSelector e)ᴴ i k=(if e.symm i=Sum.inl k then 1 else 0) := by
    change star (if e.symm i=Sum.inl k then (1:ℂ) else 0)=_
    split_ifs <;> simp
  simp only [Matrix.mul_apply,Fin.sum_univ_two,hF,anyRetainedLift,Matrix.submatrix_apply]
  cases hi : e.symm i with
  | inl a =>
    cases hj : e.symm j with
    | inl b => fin_cases a <;> fin_cases b <;> simp [anyRetainedSelector,hi,hj]
    | inr b => fin_cases a <;> simp [anyRetainedSelector,hi,hj]
  | inr a =>
    cases hj : e.symm j with
    | inl b => fin_cases b <;> simp [anyRetainedSelector,hi,hj]
    | inr b => simp [anyRetainedSelector,hi,hj]

lemma anyRetained_lift_hermitianPart {ι κ : Type*}
    (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLift e T+(anyRetainedLift e T)ᴴ=anyRetainedLift e (T+Tᴴ) := by
  rw [anyRetained_lift_gram e T,anyRetained_lift_gram e (T+Tᴴ)]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

lemma anyRetained_lift_hermitianPart_psd {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : (T+Tᴴ).PosSemidef) :
    (anyRetainedLift e T+(anyRetainedLift e T)ᴴ).PosSemidef := by
  rw [anyRetained_lift_hermitianPart,anyRetained_lift_gram]
  exact hT.conjTranspose_mul_mul_same (anyRetainedSelector e)

lemma anyRetained_lift_colour {ι κ : Type*} (e : Fin 2⊕κ≃ι) (c : ι→Bool)
    (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : ∀ j k : Fin 2,star (T k j)=if c (e (.inl j))=c (e (.inl k)) then T j k else -T j k)
    (j k : ι) :
    star (anyRetainedLift e T k j)=if c j=c k then anyRetainedLift e T j k else -anyRetainedLift e T j k := by
  obtain ⟨j,rfl⟩ := e.surjective j
  obtain ⟨k,rfl⟩ := e.surjective k
  rcases j with j|j <;> rcases k with k|k
  · simpa [anyRetainedLift,Matrix.submatrix_apply] using hT j k
  · simp [anyRetainedLift,Matrix.submatrix_apply]
  · simp [anyRetainedLift,Matrix.submatrix_apply]
  · simp [anyRetainedLift,Matrix.submatrix_apply]

/-- Every intermediate substitution on genuine original sector endpoints
keeps the complete retained block accretive and colour-signed. No
same-colour assumption on the entire retained graph is made. -/
theorem anyRetainedPhysicalCore_valid {ι κ η : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq κ]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (e : η→(Fin 2⊕κ≃ι))
    (S : η→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,AnyPhysicalLoadValid (fun j=>(f (e i (.inl j))).2.2) (S i)) :
    let O := physicalShift H θ f t+∑ i,anyRetainedLift (e i) (S i)
    (O+Oᴴ-(1+1)).PosSemidef ∧
      ∀ j k,star (O k j)=if (f j).2.2=(f k).2.2 then O j k else -O j k := by
  classical
  let L : η→Matrix ι ι ℂ := fun i=>anyRetainedLift (e i) (S i)
  have hSet (u : Finset η) : (∑ i∈u,(L i+(L i)ᴴ)).PosSemidef := by
    induction u using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
    | @insert i u hi ih =>
      rw [Finset.sum_insert hi]
      exact (anyRetained_lift_hermitianPart_psd (e i) (S i) (hS i).1).add ih
  have hL : (∑ i,(L i+(L i)ᴴ)).PosSemidef := hSet Finset.univ
  refine ⟨?_,?_⟩
  · have he : (physicalShift H θ f t+∑ i,L i)+(physicalShift H θ f t+∑ i,L i)ᴴ-(1+1)=
        ∑ i,(L i+(L i)ᴴ) := by
      rw [Matrix.conjTranspose_add,Matrix.conjTranspose_sum,Finset.sum_add_distrib]
      have h := anyRetainedPhysicalShift_hermitianPart H θ hθ f t
      calc
        _ = (physicalShift H θ f t+(physicalShift H θ f t)ᴴ)-(1+1)+(∑ i,L i)+(∑ i,(L i)ᴴ) := by abel
        _ = _ := by rw [h]; abel
    change ((physicalShift H θ f t+∑ i,L i)+(physicalShift H θ f t+∑ i,L i)ᴴ-(1+1)).PosSemidef
    rwa [he]
  · intro j k
    change star ((physicalShift H θ f t+∑ i : η,L i : Matrix ι ι ℂ) k j)=
      if (f j).2.2=(f k).2.2 then (physicalShift H θ f t+∑ i : η,L i : Matrix ι ι ℂ) j k
      else -(physicalShift H θ f t+∑ i : η,L i : Matrix ι ι ℂ) j k
    have hC := anyRetainedPhysicalShift_colour H θ hθ f t j k
    have hT (i : η) : star (L i k j)=if (f j).2.2=(f k).2.2 then L i j k else -L i j k :=
      anyRetained_lift_colour (e i) (fun u=>(f u).2.2) (S i) (hS i).2 j k
    simp only [Matrix.add_apply,Matrix.sum_apply,star_add,star_sum,hC,hT]
    split_ifs
    · rfl
    · rw [Finset.sum_neg_distrib]
      ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalPureTwoPortPolarRepresentationV1 bda2313cb4d1cafec892cb68c79370abfd37a02a; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidTwoAdjacent

lemma phase_star (u : ℝ) : star (phase u) = phase (-u) := by
  apply Complex.ext
  · simp only [Complex.star_def,Complex.conj_re,phase_re,Real.cos_neg]
  · simp only [Complex.star_def,Complex.conj_im,phase_im,Real.sin_neg]

lemma same_phase_exists (z : ℂ) : ∃ φ : ℝ,z=-(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (-z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg] at H
  change (‖z‖:ℂ)*phase (Complex.arg (-z))= -z at H
  linear_combination H

lemma cross_phase_exists (z : ℂ) : ∃ φ : ℝ,z= -Complex.I*(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (Complex.I*z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (Complex.I*z)
  rw [norm_mul,Complex.norm_I,one_mul] at H
  change (‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))=Complex.I*z at H
  calc
    _ = -Complex.I*(Complex.I*z) := by rw [←mul_assoc,neg_mul,←pow_two,Complex.I_sq]; ring
    _ = -Complex.I*((‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))) :=
      congrArg (fun q : ℂ => -Complex.I*q) H.symm
    _ = _ := by ring

end Astra2.BenzenoidTwoAdjacent

end
/- Exact own role source BenzenoidOriginalPureSameAndNegativePortAlignV1 f8d685d4453b65d16bf9f19048cfc7a926cc54dd; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

noncomputable def alignedSamePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,(‖T 0 1‖:ℂ);(‖T 0 1‖:ℂ),T 1 1]

/-- Rotate a PSD outside two-port correction to positive real cross
coupling. Rotating the remaining sector back preserves its *entire*
scalar data, and preserves the exact two-terminal determinant. -/
theorem align_same_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : T.IsHermitian) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedSamePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedSamePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hψ⟩ := same_phase_exists (-(T 0 1))
  have hz : T 0 1=(‖T 0 1‖:ℂ)*phase ψ := by
    simp only [norm_neg] at hψ
    linear_combination -hψ
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq' 
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0=star (T 0 1) := (hT.apply 1 0).symm
  have hTalign : alignedSamePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedSamePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(‖T 0 1‖:ℂ)*(q*star q) := by rw [hq,mul_one]
        _=T 0 1*star q := by rw [←mul_assoc]; exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0=(‖T 0 1‖:ℂ) := by
        calc
          _=q*star (T 0 1) := by rw [hT10]
          _=q*star ((‖T 0 1‖:ℂ)*q) := congrArg (fun z : ℂ=>q*star z) hz
          _=(‖T 0 1‖:ℂ)*(q*star q) := by
            rw [star_mul]
            have H : star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) := by simp [Complex.star_def]
            rw [H]
            ring
          _=_ := by rw [hq,mul_one]
      exact h.symm
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  refine ⟨Q,h₁,h₂,hTalign,?_,?_⟩
  · intro d S
    have Hdiag (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
      rw [hQ]
      unfold Q
      fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
      change star q*S 1 1*q=S 1 1
      rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
    have Hnorm : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
      rw [hQ]
      unfold Q
      simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S
    have heq : Qᴴ*(1+S+alignedSamePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedSamePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedSamePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedSamePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidSeparated

namespace Astra2.BenzenoidThreeAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def alignedNegativePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,-(‖T 0 1‖:ℂ);-(‖T 0 1‖:ℂ),T 1 1]

theorem align_negative_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : T.IsHermitian) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedNegativePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedNegativePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hz⟩ := same_phase_exists (T 0 1)
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq' 
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0=star (T 0 1) := (hT.apply 1 0).symm
  have hTalign : alignedNegativePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedNegativePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(-(‖T 0 1‖:ℂ))*(q*star q) := by rw [hq,mul_one]
        _=T 0 1*star q := by rw [←mul_assoc]; exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0=(-(‖T 0 1‖:ℂ)) := by
        calc
          _=q*star (T 0 1) := by rw [hT10]
          _=q*star ((-(‖T 0 1‖:ℂ))*q) := congrArg (fun z : ℂ=>q*star z) hz
          _=(-(‖T 0 1‖:ℂ))*(q*star q) := by
            rw [star_mul,star_neg]
            have H : star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) := by simp [Complex.star_def]
            rw [H]
            ring
          _=_ := by rw [hq,mul_one]
      exact h.symm
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  refine ⟨Q,h₁,h₂,hTalign,?_,?_⟩
  · intro d S
    have Hdiag (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
      rw [hQ]
      unfold Q
      fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
      change star q*S 1 1*q=S 1 1
      rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
    have Hnorm : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
      rw [hQ]
      unfold Q
      simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S
    have heq : Qᴴ*(1+S+alignedNegativePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedNegativePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedNegativePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedNegativePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidThreeAdjacent

end
/- Exact own role source BenzenoidOriginalPureOppositePortAlignmentV1 cbeddca32fd99208f523aefa335ca9553872292d; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def alignedOppositePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);-Complex.I*(‖T 0 1‖:ℂ),T 1 1]

/-- Rotate only the two actual boundary coordinates, with the
opposite-colour zero-phase direction arising from its real central
three-edge chain. Rotating the replacement sector back keeps all its
scalar data and its cross parity. -/
theorem align_opposite_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : star (T 1 0)= -T 0 1) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedOppositePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      (∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        ((∀ i,0 ≤ S i i) ∧ star (S 1 0)= -S 0 1)→
        (∀ i,0 ≤ (Qᴴ*S*Q) i i) ∧ star ((Qᴴ*S*Q) 1 0)= -(Qᴴ*S*Q) 0 1) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedOppositePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hz⟩ := cross_phase_exists (T 0 1)
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq'
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0= -star (T 0 1) := by
    simpa only [star_star,star_neg] using congrArg star hT
  have hTalign : alignedOppositePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedOppositePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(-Complex.I*(‖T 0 1‖:ℂ))*(q*star q) := by rw [hq,mul_one];ring
        _=T 0 1*star q := by rw [←mul_assoc];exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0= -Complex.I*(‖T 0 1‖:ℂ) := by
        calc
          _=q*(-star (T 0 1)) := by rw [hT10]
          _=q*(-star ((-Complex.I*(‖T 0 1‖:ℂ))*q)) :=
            congrArg (fun z : ℂ=>q*(-star z)) hz
          _=(-Complex.I*(‖T 0 1‖:ℂ))*(q*star q) := by
            rw [star_mul,star_mul,star_neg,
              show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I],
              show star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) by simp [Complex.star_def]]
            ring
          _=_ := by rw [hq,mul_one]
      rw [h]
      ring
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  have Hdiag (S : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
    rw [hQ]
    unfold Q
    fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
    change star q*S 1 1*q=S 1 1
    rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
  have Hnorm (S : Matrix (Fin 2) (Fin 2) ℂ) : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
    rw [hQ]
    unfold Q
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
  refine ⟨Q,h₁,h₂,hTalign,?_,?_,?_⟩
  · intro d S
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S hS
    refine ⟨fun i=>by rw [Hdiag];exact hS.1 i,?_⟩
    rw [hQ]
    unfold Q
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,star_mul,hS.2]
  · intro S
    have heq : Qᴴ*(1+S+alignedOppositePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedOppositePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedOppositePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedOppositePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalGenericAnyRetainedReplaceOnlyV1PurePolarV1NoUnusedFourierV1PureRootDataV1PureSectorsV2TripleNarrowV1 11e8ba52672831604381d6aef9774d66169556ed; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

lemma anyPhysicalLoad_zero (c : Fin 2→Bool) : AnyPhysicalLoadValid c 0 := by
  constructor
  · simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef)
  · intro j k
    simp

lemma anyPhysicalLoad_of_same_psd (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hc : c 0=c 1) (hT : T.PosSemidef) : AnyPhysicalLoadValid c T := by
  constructor
  · rw [hT.isHermitian.eq]
    exact hT.add hT
  · intro j k
    have H : c j=c k := by fin_cases j <;> fin_cases k <;> simp_all
    rw [if_pos H]
    exact hT.isHermitian.apply j k

lemma anyPhysicalLoad_of_cross (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hc : c 0≠c 1) (hT : (∀ j,0≤T j j) ∧ star (T 1 0)= -T 0 1) :
    AnyPhysicalLoadValid c T := by
  have H : TripleLoadValid 3 T := by simpa [TripleLoadValid] using hT
  refine ⟨triple_load_hermitianPart_psd 3 T H,?_⟩
  have h01 : star (T 0 1)= -T 1 0 := by
    have hh := congrArg star hT.2
    have hh' : T 1 0= -star (T 0 1) := by simpa only [star_star,star_neg] using hh
    rw [hh',neg_neg]
  have hdiag (j : Fin 2) : star (T j j)=T j j := by
    rw [real_of_complex_nonneg _ (hT.1 j)]
    simp [Complex.star_def]
  intro j k
  fin_cases j <;> fin_cases k <;> simp_all [hdiag,hT.2,h01,Ne.symm hc]

noncomputable def anyRetainedAlignedOutside (k : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) :=
  if k=3 then alignedNegativePort T else if k=1 then alignedSamePort T else alignedOppositePort T

/-- Two-terminal exterior rotation preserves the physical scalar
data and the correct actual colour signature. Kind 0 is an inactive
outside sector; its retained endpoints can still be opposite colours. -/
theorem anyRetained_load_alignment (c : Fin 2→Bool) (k : Fin 4)
    (hc : (c 0=c 1)↔k=1∨k=3) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (d : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : AnyPhysicalLoadValid c S) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,AnyPhysicalLoadValid c R ∧
      dataOf d R=dataOf d S ∧ (1+S+anyRetainedAlignedOutside k T).det=(1+R+T).det := by
  by_cases hsame : c 0=c 1
  · have hT' := anyPhysicalLoad_same_psd c T hT hsame
    have hS' := anyPhysicalLoad_same_psd c S hS hsame
    by_cases h3 : k=3
    · obtain ⟨Q,hq1,hq2,hTQ,hdata,hdet⟩ := align_negative_port_similarity T hT'.isHermitian
      refine ⟨Qᴴ*S*Q,anyPhysicalLoad_of_same_psd c _ hsame (hS'.conjTranspose_mul_mul_same Q),hdata _ _,?_⟩
      simpa [anyRetainedAlignedOutside,h3] using hdet S
    · have h1 : k=1 := by rcases hc.mp hsame with h|h;exact h;contradiction
      obtain ⟨Q,hq1,hq2,hTQ,hdata,hdet⟩ := align_same_port_similarity T hT'.isHermitian
      refine ⟨Qᴴ*S*Q,anyPhysicalLoad_of_same_psd c _ hsame (hS'.conjTranspose_mul_mul_same Q),hdata _ _,?_⟩
      simpa [anyRetainedAlignedOutside,h3,h1] using hdet S
  · have h3 : k≠3 := fun e=>hsame (hc.mpr (Or.inr e))
    have h1 : k≠1 := fun e=>hsame (hc.mpr (Or.inl e))
    have hT' := anyPhysicalLoad_cross_skew c T hT hsame
    have hS' := anyPhysicalLoad_cross_skew c S hS hsame
    obtain ⟨Q,hq1,hq2,hTQ,hdata,hvalid,hdet⟩ := align_opposite_port_similarity T hT'.2
    exact ⟨Qᴴ*S*Q,anyPhysicalLoad_of_cross c _ hsame (hvalid S hS'),hdata _ _,
      by simpa [anyRetainedAlignedOutside,h3,h1] using hdet S⟩

noncomputable def anyRetainedLoadCore {ι κ η : Type*} [DecidableEq ι] [Fintype η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (f : ι→Vertex) (t : ℝ)
    (e : η→(Fin 2⊕κ≃ι)) (S : η→Matrix (Fin 2) (Fin 2) ℂ) :=
  physicalShift H θ f t+∑ i,anyRetainedLift (e i) (S i)

noncomputable def anyRetainedLoadScore {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (f : ι→Vertex) (t : ℝ)
    (e : η→(Fin 2⊕κ≃ι)) (d : η→ℝ) (S : η→Matrix (Fin 2) (Fin 2) ℂ) :=
  (∏ i,d i)*(anyRetainedLoadCore H θ f t e S).det.re

lemma anyRetained_lift_zero {ι κ : Type*} (e : Fin 2⊕κ≃ι) :
    anyRetainedLift e 0=0 := by
  ext j k
  unfold anyRetainedLift
  cases hj : e.symm j <;> cases hk : e.symm k <;> simp [Matrix.submatrix_apply,hj,hk]

lemma anyRetained_lift_update {ι κ η : Type*} [DecidableEq ι] [Fintype η] [DecidableEq η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (f : ι→Vertex) (t : ℝ)
    (e : η→(Fin 2⊕κ≃ι)) (S : η→Matrix (Fin 2) (Fin 2) ℂ) (i : η) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLoadCore H θ f t e (Function.update S i R)=
      anyRetainedLoadCore H θ f t e (Function.update S i 0)+anyRetainedLift (e i) R := by
  classical
  have hf (X : Matrix (Fin 2) (Fin 2) ℂ) :
      ∑ j,anyRetainedLift (e j) (Function.update S i X j)=
        (∑ j∈Finset.univ.erase i,anyRetainedLift (e j) (S j))+anyRetainedLift (e i) X := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  unfold anyRetainedLoadCore
  rw [hf R,hf 0,anyRetained_lift_zero]
  abel

/-- Replace one genuine physical outside sector without altering any
other sector or the original retained angular graph. -/
theorem anyRetained_replace_one {ι κ η : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (e : η→(Fin 2⊕κ≃ι)) (kind : η→Fin 4)
    (hk : ∀ i,(f (e i (.inl 0))).2.2=(f (e i (.inl 1))).2.2 ↔ kind i=1∨kind i=3)
    (i : η) (d d' : η→ℝ) (S S' : η→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,AnyPhysicalLoadValid (fun k=>(f (e j (.inl k))).2.2) (S j))
    (hS' : ∀ j,AnyPhysicalLoadValid (fun k=>(f (e j (.inl k))).2.2) (S' j))
    (hd : ∀ j,0≤d j)
    (hmid : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,AnyPhysicalLoadValid (fun k=>(f (e i (.inl k))).2.2) T→
      d i*(1+S i+T).det.re ≤ d' i*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,AnyPhysicalLoadValid (fun k=>(f (e i (.inl k))).2.2) R ∧
      dataOf (d' i) R=dataOf (d' i) (S' i) ∧
      anyRetainedLoadScore H θ f t e d S≤
        anyRetainedLoadScore H θ f t e (Function.update d i (d' i)) (Function.update S i R) := by
  classical
  let O := anyRetainedLoadCore H θ f t e (Function.update S i 0)
  have hO (j : η) : AnyPhysicalLoadValid (fun k=>(f (e j (.inl k))).2.2) (Function.update S i 0 j) := by
    by_cases h : j=i
    · subst j; simpa using anyPhysicalLoad_zero (fun k=>(f (e i (.inl k))).2.2)
    · simpa [Function.update,h] using hS j
  obtain ⟨hK,hcol⟩ := anyRetainedPhysicalCore_valid H θ hθ f t e (Function.update S i 0) hO
  have hdO : 0<(anyRetainedOutsideD (e i) O).det :=
    anyRetained_outsideD_det_positive (e i) (fun u=>(f u).2.2) O hK hcol
  have hD : IsUnit (anyRetainedOutsideD (e i) O).det := isUnit_iff_ne_zero.mpr (ne_of_gt hdO)
  let T := anyRetainedOutsideLoad (e i) O
  have hT : AnyPhysicalLoadValid (fun k=>(f (e i (.inl k))).2.2) T :=
    anyRetained_outside_load_signature (e i) (fun u=>(f u).2.2) O hK hcol
  obtain ⟨R,hR,hdata,hdet⟩ :=
    anyRetained_load_alignment (fun k=>(f (e i (.inl k))).2.2) (kind i) (hk i) T hT (d' i) (S' i) (hS' i)
  let ds := Function.update d i (d' i)
  let Ss := Function.update S i R
  have hsplit : anyRetainedLoadCore H θ f t e S=O+anyRetainedLift (e i) (S i) := by
    simpa [Function.update_eq_self,O] using anyRetained_lift_update H θ f t e S i (S i)
  have hsplit' : anyRetainedLoadCore H θ f t e Ss=O+anyRetainedLift (e i) R :=
    anyRetained_lift_update H θ f t e S i R
  let z := (anyRetainedOutsideD (e i) O).det
  have hz : 0 ≤ z.re := (RCLike.pos_iff.mp hdO).1.le
  have hzi : z.im=0 := (RCLike.pos_iff.mp hdO).2
  have hf : (anyRetainedLoadCore H θ f t e S).det.re=z.re*(1+S i+T).det.re := by
    rw [hsplit,anyRetained_outside_det_factor (e i) O hD]
    change (z*(1+S i+T).det).re=_
    simp [Complex.mul_re,hzi]
  have hf' : (anyRetainedLoadCore H θ f t e Ss).det.re=z.re*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re := by
    rw [hsplit',anyRetained_outside_det_factor (e i) O hD]
    change (z*(1+R+T).det).re=_
    rw [←hdet]
    simp [Complex.mul_re,hzi]
  have hprod (f : η→ℝ) (v : ℝ) :
      ∏ j,Function.update f i v j=(∏ j∈Finset.univ.erase i,f j)*v := by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  have hpd : (∏ j,d j)=(∏ j∈Finset.univ.erase i,d j)*d i := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hpds : (∏ j,ds j)=(∏ j∈Finset.univ.erase i,d j)*d' i := hprod d _
  have hP : 0 ≤ ∏ j∈Finset.univ.erase i,d j := Finset.prod_nonneg (fun _ _=>hd _)
  refine ⟨R,hR,hdata,?_⟩
  change (∏ j,d j)*(anyRetainedLoadCore H θ f t e S).det.re ≤ (∏ j,ds j)*(anyRetainedLoadCore H θ f t e Ss).det.re
  rw [hpd,hpds,hf,hf']
  have H := mul_le_mul_of_nonneg_left (hmid T hT) (mul_nonneg hP hz)
  calc
    _=((∏ j∈Finset.univ.erase i,d j)*z.re)*(d i*(1+S i+T).det.re) := by ring
    _ ≤ ((∏ j∈Finset.univ.erase i,d j)*z.re)*
        (d' i*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re) := H
    _=_ := by ring

/-- All actual sector substitutions preserve scalar data of the zero-phase
target, while each intermediate retained phase remains free. -/
theorem anyRetained_replace_all_rotated {ι κ η : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (ports : η→(Fin 2⊕κ≃ι)) (kind : η→Fin 4)
    (hkind : ∀ i,(f (ports i (.inl 0))).2.2=(f (ports i (.inl 1))).2.2 ↔ kind i=1∨kind i=3)
    (d d' : η→ℝ) (S S' : η→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (S j))
    (hS' : ∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (S' j))
    (hd : ∀ j,0≤d j) (hd' : ∀ j,0≤d' j)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),AnyPhysicalLoadValid (fun k=>(f (ports i (.inl k))).2.2) T→
      d i*(1+S i+T).det.re≤d' i*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re) :
    ∃ R : η→Matrix (Fin 2) (Fin 2) ℂ,
      (∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (R j)) ∧
      (∀ j,dataOf (d' j) (R j)=dataOf (d' j) (S' j)) ∧
      anyRetainedLoadScore H θ f t ports d S≤anyRetainedLoadScore H θ f t ports d' R := by
  classical
  have hex (J : Finset (η)) :
      ∃ (e : η→ℝ) (R : η → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j,0 ≤ e j) ∧ (∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (R j)) ∧
        (∀ j∈J,e j=d' j ∧ dataOf (e j) (R j)=dataOf (d' j) (S' j)) ∧
        (∀ j∉J,e j=d j ∧ R j=S j) ∧
        anyRetainedLoadScore H θ f t ports d S ≤ anyRetainedLoadScore H θ f t ports e R := by
    induction J using Finset.induction_on with
    | empty => exact ⟨d,S,hd,hS,by simp,fun _ _=>⟨rfl,rfl⟩,le_rfl⟩
    | @insert k J hk ih =>
      obtain ⟨e,R,he,hR,hJ,hnot,hscore⟩ := ih
      have hm (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : AnyPhysicalLoadValid (fun l=>(f (ports k (.inl l))).2.2) T) :
          e k*(1+R k+T).det.re ≤ d' k*(1+S' k+anyRetainedAlignedOutside (kind k) T).det.re := by
        obtain ⟨hed,hRs⟩ := hnot k hk
        rw [hed,hRs]
        exact hmid k T hT
      obtain ⟨A,hA,hdata,hcomp⟩ :=
        anyRetained_replace_one H θ hθ f t ports kind hkind k e d' R S' hR hS' he hm
      let e' := Function.update e k (d' k)
      let R' := Function.update R k A
      refine ⟨e',R',?_,?_,?_,?_,hscore.trans hcomp⟩
      · intro j
        by_cases h : j=k
        · subst j;simpa [e'] using hd' k
        · simpa [e',Function.update,h] using he j
      · intro j
        by_cases h : j=k
        · subst j;simpa [R'] using hA
        · simpa [R',Function.update,h] using hR j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact ⟨by simp [e'],by simpa [e',R'] using hdata⟩
        · have h : j≠k := fun hh=>hk (hh ▸ hj)
          simpa [e',R',Function.update,h] using hJ j hj
      · intro j hj
        have h : j≠k := fun hh=>hj (Finset.mem_insert.mpr (Or.inl hh))
        have hn : j∉J := fun hmem=>hj (Finset.mem_insert_of_mem hmem)
        simpa [e',R',Function.update,h] using hnot j hn
  obtain ⟨e,R,he,hR,hJ,hnot,hscore⟩ := hex Finset.univ
  have hed : e=d' := funext (fun j=>(hJ j (Finset.mem_univ _)).1)
  have hdata (i : η) : dataOf (e i) (R i)=dataOf (d' i) (S' i) :=
    (hJ i (Finset.mem_univ _)).2
  subst e
  exact ⟨R,hR,hdata,hscore⟩
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalMixedRetainedReindexV2CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1RosterSplitV1c7GaugeOriginV1b4c9f44980 9d2135cb09e3fb24a139d0cb3db2803fcb79f803; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Each pair of actual sector ports is first; the other four ports
and all six original centers form its ten-vertex complement. -/
def sixRingPhysicalKind (i:Fin 7) : Fin 4 := if i=0 then 0 else 2
def sixRingPhysicalRetainedOutsideOrder (i : Fin 7) : Fin 10 → Fin 6⊕Fin 6 :=
  ![![.inl 2,.inl 3,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5],![.inl 2,.inl 3,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5],![.inl 0,.inl 3,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5],![.inl 0,.inl 1,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5],![.inl 0,.inl 1,.inl 2,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5],![.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5],![.inl 1,.inl 2,.inl 3,.inl 4,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5]] i

def sixRingPhysicalSectorRetainedMap (i : Fin 7) : Fin 2⊕Fin 10 → Fin 6⊕Fin 6 :=
  Sum.elim (fun j=>.inl (sixRingFullEnds i j)) (sixRingPhysicalRetainedOutsideOrder i)

lemma sixRingPhysicalSectorRetainedMap_bijective (i : Fin 7) :
    Function.Bijective (sixRingPhysicalSectorRetainedMap i) := by
  fin_cases i <;> decide +kernel

noncomputable def sixRingPhysicalSectorRetainedEquiv (i : Fin 7) : Fin 2⊕Fin 10 ≃ Fin 6⊕Fin 6 :=
  Equiv.ofBijective _ (sixRingPhysicalSectorRetainedMap_bijective i)

lemma sixRingPhysicalSectorRetainedEquiv_left (i : Fin 7) (j : Fin 2) :
    sixRingPhysicalSectorRetainedEquiv i (.inl j)=Sum.inl (sixRingFullEnds i j) := rfl

lemma sixRingPhysicalSectorRetainedEquiv_right_ne (i : Fin 7) (k : Fin 10) (j : Fin 2) :
    sixRingPhysicalSectorRetainedEquiv i (.inr k)≠Sum.inl (sixRingFullEnds i j) := by
  intro h
  have E := (sixRingPhysicalSectorRetainedEquiv i).injective
    (h.trans (sixRingPhysicalSectorRetainedEquiv_left i j).symm)
  cases E

lemma sixRingPhysicalLiftSector_left_left (i : Fin 7) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (j k : Fin 2) :
    sixRingPhysicalLiftSector i T
      (sixRingPhysicalSectorRetainedEquiv i (.inl j))
      (sixRingPhysicalSectorRetainedEquiv i (.inl k))=T j k := by
  have hn : sixRingFullEnds i 1≠sixRingFullEnds i 0 := by
    intro h
    exact (by decide : (1 : Fin 2)≠0) (sixRingFullEnds_injective i h)
  rw [sixRingPhysicalSectorRetainedEquiv_left,sixRingPhysicalSectorRetainedEquiv_left]
  fin_cases j <;> fin_cases k <;>
    simp [sixRingPhysicalLiftSector,sixRingPhysicalTerminalLift,hn,Ne.symm hn]

lemma sixRingPhysicalLiftSector_right_row (i : Fin 7) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 10) (v : Fin 6⊕Fin 6) :
    sixRingPhysicalLiftSector i T (sixRingPhysicalSectorRetainedEquiv i (.inr k)) v=0 := by
  rcases h : sixRingPhysicalSectorRetainedEquiv i (.inr k) with u|u
  · have hn0 : u≠sixRingFullEnds i 0 := fun e=>sixRingPhysicalSectorRetainedEquiv_right_ne i k 0
      (h.trans (congrArg Sum.inl e))
    have hn1 : u≠sixRingFullEnds i 1 := fun e=>sixRingPhysicalSectorRetainedEquiv_right_ne i k 1
      (h.trans (congrArg Sum.inl e))
    rcases v with v|v <;> simp [sixRingPhysicalLiftSector,sixRingPhysicalTerminalLift,hn0,hn1]
  · rcases v with v|v <;> simp [sixRingPhysicalLiftSector]

lemma sixRingPhysicalLiftSector_right_col (i : Fin 7) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 10) (u : Fin 6⊕Fin 6) :
    sixRingPhysicalLiftSector i T u (sixRingPhysicalSectorRetainedEquiv i (.inr k))=0 := by
  rcases h : sixRingPhysicalSectorRetainedEquiv i (.inr k) with v|v
  · have hn0 : v≠sixRingFullEnds i 0 := fun e=>sixRingPhysicalSectorRetainedEquiv_right_ne i k 0
      (h.trans (congrArg Sum.inl e))
    have hn1 : v≠sixRingFullEnds i 1 := fun e=>sixRingPhysicalSectorRetainedEquiv_right_ne i k 1
      (h.trans (congrArg Sum.inl e))
    rcases u with u|u <;> simp [sixRingPhysicalLiftSector,sixRingPhysicalTerminalLift,hn0,hn1]
  · rcases u with u|u <;> simp [sixRingPhysicalLiftSector]

theorem sixRingPhysicalLiftSector_generic (i : Fin 7) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLift (sixRingPhysicalSectorRetainedEquiv i) T=sixRingPhysicalLiftSector i T := by
  ext u v
  obtain ⟨j,rfl⟩:=(sixRingPhysicalSectorRetainedEquiv i).surjective u
  obtain ⟨k,rfl⟩:=(sixRingPhysicalSectorRetainedEquiv i).surjective v
  rcases j with j|j <;> rcases k with k|k <;>
    simp [anyRetainedLift,Matrix.submatrix_apply,sixRingPhysicalLiftSector_left_left,
      sixRingPhysicalLiftSector_right_row,sixRingPhysicalLiftSector_right_col]

theorem sixRingPhysicalSectorRetained_colour (a b : ℤ) (i : Fin 7) :
    (sixRingVertex a b (sixRingPhysicalSectorRetainedEquiv i (.inl 0))).2.2=
    (sixRingVertex a b (sixRingPhysicalSectorRetainedEquiv i (.inl 1))).2.2 ↔
      sixRingPhysicalKind i=1∨sixRingPhysicalKind i=3 := by
  rw [sixRingPhysicalSectorRetainedEquiv_left,sixRingPhysicalSectorRetainedEquiv_left]
  fin_cases i <;> simp [sixRingVertex,sixRingPort,sixRingFullEnds,sixRingPhysicalKind]

lemma sixRingPhysicalLoadRetained_generic (H : Finset Cell) (a b : ℤ)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) (S : Fin 7→Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLoadCore H θ (sixRingVertex a b) t sixRingPhysicalSectorRetainedEquiv S=
      sixRingPhysicalLoadRetained H a b θ t S := by
  simp [anyRetainedLoadCore,sixRingPhysicalLoadRetained,sixRingPhysicalLiftSector_generic]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedSumV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpecRosterSplitV108UniqueOriginV19629b3e4d9EdgeOriginV1GaugeOriginV1 e5d5b4058521fe4275be7836cc3fb5535262c12e; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit

lemma sixRingFin7_sum {α : Type*} [AddCommMonoid α] (f : Fin 7→α) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  simp [Fin.sum_univ_succ,add_assoc]
lemma sixRing_retained_center_edge_iff {H:Finset Cell}{a b:ℤ}
    (hC:closedFullCluster H (sixRingCluster a b))(i j:Fin 6):
    IsEdge H (sixRingCenter a b i) (sixRingCenter a b j) ↔
      lace (sixRingCenter a b i) (sixRingCenter a b j) :=
  sixRingPhysical_global_edge_iff_lace hC (.inr i) (.inr j)
lemma sixRing_retained_center_port_iff {H:Finset Cell}{a b:ℤ}
    (hC:closedFullCluster H (sixRingCluster a b))(i j:Fin 6):
    IsEdge H (sixRingCenter a b i) (sixRingPort a b j) ↔ j=i :=
  (sixRingPhysical_global_edge_iff_lace hC (.inr i) (.inl j)).trans
    (sixRing_port_center_lace_iff a b j i)
lemma sixRing_retained_port_center_iff {H:Finset Cell}{a b:ℤ}
    (hC:closedFullCluster H (sixRingCluster a b))(i j:Fin 6):
    IsEdge H (sixRingPort a b i) (sixRingCenter a b j) ↔ i=j := by
  exact ⟨fun h=>(sixRing_retained_center_port_iff hC j i).mp (physical_edge_symm h),
    fun h=>physical_edge_symm ((sixRing_retained_center_port_iff hC j i).mpr h)⟩
lemma sixRing_retained_ports_noedge {H:Finset Cell}{a b:ℤ}
    (hC:closedFullCluster H (sixRingCluster a b))(i j:Fin 6):
    ¬IsEdge H (sixRingPort a b i) (sixRingPort a b j) := by
  intro h
  exact (sixRing_port_lace_iff a b i j).mp ((sixRingPhysical_global_edge_iff_lace hC (.inl i) (.inl j)).mp h)
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow00ActualOriginV1 2d15695d3ec599e4c99503f86bbb92cc5578f78e; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_0
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 0 j=ringMatrix v φ 0 j := by
  classical
  have heCC := sixRing_retained_center_edge_iff hC
  have heCP := sixRing_retained_center_port_iff hC
  have hePC := sixRing_retained_port_center_iff hC
  have hePP := sixRing_retained_ports_noedge hC
  have hc01 : θ (sixRingCenter a b 0) (sixRingCenter a b 1)=0 := hgC 0
  have hc10 : θ (sixRingCenter a b 1) (sixRingCenter a b 0)=0 := by rw [hθ,hc01,neg_zero]
  have hc12 : θ (sixRingCenter a b 1) (sixRingCenter a b 2)=0 := hgC 1
  have hc21 : θ (sixRingCenter a b 2) (sixRingCenter a b 1)=0 := by rw [hθ,hc12,neg_zero]
  have hc23 : θ (sixRingCenter a b 2) (sixRingCenter a b 3)=0 := hgC 2
  have hc32 : θ (sixRingCenter a b 3) (sixRingCenter a b 2)=0 := by rw [hθ,hc23,neg_zero]
  have hc34 : θ (sixRingCenter a b 3) (sixRingCenter a b 4)=0 := hgC 3
  have hc43 : θ (sixRingCenter a b 4) (sixRingCenter a b 3)=0 := by rw [hθ,hc34,neg_zero]
  have hc45 : θ (sixRingCenter a b 4) (sixRingCenter a b 5)=0 := hgC 4
  have hc54 : θ (sixRingCenter a b 5) (sixRingCenter a b 4)=0 := by rw [hθ,hc45,neg_zero]
  have hp0 : θ (sixRingPort a b 0) (sixRingCenter a b 0)=0 := by rw [hθ,hgP,neg_zero]
  have hp1 : θ (sixRingPort a b 1) (sixRingCenter a b 1)=0 := by rw [hθ,hgP,neg_zero]
  have hp2 : θ (sixRingPort a b 2) (sixRingCenter a b 2)=0 := by rw [hθ,hgP,neg_zero]
  have hp3 : θ (sixRingPort a b 3) (sixRingCenter a b 3)=0 := by rw [hθ,hgP,neg_zero]
  have hp4 : θ (sixRingPort a b 4) (sixRingCenter a b 4)=0 := by rw [hθ,hgP,neg_zero]
  have hp5 : θ (sixRingPort a b 5) (sixRingCenter a b 5)=0 := by rw [hθ,hgP,neg_zero]
  have hflux' : θ (sixRingCenter a b 0) (sixRingCenter a b 5)= -φ 0 := by rw [hθ,hflux]
  fin_cases j <;>
    simp [sixRingPhysicalLoadRetained,sixRingPhysicalRetainedEquiv,sixRingPhysicalRetainedOrder,
      sixRingPhysicalScalarSector,sixRingPhysicalLiftSector,sixRingPhysicalTerminalLift,sixRingFullEnds,
      physicalShift,physicalAdj,sixRingVertex,heCC,heCP,hePC,hePP,sixRing_center_lace_iff,
      phaseZ,phase,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,sixRingFin7_sum,ringMatrix,
      hgP,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54,hp0,hp1,hp2,hp3,hp4,hp5] <;>
    push_cast <;> ring <;> simp
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow01ActualOriginV1 9bd7fd8ff6cfada53b3e68f2a7dd7a31b76fb44a; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_1
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 1 j=ringMatrix v φ 1 j := by
  classical
  have heCC := sixRing_retained_center_edge_iff hC
  have heCP := sixRing_retained_center_port_iff hC
  have hePC := sixRing_retained_port_center_iff hC
  have hePP := sixRing_retained_ports_noedge hC
  have hc01 : θ (sixRingCenter a b 0) (sixRingCenter a b 1)=0 := hgC 0
  have hc10 : θ (sixRingCenter a b 1) (sixRingCenter a b 0)=0 := by rw [hθ,hc01,neg_zero]
  have hc12 : θ (sixRingCenter a b 1) (sixRingCenter a b 2)=0 := hgC 1
  have hc21 : θ (sixRingCenter a b 2) (sixRingCenter a b 1)=0 := by rw [hθ,hc12,neg_zero]
  have hc23 : θ (sixRingCenter a b 2) (sixRingCenter a b 3)=0 := hgC 2
  have hc32 : θ (sixRingCenter a b 3) (sixRingCenter a b 2)=0 := by rw [hθ,hc23,neg_zero]
  have hc34 : θ (sixRingCenter a b 3) (sixRingCenter a b 4)=0 := hgC 3
  have hc43 : θ (sixRingCenter a b 4) (sixRingCenter a b 3)=0 := by rw [hθ,hc34,neg_zero]
  have hc45 : θ (sixRingCenter a b 4) (sixRingCenter a b 5)=0 := hgC 4
  have hc54 : θ (sixRingCenter a b 5) (sixRingCenter a b 4)=0 := by rw [hθ,hc45,neg_zero]
  have hp0 : θ (sixRingPort a b 0) (sixRingCenter a b 0)=0 := by rw [hθ,hgP,neg_zero]
  have hp1 : θ (sixRingPort a b 1) (sixRingCenter a b 1)=0 := by rw [hθ,hgP,neg_zero]
  have hp2 : θ (sixRingPort a b 2) (sixRingCenter a b 2)=0 := by rw [hθ,hgP,neg_zero]
  have hp3 : θ (sixRingPort a b 3) (sixRingCenter a b 3)=0 := by rw [hθ,hgP,neg_zero]
  have hp4 : θ (sixRingPort a b 4) (sixRingCenter a b 4)=0 := by rw [hθ,hgP,neg_zero]
  have hp5 : θ (sixRingPort a b 5) (sixRingCenter a b 5)=0 := by rw [hθ,hgP,neg_zero]
  have hflux' : θ (sixRingCenter a b 0) (sixRingCenter a b 5)= -φ 0 := by rw [hθ,hflux]
  fin_cases j <;>
    simp [sixRingPhysicalLoadRetained,sixRingPhysicalRetainedEquiv,sixRingPhysicalRetainedOrder,
      sixRingPhysicalScalarSector,sixRingPhysicalLiftSector,sixRingPhysicalTerminalLift,sixRingFullEnds,
      physicalShift,physicalAdj,sixRingVertex,heCC,heCP,hePC,hePP,sixRing_center_lace_iff,
      phaseZ,phase,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,sixRingFin7_sum,ringMatrix,
      hgP,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54,hp0,hp1,hp2,hp3,hp4,hp5] <;>
    push_cast <;> ring <;> simp
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow02ActualOriginLowV1 0f47b6cb446ea48a4ce3550ec7d79170e40b35e4; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_2_low
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 6):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 2 (Fin.castAdd 6 j)=ringMatrix v φ 2 (Fin.castAdd 6 j) := by
  classical
  have heCC := sixRing_retained_center_edge_iff hC
  have heCP := sixRing_retained_center_port_iff hC
  have hePC := sixRing_retained_port_center_iff hC
  have hePP := sixRing_retained_ports_noedge hC
  have hc01 : θ (sixRingCenter a b 0) (sixRingCenter a b 1)=0 := hgC 0
  have hc10 : θ (sixRingCenter a b 1) (sixRingCenter a b 0)=0 := by rw [hθ,hc01,neg_zero]
  have hc12 : θ (sixRingCenter a b 1) (sixRingCenter a b 2)=0 := hgC 1
  have hc21 : θ (sixRingCenter a b 2) (sixRingCenter a b 1)=0 := by rw [hθ,hc12,neg_zero]
  have hc23 : θ (sixRingCenter a b 2) (sixRingCenter a b 3)=0 := hgC 2
  have hc32 : θ (sixRingCenter a b 3) (sixRingCenter a b 2)=0 := by rw [hθ,hc23,neg_zero]
  have hc34 : θ (sixRingCenter a b 3) (sixRingCenter a b 4)=0 := hgC 3
  have hc43 : θ (sixRingCenter a b 4) (sixRingCenter a b 3)=0 := by rw [hθ,hc34,neg_zero]
  have hc45 : θ (sixRingCenter a b 4) (sixRingCenter a b 5)=0 := hgC 4
  have hc54 : θ (sixRingCenter a b 5) (sixRingCenter a b 4)=0 := by rw [hθ,hc45,neg_zero]
  have hp0 : θ (sixRingPort a b 0) (sixRingCenter a b 0)=0 := by rw [hθ,hgP,neg_zero]
  have hp1 : θ (sixRingPort a b 1) (sixRingCenter a b 1)=0 := by rw [hθ,hgP,neg_zero]
  have hp2 : θ (sixRingPort a b 2) (sixRingCenter a b 2)=0 := by rw [hθ,hgP,neg_zero]
  have hp3 : θ (sixRingPort a b 3) (sixRingCenter a b 3)=0 := by rw [hθ,hgP,neg_zero]
  have hp4 : θ (sixRingPort a b 4) (sixRingCenter a b 4)=0 := by rw [hθ,hgP,neg_zero]
  have hp5 : θ (sixRingPort a b 5) (sixRingCenter a b 5)=0 := by rw [hθ,hgP,neg_zero]
  have hflux' : θ (sixRingCenter a b 0) (sixRingCenter a b 5)= -φ 0 := by rw [hθ,hflux]
  fin_cases j <;>
    simp [Fin.castAdd,Fin.natAdd,sixRingPhysicalLoadRetained,sixRingPhysicalRetainedEquiv,sixRingPhysicalRetainedOrder,
      sixRingPhysicalScalarSector,sixRingPhysicalLiftSector,sixRingPhysicalTerminalLift,sixRingFullEnds,
      physicalShift,physicalAdj,sixRingVertex,heCC,heCP,hePC,hePP,sixRing_center_lace_iff,
      phaseZ,phase,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,sixRingFin7_sum,ringMatrix,
      hgP,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54,hp0,hp1,hp2,hp3,hp4,hp5] <;>
    push_cast <;> ring <;> simp
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow02ActualOriginHighFirstV1 bb6172f3abc1c2b0b44953619ced01d9be896587; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_2_high_first
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 3):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 2 (Fin.natAdd 6 (Fin.castAdd 3 j))=ringMatrix v φ 2 (Fin.natAdd 6 (Fin.castAdd 3 j)) := by
  classical
  have heCC := sixRing_retained_center_edge_iff hC
  have heCP := sixRing_retained_center_port_iff hC
  have hePC := sixRing_retained_port_center_iff hC
  have hePP := sixRing_retained_ports_noedge hC
  have hc01 : θ (sixRingCenter a b 0) (sixRingCenter a b 1)=0 := hgC 0
  have hc10 : θ (sixRingCenter a b 1) (sixRingCenter a b 0)=0 := by rw [hθ,hc01,neg_zero]
  have hc12 : θ (sixRingCenter a b 1) (sixRingCenter a b 2)=0 := hgC 1
  have hc21 : θ (sixRingCenter a b 2) (sixRingCenter a b 1)=0 := by rw [hθ,hc12,neg_zero]
  have hc23 : θ (sixRingCenter a b 2) (sixRingCenter a b 3)=0 := hgC 2
  have hc32 : θ (sixRingCenter a b 3) (sixRingCenter a b 2)=0 := by rw [hθ,hc23,neg_zero]
  have hc34 : θ (sixRingCenter a b 3) (sixRingCenter a b 4)=0 := hgC 3
  have hc43 : θ (sixRingCenter a b 4) (sixRingCenter a b 3)=0 := by rw [hθ,hc34,neg_zero]
  have hc45 : θ (sixRingCenter a b 4) (sixRingCenter a b 5)=0 := hgC 4
  have hc54 : θ (sixRingCenter a b 5) (sixRingCenter a b 4)=0 := by rw [hθ,hc45,neg_zero]
  have hp0 : θ (sixRingPort a b 0) (sixRingCenter a b 0)=0 := by rw [hθ,hgP,neg_zero]
  have hp1 : θ (sixRingPort a b 1) (sixRingCenter a b 1)=0 := by rw [hθ,hgP,neg_zero]
  have hp2 : θ (sixRingPort a b 2) (sixRingCenter a b 2)=0 := by rw [hθ,hgP,neg_zero]
  have hp3 : θ (sixRingPort a b 3) (sixRingCenter a b 3)=0 := by rw [hθ,hgP,neg_zero]
  have hp4 : θ (sixRingPort a b 4) (sixRingCenter a b 4)=0 := by rw [hθ,hgP,neg_zero]
  have hp5 : θ (sixRingPort a b 5) (sixRingCenter a b 5)=0 := by rw [hθ,hgP,neg_zero]
  have hflux' : θ (sixRingCenter a b 0) (sixRingCenter a b 5)= -φ 0 := by rw [hθ,hflux]
  fin_cases j <;>
    simp [Fin.castAdd,Fin.natAdd,sixRingPhysicalLoadRetained,sixRingPhysicalRetainedEquiv,sixRingPhysicalRetainedOrder,
      sixRingPhysicalScalarSector,sixRingPhysicalLiftSector,sixRingPhysicalTerminalLift,sixRingFullEnds,
      physicalShift,physicalAdj,sixRingVertex,heCC,heCP,hePC,hePP,sixRing_center_lace_iff,
      phaseZ,phase,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,sixRingFin7_sum,ringMatrix,
      hgP,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54,hp0,hp1,hp2,hp3,hp4,hp5] <;>
    push_cast <;> ring <;> simp
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow02ActualOriginHighLastDirectV1 c934f6f9abe99da502882c9a2ac6fe4954daf61f; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_2_high_last
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 3):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 2 (Fin.natAdd 6 (Fin.natAdd 3 j))=ringMatrix v φ 2 (Fin.natAdd 6 (Fin.natAdd 3 j)) := by
  classical
  have H (k : Fin 6) (hk:k≠2) :
      sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 2) (.inl k)=0 := by
    rw [sixRingPhysicalLoadRetained,Matrix.add_apply,sixRingPhysicalRetainedSum_center_left,add_zero]
    have hn : ¬IsEdge H (sixRingCenter a b 2) (sixRingPort a b k) :=
      fun h=>hk ((sixRing_retained_center_port_iff hC 2 k).mp h)
    simp [physicalShift,physicalAdj,sixRingVertex,Matrix.one_apply,hn]
  fin_cases j
  · exact H 3 (by decide)
  · exact H 4 (by decide)
  · exact H 5 (by decide)
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow02ActualOriginHighSplitV3 ed7a63b4e02f169d3efc3e54a35a5c4bbda2bb75; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_2_high
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 6):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 2 (Fin.natAdd 6 j)=ringMatrix v φ 2 (Fin.natAdd 6 j) := by
  fin_cases j
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high_first hC θ hθ hgC hgP v φ hflux 0
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high_first hC θ hθ hgC hgP v φ hflux 1
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high_first hC θ hθ hgC hgP v φ hflux 2
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high_last hC θ hθ hgC hgP v φ hflux 0
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high_last hC θ hθ hgC hgP v φ hflux 1
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high_last hC θ hθ hgC hgP v φ hflux 2
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow02ActualOriginSplitV4 effe9dd6fd624c8257b0932336e702f1712546c2; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_2
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 2 j=ringMatrix v φ 2 j := by
  fin_cases j
  · exact sixRingPhysicalLoadRetained_scalar_row_2_low hC θ hθ hgC hgP v φ hflux 0
  · exact sixRingPhysicalLoadRetained_scalar_row_2_low hC θ hθ hgC hgP v φ hflux 1
  · exact sixRingPhysicalLoadRetained_scalar_row_2_low hC θ hθ hgC hgP v φ hflux 2
  · exact sixRingPhysicalLoadRetained_scalar_row_2_low hC θ hθ hgC hgP v φ hflux 3
  · exact sixRingPhysicalLoadRetained_scalar_row_2_low hC θ hθ hgC hgP v φ hflux 4
  · exact sixRingPhysicalLoadRetained_scalar_row_2_low hC θ hθ hgC hgP v φ hflux 5
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high hC θ hθ hgC hgP v φ hflux 0
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high hC θ hθ hgC hgP v φ hflux 1
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high hC θ hθ hgC hgP v φ hflux 2
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high hC θ hθ hgC hgP v φ hflux 3
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high hC θ hθ hgC hgP v φ hflux 4
  · exact sixRingPhysicalLoadRetained_scalar_row_2_high hC θ hθ hgC hgP v φ hflux 5
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedCenterEntriesDirectV2 49b29fd6b994bd8799618b0070e1542ddf060eda; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit

local instance (u v:Vertex):Decidable (lace u v):=by unfold lace;infer_instance

/-- The selected original retained center-to-port entries receive no exterior load. -/
theorem sixRingPhysicalRetained_center_port_direct {H:Finset Cell}{a b:ℤ}
    (hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (t:ℝ)(S:Fin 7→Matrix (Fin 2) (Fin 2) ℂ)(i k:Fin 6):
    sixRingPhysicalLoadRetained H a b θ t S (.inr i) (.inl k)=
      if k=i then Complex.I*(t:ℂ) else 0 := by
  classical
  rw [sixRingPhysicalLoadRetained,Matrix.add_apply,sixRingPhysicalRetainedSum_center_left,add_zero]
  have he := sixRing_retained_center_port_iff hC i k
  by_cases hk:k=i
  · subst k
    simp [physicalShift,physicalAdj,sixRingVertex,he,phaseZ,phase,hgP]
  · have hn:¬IsEdge H (sixRingCenter a b i) (sixRingPort a b k):=fun h=>hk (he.mp h)
    simp [physicalShift,physicalAdj,sixRingVertex,hn,hk]

/-- Every original center-center entry is its true lattice lace, with no exterior load. -/
theorem sixRingPhysicalRetained_center_center_direct {H:Finset Cell}{a b:ℤ}
    (hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(t:ℝ)(S:Fin 7→Matrix (Fin 2) (Fin 2) ℂ)(i k:Fin 6):
    sixRingPhysicalLoadRetained H a b θ t S (.inr i) (.inr k)=
      (if i=k then 1 else 0)+(Complex.I*(t:ℂ))*(if lace (sixRingCenter a b i) (sixRingCenter a b k) then phaseZ θ (sixRingCenter a b i) (sixRingCenter a b k) else 0) := by
  classical
  rw [sixRingPhysicalLoadRetained,Matrix.add_apply,sixRingPhysicalRetainedSum_center_left,add_zero]
  simp [physicalShift,physicalAdj,sixRingVertex,sixRing_retained_center_edge_iff hC,Matrix.one_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow03ActualOriginCenterDirectLowV1 7ce42c3d635bd510fb515901be959aeb164fd93c; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_3_low
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 6):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 3 (Fin.castAdd 6 j)=ringMatrix v φ 3 (Fin.castAdd 6 j) := by
  classical
  have heCC := sixRing_retained_center_edge_iff hC
  have heCP := sixRing_retained_center_port_iff hC
  have hePC := sixRing_retained_port_center_iff hC
  have hePP := sixRing_retained_ports_noedge hC
  have hc01 : θ (sixRingCenter a b 0) (sixRingCenter a b 1)=0 := hgC 0
  have hc10 : θ (sixRingCenter a b 1) (sixRingCenter a b 0)=0 := by rw [hθ,hc01,neg_zero]
  have hc12 : θ (sixRingCenter a b 1) (sixRingCenter a b 2)=0 := hgC 1
  have hc21 : θ (sixRingCenter a b 2) (sixRingCenter a b 1)=0 := by rw [hθ,hc12,neg_zero]
  have hc23 : θ (sixRingCenter a b 2) (sixRingCenter a b 3)=0 := hgC 2
  have hc32 : θ (sixRingCenter a b 3) (sixRingCenter a b 2)=0 := by rw [hθ,hc23,neg_zero]
  have hc34 : θ (sixRingCenter a b 3) (sixRingCenter a b 4)=0 := hgC 3
  have hc43 : θ (sixRingCenter a b 4) (sixRingCenter a b 3)=0 := by rw [hθ,hc34,neg_zero]
  have hc45 : θ (sixRingCenter a b 4) (sixRingCenter a b 5)=0 := hgC 4
  have hc54 : θ (sixRingCenter a b 5) (sixRingCenter a b 4)=0 := by rw [hθ,hc45,neg_zero]
  have hp0 : θ (sixRingPort a b 0) (sixRingCenter a b 0)=0 := by rw [hθ,hgP,neg_zero]
  have hp1 : θ (sixRingPort a b 1) (sixRingCenter a b 1)=0 := by rw [hθ,hgP,neg_zero]
  have hp2 : θ (sixRingPort a b 2) (sixRingCenter a b 2)=0 := by rw [hθ,hgP,neg_zero]
  have hp3 : θ (sixRingPort a b 3) (sixRingCenter a b 3)=0 := by rw [hθ,hgP,neg_zero]
  have hp4 : θ (sixRingPort a b 4) (sixRingCenter a b 4)=0 := by rw [hθ,hgP,neg_zero]
  have hp5 : θ (sixRingPort a b 5) (sixRingCenter a b 5)=0 := by rw [hθ,hgP,neg_zero]
  have hflux' : θ (sixRingCenter a b 0) (sixRingCenter a b 5)= -φ 0 := by rw [hθ,hflux]
  fin_cases j
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inr 0)=ringMatrix v φ 3 0
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inr 1)=ringMatrix v φ 3 1
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inr 2)=ringMatrix v φ 3 2
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inr 3)=ringMatrix v φ 3 3
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inr 4)=ringMatrix v φ 3 4
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inr 5)=ringMatrix v φ 3 5
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow03ActualOriginCenterDirectHighV1 166a820d6056eef29e1df24302f561dbacc537d7; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_3_high
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 6):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 3 (Fin.natAdd 6 j)=ringMatrix v φ 3 (Fin.natAdd 6 j) := by
  classical
  have heCC := sixRing_retained_center_edge_iff hC
  have heCP := sixRing_retained_center_port_iff hC
  have hePC := sixRing_retained_port_center_iff hC
  have hePP := sixRing_retained_ports_noedge hC
  have hc01 : θ (sixRingCenter a b 0) (sixRingCenter a b 1)=0 := hgC 0
  have hc10 : θ (sixRingCenter a b 1) (sixRingCenter a b 0)=0 := by rw [hθ,hc01,neg_zero]
  have hc12 : θ (sixRingCenter a b 1) (sixRingCenter a b 2)=0 := hgC 1
  have hc21 : θ (sixRingCenter a b 2) (sixRingCenter a b 1)=0 := by rw [hθ,hc12,neg_zero]
  have hc23 : θ (sixRingCenter a b 2) (sixRingCenter a b 3)=0 := hgC 2
  have hc32 : θ (sixRingCenter a b 3) (sixRingCenter a b 2)=0 := by rw [hθ,hc23,neg_zero]
  have hc34 : θ (sixRingCenter a b 3) (sixRingCenter a b 4)=0 := hgC 3
  have hc43 : θ (sixRingCenter a b 4) (sixRingCenter a b 3)=0 := by rw [hθ,hc34,neg_zero]
  have hc45 : θ (sixRingCenter a b 4) (sixRingCenter a b 5)=0 := hgC 4
  have hc54 : θ (sixRingCenter a b 5) (sixRingCenter a b 4)=0 := by rw [hθ,hc45,neg_zero]
  have hp0 : θ (sixRingPort a b 0) (sixRingCenter a b 0)=0 := by rw [hθ,hgP,neg_zero]
  have hp1 : θ (sixRingPort a b 1) (sixRingCenter a b 1)=0 := by rw [hθ,hgP,neg_zero]
  have hp2 : θ (sixRingPort a b 2) (sixRingCenter a b 2)=0 := by rw [hθ,hgP,neg_zero]
  have hp3 : θ (sixRingPort a b 3) (sixRingCenter a b 3)=0 := by rw [hθ,hgP,neg_zero]
  have hp4 : θ (sixRingPort a b 4) (sixRingCenter a b 4)=0 := by rw [hθ,hgP,neg_zero]
  have hp5 : θ (sixRingPort a b 5) (sixRingCenter a b 5)=0 := by rw [hθ,hgP,neg_zero]
  have hflux' : θ (sixRingCenter a b 0) (sixRingCenter a b 5)= -φ 0 := by rw [hθ,hflux]
  fin_cases j
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inl 0)=ringMatrix v φ 3 6
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inl 1)=ringMatrix v φ 3 7
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inl 2)=ringMatrix v φ 3 8
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inl 3)=ringMatrix v φ 3 9
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inl 4)=ringMatrix v φ 3 10
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 3) (.inl 5)=ringMatrix v φ 3 11
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow03ActualOriginCenterDirectSplitV1 547ec9d27c17c1fc67fd4baf8e460d30c55c57e5; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_3
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 3 j=ringMatrix v φ 3 j := by
  refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
  · intro k
    exact sixRingPhysicalLoadRetained_scalar_row_3_low hC θ hθ hgC hgP v φ hflux k
  · intro k
    exact sixRingPhysicalLoadRetained_scalar_row_3_high hC θ hθ hgC hgP v φ hflux k
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow04ActualOriginCenterDirectLowV1 242f5bc33f96102a131b5dd3fb501f5f5e880e41; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_4_low
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 6):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 4 (Fin.castAdd 6 j)=ringMatrix v φ 4 (Fin.castAdd 6 j) := by
  classical
  have heCC := sixRing_retained_center_edge_iff hC
  have heCP := sixRing_retained_center_port_iff hC
  have hePC := sixRing_retained_port_center_iff hC
  have hePP := sixRing_retained_ports_noedge hC
  have hc01 : θ (sixRingCenter a b 0) (sixRingCenter a b 1)=0 := hgC 0
  have hc10 : θ (sixRingCenter a b 1) (sixRingCenter a b 0)=0 := by rw [hθ,hc01,neg_zero]
  have hc12 : θ (sixRingCenter a b 1) (sixRingCenter a b 2)=0 := hgC 1
  have hc21 : θ (sixRingCenter a b 2) (sixRingCenter a b 1)=0 := by rw [hθ,hc12,neg_zero]
  have hc23 : θ (sixRingCenter a b 2) (sixRingCenter a b 3)=0 := hgC 2
  have hc32 : θ (sixRingCenter a b 3) (sixRingCenter a b 2)=0 := by rw [hθ,hc23,neg_zero]
  have hc34 : θ (sixRingCenter a b 3) (sixRingCenter a b 4)=0 := hgC 3
  have hc43 : θ (sixRingCenter a b 4) (sixRingCenter a b 3)=0 := by rw [hθ,hc34,neg_zero]
  have hc45 : θ (sixRingCenter a b 4) (sixRingCenter a b 5)=0 := hgC 4
  have hc54 : θ (sixRingCenter a b 5) (sixRingCenter a b 4)=0 := by rw [hθ,hc45,neg_zero]
  have hp0 : θ (sixRingPort a b 0) (sixRingCenter a b 0)=0 := by rw [hθ,hgP,neg_zero]
  have hp1 : θ (sixRingPort a b 1) (sixRingCenter a b 1)=0 := by rw [hθ,hgP,neg_zero]
  have hp2 : θ (sixRingPort a b 2) (sixRingCenter a b 2)=0 := by rw [hθ,hgP,neg_zero]
  have hp3 : θ (sixRingPort a b 3) (sixRingCenter a b 3)=0 := by rw [hθ,hgP,neg_zero]
  have hp4 : θ (sixRingPort a b 4) (sixRingCenter a b 4)=0 := by rw [hθ,hgP,neg_zero]
  have hp5 : θ (sixRingPort a b 5) (sixRingCenter a b 5)=0 := by rw [hθ,hgP,neg_zero]
  have hflux' : θ (sixRingCenter a b 0) (sixRingCenter a b 5)= -φ 0 := by rw [hθ,hflux]
  fin_cases j
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inr 0)=ringMatrix v φ 4 0
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inr 1)=ringMatrix v φ 4 1
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inr 2)=ringMatrix v φ 4 2
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inr 3)=ringMatrix v φ 4 3
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inr 4)=ringMatrix v φ 4 4
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inr 5)=ringMatrix v φ 4 5
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow04ActualOriginCenterDirectHighV1 6217f9bdcd6c51e81e1d2abe219dd79373c5c022; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_4_high
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 6):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 4 (Fin.natAdd 6 j)=ringMatrix v φ 4 (Fin.natAdd 6 j) := by
  classical
  have heCC := sixRing_retained_center_edge_iff hC
  have heCP := sixRing_retained_center_port_iff hC
  have hePC := sixRing_retained_port_center_iff hC
  have hePP := sixRing_retained_ports_noedge hC
  have hc01 : θ (sixRingCenter a b 0) (sixRingCenter a b 1)=0 := hgC 0
  have hc10 : θ (sixRingCenter a b 1) (sixRingCenter a b 0)=0 := by rw [hθ,hc01,neg_zero]
  have hc12 : θ (sixRingCenter a b 1) (sixRingCenter a b 2)=0 := hgC 1
  have hc21 : θ (sixRingCenter a b 2) (sixRingCenter a b 1)=0 := by rw [hθ,hc12,neg_zero]
  have hc23 : θ (sixRingCenter a b 2) (sixRingCenter a b 3)=0 := hgC 2
  have hc32 : θ (sixRingCenter a b 3) (sixRingCenter a b 2)=0 := by rw [hθ,hc23,neg_zero]
  have hc34 : θ (sixRingCenter a b 3) (sixRingCenter a b 4)=0 := hgC 3
  have hc43 : θ (sixRingCenter a b 4) (sixRingCenter a b 3)=0 := by rw [hθ,hc34,neg_zero]
  have hc45 : θ (sixRingCenter a b 4) (sixRingCenter a b 5)=0 := hgC 4
  have hc54 : θ (sixRingCenter a b 5) (sixRingCenter a b 4)=0 := by rw [hθ,hc45,neg_zero]
  have hp0 : θ (sixRingPort a b 0) (sixRingCenter a b 0)=0 := by rw [hθ,hgP,neg_zero]
  have hp1 : θ (sixRingPort a b 1) (sixRingCenter a b 1)=0 := by rw [hθ,hgP,neg_zero]
  have hp2 : θ (sixRingPort a b 2) (sixRingCenter a b 2)=0 := by rw [hθ,hgP,neg_zero]
  have hp3 : θ (sixRingPort a b 3) (sixRingCenter a b 3)=0 := by rw [hθ,hgP,neg_zero]
  have hp4 : θ (sixRingPort a b 4) (sixRingCenter a b 4)=0 := by rw [hθ,hgP,neg_zero]
  have hp5 : θ (sixRingPort a b 5) (sixRingCenter a b 5)=0 := by rw [hθ,hgP,neg_zero]
  have hflux' : θ (sixRingCenter a b 0) (sixRingCenter a b 5)= -φ 0 := by rw [hθ,hflux]
  fin_cases j
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inl 0)=ringMatrix v φ 4 6
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inl 1)=ringMatrix v φ 4 7
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inl 2)=ringMatrix v φ 4 8
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inl 3)=ringMatrix v φ 4 9
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inl 4)=ringMatrix v φ 4 10
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 4) (.inl 5)=ringMatrix v φ 4 11
    rw [sixRingPhysicalRetained_center_port_direct hC θ hgP]
    simp [ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow04ActualOriginCenterDirectSplitV1 83c9c023ad2cf4b8647da196bcd974b814691669; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_4
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 4 j=ringMatrix v φ 4 j := by
  refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
  · intro k
    exact sixRingPhysicalLoadRetained_scalar_row_4_low hC θ hθ hgC hgP v φ hflux k
  · intro k
    exact sixRingPhysicalLoadRetained_scalar_row_4_high hC θ hθ hgC hgP v φ hflux k
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow05ActualOriginCenterDirectLowV1 f236e90c7354736683f059218a5bfbbcaefa1516; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_5_low
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 6):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 5 (Fin.castAdd 6 j)=ringMatrix v φ 5 (Fin.castAdd 6 j) := by
  classical
  have heCC := sixRing_retained_center_edge_iff hC
  have heCP := sixRing_retained_center_port_iff hC
  have hePC := sixRing_retained_port_center_iff hC
  have hePP := sixRing_retained_ports_noedge hC
  have hc01 : θ (sixRingCenter a b 0) (sixRingCenter a b 1)=0 := hgC 0
  have hc10 : θ (sixRingCenter a b 1) (sixRingCenter a b 0)=0 := by rw [hθ,hc01,neg_zero]
  have hc12 : θ (sixRingCenter a b 1) (sixRingCenter a b 2)=0 := hgC 1
  have hc21 : θ (sixRingCenter a b 2) (sixRingCenter a b 1)=0 := by rw [hθ,hc12,neg_zero]
  have hc23 : θ (sixRingCenter a b 2) (sixRingCenter a b 3)=0 := hgC 2
  have hc32 : θ (sixRingCenter a b 3) (sixRingCenter a b 2)=0 := by rw [hθ,hc23,neg_zero]
  have hc34 : θ (sixRingCenter a b 3) (sixRingCenter a b 4)=0 := hgC 3
  have hc43 : θ (sixRingCenter a b 4) (sixRingCenter a b 3)=0 := by rw [hθ,hc34,neg_zero]
  have hc45 : θ (sixRingCenter a b 4) (sixRingCenter a b 5)=0 := hgC 4
  have hc54 : θ (sixRingCenter a b 5) (sixRingCenter a b 4)=0 := by rw [hθ,hc45,neg_zero]
  have hp0 : θ (sixRingPort a b 0) (sixRingCenter a b 0)=0 := by rw [hθ,hgP,neg_zero]
  have hp1 : θ (sixRingPort a b 1) (sixRingCenter a b 1)=0 := by rw [hθ,hgP,neg_zero]
  have hp2 : θ (sixRingPort a b 2) (sixRingCenter a b 2)=0 := by rw [hθ,hgP,neg_zero]
  have hp3 : θ (sixRingPort a b 3) (sixRingCenter a b 3)=0 := by rw [hθ,hgP,neg_zero]
  have hp4 : θ (sixRingPort a b 4) (sixRingCenter a b 4)=0 := by rw [hθ,hgP,neg_zero]
  have hp5 : θ (sixRingPort a b 5) (sixRingCenter a b 5)=0 := by rw [hθ,hgP,neg_zero]
  have hflux' : θ (sixRingCenter a b 0) (sixRingCenter a b 5)= -φ 0 := by rw [hθ,hflux]
  fin_cases j
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 5) (.inr 0)=ringMatrix v φ 5 0
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 5) (.inr 1)=ringMatrix v φ 5 1
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 5) (.inr 2)=ringMatrix v φ 5 2
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 5) (.inr 3)=ringMatrix v φ 5 3
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 5) (.inr 4)=ringMatrix v φ 5 4
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
  · change sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ) (.inr 5) (.inr 5)=ringMatrix v φ 5 5
    rw [sixRingPhysicalRetained_center_center_direct hC]
    simp [sixRing_center_lace_iff,ringMatrix,phaseZ,phase,hflux,hflux',hc01,hc10,hc12,hc21,hc23,hc32,hc34,hc43,hc45,hc54] <;> push_cast <;> ring <;> simp
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingScalarCenter5PortRowV1 254463d310899a9c0dfb33840bd1c4f9225e62a5; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
/-- Exact last original scalar center row's six port entries, established
in the actual narrow finite scalar matrix context. -/
theorem ringMatrix_center5_ports_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 5 (Fin.natAdd 6 j)=if j=5 then Complex.I*(v 0:ℂ) else 0 := by
  fin_cases j <;> simp [ringMatrix,phase]
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedEquivActualOrderDirectV1 b8cc0263d73a6635dc8eb3be5755ba1edab029e2; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
/-- The actual retained coordinate order uses centers then ports. -/
theorem sixRingPhysicalRetainedEquiv_center_direct (j:Fin 6):
    sixRingPhysicalRetainedEquiv (Fin.castAdd 6 j)=.inr j := by
  fin_cases j <;> rfl
theorem sixRingPhysicalRetainedEquiv_port_direct (j:Fin 6):
    sixRingPhysicalRetainedEquiv (Fin.natAdd 6 j)=.inl j := by
  fin_cases j <;> rfl
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow05ActualOriginCenterDirectHighGenericV3 b8f6d51425bc8027f6bb615b2843c3b77459227b; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_5_high
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 6):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 5 (Fin.natAdd 6 j)=ringMatrix v φ 5 (Fin.natAdd 6 j) := by
  rw [Matrix.submatrix_apply]
  have e:sixRingPhysicalRetainedEquiv (5:Fin 12) = .inr 5 := rfl
  rw [e,sixRingPhysicalRetainedEquiv_port_direct,
    sixRingPhysicalRetained_center_port_direct hC θ hgP,ringMatrix_center5_ports_direct]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow05ActualOriginCenterDirectSplitV3 dccf8bef675aa7451ac72c6947a62bce4321ea86; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_5
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 5 j=ringMatrix v φ 5 j := by
  refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
  · intro k
    exact sixRingPhysicalLoadRetained_scalar_row_5_low hC θ hθ hgC hgP v φ hflux k
  · intro k
    exact sixRingPhysicalLoadRetained_scalar_row_5_high hC θ hθ hgC hgP v φ hflux k
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedPortEntriesDirectV1 6a3d6d512d27f85150ff4869afc6dea351076057; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit

/-- The selected original retained port-to-center entries are exact physical
unit laces and receive no exterior-sector load. -/
theorem sixRingPhysicalRetained_port_center_direct {H:Finset Cell}{a b:ℤ}
    (hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (t:ℝ)(S:Fin 7→Matrix (Fin 2) (Fin 2) ℂ)(i k:Fin 6):
    sixRingPhysicalLoadRetained H a b θ t S (.inl i) (.inr k)=
      if i=k then Complex.I*(t:ℂ) else 0 := by
  classical
  rw [sixRingPhysicalLoadRetained,Matrix.add_apply,sixRingPhysicalRetainedSum_center_right,add_zero]
  have he := sixRing_retained_port_center_iff hC i k
  by_cases hk:i=k
  · subst k
    have hg : θ (sixRingPort a b i) (sixRingCenter a b i)=0 := by rw [hθ,hgP,neg_zero]
    simp [physicalShift,physicalAdj,sixRingVertex,he,phaseZ,phase,hg]
  · have hn:¬IsEdge H (sixRingPort a b i) (sixRingCenter a b k):=fun h=>hk (he.mp h)
    simp [physicalShift,physicalAdj,sixRingVertex,hn,hk]

/-- Every original retained port-to-port entry is its diagonal identity and
the true sum of seven exterior sector lifts; no port-port physical lace. -/
theorem sixRingPhysicalRetained_port_port_direct {H:Finset Cell}{a b:ℤ}
    (hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(t:ℝ)(S:Fin 7→Matrix (Fin 2) (Fin 2) ℂ)(i k:Fin 6):
    sixRingPhysicalLoadRetained H a b θ t S (.inl i) (.inl k)=
      (if i=k then 1 else 0)+∑ j,sixRingPhysicalTerminalLift j (S j) i k := by
  classical
  have hn := sixRing_retained_ports_noedge hC i k
  simp [sixRingPhysicalLoadRetained,physicalShift,physicalAdj,sixRingVertex,hn,sixRingPhysicalLiftSector,
    Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingScalarPortBlockDataActualV1 1e15af0501e9a32a35fc3ff0640d0b89fc0eff20; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
def ringPureFullEnds : Fin 7→Fin 2→Fin 6 :=
  ![![0,1],![0,1],![1,2],![2,3],![3,4],![4,5],![5,0]]
noncomputable def ringPureScalarSector (v : Fin 19→ℝ)(φ : Fin 7→ℝ) :
    Fin 7→Matrix (Fin 2) (Fin 2) ℂ :=
  ![0,
    !![(((v 0)^2*v 1:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 3:ℝ):ℂ))*phase (φ 1);(-Complex.I*(((v 0)^2*v 3:ℝ):ℂ))*phase (-φ 1),(((v 0)^2*v 2:ℝ):ℂ)],
    !![(((v 0)^2*v 4:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 6:ℝ):ℂ))*phase (φ 2);(-Complex.I*(((v 0)^2*v 6:ℝ):ℂ))*phase (-φ 2),(((v 0)^2*v 5:ℝ):ℂ)],
    !![(((v 0)^2*v 7:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 9:ℝ):ℂ))*phase (φ 3);(-Complex.I*(((v 0)^2*v 9:ℝ):ℂ))*phase (-φ 3),(((v 0)^2*v 8:ℝ):ℂ)],
    !![(((v 0)^2*v 10:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 12:ℝ):ℂ))*phase (φ 4);(-Complex.I*(((v 0)^2*v 12:ℝ):ℂ))*phase (-φ 4),(((v 0)^2*v 11:ℝ):ℂ)],
    !![(((v 0)^2*v 13:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 15:ℝ):ℂ))*phase (φ 5);(-Complex.I*(((v 0)^2*v 15:ℝ):ℂ))*phase (-φ 5),(((v 0)^2*v 14:ℝ):ℂ)],
    !![(((v 0)^2*v 16:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 18:ℝ):ℂ))*phase (φ 6);(-Complex.I*(((v 0)^2*v 18:ℝ):ℂ))*phase (-φ 6),(((v 0)^2*v 17:ℝ):ℂ)]]

def ringPureTerminalLift (i : Fin 7) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ := fun u v=>
      if u=ringPureFullEnds i 0 then
        if v=ringPureFullEnds i 0 then S 0 0 else if v=ringPureFullEnds i 1 then S 0 1 else 0
      else if u=ringPureFullEnds i 1 then
        if v=ringPureFullEnds i 0 then S 1 0 else if v=ringPureFullEnds i 1 then S 1 1 else 0
      else 0

lemma ringPureFin7_sum {α : Type*} [AddCommMonoid α] (f : Fin 7→α) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  simp [Fin.sum_univ_succ,add_assoc]
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort0CenterRowV1 1ac9024bf3e902bba98828258f20982faefd17d4; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port0_centers_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 6 (Fin.castAdd 6 j)=if (0:Fin 6)=j then Complex.I*(v 0:ℂ) else 0 := by
  fin_cases j <;> simp [ringMatrix,phase]
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow06ActualOriginPortDirectLowScalarFactorV2 f347b4b47b02566af9f6073296e2bbc6c9f5a8bc; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_6_low
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 6):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 6 (Fin.castAdd 6 j)=ringMatrix v φ 6 (Fin.castAdd 6 j) := by
  rw [Matrix.submatrix_apply]
  have e:sixRingPhysicalRetainedEquiv (6:Fin 12) = .inl 0 := rfl
  rw [e,sixRingPhysicalRetainedEquiv_center_direct,
    sixRingPhysicalRetained_port_center_direct hC θ hθ hgP,ringMatrix_port0_centers_direct]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingScalarPort0PortRowFirstV1 08b699d53a545f38c28fb360ada384d117d7c3c3; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port0_ports_first (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 6 (Fin.natAdd 6 (Fin.castAdd 3 j))=(if (0:Fin 6)=(Fin.castAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 0 (Fin.castAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort0PortRowLastV1 bf20d876430bab807054d5a241674f62888dc362; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port0_ports_last (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 6 (Fin.natAdd 6 (Fin.natAdd 3 j))=(if (0:Fin 6)=(Fin.natAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 0 (Fin.natAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort0PortRowJoinV2 45f9b95f09a3fb1354865d5836e1b2a452eed695; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port0_ports_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 6 (Fin.natAdd 6 j)=(if (0:Fin 6)=j then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 0 j := by
  refine Fin.addCases (m:=3) (n:=3) ?_ ?_ j
  · intro k
    exact ringMatrix_port0_ports_first v φ k
  · intro k
    exact ringMatrix_port0_ports_last v φ k
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow06ActualOriginPortDirectHighScalarFactorV3 7b5fcf1b6c50ef6890d27f5b5017ef52f2769af6; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_6_high
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 6):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 6 (Fin.natAdd 6 j)=ringMatrix v φ 6 (Fin.natAdd 6 j) := by
  rw [Matrix.submatrix_apply]
  have e:sixRingPhysicalRetainedEquiv (6:Fin 12) = .inl 0 := rfl
  rw [e,sixRingPhysicalRetainedEquiv_port_direct,sixRingPhysicalRetained_port_port_direct hC]
  change ((if (0:Fin 6)=j then 1 else 0)+∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 0 j)=ringMatrix v φ 6 (Fin.natAdd 6 j)
  exact (ringMatrix_port0_ports_direct v φ j).symm
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow06ActualOriginPortDirectSplitScalarFactorV3 fc426757f11310dae870ff82be0e3928b98cd939; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_6
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 6 j=ringMatrix v φ 6 j := by
  refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
  · intro k
    exact sixRingPhysicalLoadRetained_scalar_row_6_low hC θ hθ hgC hgP v φ hflux k
  · intro k
    exact sixRingPhysicalLoadRetained_scalar_row_6_high hC θ hθ hgC hgP v φ hflux k
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedPortRowOfScalarBlocksV1 ae49738dd4e50dbdc4801577fd0099774f36c01f; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_port_row_of_blocks
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(i:Fin 6)
    (hLow:∀ j:Fin 6,ringMatrix v φ (Fin.natAdd 6 i) (Fin.castAdd 6 j)=if i=j then Complex.I*(v 0:ℂ) else 0)
    (hHigh:∀ j:Fin 6,ringMatrix v φ (Fin.natAdd 6 i) (Fin.natAdd 6 j)=(if i=j then 1 else 0)+
      ∑ k,ringPureTerminalLift k (ringPureScalarSector v φ k) i j)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) (Fin.natAdd 6 i) j=ringMatrix v φ (Fin.natAdd 6 i) j := by
  refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
  · intro k
    rw [Matrix.submatrix_apply,sixRingPhysicalRetainedEquiv_port_direct i,sixRingPhysicalRetainedEquiv_center_direct k,
      sixRingPhysicalRetained_port_center_direct hC θ hθ hgP,hLow]
  · intro k
    rw [Matrix.submatrix_apply,sixRingPhysicalRetainedEquiv_port_direct i,sixRingPhysicalRetainedEquiv_port_direct k,
      sixRingPhysicalRetained_port_port_direct hC]
    change ((if i=k then 1 else 0)+∑ l,ringPureTerminalLift l (ringPureScalarSector v φ l) i k)=ringMatrix v φ (Fin.natAdd 6 i) (Fin.natAdd 6 k)
    exact (hHigh k).symm
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingScalarPort1CenterRowV1 7f895e592394ad97e29aa80502bb324f485d8bf0; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port1_centers_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 7 (Fin.castAdd 6 j)=if (1:Fin 6)=j then Complex.I*(v 0:ℂ) else 0 := by
  fin_cases j <;> simp [ringMatrix,phase]
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort1PortRowFirstV1 42c3fc0d8ab5e771e1ce5c4bc7f72108252a2fc1; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port1_ports_first (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 7 (Fin.natAdd 6 (Fin.castAdd 3 j))=(if (1:Fin 6)=(Fin.castAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 1 (Fin.castAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort1PortRowLastV1 e4988b77a0eef937974b51f7b5c0daed9e5c0c2c; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port1_ports_last (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 7 (Fin.natAdd 6 (Fin.natAdd 3 j))=(if (1:Fin 6)=(Fin.natAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 1 (Fin.natAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort1PortRowJoinV1 750d56e137fc0c346e51e99cd29bd97acc0e39e0; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port1_ports_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 7 (Fin.natAdd 6 j)=(if (1:Fin 6)=j then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 1 j := by
  refine Fin.addCases (m:=3) (n:=3) ?_ ?_ j
  · intro k
    exact ringMatrix_port1_ports_first v φ k
  · intro k
    exact ringMatrix_port1_ports_last v φ k
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow07ActualOriginPortScalarBlockGenericV1 bde3e63805942890f92212e5d8e30f7fb7435f59; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_7
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 7 j=ringMatrix v φ 7 j := by
  exact sixRingPhysicalLoadRetained_scalar_port_row_of_blocks hC θ hθ hgP v φ (1:Fin 6)
    (ringMatrix_port1_centers_direct v φ) (ringMatrix_port1_ports_direct v φ) j
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingScalarPort2CenterRowV1 dd0d356697f54c1146128805605ac85629ec1983; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port2_centers_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 8 (Fin.castAdd 6 j)=if (2:Fin 6)=j then Complex.I*(v 0:ℂ) else 0 := by
  fin_cases j <;> simp [ringMatrix,phase]
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort2PortRowFirstV1 aaedbdaf4bdec834a33d3552d96be09bf62a2b81; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port2_ports_first (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 8 (Fin.natAdd 6 (Fin.castAdd 3 j))=(if (2:Fin 6)=(Fin.castAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 2 (Fin.castAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort2PortRowLastV1 3385ace4ed18715b4978fb5a61da6899ccd4c3c8; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port2_ports_last (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 8 (Fin.natAdd 6 (Fin.natAdd 3 j))=(if (2:Fin 6)=(Fin.natAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 2 (Fin.natAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort2PortRowJoinV1 4fafdc8a03f6316877ed1de2597f50fa13c400d2; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port2_ports_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 8 (Fin.natAdd 6 j)=(if (2:Fin 6)=j then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 2 j := by
  refine Fin.addCases (m:=3) (n:=3) ?_ ?_ j
  · intro k
    exact ringMatrix_port2_ports_first v φ k
  · intro k
    exact ringMatrix_port2_ports_last v φ k
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow08ActualOriginPortScalarBlockGenericV1 b4ccd9bb7ac83e98258b738dae6af6eb8a2c39da; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_8
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 8 j=ringMatrix v φ 8 j := by
  exact sixRingPhysicalLoadRetained_scalar_port_row_of_blocks hC θ hθ hgP v φ (2:Fin 6)
    (ringMatrix_port2_centers_direct v φ) (ringMatrix_port2_ports_direct v φ) j
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingScalarPort3CenterRowV1 0b90c113a28f194a793e0260a47fdf756f412a1e; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port3_centers_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 9 (Fin.castAdd 6 j)=if (3:Fin 6)=j then Complex.I*(v 0:ℂ) else 0 := by
  fin_cases j <;> simp [ringMatrix,phase]
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort3PortRowFirstV1 b5ad213e549a4d585e41909b9d723778bc0f50cc; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port3_ports_first (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 9 (Fin.natAdd 6 (Fin.castAdd 3 j))=(if (3:Fin 6)=(Fin.castAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 3 (Fin.castAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort3PortRowLastV1 f261005e53eb39f4b3ca6f6e870fca783b6a8559; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port3_ports_last (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 9 (Fin.natAdd 6 (Fin.natAdd 3 j))=(if (3:Fin 6)=(Fin.natAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 3 (Fin.natAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort3PortRowJoinV1 471e09927824ad01ffadfc48aa0a51e3ed2eb0ab; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port3_ports_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 9 (Fin.natAdd 6 j)=(if (3:Fin 6)=j then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 3 j := by
  refine Fin.addCases (m:=3) (n:=3) ?_ ?_ j
  · intro k
    exact ringMatrix_port3_ports_first v φ k
  · intro k
    exact ringMatrix_port3_ports_last v φ k
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow09ActualOriginPortScalarBlockGenericV1 bbb259cc93ceb04f9bdb049c7dce1258869a7ad9; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_9
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 9 j=ringMatrix v φ 9 j := by
  exact sixRingPhysicalLoadRetained_scalar_port_row_of_blocks hC θ hθ hgP v φ (3:Fin 6)
    (ringMatrix_port3_centers_direct v φ) (ringMatrix_port3_ports_direct v φ) j
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingScalarPort4CenterRowV1 e82bb099055cf691c269cce60888d978c55ac2ae; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port4_centers_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 10 (Fin.castAdd 6 j)=if (4:Fin 6)=j then Complex.I*(v 0:ℂ) else 0 := by
  fin_cases j <;> simp [ringMatrix,phase]
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort4PortRowFirstV1 5f6eba489378c9a24c073c7fb81b69a322f74368; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port4_ports_first (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 10 (Fin.natAdd 6 (Fin.castAdd 3 j))=(if (4:Fin 6)=(Fin.castAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 4 (Fin.castAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort4PortRowLastV1 83abb878ed3b39a27c605f5ca3ee1d923db0e26a; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port4_ports_last (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 10 (Fin.natAdd 6 (Fin.natAdd 3 j))=(if (4:Fin 6)=(Fin.natAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 4 (Fin.natAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort4PortRowJoinV1 bc5ff40c25e74ba5e4a6585d26d119be8e8885d3; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port4_ports_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 10 (Fin.natAdd 6 j)=(if (4:Fin 6)=j then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 4 j := by
  refine Fin.addCases (m:=3) (n:=3) ?_ ?_ j
  · intro k
    exact ringMatrix_port4_ports_first v φ k
  · intro k
    exact ringMatrix_port4_ports_last v φ k
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow10ActualOriginPortScalarBlockGenericV1 c97086290d0526dd410bec12addce2c141973360; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_10
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 10 j=ringMatrix v φ 10 j := by
  exact sixRingPhysicalLoadRetained_scalar_port_row_of_blocks hC θ hθ hgP v φ (4:Fin 6)
    (ringMatrix_port4_centers_direct v φ) (ringMatrix_port4_ports_direct v φ) j
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingScalarPort5CenterRowV1 6392bdc5b1a47275e691faa3a956a4bf97d2cbbf; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port5_centers_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 11 (Fin.castAdd 6 j)=if (5:Fin 6)=j then Complex.I*(v 0:ℂ) else 0 := by
  fin_cases j <;> simp [ringMatrix,phase]
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort5PortRowFirstV1 06125891f368587c44fd01d5186c0055e6b28a65; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port5_ports_first (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 11 (Fin.natAdd 6 (Fin.castAdd 3 j))=(if (5:Fin 6)=(Fin.castAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 5 (Fin.castAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort5PortRowLastV1 d8ed1f182675c529b0f114eb9fbd75969f55d520; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port5_ports_last (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 3):
    ringMatrix v φ 11 (Fin.natAdd 6 (Fin.natAdd 3 j))=(if (5:Fin 6)=(Fin.natAdd 3 j) then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 5 (Fin.natAdd 3 j) := by
  classical
  fin_cases j <;> simp [ringPureScalarSector,ringPureTerminalLift,ringPureFullEnds,ringPureFin7_sum,ringMatrix,phase] <;> push_cast <;> ring <;> simp
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingScalarPort5PortRowJoinV1 4e0bfe8e6768cd60cbbb6df10f41ad6c17a0a641; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Matrix
open scoped BigOperators
theorem ringMatrix_port5_ports_direct (v:Fin 19→ℝ)(φ:Fin 7→ℝ)(j:Fin 6):
    ringMatrix v φ 11 (Fin.natAdd 6 j)=(if (5:Fin 6)=j then 1 else 0)+
      ∑ i,ringPureTerminalLift i (ringPureScalarSector v φ i) 5 j := by
  refine Fin.addCases (m:=3) (n:=3) ?_ ?_ j
  · intro k
    exact ringMatrix_port5_ports_first v φ k
  · intro k
    exact ringMatrix_port5_ports_last v φ k
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedRow11ActualOriginPortScalarBlockGenericV1 ce06b685777eeb39d425f552014c14c0783feb85; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar_row_11
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    (j:Fin 12):
    ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv) 11 j=ringMatrix v φ 11 j := by
  exact sixRingPhysicalLoadRetained_scalar_port_row_of_blocks hC θ hθ hgP v φ (5:Fin 6)
    (ringMatrix_port5_centers_direct v φ) (ringMatrix_port5_ports_direct v φ) j
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalRetainedCompleteV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndeRosterSplitV18bAllRowsV1d5c8382592 150349fb775ceb8617ea31ffe5e37dcef8f720da; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit
theorem sixRingPhysicalLoadRetained_scalar
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (v:Fin 19→ℝ)(φ:Fin 7→ℝ)
    (hflux:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0)
    : ((sixRingPhysicalLoadRetained H a b θ (v 0) (sixRingPhysicalScalarSector v φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv)=ringMatrix v φ := by
  ext i j
  fin_cases i
  · exact sixRingPhysicalLoadRetained_scalar_row_0 hC θ hθ hgC hgP v φ hflux j
  · exact sixRingPhysicalLoadRetained_scalar_row_1 hC θ hθ hgC hgP v φ hflux j
  · exact sixRingPhysicalLoadRetained_scalar_row_2 hC θ hθ hgC hgP v φ hflux j
  · exact sixRingPhysicalLoadRetained_scalar_row_3 hC θ hθ hgC hgP v φ hflux j
  · exact sixRingPhysicalLoadRetained_scalar_row_4 hC θ hθ hgC hgP v φ hflux j
  · exact sixRingPhysicalLoadRetained_scalar_row_5 hC θ hθ hgC hgP v φ hflux j
  · exact sixRingPhysicalLoadRetained_scalar_row_6 hC θ hθ hgC hgP v φ hflux j
  · exact sixRingPhysicalLoadRetained_scalar_row_7 hC θ hθ hgC hgP v φ hflux j
  · exact sixRingPhysicalLoadRetained_scalar_row_8 hC θ hθ hgC hgP v φ hflux j
  · exact sixRingPhysicalLoadRetained_scalar_row_9 hC θ hθ hgC hgP v φ hflux j
  · exact sixRingPhysicalLoadRetained_scalar_row_10 hC θ hθ hgC hgP v φ hflux j
  · exact sixRingPhysicalLoadRetained_scalar_row_11 hC θ hθ hgC hgP v φ hflux j
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingOrbitActionDataV1CurrentCommonCoreV1 1c211fd28a356209f38fac424d60678401b39657; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior
open scoped BigOperators

def rotIndex : Fin 19 ≃ Fin 19 where
  toFun := ![0,16,17,18,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  invFun := ![0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,1,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def refIndex : Fin 19 ≃ Fin 19 where
  toFun := ![0,14,13,15,11,10,12,8,7,9,5,4,6,2,1,3,17,16,18]
  invFun := ![0,14,13,15,11,10,12,8,7,9,5,4,6,2,1,3,17,16,18]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
def rotVals (v : Fin 19→ℝ) : Fin 19→ℝ := v ∘ rotIndex
def refVals (v : Fin 19→ℝ) : Fin 19→ℝ := v ∘ refIndex
def rotPhase (θ : Fin 7→ℝ) : Fin 7→ℝ :=
  ![θ 0,θ 6-θ 0,θ 1,θ 2,θ 3,θ 4,θ 5+θ 0]
def refPhase (θ : Fin 7→ℝ) : Fin 7→ℝ :=
  ![-θ 0,-θ 5,-θ 4,-θ 3,-θ 2,-θ 1,-θ 6]
def rotTerm (t : ExpTerm 19 7) : ExpTerm 19 7 :=
  ⟨t.power ∘ rotIndex.symm, ![t.phase 0+t.phase 6-t.phase 1,t.phase 2,t.phase 3,t.phase 4,t.phase 5,t.phase 6,t.phase 1]⟩
def refTerm (t : ExpTerm 19 7) : ExpTerm 19 7 :=
  ⟨t.power ∘ refIndex.symm, ![-t.phase 0,-t.phase 5,-t.phase 4,-t.phase 3,-t.phase 2,-t.phase 1,-t.phase 6]⟩

end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidSixRingOrbitConeTransportV2CurrentCommonCoreV1 4162796569cc3a572277ac5d35ed7bba8a8a6ee9; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior
open scoped BigOperators

def lower : List (Fin 19×Fin 19) := [(1,3),(2,3),(4,6),(5,6),(7,9),(8,9),(10,12),(11,12),(13,15),(14,15),(16,18),(17,18)]
def cap (_ : Fin 19) : ℚ := 1
def unbounded : Fin 19 := 0
def cone (v : Fin 19→ℝ) (hn : ∀ i,0≤v i)
    (hl : ∀ p∈lower,(v p.2)^2≤v p.1) (hc : ∀ i,i≠unbounded→v i≤(cap i:ℝ)) : ExpCone 19 :=
  ⟨v,lower,cap,unbounded,hn,hl,hc⟩
lemma rotVals_nonneg (v : Fin 19→ℝ) (hn : ∀ i,0≤v i) :
    ∀ i,0≤rotVals v i := fun i=>hn (rotIndex i)
lemma rotVals_lower (v : Fin 19→ℝ) (hl : ∀ p∈lower,(v p.2)^2≤v p.1) :
    ∀ p∈lower,(rotVals v p.2)^2≤rotVals v p.1 := by
  intro p hp
  have E : (rotIndex p.1,rotIndex p.2)∈lower := by
    simp only [lower,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact hl _ E
lemma rotVals_cap (v : Fin 19→ℝ) (hc : ∀ i,i≠unbounded→v i≤(cap i:ℝ)) :
    ∀ i,i≠unbounded → rotVals v i≤(cap i:ℝ) := by
  intro i hi
  have H : rotIndex i≠unbounded := by
    intro e
    have E : rotIndex unbounded=unbounded := by decide
    exact hi (rotIndex.injective (e.trans E.symm))
  exact hc _ H
lemma refVals_nonneg (v : Fin 19→ℝ) (hn : ∀ i,0≤v i) :
    ∀ i,0≤refVals v i := fun i=>hn (refIndex i)
lemma refVals_lower (v : Fin 19→ℝ) (hl : ∀ p∈lower,(v p.2)^2≤v p.1) :
    ∀ p∈lower,(refVals v p.2)^2≤refVals v p.1 := by
  intro p hp
  have E : (refIndex p.1,refIndex p.2)∈lower := by
    simp only [lower,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact hl _ E
lemma refVals_cap (v : Fin 19→ℝ) (hc : ∀ i,i≠unbounded→v i≤(cap i:ℝ)) :
    ∀ i,i≠unbounded → refVals v i≤(cap i:ℝ) := by
  intro i hi
  have H : refIndex i≠unbounded := by
    intro e
    have E : refIndex unbounded=unbounded := by decide
    exact hi (refIndex.injective (e.trans E.symm))
  exact hc _ H

end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidOriginalPurePhysicalPathPortBoundsV1PurePolarV1 2c622d9b61365ed7e31f7f989d483bd5b65ffcf0; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- All genuinely physically realized exterior entries are at most
the coupling scale X=t², and each two-port modulus squared is bounded
by X times the corresponding diagonal. -/
def PathPortBounds (X : ℝ) (s : SectorData) : Prop :=
  0≤ s.α ∧ s.α≤X ∧ 0≤ s.β ∧ s.β≤X ∧ 0≤ s.b ∧ s.b≤X ∧
    s.b^2≤X*s.α ∧ s.b^2≤X*s.β

lemma pathPortBounds_of_same (X : ℝ) (s : SectorData) (h : s.Valid X)
    (hX : 0≤X) (ha : s.α≤X) (hb : s.β≤X) : PathPortBounds X s := by
  refine ⟨h.2.1,ha,h.2.2.1,hb,h.2.2.2.1,?_,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  linarith only [h.2.2.2.2.1,hX]

lemma pathPortBounds_of_cross (X : ℝ) (s : SectorData) (h : CrossValid X s)
    (ha : s.α≤X) (hb : s.β≤X) (he : s.b≤X) : PathPortBounds X s :=
  ⟨h.2.1,ha,h.2.2.1,hb,h.2.2.2.1,he,h.2.2.2.2.1,h.2.2.2.2.2⟩

lemma pathPortBounds_of_coincident (X : ℝ) (s : SectorData)
    (ha : s.α=s.b) (hb : s.β=s.b) (hn : 0≤ s.b) (he : s.b≤X) : PathPortBounds X s := by
  have H := mul_le_mul_of_nonneg_right he hn
  refine ⟨by simpa [ha] using hn,by simpa [ha] using he,
    by simpa [hb] using hn,by simpa [hb] using he,hn,he,?_,?_⟩
  · rw [ha];nlinarith only [H]
  · rw [hb];nlinarith only [H]

lemma path_normalize_square_le (X a b : ℝ) (hX : 0<X) (h : b^2≤X*a) :
    (b/X)^2≤a/X := by
  calc
    _=b^2/X^2 := by rw [div_pow]
    _≤(X*a)/X^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _=a/X := by field_simp [hX.ne'] <;> ring

lemma path_normalize_gap_nonneg (X : ℝ) (s : SectorData) (hX : 0<X)
    (h : s.b^2≤ s.α*s.β) : 0≤(s.α/X)*(s.β/X)-(s.b/X)^2 := by
  rw [div_mul_div_comm,div_pow,pow_two X]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right h (mul_nonneg hX.le hX.le))

lemma path_normalize_gap_le_one (X : ℝ) (s : SectorData) (hX : 0<X)
    (h : PathPortBounds X s) : (s.α/X)*(s.β/X)-(s.b/X)^2≤1 := by
  have ha0 := div_nonneg h.1 hX.le
  have ha1 : s.α/X≤1 := (div_le_iff₀ hX).mpr (by simpa using h.2.1)
  have hb0 := div_nonneg h.2.2.1 hX.le
  have hb1 : s.β/X≤1 := (div_le_iff₀ hX).mpr (by simpa using h.2.2.2.1)
  have H := mul_le_mul ha1 hb1 hb0 zero_le_one
  nlinarith only [H,sq_nonneg (s.b/X)]

end Astra2.BenzenoidFourAdjacent

end
/- Exact own role source BenzenoidSixRingPhysicalScalarConeActualOriginV1 7d9cfe3ab283cae345e31b1db6c0ffea426d0a9b; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingOrbit
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
/-- Normalize all six true opposite-color physical two-port responses;
the central singleton sector contributes no exterior load. -/
noncomputable def ringPhysicalScalarVector (t:ℝ)(s:Fin 7→SectorData):Fin 19→ℝ :=
  let X:=t^2
  let A (i:Fin 7):=(s i).α/X
  let B (i:Fin 7):=(s i).β/X
  let C (i:Fin 7):=(s i).b/X
  ![t,A 1,B 1,C 1,A 2,B 2,C 2,A 3,B 3,C 3,A 4,B 4,C 4,A 5,B 5,C 5,A 6,B 6,C 6]
theorem ringPhysicalScalarVector_valid (t:ℝ)(ht:0<t)(s:Fin 7→SectorData)
    (h:∀ i,PathPortBounds (t^2) (s i)):
    (∀ i,0≤ringPhysicalScalarVector t s i) ∧
    (∀ p∈lower,(ringPhysicalScalarVector t s p.2)^2≤ringPhysicalScalarVector t s p.1) ∧
    (∀ i,i≠unbounded→ ringPhysicalScalarVector t s i≤(cap i:ℝ)) := by
  let X:=t^2
  have hX:0<X:=sq_pos_of_pos ht
  let A (i:Fin 7):=(s i).α/X
  let B (i:Fin 7):=(s i).β/X
  let C (i:Fin 7):=(s i).b/X
  have hA0 (i:Fin 7):0≤A i:=div_nonneg (h i).1 hX.le
  have hB0 (i:Fin 7):0≤B i:=div_nonneg (h i).2.2.1 hX.le
  have hC0 (i:Fin 7):0≤C i:=div_nonneg (h i).2.2.2.2.1 hX.le
  have hA1 (i:Fin 7):A i≤1:=(div_le_iff₀ hX).mpr (by simpa using (h i).2.1)
  have hB1 (i:Fin 7):B i≤1:=(div_le_iff₀ hX).mpr (by simpa using (h i).2.2.2.1)
  have hC1 (i:Fin 7):C i≤1:=(div_le_iff₀ hX).mpr (by simpa using (h i).2.2.2.2.2.1)
  have hAsq (i:Fin 7):(C i)^2≤A i:=
    path_normalize_square_le X _ _ hX (h i).2.2.2.2.2.2.1
  have hBsq (i:Fin 7):(C i)^2≤B i:=
    path_normalize_square_le X _ _ hX (h i).2.2.2.2.2.2.2
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ht.le
    · exact hA0 1
    · exact hB0 1
    · exact hC0 1
    · exact hA0 2
    · exact hB0 2
    · exact hC0 2
    · exact hA0 3
    · exact hB0 3
    · exact hC0 3
    · exact hA0 4
    · exact hB0 4
    · exact hC0 4
    · exact hA0 5
    · exact hB0 5
    · exact hC0 5
    · exact hA0 6
    · exact hB0 6
    · exact hC0 6
  · intro p hp
    simp only [lower,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hAsq 1
    · exact hBsq 1
    · exact hAsq 2
    · exact hBsq 2
    · exact hAsq 3
    · exact hBsq 3
    · exact hAsq 4
    · exact hBsq 4
    · exact hAsq 5
    · exact hBsq 5
    · exact hAsq 6
    · exact hBsq 6
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · change A 1≤(cap 1:ℝ)
      simpa [cap] using hA1 1
    · change B 1≤(cap 2:ℝ)
      simpa [cap] using hB1 1
    · change C 1≤(cap 3:ℝ)
      simpa [cap] using hC1 1
    · change A 2≤(cap 4:ℝ)
      simpa [cap] using hA1 2
    · change B 2≤(cap 5:ℝ)
      simpa [cap] using hB1 2
    · change C 2≤(cap 6:ℝ)
      simpa [cap] using hC1 2
    · change A 3≤(cap 7:ℝ)
      simpa [cap] using hA1 3
    · change B 3≤(cap 8:ℝ)
      simpa [cap] using hB1 3
    · change C 3≤(cap 9:ℝ)
      simpa [cap] using hC1 3
    · change A 4≤(cap 10:ℝ)
      simpa [cap] using hA1 4
    · change B 4≤(cap 11:ℝ)
      simpa [cap] using hB1 4
    · change C 4≤(cap 12:ℝ)
      simpa [cap] using hC1 4
    · change A 5≤(cap 13:ℝ)
      simpa [cap] using hA1 5
    · change B 5≤(cap 14:ℝ)
      simpa [cap] using hB1 5
    · change C 5≤(cap 15:ℝ)
      simpa [cap] using hC1 5
    · change A 6≤(cap 16:ℝ)
      simpa [cap] using hA1 6
    · change B 6≤(cap 17:ℝ)
      simpa [cap] using hB1 6
    · change C 6≤(cap 18:ℝ)
      simpa [cap] using hC1 6
end Astra2.ClosedSixRingOrbit

end
/- Exact own role source BenzenoidTwoAdjacentSectorShapeV4CurrentCommonCoreV1PhysicalRepairV1PurePolarV1 e03de6b52e844085ea2770fbf1ed9f7c8d3f9df1; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

def SameShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1=-(d.b:ℂ)*phase φ ∧ S 1 0=-(d.b:ℂ)*phase (-φ)

def CrossShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1= -Complex.I*(d.b:ℂ)*phase φ ∧ S 1 0= -Complex.I*(d.b:ℂ)*phase (-φ)

lemma same_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    ∃ φ, SameShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := same_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),hφ,?_⟩
  change S 1 0= -(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _ = star (S 0 1) := (hS.isHermitian.apply 1 0).symm
    _ = star (-(‖S 0 1‖:ℂ)*phase φ) := congrArg star hφ
    _ = _ := by
      rw [star_mul,star_neg,phase_star]
      simp only [Complex.star_def,Complex.conj_ofReal]
      ring


lemma same_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (hzero : S 0 1≤0) : SameShape S (dataOf D S) 0 := by
  have H := neg_nonneg.mpr hzero
  have H0 : -S 0 1=(‖S 0 1‖:ℂ) := by
    rw [real_of_complex_nonneg _ H,←complex_norm_eq_re_of_nonneg _ H,norm_neg]
  have hφ : S 0 1= -(‖S 0 1‖:ℂ) := by linear_combination -H0
  refine ⟨real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),?_,?_⟩
  · simpa [dataOf,phase_zero] using hφ
  · rw [← hS.isHermitian.apply 1 0,hφ,star_neg]
    simp [dataOf,phase_zero,Complex.star_def,Complex.conj_ofReal]

lemma cross_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1) :
    ∃ φ, CrossShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := cross_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hdiag 0),
    real_of_complex_nonneg _ (hdiag 1),hφ,?_⟩
  change S 1 0= -Complex.I*(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _ = star (star (S 1 0)) := by simp
    _ = star (-S 0 1) := congrArg star hskew
    _ = star (-(-Complex.I*(‖S 0 1‖:ℂ)*phase φ)) := congrArg (fun q : ℂ=> star (-q)) hφ
    _ = _ := by
      rw [star_neg,star_mul,star_mul,star_neg,phase_star]
      simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
      ring


lemma cross_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1)
    (hzero : ∃ f : ℝ,0≤f ∧ S 0 1= -Complex.I*(f:ℂ)) :
    CrossShape S (dataOf D S) 0 := by
  obtain ⟨f,hf,he⟩ := hzero
  have hn : ‖S 0 1‖=f := by
    rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hf]
  refine ⟨real_of_complex_nonneg _ (hdiag 0),
    real_of_complex_nonneg _ (hdiag 1),?_,?_⟩
  · simpa [dataOf,phase_zero,hn] using he
  · change S 1 0 = -Complex.I*(‖S 0 1‖:ℂ)*phase (-0)
    calc
      _ = star (star (S 1 0)) := by simp
      _ = star (-S 0 1) := congrArg star hskew
      _ = star (-(-Complex.I*(f:ℂ))) := congrArg (fun q : ℂ=>star (-q)) he
      _ = _ := by
        rw [hn,neg_zero,phase_zero,star_neg,star_mul,star_neg]
        simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
        ring


end Astra2.BenzenoidTwoAdjacent

end
/- Exact own role source BenzenoidSixRingPhysicalScalarAlignmentActualCrossShapeOriginV2 28b0eb1669cdee80c5a3c7ca20f427afa2cfd50d; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidFourAdjacent Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit

def sixRingPhysicalSectorShapes (S:Fin 7→Matrix (Fin 2) (Fin 2) ℂ)
    (q:Fin 7→SectorData)(φ:Fin 7→ℝ) : Prop :=
  ∀ i,if i=0 then S i=0 else CrossShape (S i) (q i) (φ i)
theorem sixRingPhysicalSectorScalarModel_eq (t:ℝ)(ht:0<t)
    (q:Fin 7→SectorData)(S:Fin 7→Matrix (Fin 2) (Fin 2) ℂ)(φ:Fin 7→ℝ)
    (hs:sixRingPhysicalSectorShapes S q φ):
    S=sixRingPhysicalScalarSector (ringPhysicalScalarVector t q) φ := by
  have hm (x:ℝ):t^2*(x/t^2)=x := by field_simp [ht.ne'] <;> ring
  funext i
  fin_cases i
  · have H : S 0=0 := by simpa [sixRingPhysicalSectorShapes] using hs 0
    simpa [sixRingPhysicalScalarSector] using H
  · have H : CrossShape (S 1) (q 1) (φ 1) := by simpa [sixRingPhysicalSectorShapes] using hs 1
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [sixRingPhysicalScalarSector,ringPhysicalScalarVector,hm,h0,h1,h01,h10]
  · have H : CrossShape (S 2) (q 2) (φ 2) := by simpa [sixRingPhysicalSectorShapes] using hs 2
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [sixRingPhysicalScalarSector,ringPhysicalScalarVector,hm,h0,h1,h01,h10]
  · have H : CrossShape (S 3) (q 3) (φ 3) := by simpa [sixRingPhysicalSectorShapes] using hs 3
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [sixRingPhysicalScalarSector,ringPhysicalScalarVector,hm,h0,h1,h01,h10]
  · have H : CrossShape (S 4) (q 4) (φ 4) := by simpa [sixRingPhysicalSectorShapes] using hs 4
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [sixRingPhysicalScalarSector,ringPhysicalScalarVector,hm,h0,h1,h01,h10]
  · have H : CrossShape (S 5) (q 5) (φ 5) := by simpa [sixRingPhysicalSectorShapes] using hs 5
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [sixRingPhysicalScalarSector,ringPhysicalScalarVector,hm,h0,h1,h01,h10]
  · have H : CrossShape (S 6) (q 6) (φ 6) := by simpa [sixRingPhysicalSectorShapes] using hs 6
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [sixRingPhysicalScalarSector,ringPhysicalScalarVector,hm,h0,h1,h01,h10]

theorem sixRingPhysicalSectorScalarDet_eq {H:Finset Cell}{a b:ℤ}
    (hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (t:ℝ)(ht:0<t)(q:Fin 7→SectorData)
    (S:Fin 7→Matrix (Fin 2) (Fin 2) ℂ)(φ:Fin 7→ℝ)
    (hs:sixRingPhysicalSectorShapes S q φ)
    (hchord:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=φ 0):
    (sixRingPhysicalLoadRetained H a b θ t S).det=(ringMatrix (ringPhysicalScalarVector t q) φ).det := by
  rw [sixRingPhysicalSectorScalarModel_eq t ht q S φ hs]
  let d:=ringPhysicalScalarVector t q
  change (sixRingPhysicalLoadRetained H a b θ (d 0) (sixRingPhysicalScalarSector d φ)).det=(ringMatrix d φ).det
  calc
    _=(((sixRingPhysicalLoadRetained H a b θ (d 0) (sixRingPhysicalScalarSector d φ)).submatrix
      sixRingPhysicalRetainedEquiv sixRingPhysicalRetainedEquiv)).det :=
      (Matrix.det_submatrix_equiv_self sixRingPhysicalRetainedEquiv _).symm
    _=_ := by rw [sixRingPhysicalLoadRetained_scalar hC θ hθ hgC hgP d φ hchord]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidAnyPhysicalLoadZeroOfActualDataV2 bdadf704c6c45a99ff1fb26fb8d3aa69d8f31275; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open scoped ComplexOrder Matrix
/-- The actual two-port load is zero when all three real sector data values are zero:
its diagonal entries are nonnegative real and its off-diagonal entries have equal norm. -/
theorem anyPhysicalLoad_zero_of_data (c:Fin 2→Bool)(S:Matrix (Fin 2) (Fin 2) ℂ)(d:ℝ)
    (hS:AnyPhysicalLoadValid c S)(he:dataOf d S=dataOf d 0) : S=0 := by
  have h0 : (S 0 0).re=0 := by simpa [dataOf] using congrArg SectorData.α he
  have h1 : (S 1 1).re=0 := by simpa [dataOf] using congrArg SectorData.β he
  have h00 : S 0 0=0 := by
    apply Complex.ext
    · simpa using h0
    · simpa using (RCLike.nonneg_iff.mp (anyPhysicalLoad_diagonal_nonneg c S hS 0)).2
  have h11 : S 1 1=0 := by
    apply Complex.ext
    · simpa using h1
    · simpa using (RCLike.nonneg_iff.mp (anyPhysicalLoad_diagonal_nonneg c S hS 1)).2
  have hn : ‖S 0 1‖=0 := by simpa [dataOf] using congrArg SectorData.b he
  have h01 : S 0 1=0 := norm_eq_zero.mp hn
  have hstar : star (S 1 0)=0 := by
    have H := hS.2 0 1
    by_cases hc:c 0=c 1 <;> simpa [hc,h01] using H
  have h10 : S 1 0=0 := by
    simpa only [star_star,star_zero] using congrArg star hstar
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h00,h01,h10,h11]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalCompareAllConditionalActualZeroDataOriginV4 1571d652de58b6769c4dd9697984bbc862eec083; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidFourAdjacent Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidScalarCertificate
open Astra2.ClosedSixRingOrbit

/-- The actual independent nonnegative six-ring determinant statement
will discharge only this scalar hypothesis, leaving the full arbitrary-size
physical sector comparison separate. -/
def sixRingPhysicalScalarAlignClaim : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ p∈lower,(v p.2)^2≤v p.1)→
    (∀ i,i≠unbounded→v i≤(cap i:ℝ))→
    (ringMatrix v φ).det.re≤(ringMatrix v 0).det.re

theorem sixRingPhysical_compare_all_loaded_conditional
    (hAlign:sixRingPhysicalScalarAlignClaim)
    {H:Finset Cell}{a b:ℤ}(hC:closedFullCluster H (sixRingCluster a b))
    (θ:Vertex→Vertex→ℝ)(hθ:∀ u v,θ v u= -θ u v)
    (hgC:∀ i:Fin 5,θ (sixRingCenter a b i.castSucc) (sixRingCenter a b i.succ)=0)
    (hgP:∀ i:Fin 6,θ (sixRingCenter a b i) (sixRingPort a b i)=0)
    (t:ℝ)(ht:0<t)(d d':Fin 7→ℝ)(S S':Fin 7→Matrix (Fin 2) (Fin 2) ℂ)
    (hS:∀ i,AnyPhysicalLoadValid (fun k=>(sixRingVertex a b
      (sixRingPhysicalSectorRetainedEquiv i (.inl k))).2.2) (S i))
    (hS':∀ i,AnyPhysicalLoadValid (fun k=>(sixRingVertex a b
      (sixRingPhysicalSectorRetainedEquiv i (.inl k))).2.2) (S' i))
    (hd:∀ i,0≤d i)(hd':∀ i,0≤d' i)
    (hb:∀ i,PathPortBounds (t^2) (dataOf (d' i) (S' i)))
    (hzero:sixRingPhysicalSectorShapes S' (fun i=>dataOf (d' i) (S' i)) 0)
    (hmid:∀ i (T:Matrix (Fin 2) (Fin 2) ℂ),
      AnyPhysicalLoadValid (fun k=>(sixRingVertex a b
        (sixRingPhysicalSectorRetainedEquiv i (.inl k))).2.2) T→
      d i*(1+S i+T).det.re≤
        d' i*(1+S' i+anyRetainedAlignedOutside (sixRingPhysicalKind i) T).det.re):
    (∏ i,d i)*(sixRingPhysicalLoadRetained H a b θ t S).det.re≤
      (∏ i,d' i)*(sixRingPhysicalLoadRetained H a b (fun _ _=>0) t S').det.re := by
  classical
  obtain ⟨R,hR,hdata,hscore⟩ := anyRetained_replace_all_rotated H θ hθ (sixRingVertex a b) t
    sixRingPhysicalSectorRetainedEquiv sixRingPhysicalKind (sixRingPhysicalSectorRetained_colour a b)
    d d' S S' hS hS' hd hd' hmid
  let q (i:Fin 7):=dataOf (d' i) (S' i)
  let c (i:Fin 7)(j:Fin 2):=(sixRingVertex a b
    (sixRingPhysicalSectorRetainedEquiv i (.inl j))).2.2
  have hex (i:Fin 7):∃ φ:ℝ,if i=0 then R i=0 else CrossShape (R i) (q i) φ := by
    by_cases hi:i=0
    · subst i
      have hSz:S' 0=0 := by simpa [sixRingPhysicalSectorShapes] using hzero 0
      have hrz:R 0=0 := anyPhysicalLoad_zero_of_data (c 0) _ (d' 0) (hR 0) (by rw [hdata 0,hSz])
      exact ⟨0,by simpa using hrz⟩
    · have he:c i 0≠c i 1 := by
        intro H
        have E: sixRingPhysicalKind i=1∨sixRingPhysicalKind i=3 :=
          (sixRingPhysicalSectorRetained_colour a b i).mp H
        simp [sixRingPhysicalKind,hi] at E
      obtain ⟨hd0,hsk⟩ := anyPhysicalLoad_cross_skew (c i) _ (hR i) he
      obtain ⟨φ,hφ⟩ := cross_shape_exists (d' i) (R i) hd0 hsk
      rw [hdata i] at hφ
      exact ⟨φ,by simpa [hi,q] using hφ⟩
  choose φ hφ using hex
  let ψ:=Function.update φ 0 (θ (sixRingCenter a b 5) (sixRingCenter a b 0))
  have hψ:sixRingPhysicalSectorShapes R q ψ := by
    intro i
    by_cases hi:i=0
    · simpa [hi,sixRingPhysicalSectorShapes] using hφ i
    · simpa [hi,ψ,Function.update] using hφ i
  have hchord:θ (sixRingCenter a b 5) (sixRingCenter a b 0)=ψ 0 := by simp [ψ]
  let D:=ringPhysicalScalarVector t q
  obtain ⟨hn,hl,hc⟩ := ringPhysicalScalarVector_valid t ht q hb
  have he := sixRingPhysicalSectorScalarDet_eq hC θ hθ hgC hgP t ht q R ψ hψ hchord
  have he' := sixRingPhysicalSectorScalarDet_eq hC (fun _ _=>0) (by simp) (by simp) (by simp)
    t ht q S' 0 hzero (by simp)
  have hal:(sixRingPhysicalLoadRetained H a b θ t R).det.re≤
      (sixRingPhysicalLoadRetained H a b (fun _ _=>0) t S').det.re := by
    rw [he,he']
    exact hAlign D ψ hn hl hc
  unfold anyRetainedLoadScore at hscore
  rw [sixRingPhysicalLoadRetained_generic,sixRingPhysicalLoadRetained_generic] at hscore
  exact hscore.trans (mul_le_mul_of_nonneg_left hal (Finset.prod_nonneg (fun i _=>hd' i)))
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalSectorRealDataV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSRosterSplitV1e0CrossShapeV29a9a8807ddZeroDataV4 529f4c67d9020db20483b14d57a093747f77d72f; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidSeparated Astra2.BenzenoidFourAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

lemma sixRingPhysical_all_port_colors (a b:ℤ)(i:Fin 7) :
    (sixRingVertex a b (sixRingPhysicalSectorRetainedEquiv i (.inl 0))).2.2≠
      (sixRingVertex a b (sixRingPhysicalSectorRetainedEquiv i (.inl 1))).2.2 := by
  intro h
  have E := (sixRingPhysicalSectorRetained_colour a b i).mp h
  by_cases hi:i=0 <;> simp [sixRingPhysicalKind,hi] at E

/-- Every genuine original exterior sector supplies both physical load positivity
and the actual contraction bound; the inactive center contributes exactly zero. -/
theorem sixRingPhysical_sector_real_data {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex→ℝ) (hr : ∀ u,1≤r u) (t : ℝ) (i : Fin 7) :
    let T := rootAny_loadedSixRingPhysicalS p i θ W r t
    let q := dataOf (rootAny_loadedSixRingPhysicalD p i θ W r t).det.re T
    AnyPhysicalLoadValid (fun j=>(sixRingVertex a b
      (sixRingPhysicalSectorRetainedEquiv i (.inl j))).2.2) T ∧ PathPortBounds (t^2) q := by
  let T := rootAny_loadedSixRingPhysicalS p i θ W r t
  let q := dataOf (rootAny_loadedSixRingPhysicalD p i θ W r t).det.re T
  let c (j : Fin 2) := (sixRingVertex a b (sixRingPhysicalSectorRetainedEquiv i (.inl j))).2.2
  change AnyPhysicalLoadValid c T ∧ PathPortBounds (t^2) q
  by_cases hi:i=0
  · subst i
    have H := sixRing_empty_data p (hpart 0) θ W r t
    have hT : T=0 := H.2
    refine ⟨by rw [hT]; exact anyPhysicalLoad_zero c,?_⟩
    simp [PathPortBounds,q,hT,dataOf] <;> positivity
  · have ha : sixRingFullActive i := hi
    have hb (j l : Fin 2) : ‖T j l‖≤t^2 :=
      rootAny_loadedSixRingPhysical_all_entry_bound p i ha θ hθ W hW r hr t j l
    have hα : q.α≤t^2 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb 0 0))
    have hβ : q.β≤t^2 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb 1 1))
    obtain ⟨hd,hsk,hq,hb'⟩ := rootAny_loadedSixRingPhysicalCross_valid p i ha θ hθ W hW r hr t
    exact ⟨anyPhysicalLoad_of_cross c T (sixRingPhysical_all_port_colors a b i) ⟨hd,hsk⟩,
      pathPortBounds_of_cross (t^2) q hq hα hβ hb'⟩
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalActiveSectorEquivV2CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndRosterSplitV11bTerminalOriginV113b45ba11fFullNextOriginV1 5ad7c7fee1cedd463ff8ecaa4be4732a3d3d033d; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
abbrev SelectedSixRingPhysicalSectorCenter (i : Fin 7) :=
  {k : Fin 6 // i∈sixRingCenterRoots k}

def selectedSixRingPhysicalActiveWholeSectorVertex {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (u : (rootAny_sixRingPhysicalInterior p i⊕Fin 2)⊕SelectedSixRingPhysicalSectorCenter i) : Vertex :=
  Sum.elim (rootAny_sixRingPhysicalLocalEmbedding p i) (fun k=>sixRingCenter a b k.val) u

lemma selectedSixRingPhysicalActiveWholeSectorVertex_mem {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (hi : sixRingFullActive i)
    (u : (rootAny_sixRingPhysicalInterior p i⊕Fin 2)⊕SelectedSixRingPhysicalSectorCenter i) :
    selectedSixRingPhysicalActiveWholeSectorVertex p i u∈verts (p.part i) := by
  rcases u with (u|u)|u
  · exact ((rootAny_sixRingPhysicalInterior_iff p i u.val).mp u.property).1
  · apply (rootAny_sixRingPhysical_global_vertex_sector_iff p i (.inl (sixRingFullEnds i u))).mpr
    exact (sixRingFullPortRoot_iff a b i _).mpr ⟨hi,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩⟩
  · apply (rootAny_sixRingPhysical_global_vertex_sector_iff p i (.inr u.val)).mpr
    exact (sixRing_full_center_root_iff a b i u.val).mpr u.property

def selectedSixRingPhysicalActiveWholeSectorMap {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (hi : sixRingFullActive i)
    (u : (rootAny_sixRingPhysicalInterior p i⊕Fin 2)⊕SelectedSixRingPhysicalSectorCenter i) : verts (p.part i) :=
  ⟨selectedSixRingPhysicalActiveWholeSectorVertex p i u,selectedSixRingPhysicalActiveWholeSectorVertex_mem p i hi u⟩

theorem selectedSixRingPhysicalActiveWholeSectorMap_bijective {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (hi : sixRingFullActive i) :
    Function.Bijective (selectedSixRingPhysicalActiveWholeSectorMap p i hi) := by
  classical
  constructor
  · intro j k h
    have e := congrArg Subtype.val h
    rcases j with j|j <;> rcases k with k|k
    · exact congrArg Sum.inl ((rootAny_sixRingPhysicalLocalEmbedding p i).injective e)
    · exact False.elim (rootAny_sixRingPhysicalLocalEmbedding_no_center p i j k.val e)
    · exact False.elim (rootAny_sixRingPhysicalLocalEmbedding_no_center p i k j.val e.symm)
    · have h' : (Sum.inr j.val : Fin 6⊕Fin 6)=Sum.inr k.val :=
        sixRingVertex_injective a b e
      exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h'))
  · intro w
    by_cases h : ∃ k : Fin 6⊕Fin 6,w.val=sixRingVertex a b k
    · obtain ⟨k,hk⟩ := h
      have hw : sixRingVertex a b k∈verts (p.part i) := hk ▸ w.property
      have hr := (rootAny_sixRingPhysical_global_vertex_sector_iff p i k).mp hw
      rcases k with k|k
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((sixRingFullPortRoot_iff a b i k).mp hr).2
        refine ⟨.inl (.inr j),Subtype.ext ?_⟩
        change sixRingPort a b (sixRingFullEnds i j)=w.val
        rw [hj,hk]
        rfl
      · have hk' := (sixRing_full_center_root_iff a b i k).mp hr
        exact ⟨.inr ⟨k,hk'⟩,Subtype.ext hk.symm⟩
    · have hn : ∀ k : Fin 6⊕Fin 6,w.val≠sixRingVertex a b k := fun k e=>h ⟨k,e⟩
      have hmem : w.val∈rootAny_sixRingPhysicalInterior p i :=
        (rootAny_sixRingPhysicalInterior_iff p i _).mpr ⟨w.property,hn⟩
      exact ⟨.inl (.inl ⟨w.val,hmem⟩),Subtype.ext rfl⟩

noncomputable def selectedSixRingPhysicalActiveWholeSectorEquiv {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (hi : sixRingFullActive i) :
    ((rootAny_sixRingPhysicalInterior p i⊕Fin 2)⊕SelectedSixRingPhysicalSectorCenter i) ≃ verts (p.part i) :=
  Equiv.ofBijective _ (selectedSixRingPhysicalActiveWholeSectorMap_bijective p i hi)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSafeFiniteVertexLoadFusedV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1SignRepairV1PureRingGeomV1 66d7cf0af826d10ee44937be1436803a3f8162b7; mathematical declarations retained. -/
section

/- Exact source component BenzenoidSafeFiniteVertexLoadV1 ce8251a0bdf81adb49f0023fa682142612593f06 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder

/-- Independently replace the weights or phase of edges whose two
endpoints are in the specified finite protected-safe vertex set. -/
noncomputable def replaceSafePair (U : Finset Vertex) (A B : Vertex→Vertex→ℝ) :
    Vertex→Vertex→ℝ := fun u v=>if u∈U∧v∈U then B u v else A u v

noncomputable def replaceSafeDiagonal (U : Finset Vertex) (r s : Vertex→ℝ) :
    Vertex→ℝ := fun u=>if u∈U then s u else r u

lemma replaceSafePair_symm (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A v u=A u v) (hB : ∀ u v,B v u=B u v) :
    ∀ u v,replaceSafePair U A B v u=replaceSafePair U A B u v := by
  intro u v
  by_cases hu : u∈U <;> by_cases hv : v∈U <;>
    simp only [replaceSafePair,hu,hv,and_true,and_false,false_and,if_true,if_false] <;>
    first | exact hB u v | exact hA u v

lemma replaceSafePair_antisymm (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A v u= -A u v) (hB : ∀ u v,B v u= -B u v) :
    ∀ u v,replaceSafePair U A B v u= -replaceSafePair U A B u v := by
  intro u v
  by_cases hu : u∈U <;> by_cases hv : v∈U <;>
    simp only [replaceSafePair,hu,hv,and_true,and_false,false_and,if_true,if_false] <;>
    first | exact hB u v | exact hA u v

lemma replaceSafePair_nonneg (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,0 ≤ A u v) (hB : ∀ u v,0 ≤ B u v) :
    ∀ u v,0 ≤ replaceSafePair U A B u v := by
  intro u v
  unfold replaceSafePair
  split_ifs
  · exact hB u v
  · exact hA u v

lemma replaceSafePair_mono (U : Finset Vertex) (A A' B B' : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A u v ≤ A' u v) (hB : ∀ u v,B u v ≤ B' u v) :
    ∀ u v,replaceSafePair U A B u v ≤ replaceSafePair U A' B' u v := by
  intro u v
  unfold replaceSafePair
  split_ifs
  · exact hB u v
  · exact hA u v

lemma replaceSafeDiagonal_mono (U : Finset Vertex) (r r' s s' : Vertex→ℝ)
    (hr : ∀ u,r u ≤ r' u) (hs : ∀ u,s u ≤ s' u) :
    ∀ u,replaceSafeDiagonal U r s u ≤ replaceSafeDiagonal U r' s' u := by
  intro u
  unfold replaceSafeDiagonal
  split_ifs
  · exact hs u
  · exact hr u

lemma replaceSafeDiagonal_ge_one (U : Finset Vertex) (r s : Vertex→ℝ)
    (hr : ∀ u,1 ≤ r u) (hs : ∀ u,1 ≤ s u) :
    ∀ u,1 ≤ replaceSafeDiagonal U r s u := by
  intro u
  unfold replaceSafeDiagonal
  split_ifs
  · exact hs u
  · exact hr u

/-- All protected rows outside the selected safe set are unchanged.
This is the actual strong weighted-body hypothesis, not a merely
formal assertion of diagonal safety. -/
theorem replaceSafe_coreProtected {H : Finset Cell}
    (U : Finset Vertex) (hU : ∀ u∈U,awayFromCores H u)
    (W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (hp : coreProtected H W r) :
    coreProtected H (replaceSafePair U W W') (replaceSafeDiagonal U r r') := by
  intro a b s h
  obtain ⟨hc,hm⟩ := hp a b s h
  have ha : (a,b,s)∉U := fun hmem=>(hU _ hmem a b s h).1 rfl
  have hb (j : Fin 3) : terminal a b s j∉U := fun hmem=>(hU _ hmem a b s h).2 j rfl
  refine ⟨?_,fun j=>?_⟩
  · simpa [unloadedAt,replaceSafePair,replaceSafeDiagonal,ha] using hc
  · simpa [unloadedAt,replaceSafePair,replaceSafeDiagonal,hb j] using hm j

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSafeLoadedShiftEntriesV1 aff28f78236a0820dd8c9ff684e1678c4f2e9725 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix

/-- A safe finite vertex modification never alters any physical
matrix entry having at least one endpoint outside the modified set.
This includes the diagonal exactly when that physical vertex is
outside the set. -/
theorem loadedShift_safe_replace_outside {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (U : Finset Vertex) (f : ι→Vertex) (i j : ι)
    (h : f i∉U∨f j∉U)
    (θ φ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ) :
    loadedShift H (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') f t i j =
      loadedShift H θ W r f t i j := by
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  by_cases e : i=j
  · subst j
    have hu : f i∉U := h.elim id id
    simp [WeightedDet.weightedPhaseMatrix,replaceSafeDiagonal,hu]
  · have hh : ¬(f i∈U∧f j∈U) := by
      intro q
      rcases h with h|h
      · exact h q.1
      · exact h q.2
    simp [WeightedDet.weightedPhaseMatrix,replaceSafePair,phaseZ,hh,e]

/-- On the selected finite physical block both entries instead
use the specified external weights, phases and diagonal loads. -/
theorem loadedShift_safe_replace_inside {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (U : Finset Vertex) (f : ι→Vertex) (i j : ι)
    (hi : f i∈U) (hj : f j∈U)
    (θ φ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ) :
    loadedShift H (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') f t i j =
      loadedShift H φ W' r' f t i j := by
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  by_cases e : i=j <;>
    simp [WeightedDet.weightedPhaseMatrix,replaceSafeDiagonal,replaceSafePair,phaseZ,hi,hj,e]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalWholeSectorBlocksV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndRosterSplitV19dUniqueOriginV114f6b63322EdgeOriginV1BlockSectorV1 3d30811291c27a7c24181ecfb66d703d7928ca0d; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidOneInterior

/-- Keep the selected two boundary ports and all the selected centers
present in this actual root cell; the remaining vertices are exactly
the sector's real internal block. -/
def selectedSixRingPhysicalRetainedVertex (a b : ℤ) (i : Fin 7) :
    Fin 2⊕SelectedSixRingPhysicalSectorCenter i → Vertex :=
  Sum.elim (fun j=>sixRingPort a b (sixRingFullEnds i j)) (fun k=>sixRingCenter a b k.val)

def selectedSixRingPhysicalBlockVertex {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) :
    rootAny_sixRingPhysicalInterior p i⊕(Fin 2⊕SelectedSixRingPhysicalSectorCenter i) → Vertex :=
  Sum.elim Subtype.val (selectedSixRingPhysicalRetainedVertex a b i)

noncomputable def selectedSixRingPhysicalBlockEquiv {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (hi:sixRingFullActive i) :
    (rootAny_sixRingPhysicalInterior p i⊕(Fin 2⊕SelectedSixRingPhysicalSectorCenter i)) ≃ verts (p.part i) :=
  (Equiv.sumAssoc (rootAny_sixRingPhysicalInterior p i) (Fin 2) (SelectedSixRingPhysicalSectorCenter i)).symm.trans
    (selectedSixRingPhysicalActiveWholeSectorEquiv p i hi)

lemma selectedSixRingPhysicalBlockEquiv_val {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (hi:sixRingFullActive i)
    (u : rootAny_sixRingPhysicalInterior p i⊕(Fin 2⊕SelectedSixRingPhysicalSectorCenter i)) :
    (selectedSixRingPhysicalBlockEquiv p i hi u).val=selectedSixRingPhysicalBlockVertex p i u := by
  rw [selectedSixRingPhysicalBlockEquiv,Equiv.trans_apply,selectedSixRingPhysicalActiveWholeSectorEquiv,Equiv.ofBijective_apply]
  change selectedSixRingPhysicalActiveWholeSectorVertex p i ((Equiv.sumAssoc _ _ _).symm u)=_
  rcases u with u|(u|u)
  · simp only [Equiv.sumAssoc_symm_apply_inl,selectedSixRingPhysicalActiveWholeSectorVertex,Sum.elim_inl,
      rootAny_sixRingPhysicalLocalEmbedding_inl,selectedSixRingPhysicalBlockVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inl,selectedSixRingPhysicalActiveWholeSectorVertex,Sum.elim_inl,
      rootAny_sixRingPhysicalLocalEmbedding_inr,selectedSixRingPhysicalBlockVertex,Sum.elim_inr,selectedSixRingPhysicalRetainedVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inr,selectedSixRingPhysicalActiveWholeSectorVertex,
      Sum.elim_inr,selectedSixRingPhysicalBlockVertex,selectedSixRingPhysicalRetainedVertex]

noncomputable def selectedSixRingPhysicalRetainedB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (rootAny_sixRingPhysicalInterior p i) (Fin 2⊕SelectedSixRingPhysicalSectorCenter i) ℂ :=
  fun u=>Sum.elim (rootAny_sixRingPhysicalB p i θ t u) (fun _=>0)

noncomputable def selectedSixRingPhysicalRetainedC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (Fin 2⊕SelectedSixRingPhysicalSectorCenter i) (rootAny_sixRingPhysicalInterior p i) ℂ :=
  Sum.elim (rootAny_sixRingPhysicalC p i θ t) (fun _ _=>0)

lemma selectedSixRingPhysicalRetained_mem_global (a b : ℤ) (i : Fin 7)
    (j : Fin 2⊕SelectedSixRingPhysicalSectorCenter i) :
    selectedSixRingPhysicalRetainedVertex a b i j∈sixRingPhysicalGlobalSet a b := by
  rcases j with j|j
  · exact Finset.mem_image.mpr ⟨.inl (sixRingFullEnds i j),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr j.val,Finset.mem_univ _,rfl⟩

lemma selectedSixRingPhysicalInterior_not_global {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (u : rootAny_sixRingPhysicalInterior p i) : u.val∉sixRingPhysicalGlobalSet a b := by
  intro h
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  exact ((rootAny_sixRingPhysicalInterior_iff p i _).mp u.property).2 k he.symm

/-- The selected finite star modification leaves the actual loaded
sector internal block and its two genuine physical port couplings
unaltered. Every other retained-center coupling to the internal
vertices is zero by original lattice incidence. -/
theorem selectedSixRingPhysicalWholeSector_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (r r' : Vertex→ℝ) (hport : ∀ j,unloadedAt W r (sixRingPort a b j)) (t : ℝ) :
    let U := sixRingPhysicalGlobalSet a b
    loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (selectedSixRingPhysicalBlockVertex p i) t =
    Matrix.fromBlocks (rootAny_loadedSixRingPhysicalD p i θ W r t)
      (selectedSixRingPhysicalRetainedB p i θ t) (selectedSixRingPhysicalRetainedC p i θ t)
      (loadedShift (p.part i) φ W' r' (selectedSixRingPhysicalRetainedVertex a b i) t) := by
  classical
  dsimp only
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · rw [loadedShift_safe_replace_outside (p.part i) (sixRingPhysicalGlobalSet a b) (selectedSixRingPhysicalBlockVertex p i)
        (.inl u) (.inl v) (Or.inl (selectedSixRingPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₁,rootAny_loadedSixRingPhysicalD,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedSixRingPhysicalBlockVertex,h]
  · rw [loadedShift_safe_replace_outside (p.part i) (sixRingPhysicalGlobalSet a b) (selectedSixRingPhysicalBlockVertex p i)
        (.inl u) (.inr v) (Or.inl (selectedSixRingPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₂]
    rcases v with v|v
    · rw [show selectedSixRingPhysicalRetainedB p i θ t u (.inl v)=rootAny_sixRingPhysicalB p i θ t u v from rfl,
        rootAny_sixRingPhysical_B_entry]
      simp [WeightedDet.weightedPhaseMatrix,selectedSixRingPhysicalBlockVertex,selectedSixRingPhysicalRetainedVertex,
        ((hport (sixRingFullEnds i v)).2 u.val).2,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) u.val (sixRingCenter a b v.val) :=
        fun h=>(rootAny_sixRingPhysical_internal_center_noedge p i u v.val) (physical_edge_symm ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩))
      simp [WeightedDet.weightedPhaseMatrix,selectedSixRingPhysicalBlockVertex,selectedSixRingPhysicalRetainedVertex,
        selectedSixRingPhysicalRetainedB,hno]
  · rw [loadedShift_safe_replace_outside (p.part i) (sixRingPhysicalGlobalSet a b) (selectedSixRingPhysicalBlockVertex p i)
        (.inr u) (.inl v) (Or.inr (selectedSixRingPhysicalInterior_not_global p i v)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₂₁]
    rcases u with u|u
    · rw [show selectedSixRingPhysicalRetainedC p i θ t (.inl u) v=rootAny_sixRingPhysicalC p i θ t u v from rfl,
        rootAny_sixRingPhysical_C_entry _ _ _ hθ]
      simp [WeightedDet.weightedPhaseMatrix,selectedSixRingPhysicalBlockVertex,selectedSixRingPhysicalRetainedVertex,
        ((hport (sixRingFullEnds i u)).2 v.val).1,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) (sixRingCenter a b u.val) v.val :=
        fun h=>(rootAny_sixRingPhysical_internal_center_noedge p i v u.val) ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩)
      simp [WeightedDet.weightedPhaseMatrix,selectedSixRingPhysicalBlockVertex,selectedSixRingPhysicalRetainedVertex,
        selectedSixRingPhysicalRetainedC,hno] <;> rfl
  · rw [loadedShift_safe_replace_inside (p.part i) (sixRingPhysicalGlobalSet a b) (selectedSixRingPhysicalBlockVertex p i)
        (.inr u) (.inr v)
        (selectedSixRingPhysicalRetained_mem_global a b i u) (selectedSixRingPhysicalRetained_mem_global a b i v) θ φ W W' r r' t,
        Matrix.fromBlocks_apply₂₂,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedSixRingPhysicalBlockVertex,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalWholeSectorSchurV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndeRosterSplitV1b7UniqueOriginV142b5979ec7EdgeOriginV1BlockSectorV1 c43e348e7dfb9c0d7ae3227d6acd1580bc059a04; mathematical declarations retained. -/
section
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidOneInterior

/-- Only the two original retained boundary ports receive a Schur
load from the actual sector interior. The selected centers have
identically zero interior couplings. -/
theorem selectedSixRingPhysicalRetainedCoupling_product {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex→ℝ) (t : ℝ)
    (X : Matrix (rootAny_sixRingPhysicalInterior p i) (rootAny_sixRingPhysicalInterior p i) ℂ) :
    selectedSixRingPhysicalRetainedC p i θ t*X*selectedSixRingPhysicalRetainedB p i θ t =
      Matrix.fromBlocks (rootAny_sixRingPhysicalC p i θ t*X*rootAny_sixRingPhysicalB p i θ t)
        (0 : Matrix (Fin 2) (SelectedSixRingPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedSixRingPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
  classical
  have hC (j : Fin 2) (k : rootAny_sixRingPhysicalInterior p i) :
      (selectedSixRingPhysicalRetainedC p i θ t*X) (.inl j) k=(rootAny_sixRingPhysicalC p i θ t*X) j k := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  have hC0 (j : SelectedSixRingPhysicalSectorCenter i) (k : rootAny_sixRingPhysicalInterior p i) :
      (selectedSixRingPhysicalRetainedC p i θ t*X) (.inr j) k=0 := by
    rw [Matrix.mul_apply]
    change (∑ u, (0:ℂ)*X u k)=0
    simp
  ext j k
  rcases j with j|j <;> rcases k with k|k
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₁₁,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hC]
    rfl
  · simp [Matrix.mul_apply,selectedSixRingPhysicalRetainedB]
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁]
    simp [hC0]
  · simp [Matrix.mul_apply,selectedSixRingPhysicalRetainedB]

/-- First eliminate the true physical sector interior. Its same
Schur block is retained under arbitrary modifications of the
center-star submatrix; all new loads act on the actual root cell. -/
theorem selectedSixRingPhysicalWholeSector_schur {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (hi:sixRingFullActive i)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hW : ∀ u v,W v u=W u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u)
    (hport : ∀ j,unloadedAt W r (sixRingPort a b j)) (t : ℝ) :
    let U := sixRingPhysicalGlobalSet a b
    (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t).det =
      (rootAny_loadedSixRingPhysicalD p i θ W r t).det*
      (loadedShift (p.part i) φ W' r' (selectedSixRingPhysicalRetainedVertex a b i) t+
        Matrix.fromBlocks (rootAny_loadedSixRingPhysicalS p i θ W r t)
          (0 : Matrix (Fin 2) (SelectedSixRingPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedSixRingPhysicalSectorCenter i) (Fin 2) ℂ) 0).det := by
  classical
  dsimp only
  let U := sixRingPhysicalGlobalSet a b
  let M := loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t
  change M.det=_
  have hM : M.submatrix (selectedSixRingPhysicalBlockEquiv p i hi) (selectedSixRingPhysicalBlockEquiv p i hi)=
      loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') (selectedSixRingPhysicalBlockVertex p i) t := by
    unfold M
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,selectedSixRingPhysicalBlockEquiv_val,
      (selectedSixRingPhysicalBlockEquiv p i hi).injective.eq_iff]
  have hD : IsUnit (rootAny_loadedSixRingPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (ne_of_gt (rootAny_loadedSixRingPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [←Matrix.det_submatrix_equiv_self (selectedSixRingPhysicalBlockEquiv p i hi),hM,
    selectedSixRingPhysicalWholeSector_fromBlocks p i θ φ W W' hθ r r' hport t,
    det_sector_schur _ _ _ _ hD,selectedSixRingPhysicalRetainedCoupling_product]
  have hs : - (rootAny_sixRingPhysicalC p i θ t*(rootAny_loadedSixRingPhysicalD p i θ W r t)⁻¹*
      rootAny_sixRingPhysicalB p i θ t)=rootAny_loadedSixRingPhysicalS p i θ W r t := by
    rw [rootAny_loadedSixRingPhysicalS_eq]
    simp [Matrix.neg_mul]
  congr 2
  rw [sub_eq_add_neg]
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [Matrix.sub_apply,Matrix.add_apply,←hs,Matrix.neg_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

end
/- Exact own role source BenzenoidSafeMatrixPhaseFieldsV1 57adf65a146c7fb4e1aea2d81ab3bc0c66c95e13; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

/-- All complex physical off-diagonal entries can be represented by
positive real amplitudes and a phase of an imaginary adjacency. -/
lemma positive_imaginary_phase_exists (z : ℂ) :
    ∃ φ : ℝ,z=Complex.I*(‖z‖:ℂ)*Complex.exp (Complex.I*(φ:ℂ)) := by
  let w := -Complex.I*z
  refine ⟨Complex.arg w,?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I w
  have hn : ‖w‖=‖z‖ := by simp [w,norm_mul]
  rw [hn,mul_comm (Complex.arg w : ℂ) Complex.I] at H
  calc
    z = Complex.I*w := by
      change z=Complex.I*(-Complex.I*z)
      rw [show Complex.I*(-Complex.I*z)= -(Complex.I^2)*z by ring,Complex.I_sq] <;> ring
    _ = Complex.I*((‖z‖:ℂ)*Complex.exp (Complex.I*(Complex.arg w:ℂ))) :=
      congrArg (fun q : ℂ=>Complex.I*q) H.symm
    _ = _ := by ring

/-- The diagonal-independent antisymmetric phase choice for every
off-diagonal entry of a skew-Hermitian physical matrix. Assigning
each unordered pair only once bypasses any fixed lattice orientation
or separate treatment of the three possible core-pair coordinates. -/
theorem skew_physical_matrix_phase_fields {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ)
    (hskew : ∀ i j,i≠j→M j i= -star (M i j)) :
    ∃ θ : ι→ι→ℝ, (∀ i j,θ j i= -θ i j) ∧
      ∀ i j,i≠j→M i j=Complex.I*(‖M i j‖:ℂ)*Complex.exp (Complex.I*(θ i j:ℂ)) := by
  classical
  let α : ι→ι→ℝ := fun i j=>Classical.choose (positive_imaginary_phase_exists (M i j))
  have hα (i j : ι) : M i j=Complex.I*(‖M i j‖:ℂ)*Complex.exp (Complex.I*(α i j:ℂ)) :=
    Classical.choose_spec (positive_imaginary_phase_exists (M i j))
  let e := Fintype.equivFin ι
  let θ : ι→ι→ℝ := fun i j=>if e i<e j then α i j else if e j<e i then -α j i else 0
  refine ⟨θ,?_,?_⟩
  · intro i j
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · simp [θ,h,not_lt_of_ge h.le]
    · have he : i=j := e.injective h
      subst j
      simp [θ]
    · simp [θ,h,not_lt_of_ge h.le]
  · intro i j hne
    rcases lt_or_gt_of_ne (show e i≠e j from fun h=>hne (e.injective h)) with h|h
    · simpa [θ,h] using hα i j
    · have hnorm : ‖M i j‖=‖M j i‖ := by
        rw [hskew j i hne.symm]
        simp
      have hstar : star (Complex.exp (Complex.I*(α j i:ℂ))) =
          Complex.exp (Complex.I*((-α j i:ℝ):ℂ)) := by
        rw [Complex.star_def,←Complex.exp_conj]
        congr 1
        simp [Complex.conj_I] <;> ring
      calc
        M i j = -star (M j i) := hskew j i hne.symm
        _ = -star (Complex.I*(‖M j i‖:ℂ)*Complex.exp (Complex.I*(α j i:ℂ))) :=
          congrArg (fun z : ℂ=> -star z) (hα j i)
        _ = Complex.I*(‖M j i‖:ℂ)*Complex.exp (Complex.I*((-α j i:ℝ):ℂ)) := by
          simp only [star_mul,hstar,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
          ring
        _ = _ := by rw [←hnorm,show θ i j= -α j i by simp [θ,h,not_lt_of_ge h.le]]

end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidPhaseFreeRetainedV1 6ec0d46d7e22a5f52eae0c88c73d731db5cdb20a; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix

/-- Turning every actual non-diagonal imaginary-adjacency entry
to its positive imaginary amplitude, while retaining the diagonal. -/
noncomputable def phaseFreeRetainedMatrix {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j=>if i=j then M i j else Complex.I*(‖M i j‖:ℂ)

noncomputable def imaginaryAmplitudeMatrix {ι κ : Type*}
    (B : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  fun i j=>Complex.I*(‖B i j‖:ℂ)

theorem phaseFreeRetained_submatrix_equiv {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (e : ι≃κ) (M : Matrix κ κ ℂ) :
    phaseFreeRetainedMatrix (M.submatrix e e)=(phaseFreeRetainedMatrix M).submatrix e e := by
  ext i j
  simp [phaseFreeRetainedMatrix,Matrix.submatrix_apply,e.injective.eq_iff]

theorem phaseFreeRetained_fromBlocks {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ)
    (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    phaseFreeRetainedMatrix (Matrix.fromBlocks A B C D)=
      Matrix.fromBlocks (phaseFreeRetainedMatrix A) (imaginaryAmplitudeMatrix B)
        (imaginaryAmplitudeMatrix C) (phaseFreeRetainedMatrix D) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [phaseFreeRetainedMatrix,imaginaryAmplitudeMatrix]

theorem phaseFreeRetained_diagonal {ι : Type*} [DecidableEq ι] (d : ι→ℂ) :
    phaseFreeRetainedMatrix (Matrix.diagonal d)=Matrix.diagonal d := by
  ext i j
  by_cases h : i=j <;> simp [phaseFreeRetainedMatrix,Matrix.diagonal_apply,h]

/-- Matrices whose original couplings are already positive imaginary
amplitudes are unchanged. This identifies the actual zero-phase
retained-star or retained-path matrix independently of the shape. -/
theorem phaseFreeRetained_fixed {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : ∀ i j,i≠j→∃ x : ℝ,0≤x ∧ M i j=Complex.I*(x:ℂ)) :
    phaseFreeRetainedMatrix M=M := by
  ext i j
  by_cases h : i=j
  · simp [phaseFreeRetainedMatrix,h]
  · obtain ⟨x,hx,hxM⟩ := hM i j h
    simp [phaseFreeRetainedMatrix,h,hxM,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSafeMatrixPhysicalRealizeV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1SignRepairV1 db6eb202a34a5bfb5d6d9722e4e84c1a5e319911; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix

/-- An arbitrary finite physical retained matrix with real positive
diagonal, skew-Hermitian off-diagonal entries and actual lattice edge
support can be encoded in one set of nonnegative symmetric real edge
weights, positive diagonal masses, and an antisymmetric real phase.
The zero-phase matrix with the same weights and masses is exactly
the positive-imaginary-amplitude matrix. Thus realizations of the
two- and three-spoke comparison loads use a single generic operator,
not separately guessed lattice orientations. -/
theorem physical_retained_matrix_realization {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Finset Cell) (f : ι→Vertex) (hf : Function.Injective f)
    (M : Matrix ι ι ℂ) (hdiag : ∀ i,1≤(M i i).re ∧ (M i i).im=0)
    (hskew : ∀ i j,i≠j→M j i= -star (M i j))
    (hzero : ∀ i j,i≠j→¬IsEdge H (f i) (f j)→M i j=0)
    (t : ℝ) (ht : 0<t) :
    ∃ θ W r, (∀ u v,θ v u= -θ u v) ∧ (∀ u v,W v u=W u v) ∧
      (∀ u v,0≤W u v) ∧ (∀ u,1≤r u) ∧
      loadedShift H θ W r f t=M ∧
      loadedShift H (fun _ _=>0) W r f t=phaseFreeRetainedMatrix M := by
  classical
  obtain ⟨φ,hφ,hrepr⟩ := skew_physical_matrix_phase_fields M hskew
  let g : Vertex→ι := Function.invFun f
  have hg (i : ι) : g (f i)=i := Function.leftInverse_invFun hf i
  let θ : Vertex→Vertex→ℝ := fun u v=>φ (g u) (g v)
  let W : Vertex→Vertex→ℝ := fun u v=>‖M (g u) (g v)‖/t
  let r : Vertex→ℝ := fun u=>Real.sqrt (M (g u) (g u)).re
  have hnorm (i j : ι) : ‖M j i‖=‖M i j‖ := by
    by_cases h : i=j
    · subst j; rfl
    · rw [hskew i j h]
      simp
  have hd (i : ι) : ((r (f i))^2:ℝ)=(M i i).re := by
    simp only [r,hg]
    exact Real.sq_sqrt (zero_le_one.trans (hdiag i).1)
  have hc (i : ι) : (((r (f i))^2:ℝ):ℂ)=M i i := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hd i
    · exact (Complex.ofReal_im ((r (f i))^2)).trans (hdiag i).2.symm
  have hw (i j : ι) : t*W (f i) (f j)=‖M i j‖ := by
    simp only [W,hg]
    field_simp [ht.ne']
  have hp (i j : ι) :
      phaseZ θ (f i) (f j)=Complex.exp (Complex.I*(φ i j:ℂ)) := by
    simp [phaseZ,θ,hg]
  refine ⟨θ,W,r,fun u v=>hφ (g u) (g v),fun u v=>?_,
    fun u v=>div_nonneg (norm_nonneg _) ht.le,
    fun u=>Real.one_le_sqrt.mpr (hdiag (g u)).1,?_,?_⟩
  · dsimp [W]
    rw [hnorm (g u) (g v)]
  · rw [loadedShift_as_weighted]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,if_true]
      exact hc i
    · by_cases he : IsEdge H (f i) (f j)
      · simp only [WeightedDet.weightedPhaseMatrix,if_neg h,if_pos he]
        rw [hw,hp]
        exact (hrepr i j h).symm
      · simp only [WeightedDet.weightedPhaseMatrix,if_neg h,if_neg he]
        exact (hzero i j h he).symm
  · rw [loadedShift_as_weighted]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,if_true]
      exact hc i
    · by_cases he : IsEdge H (f i) (f j)
      · simp only [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,if_neg h,if_pos he]
        rw [hw,phaseZ_zero,mul_one]
      · simp [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,h,he,hzero i j h he]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalSectorCompareV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpRosterSplitV153UniqueOriginV104d2ebd5c6EdgeOriginV1BlockSectorV1 cf96852cd314b816cbf65c0d2614f3951d7d1ef1; mathematical declarations retained. -/
section
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix

/-- Apply the exact strong physical determinant comparison of the
actual smaller sector with an arbitrary safely modified retained
star matrix. This represents every allowable outside load by actual
physical amplitudes and diagonal masses before eliminating the
selected centers. No catacondensed supposition on the sector or
artificial enlargement of its vertex set is used. -/
theorem selected_sixRingPhysical_generic_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (i : Fin 7) (hi:sixRingFullActive i) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈sixRingPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (sixRingPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (sixRingPort a b j))
    (t : ℝ) (ht : 0<t)
    (M : Matrix (Fin 2⊕SelectedSixRingPhysicalSectorCenter i) (Fin 2⊕SelectedSixRingPhysicalSectorCenter i) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedSixRingPhysicalRetainedVertex a b i j) (selectedSixRingPhysicalRetainedVertex a b i k) → M j k=0) :
    ((rootAny_loadedSixRingPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedSixRingPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) (SelectedSixRingPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedSixRingPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedSixRingPhysicalD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedSixRingPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) (SelectedSixRingPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedSixRingPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re := by
  classical
  let f := selectedSixRingPhysicalRetainedVertex a b i
  have hf : Function.Injective f := by
    intro j k h
    have H : (Sum.inr j : rootAny_sixRingPhysicalInterior p i⊕(Fin 2⊕SelectedSixRingPhysicalSectorCenter i))=Sum.inr k := by
      apply (selectedSixRingPhysicalBlockEquiv p i hi).injective
      apply Subtype.ext
      simpa only [selectedSixRingPhysicalBlockEquiv_val,selectedSixRingPhysicalBlockVertex,Sum.elim_inr] using h
    exact Sum.inr.inj H
  obtain ⟨φ,X,ρ,hφ,hX,hnX,hρ,hM,hM'⟩ :=
    physical_retained_matrix_realization (p.part i) f hf M hdiag hskew hzero t ht
  let U := sixRingPhysicalGlobalSet a b
  let F := replaceSafePair U θ φ
  let A := replaceSafePair U W X
  let A' := replaceSafePair U W' X
  let R := replaceSafeDiagonal U r ρ
  let R' := replaceSafeDiagonal U r' ρ
  have hF := replaceSafePair_antisymm U θ φ hθ hφ
  have hA := replaceSafePair_symm U W X hW hX
  have hA' := replaceSafePair_symm U W' X hW' hX
  have hAn := replaceSafePair_nonneg U W X hn hnX
  have hAle := replaceSafePair_mono U W W' X X hwle (fun _ _=>le_rfl)
  have hR := replaceSafeDiagonal_ge_one U r ρ hr hρ
  have hRle := replaceSafeDiagonal_mono U r r' ρ ρ hrle (fun _=>le_rfl)
  have hr' (u : Vertex) : 1 ≤ r' u := (hr u).trans (hrle u)
  have hR' (u : Vertex) : 1 ≤ R' u := (hR u).trans (hRle u)
  have H := hg F hF A A' hA hA' hAn hAle R R' hR hRle
    (replaceSafe_coreProtected U hsafe W X r ρ hp)
    (replaceSafe_coreProtected U hsafe W' X r' ρ hp') t ht
  have hpos (ϕ : Vertex → Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (B : Vertex → Vertex→ℝ) (hB : ∀ u v,B v u=B u v)
      (P : Vertex→ℝ) (hP : ∀ u,1 ≤ P u) :
      0<(loadedShift (p.part i) ϕ B P (Subtype.val : verts (p.part i) → Vertex) t).det :=
    weightedShift_det_positive (loadedAdj (p.part i) ϕ B Subtype.val) _
      (fun z=>by dsimp;linarith [hP z.val]) (fun z : verts (p.part i)=>z.val.2.2) false
      (loadedAdj_hermitian (p.part i) ϕ hϕ B hB Subtype.val)
      (loadedAdj_same_color (p.part i) ϕ B Subtype.val) t
  rw [complex_norm_eq_re_of_nonneg _ (hpos F hF A hA R hR).le,
    complex_norm_eq_re_of_nonneg _ (hpos (fun _ _=>0) (by simp) A' hA' R' hR').le] at H
  have hL := selectedSixRingPhysicalWholeSector_schur p i hi θ φ W X hθ hW r ρ hr hport t
  have hQ := selectedSixRingPhysicalWholeSector_schur p i hi (fun _ _=>0) (fun _ _=>0) W' X
    (by simp) hW' r' ρ hr' hport' t
  dsimp only at hL hQ
  have hθ0 : replaceSafePair U (fun _ _=>0) (fun _ _=>0)=(fun _ _=>0) := by
    funext u v
    simp [replaceSafePair]
  have hM0 : loadedShift (p.part i) (fun _ _=>0) X ρ (selectedSixRingPhysicalRetainedVertex a b i) t=
      phaseFreeRetainedMatrix M := hM'
  change loadedShift (p.part i) φ X ρ (selectedSixRingPhysicalRetainedVertex a b i) t=M at hM
  rw [hM] at hL
  rw [hM0,hθ0] at hQ
  change (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W X)
    (replaceSafeDiagonal U r ρ) (Subtype.val : verts (p.part i) → Vertex) t).det.re ≤
    (loadedShift (p.part i) (fun _ _=>0) (replaceSafePair U W' X)
      (replaceSafeDiagonal U r' ρ) (Subtype.val : verts (p.part i) → Vertex) t).det.re at H
  rw [hL,hQ] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

end
/- Exact own role source BenzenoidSixRingPhysicalSectorReindexedCompareV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitRosterSplitV1c1UniqueOriginV1a3d5d38c7cEdgeOriginV1BlockSectorV1 49177ae16787261c7d14ed0f8a5b7b3a5c4f10ab; mathematical declarations retained. -/
section
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder

theorem selected_sixRingPhysical_reindexed_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (i : Fin 7) (hi:sixRingFullActive i) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈sixRingPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (sixRingPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (sixRingPort a b j))
    (t : ℝ) (ht : 0<t)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : SelectedSixRingPhysicalSectorCenter i ≃ κ)
    (M : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedSixRingPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm j))
      (selectedSixRingPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm k)) → M j k=0) :
    ((rootAny_loadedSixRingPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedSixRingPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedSixRingPhysicalD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedSixRingPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re := by
  classical
  let E : (Fin 2⊕SelectedSixRingPhysicalSectorCenter i)≃(Fin 2⊕κ) :=
    Equiv.sumCongr (Equiv.refl _) e
  have hd (j : Fin 2⊕SelectedSixRingPhysicalSectorCenter i) := hdiag (E j)
  have hs (j k : Fin 2⊕SelectedSixRingPhysicalSectorCenter i) (h : j≠k) :=
    hskew (E j) (E k) (fun he=>h (E.injective he))
  have hz (j k : Fin 2⊕SelectedSixRingPhysicalSectorCenter i) (h : j≠k)
      (hn : ¬IsEdge (p.part i) (selectedSixRingPhysicalRetainedVertex a b i j)
        (selectedSixRingPhysicalRetainedVertex a b i k)) :
      M.submatrix E E j k=0 := by
    change M (E j) (E k)=0
    exact hzero (E j) (E k) (fun he=>h (E.injective he))
      (by
        change ¬ IsEdge (p.part i)
          (selectedSixRingPhysicalRetainedVertex a b i (E.symm (E j)))
          (selectedSixRingPhysicalRetainedVertex a b i (E.symm (E k)))
        simpa only [Equiv.symm_apply_apply] using hn)
  have H := selected_sixRingPhysical_generic_sector_compare p i hi hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (M.submatrix E E) hd hs hz
  have hblock (S : Matrix (Fin 2) (Fin 2) ℂ) :
      (Matrix.fromBlocks S (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).submatrix E E =
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (SelectedSixRingPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedSixRingPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
    ext j k
    rcases j with j|j <;> rcases k with k|k <;> simp [E,Matrix.submatrix_apply]
  have hadd (A B : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ) :
      A.submatrix E E+B.submatrix E E=(A+B).submatrix E E := rfl
  rw [phaseFreeRetained_submatrix_equiv,←hblock,←hblock,hadd,hadd,
      Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

end
/- Exact own role source BenzenoidTwoAdjacentCenterEliminationV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1NoUnusedFourierV1PairLiteralV1NextOriginV1 71503445f4f6cbfd2ec73076601bd599ce1005de; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def centerPairMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,Complex.I*(t:ℂ);Complex.I*(t:ℂ),1]

noncomputable def centerPairInverse (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/((1+t^2:ℝ):ℂ)) • (!![1,-Complex.I*(t:ℂ);-Complex.I*(t:ℂ),1] :
    Matrix (Fin 2) (Fin 2) ℂ)

theorem centerPair_det (t : ℝ) : (centerPairMatrix t).det = ((1+t^2:ℝ):ℂ) := by
  simp [centerPairMatrix,Matrix.det_fin_two]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem centerPair_inv (t : ℝ) : (centerPairMatrix t)⁻¹=centerPairInverse t := by
  have H : (centerPairMatrix t)*(centerPairInverse t)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [centerPairMatrix,centerPairInverse,Matrix.mul_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two] <;> push_cast <;>
      field_simp [show (1+(t:ℂ)^2)≠0 by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity)] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hd : IsUnit (centerPairMatrix t).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity))
  calc
    _ = (centerPairMatrix t)⁻¹*1 := by simp
    _ = (centerPairMatrix t)⁻¹*((centerPairMatrix t)*(centerPairInverse t)) := by rw [H]
    _ = _ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

noncomputable def centerTerminalB (t : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j=>if pairPortCenterIndex i=j then Complex.I*(t:ℂ) else 0
noncomputable def centerTerminalC (t : ℝ) : Matrix (Fin 2) (Fin 4) ℂ :=
  fun i j=>if pairPortCenterIndex j=i then Complex.I*(t:ℂ) else 0

noncomputable def centralContribution (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j=>if pairPortCenterIndex i=pairPortCenterIndex j then (centerA (t^2):ℂ)
    else -Complex.I*((t*centerA (t^2):ℝ):ℂ)

/-- Exact elimination of the two neighboring original center vertices. -/
theorem centerPair_schur (t : ℝ) :
    -(centerTerminalB t*(centerPairMatrix t)⁻¹*centerTerminalC t)=centralContribution t := by
  rw [centerPair_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerTerminalB,centerTerminalC,centerPairInverse,centralContribution,pairPortCenterIndex,
      centerA,Matrix.mul_apply,Matrix.smul_apply,Matrix.neg_apply,Fin.sum_univ_two] <;>
    push_cast <;>
    field_simp [show (1+(t:ℂ)^2)≠0 by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity)] <;>
    ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring

noncomputable def pairCentralBlock (t : ℝ) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (1:Matrix (Fin 4) (Fin 4) ℂ) (centerTerminalB t)
    (centerTerminalC t) (centerPairMatrix t)

theorem centerPair_eliminate (t : ℝ) (P : Matrix (Fin 4) (Fin 4) ℂ) :
    (Matrix.fromBlocks P (centerTerminalB t) (centerTerminalC t) (centerPairMatrix t)).det =
      ((1+t^2:ℝ):ℂ)*(P+centralContribution t).det := by
  have hd : IsUnit (centerPairMatrix t).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity))
  letI : Invertible (centerPairMatrix t) := Matrix.invertibleOfIsUnitDet _ hd
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerPair_det,←sub_neg_eq_add,←centerPair_schur]
  ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSelectedPairPathRealizationFusedV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PurePolarV1NoUnusedFourierV1PairLiteralV1NextOriginV1 44f8506e23cb06e80efb91fddd40d783672724c7; mathematical declarations retained. -/
section

/- Exact source component BenzenoidSelectedPairChainRealizationV2 4d3f3cb6ff7cdf942f553c0b72a7fc5189bfad03 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder

/-- Two selected central vertices of opposite colour, coupled by a
genuine physical edge, with the two exterior ports attached one to
each center. q and x already include the common positive t scaling. -/
noncomputable def pairChainCoupling (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun _=>Complex.I*(x:ℂ))

noncomputable def pairChainOutside (q x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(pairChainCoupling x * (centerPairMatrix q)⁻¹ * pairChainCoupling x)

/-- Exact opposite-colour two-port Schur data of the physical
three-edge central path. Increasing its central edge allows its
off-diagonal term to remain prescribed while both diagonal loads
tend to zero. -/
theorem pairChainOutside_eq (q x : ℝ) :
    pairChainOutside q x =
      !![((x^2/(1+q^2):ℝ):ℂ),-Complex.I*((q*x^2/(1+q^2):ℝ):ℂ);
         -Complex.I*((q*x^2/(1+q^2):ℝ):ℂ),((x^2/(1+q^2):ℝ):ℂ)] := by
  unfold pairChainOutside
  rw [centerPair_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairChainCoupling,centerPairInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.diagonal_apply,Matrix.neg_apply,Fin.sum_univ_two] <;> push_cast <;>
      field_simp [show (1+(q:ℂ)^2)≠0 by exact_mod_cast (show (1+q^2:ℝ)≠0 by positivity)] <;>
      ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring

/-- Exact prescribed cross-coupling with diagonal load c/q. The
positive original edge amplitudes x are constructed explicitly. -/
theorem pairChain_realize_cross (q c : ℝ) (hq : 0<q) (hc : 0 ≤ c) :
    pairChainOutside q (Real.sqrt (c*(1+q^2)/q)) =
      !![((c/q:ℝ):ℂ),-Complex.I*(c:ℂ);
         -Complex.I*(c:ℂ),((c/q:ℝ):ℂ)] := by
  rw [pairChainOutside_eq]
  have hs : (Real.sqrt (c*(1+q^2)/q))^2 = c*(1+q^2)/q :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hc (by positivity)) hq.le)
  rw [hs]
  have hden : 1+q^2≠0 := by positivity
  have E1 : (c*(1+q^2)/q)/(1+q^2)=c/q := by field_simp [hq.ne',hden] <;> ring
  have E2 : q*(c*(1+q^2)/q)/(1+q^2)=c := by field_simp [hq.ne',hden] <;> ring
  rw [E1,E2]

/-- Every required positive limiting skew load is approximated by
the actual central three-edge chain with nonnegative amplitudes;
the diagonal error is arbitrarily small. This is a mathematical
Schur realization lemma, not yet a weighted core assembly proof. -/
theorem pairChain_arbitrarily_small_diagonal (c ε : ℝ) (hc : 0 ≤ c) (hε : 0<ε) :
    ∃ q x : ℝ,0<q ∧ 0 ≤ x ∧ c/q<ε ∧
      pairChainOutside q x =
        !![((c/q:ℝ):ℂ),-Complex.I*(c:ℂ);
           -Complex.I*(c:ℂ),((c/q:ℝ):ℂ)] := by
  let q := (c+1)/ε
  have hq : 0<q := div_pos (by linarith) hε
  refine ⟨q,Real.sqrt (c*(1+q^2)/q),hq,Real.sqrt_nonneg _,?_,pairChain_realize_cross q c hq hc⟩
  apply (div_lt_iff₀ hq).mpr
  change c<ε*((c+1)/ε)
  calc
    c < c+1 := by linarith
    _ = ε*((c+1)/ε) := by field_simp [hε.ne'] <;> ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSelectedPairChainPhaseLoadV1 c6d0d4a096053cdae9d4ac65478f88b060f7a267 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior

noncomputable def pairChainPhaseB (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I*(x:ℂ)*phase φ,Complex.I*(x:ℂ)]
noncomputable def pairChainPhaseC (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I*(x:ℂ)*phase (-φ),Complex.I*(x:ℂ)]

noncomputable def pairChainPhaseOutside (q x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ)

theorem pairChainPhaseOutside_eq (q x φ : ℝ) :
    pairChainPhaseOutside q x φ =
      !![((x^2/(1+q^2):ℝ):ℂ),-Complex.I*((q*x^2/(1+q^2):ℝ):ℂ)*phase φ;
          -Complex.I*((q*x^2/(1+q^2):ℝ):ℂ)*phase (-φ),((x^2/(1+q^2):ℝ):ℂ)] := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![phase φ,1]
  have hQ : Qᴴ=Matrix.diagonal ![phase (-φ),1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply,phase_star]
  have hb : pairChainPhaseB x φ=Q*pairChainCoupling x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairChainPhaseB,Q,pairChainCoupling,Matrix.diagonal_mul,Matrix.diagonal_apply] <;> ring
  have hc : pairChainPhaseC x φ=pairChainCoupling x*Qᴴ := by
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairChainPhaseC,pairChainCoupling,Matrix.mul_diagonal,Matrix.diagonal_apply] <;> ring
  have he : pairChainPhaseOutside q x φ=Q*pairChainOutside q x*Qᴴ := by
    simp only [pairChainPhaseOutside,pairChainOutside,hb,hc,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  rw [he,pairChainOutside_eq,hQ]
  have hunit : phase φ*phase (-φ)=1 := by rw [←phase_add,add_neg_cancel,phase_zero]
  unfold Q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal] <;> try ring
  calc
    _=((x:ℂ)^2*(1+(q:ℂ)^2)⁻¹)*(phase φ*phase (-φ)) := by ring
    _=_ := by rw [hunit,mul_one]

/-- Every admissible opposite-colour load is approximated by a genuine
three-edge central path and actual nonnegative diagonal loads at
the two retained ports. The same amplitudes at zero phase produce
the aligned negative imaginary load. -/
theorem arbitrary_opposite_load_phase_realization (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0 ≤ T i i) (hskew : star (T 1 0)= -T 0 1)
    (ε : ℝ) (hε : 0<ε) :
    ∃ q x a b φ : ℝ,0<q ∧ 0 ≤ x ∧ 0 ≤ a ∧ 0 ≤ b ∧
      Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x φ=
        T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
      Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x 0=
        !![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);-Complex.I*(‖T 0 1‖:ℂ),T 1 1]+
          (ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  let c := ‖T 0 1‖
  have hc : 0 ≤ c := norm_nonneg _
  have h00 := real_of_complex_nonneg _ (hdiag 0)
  have h11 := real_of_complex_nonneg _ (hdiag 1)
  have h10 : T 1 0= -star (T 0 1) := by
    simpa only [star_star,star_neg] using congrArg star hskew
  obtain ⟨φ,hφ⟩ := cross_phase_exists (T 0 1)
  by_cases hz : c=0
  · have hzero : T 0 1=0 := norm_eq_zero.mp hz
    refine ⟨1,0,(T 0 0).re+ε,(T 1 1).re+ε,0,by norm_num,le_rfl,
      add_nonneg (RCLike.nonneg_iff.mp (hdiag 0)).1 hε.le,
      add_nonneg (RCLike.nonneg_iff.mp (hdiag 1)).1 hε.le,?_,?_⟩
    all_goals
      rw [pairChainPhaseOutside_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,hzero,h10,←h00,←h11,Complex.ofReal_add] <;> ring
  · let q := c/ε
    have hc' : 0<c := lt_of_le_of_ne hc (Ne.symm hz)
    have hq : 0<q := div_pos hc' hε
    let x := Real.sqrt (c*(1+q^2)/q)
    have hxx : x^2=c*(1+q^2)/q := Real.sq_sqrt (div_nonneg (mul_nonneg hc (by positivity)) hq.le)
    have hden : 1+q^2≠0 := by positivity
    have hA : x^2/(1+q^2)=ε := by
      rw [hxx]
      dsimp [q]
      field_simp [hz,hε.ne'] <;> ring
    have hB : q*x^2/(1+q^2)=c := by
      rw [hxx];field_simp [hq.ne',hden] <;> ring
    have h10' : T 1 0= -Complex.I*(c:ℂ)*phase (-φ) := by
      rw [h10,hφ,star_mul,star_mul,star_neg,phase_star,
        show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I],
        show star ((c:ℝ):ℂ)=(c:ℂ) by simp [Complex.star_def]]
      ring
    refine ⟨q,x,(T 0 0).re,(T 1 1).re,φ,hq,Real.sqrt_nonneg _,
      (RCLike.nonneg_iff.mp (hdiag 0)).1,(RCLike.nonneg_iff.mp (hdiag 1)).1,?_,?_⟩
    all_goals
      rw [pairChainPhaseOutside_eq,hA,hB]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
          ←h00,←h11,←hφ,←h10',phase_zero] <;> ring
    all_goals
      first
      | exact (show -(Complex.I*(c:ℂ)*phase φ)=T 0 1 from
          calc
            _=-Complex.I*(c:ℂ)*phase φ := by ring
            _=_ := hφ.symm)
      | exact (show -(Complex.I*(c:ℂ)*phase (-φ))=T 1 0 from
          calc
            _=-Complex.I*(c:ℂ)*phase (-φ) := by ring
            _=_ := h10'.symm)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSelectedPairPathComparisonFusedV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1PurePolarV1NoUnusedFourierV1PairLiteralV1NextOriginV1 9c5e4d11dc1ce4f8209a7322da70e3c2912de190; mathematical declarations retained. -/
section

/- Exact source component BenzenoidSelectedPairChainLimitV1 ea993a32fa3bb9917bb3c33a434a1dc228997e9c -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Filter
open scoped Matrix ComplexOrder Topology

/-- The diagonal mass of an arbitrarily fine Schur-load realization
can be removed in a determinant comparison by continuity. There is
no claim about the existence of the sector comparison used as input. -/
theorem determinant_comparison_zero_diagonal_limit (A A' : Matrix (Fin 2) (Fin 2) ℂ)
    (D D' : ℝ)
    (h : ∀ ε : ℝ,0<ε →
      D*(A+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re ≤ 
      D'*(A'+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re) :
    D*A.det.re ≤ D'*A'.det.re := by
  let f : ℝ→ℝ := fun ε=>D*(A+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re
  let g : ℝ→ℝ := fun ε=>D'*(A'+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  letI : NeBot (𝓝[Set.Ioi (0:ℝ)] 0) := nhdsWithin_Ioi_neBot (le_rfl : (0:ℝ) ≤ 0)
  have he : ∀ᶠ ε in 𝓝[Set.Ioi (0:ℝ)] 0,f ε ≤ g ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h ε hε
  have H := le_of_tendsto_of_tendsto hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt he
  simpa [f,g] using H

noncomputable def pureOppositeCoreLoad (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0,-Complex.I*(c:ℂ);-Complex.I*(c:ℂ),0]

/-- Comparison against every actual three-edge-chain realization
implies comparison against the exact pure opposite-colour load.
The latter has no residual positive diagonal. -/
theorem determinant_comparison_pure_opposite_load (A A' : Matrix (Fin 2) (Fin 2) ℂ)
    (D D' c : ℝ) (hc : 0<c)
    (h : ∀ q : ℝ,0<q →
      D*(A+pairChainOutside q (Real.sqrt (c*(1+q^2)/q))).det.re ≤ 
      D'*(A'+pairChainOutside q (Real.sqrt (c*(1+q^2)/q))).det.re) :
    D*(A+pureOppositeCoreLoad c).det.re ≤ D'*(A'+pureOppositeCoreLoad c).det.re := by
  apply determinant_comparison_zero_diagonal_limit
  intro ε hε
  let q := c/ε
  have hq : 0<q := div_pos hc hε
  have he : c/q=ε := by
    dsimp [q]
    field_simp [hc.ne',hε.ne']
  have eqLoad : pairChainOutside q (Real.sqrt (c*(1+q^2)/q))=
      pureOppositeCoreLoad c+(ε:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pairChain_realize_cross q c hq hc.le,he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pureOppositeCoreLoad,Matrix.one_apply]
  have H := h q hq
  rwa [eqLoad,←add_assoc,←add_assoc] at H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSelectedPairPathRetainedV1 4caecb4bc71b0e8d7f154304f9be06db19f0e1e4 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder

/-- The selected physical adjacent centers and the two opposite-colour
ports. The only possible retained edges are the two like-index spokes
and the center-center edge. -/
noncomputable def pairPathRetainedMatrix (q x a b φ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal ![(1:ℂ)+a,1+b])
    (pairChainPhaseB x φ) (pairChainPhaseC x φ) (centerPairMatrix q)

theorem pairPathRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (q x a b φ : ℝ) :
    (pairPathRetainedMatrix q x a b φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det =
      ((1+q^2:ℝ):ℂ) *
        (1+S+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x φ).det := by
  have hd : IsUnit (centerPairMatrix q).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+q^2:ℝ)≠0 by positivity))
  letI : Invertible (centerPairMatrix q) := Matrix.invertibleOfIsUnitDet _ hd
  rw [pairPathRetainedMatrix,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerPair_det]
  have hD : Matrix.diagonal ![(1:ℂ)+a,1+b] =
      (1:Matrix (Fin 2) (Fin 2) ℂ)+Matrix.diagonal ![(a:ℂ),(b:ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply]
  rw [hD]
  unfold pairChainPhaseOutside
  rw [show (1:Matrix (Fin 2) (Fin 2) ℂ)+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+S-
      pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ=
      1+S+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+
      -(pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ) by abel]

theorem pairPathRetained_phaseFree (q x a b φ : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    phaseFreeRetainedMatrix (pairPathRetainedMatrix q x a b φ) =
      pairPathRetainedMatrix q x a b 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : phaseFreeRetainedMatrix (centerPairMatrix q)=centerPairMatrix q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseFreeRetainedMatrix,centerPairMatrix,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hq]
  have hB : imaginaryAmplitudeMatrix (pairChainPhaseB x φ)=pairChainPhaseB x 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,pairChainPhaseB,Matrix.diagonal_apply,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hnφ,phase_zero]
  have hC : imaginaryAmplitudeMatrix (pairChainPhaseC x φ)=pairChainPhaseC x 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,pairChainPhaseC,Matrix.diagonal_apply,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hnφ,phase_zero]
  simp only [pairPathRetainedMatrix,phaseFreeRetained_fromBlocks,
    phaseFreeRetained_diagonal,hB,hC,hD]

theorem pairPathRetained_valid (q x a b φ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ i,1 ≤ (pairPathRetainedMatrix q x a b φ i i).re ∧
        (pairPathRetainedMatrix q x a b φ i i).im=0) ∧
    (∀ i j,i≠j→pairPathRetainedMatrix q x a b φ j i =
        -star (pairPathRetainedMatrix q x a b φ i j)) ∧
    (∀ i j : Fin 2,i≠j→pairPathRetainedMatrix q x a b φ (.inl i) (.inl j)=0) ∧
    (∀ i j : Fin 2,i≠j→
        pairPathRetainedMatrix q x a b φ (.inl i) (.inr j)=0 ∧
        pairPathRetainedMatrix q x a b φ (.inr j) (.inl i)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [pairPathRetainedMatrix,Matrix.diagonal_apply,ha,hb]
    · fin_cases j <;> simp [pairPathRetainedMatrix,centerPairMatrix]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;>
      simp_all [pairPathRetainedMatrix,centerPairMatrix,pairChainPhaseB,pairChainPhaseC,
        Matrix.diagonal_apply,star_mul,phase_star,Complex.star_def,Complex.conj_I,
        Complex.conj_ofReal] <;> ring
  constructor
  · intro i j h
    simp [pairPathRetainedMatrix,Matrix.diagonal_apply,h]
  · intro i j h
    simp [pairPathRetainedMatrix,pairChainPhaseB,pairChainPhaseC,Matrix.diagonal_apply,h,Ne.symm h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSelectedPairPathLoadCompareV1 ea8435e48facaf5caec3664c52b4d503ee28361a -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder

/-- Genuine finite path comparisons imply domination against every
admissible opposite-colour exterior. The two retained center
determinants are equal and real positive, so their common factor
cancels before taking the zero extra diagonal mass limit. -/
theorem arbitrary_opposite_load_of_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x a b φ : ℝ,0<q→0 ≤ x→0 ≤ a→0 ≤ b→
      D*(pairPathRetainedMatrix q x a b φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det.re ≤ 
      D'*(pairPathRetainedMatrix q x a b 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0 ≤ T i i) (hskew : star (T 1 0)= -T 0 1) :
    D*(1+S+T).det.re ≤ D'*(1+S'+
      (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
        -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply determinant_comparison_zero_diagonal_limit
  intro ε hε
  obtain ⟨q,x,a,b,φ,hq,hx,ha,hb,hT,hT0⟩ :=
    arbitrary_opposite_load_phase_realization T hdiag hskew ε hε
  have H := h q x a b φ hq hx ha hb
  rw [pairPathRetained_det,pairPathRetained_det,add_assoc (1+S),
    add_assoc (1+S'),hT,hT0,←add_assoc,←add_assoc] at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hpos : 0<1+q^2 := by positivity
  apply le_of_mul_le_mul_left ?_ hpos
  calc
    _ = D*((1+q^2)*(1+S+T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ)).det.re) := by ring
    _ ≤ D'*((1+q^2)*(1+S'+
      (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
        -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)+
        (ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ)).det.re) := H
    _ = _ := by ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalCrossSupportActualCenterLaceOriginV2 7a22f313bd7808668fb7e58c37e313069fd2efa6; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
open Matrix Astra2.BenzenoidThreeAdjacent

def selectedSixRingPhysicalCrossCenterEquiv (i : Fin 7) (hi : sixRingFullActive i) :
    SelectedSixRingPhysicalSectorCenter i ≃ Fin 2 where
  toFun := fun k=>if k.val=sixRingFullEnds i 0 then 0 else 1
  invFun := fun k=>⟨sixRingFullEnds i k,by
    fin_cases i <;> fin_cases k <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 7),sixRingFullActive i → ∀ (k : Fin 6),
        i∈sixRingCenterRoots k →
        sixRingFullEnds i (if k=sixRingFullEnds i 0 then 0 else 1)=k := by unfold sixRingFullActive; decide +kernel
    exact h i hi k hk
  right_inv := by
    intro k
    fin_cases i <;> fin_cases k <;> first | contradiction | rfl

lemma sixRingPhysical_port_center_root_mem (a b : ℤ) (i : Fin 7) (hi:sixRingFullActive i) (j : Fin 2) :
    sixRingAllRoot a b i∈cellsOf (sixRingCenter a b (sixRingFullEnds i j)) := by
  apply (sixRing_full_center_root_iff a b i _).mpr
  exact ((selectedSixRingPhysicalCrossCenterEquiv i hi).symm j).property

lemma sixRingPhysical_sector_retained_spoke {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (hi:sixRingFullActive i) (j : Fin 2) :
    IsEdge (p.part i) (sixRingPort a b (sixRingFullEnds i j)) (sixRingCenter a b (sixRingFullEnds i j)) := by
  have hl := lace_symm ((sixRing_port_center_lace_iff a b (sixRingFullEnds i j) _).mpr rfl)
  have hc : sixRingAllRoot a b i∈cellsOf (sixRingPort a b (sixRingFullEnds i j)) :=
    (sixRingFullPortRoot_iff a b i _).mpr ⟨hi,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hc,sixRingPhysical_port_center_root_mem a b i hi j⟩,p.root_mem i⟩⟩

lemma sixRingPhysical_sector_retained_center_edge {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (j k : SelectedSixRingPhysicalSectorCenter i)
    (hl : lace (sixRingCenter a b j.val) (sixRingCenter a b k.val)) :
    IsEdge (p.part i) (sixRingCenter a b j.val) (sixRingCenter a b k.val) := by
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr
    ⟨(sixRing_full_center_root_iff a b i j.val).mpr j.property,(sixRing_full_center_root_iff a b i k.val).mpr k.property⟩,
    p.root_mem i⟩⟩
theorem selected_sixRingPhysical_cross_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (i : Fin 7) (hi : sixRingFullActive i)
    (q x d e φ : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedSixRingPhysicalCrossCenterEquiv i hi)
    let f := (selectedSixRingPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      pairPathRetainedMatrix q x d e φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (pairPathRetained_valid q x d e φ hd he).2.2.1 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (sixRingPhysical_sector_retained_spoke p i hi j))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 j k h).1
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (physical_edge_symm (sixRingPhysical_sector_retained_spoke p i hi j)))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 k j (Ne.symm h)).2
  · apply False.elim
    apply hn
    change IsEdge (p.part i)
      (sixRingCenter a b ((selectedSixRingPhysicalCrossCenterEquiv i hi).symm j).val)
      (sixRingCenter a b ((selectedSixRingPhysicalCrossCenterEquiv i hi).symm k).val)
    apply sixRingPhysical_sector_retained_center_edge p i
    apply (sixRing_center_lace_iff a b _ _).mpr
    have hv (j : Fin 2) : ((selectedSixRingPhysicalCrossCenterEquiv i hi).symm j).val =
        sixRingFullEnds i j := rfl
    simp only [hv]
    have hne : j≠k := fun h=>hjk (congrArg Sum.inr h)
    have h : ∀ (i : Fin 7) (j k : Fin 2),
        sixRingFullActive i → j≠k →
        let u := sixRingFullEnds i j
        let v := sixRingFullEnds i k
        (u=0∧v=1)∨(u=1∧v=0)∨(u=1∧v=2)∨(u=2∧v=1)∨(u=2∧v=3)∨(u=3∧v=2)∨(u=3∧v=4)∨(u=4∧v=3)∨(u=4∧v=5)∨(u=5∧v=4)∨(u=5∧v=0)∨(u=0∧v=5) := by unfold sixRingFullActive; decide +kernel
    exact h i j k hi hne

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalArbitraryCrossLoadV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1InRosterSplitV18aLaceOriginV2468c1af50c 861fe7eaf9a28d781c3026e12c75bdbedd03404a; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder
/-- A genuine shared-root sector sees its two actual opposite-colour
ports and the actual selected three-edge central path. Fine physical
path realizations yield the exact general exterior by continuity. -/
theorem selected_sixRingPhysical_cross_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (i : Fin 7) (hi : sixRingFullActive i) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈sixRingPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (sixRingPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (sixRingPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hdiag : ∀ i,0 ≤ T i i)
    (hskew : star (T 1 0)= -T 0 1) :
    (rootAny_loadedSixRingPhysicalD p i θ W r t).det.re*(1+rootAny_loadedSixRingPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedSixRingPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedSixRingPhysicalS p i (fun _ _=>0) W' r' t+
          (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
            -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply arbitrary_opposite_load_of_path_comparison _ _ _ _ _ T hdiag hskew
  intro q x d e φ hq hx hd he
  have hp0 := rootAny_loadedSixRingPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedSixRingPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_sixRingPhysical_reindexed_sector_compare p i hi hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedSixRingPhysicalCrossCenterEquiv i hi)
    (pairPathRetainedMatrix q x d e φ) (pairPathRetained_valid q x d e φ hd he).1
    (pairPathRetained_valid q x d e φ hd he).2.1
    (selected_sixRingPhysical_cross_physical_support p i hi q x d e φ hd he)
  rw [pairPathRetained_phaseFree q x d e φ hq.le hx] at H
  have hi0 : (rootAny_loadedSixRingPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedSixRingPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalGlobalVertexEquivV2CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndRosterSplitV164TerminalOriginV1889677e37cFullNextOriginV1 d0900bf9860966701ea3857482c889c230fb8491; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators
abbrev rootAny_SixRingPhysicalAllInterior {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) :=
  Σ i : Fin 7, rootAny_sixRingPhysicalInterior p i


def rootAny_sixRingPhysicalGlobalPhysicalVertex {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (u : rootAny_SixRingPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 6)) : Vertex :=
  Sum.elim (fun v=>v.2.val) (sixRingVertex a b) u


lemma rootAny_sixRingPhysicalGlobalPhysicalVertex_mem {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (u : rootAny_SixRingPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 6)) :
    rootAny_sixRingPhysicalGlobalPhysicalVertex p u∈verts H := by
  rcases u with u|u
  · exact (rootAny_sector_vertex_cover_general p _).mpr
      ⟨u.1,((rootAny_sixRingPhysicalInterior_iff p u.1 u.2.val).mp u.2.property).1⟩
  · obtain ⟨j,hj,hroot⟩ := sixRingPhysical_global_other_root a b 0 u
    exact (rootAny_sector_vertex_cover_general p _).mpr
      ⟨j,(rootAny_sixRingPhysical_global_vertex_sector_iff p j u).mpr hroot⟩


def rootAny_sixRingPhysicalGlobalMap {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (u : rootAny_SixRingPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 6)) : verts H :=
  ⟨rootAny_sixRingPhysicalGlobalPhysicalVertex p u,rootAny_sixRingPhysicalGlobalPhysicalVertex_mem p u⟩


theorem rootAny_sixRingPhysicalGlobalMap_bijective {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) : Function.Bijective (rootAny_sixRingPhysicalGlobalMap p) := by
  classical
  constructor
  · intro u v h
    have H := congrArg Subtype.val h
    change rootAny_sixRingPhysicalGlobalPhysicalVertex p u=rootAny_sixRingPhysicalGlobalPhysicalVertex p v at H
    rcases u with u|u <;> rcases v with v|v
    · obtain ⟨i,u⟩ := u
      obtain ⟨j,v⟩ := v
      change u.val=v.val at H
      obtain ⟨hi,hnot⟩ := (rootAny_sixRingPhysicalInterior_iff p i u.val).mp u.property
      obtain ⟨hj,_⟩ := (rootAny_sixRingPhysicalInterior_iff p j v.val).mp v.property
      have e : i=j := rootAny_sixRingPhysical_sector_interior_unique p u.val hnot i j hi (H.symm ▸ hj)
      subst j
      have e' : u=v := Subtype.ext H
      subst v
      rfl
    · exact False.elim (((rootAny_sixRingPhysicalInterior_iff p u.1 u.2.val).mp u.2.property).2 v H)
    · exact False.elim (((rootAny_sixRingPhysicalInterior_iff p v.1 v.2.val).mp v.2.property).2 u H.symm)
    · exact congrArg Sum.inr ((sixRingVertex_injective a b) H)
  · intro w
    by_cases h : ∃ k : Fin 6 ⊕ Fin 6,w.val=sixRingVertex a b k
    · obtain ⟨k,hk⟩ := h
      exact ⟨.inr k,Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (rootAny_sector_vertex_cover_general p w.val).mp w.property
      have hn (k : Fin 6 ⊕ Fin 6) : w.val≠sixRingVertex a b k := fun he=>h ⟨k,he⟩
      let wi : rootAny_sixRingPhysicalInterior p i := ⟨w.val,(rootAny_sixRingPhysicalInterior_iff p i w.val).mpr ⟨hi,hn⟩⟩
      exact ⟨.inl ⟨i,wi⟩,Subtype.ext rfl⟩


noncomputable def rootAny_sixRingPhysicalGlobalEquiv {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) :
    rootAny_SixRingPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 6) ≃ verts H :=
  Equiv.ofBijective (rootAny_sixRingPhysicalGlobalMap p) (rootAny_sixRingPhysicalGlobalMap_bijective p)




end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalGlobalBlockDataV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepRosterSplitV1eeUniqueOriginV1e7062a3080EdgeOriginV1 5cfca9bae60b30c11e836a649c35cb57404966c5; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix

noncomputable def rootAny_sixRingPhysicalGlobalShift {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix ((rootAny_SixRingPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 6))) ((rootAny_SixRingPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 6))) ℂ :=
  physicalShift H θ (rootAny_sixRingPhysicalGlobalPhysicalVertex p) t


noncomputable def rootAny_sixRingPhysicalGlobalB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 7,rootAny_sixRingPhysicalInterior p i) (Fin 6 ⊕ Fin 6) ℂ := fun u v=>
      rootAny_sixRingPhysicalGlobalShift p θ t (.inl u) (.inr v)


noncomputable def rootAny_sixRingPhysicalGlobalC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 6 ⊕ Fin 6) (Σ i : Fin 7,rootAny_sixRingPhysicalInterior p i) ℂ := fun u v=>
      rootAny_sixRingPhysicalGlobalShift p θ t (.inr u) (.inl v)


lemma rootAny_sixRingPhysicalGlobalB_terminal_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (θ : Vertex → Vertex → ℝ)
    (u : rootAny_sixRingPhysicalInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_sixRingPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (sixRingFullEnds i k))=rootAny_sixRingPhysicalB p i θ t u k := by
  classical
  rw [rootAny_sixRingPhysical_B_entry]
  simp [rootAny_sixRingPhysicalGlobalB,rootAny_sixRingPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_sixRingPhysicalGlobalPhysicalVertex,
    sixRingVertex,rootAny_sixRingPhysical_internal_edge_iff p i u]


lemma rootAny_sixRingPhysicalGlobalC_terminal_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : rootAny_sixRingPhysicalInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_sixRingPhysicalGlobalC p θ t (.inl (sixRingFullEnds i k)) ⟨i,u⟩=rootAny_sixRingPhysicalC p i θ t k u := by
  classical
  rw [rootAny_sixRingPhysical_C_entry _ _ _ hθ]
  have h : IsEdge H (sixRingPort a b (sixRingFullEnds i k)) u.val ↔
      IsEdge (p.part i) (sixRingPort a b (sixRingFullEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((rootAny_sixRingPhysical_internal_edge_iff p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((rootAny_sixRingPhysical_internal_edge_iff p i u _).mpr (physical_edge_symm he))⟩
  simp [rootAny_sixRingPhysicalGlobalC,rootAny_sixRingPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_sixRingPhysicalGlobalPhysicalVertex,sixRingVertex,h]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalGlobalBlockCouplingV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IRosterSplitV100UniqueOriginV1a85dc827b8EdgeOriginV1 eae57d1a52d09ef32aabe79af8f3a7ee56569b98; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix

theorem rootAny_sixRingPhysicalGlobalB_rowBlock {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (rootAny_sixRingPhysicalGlobalB p θ t) i=sixRingPhysicalExtendB i (rootAny_sixRingPhysicalB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h0 : k=sixRingFullEnds i 0
    · subst k
      change rootAny_sixRingPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (sixRingFullEnds i 0))=_
      rw [rootAny_sixRingPhysicalGlobalB_terminal_entry]
      simp [sixRingPhysicalExtendB]
    · by_cases h1 : k=sixRingFullEnds i 1
      · subst k
        change rootAny_sixRingPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (sixRingFullEnds i 1))=_
        rw [rootAny_sixRingPhysicalGlobalB_terminal_entry]
        simp [sixRingPhysicalExtendB,h0]
      · have hk : k∉Finset.univ.image (sixRingFullEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno : ¬IsEdge H u.val (sixRingPort a b k) :=
          fun h=>rootAny_sixRingPhysical_internal_port_missing p i k hk u (physical_edge_symm h)
        simp [rowBlock,sixRingPhysicalExtendB,rootAny_sixRingPhysicalGlobalB,rootAny_sixRingPhysicalGlobalShift,physicalShift,physicalAdj,
          rootAny_sixRingPhysicalGlobalPhysicalVertex,sixRingVertex,hno,h0,h1]
  · have hno : ¬IsEdge H u.val (sixRingCenter a b k) :=
      fun h=>rootAny_sixRingPhysical_internal_center_noedge p i u k (physical_edge_symm h)
    simp [rowBlock,sixRingPhysicalExtendB,rootAny_sixRingPhysicalGlobalB,rootAny_sixRingPhysicalGlobalShift,physicalShift,physicalAdj,
      rootAny_sixRingPhysicalGlobalPhysicalVertex,sixRingVertex,hno]


theorem rootAny_sixRingPhysicalGlobalC_colBlock {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (i : Fin 7)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (rootAny_sixRingPhysicalGlobalC p θ t) i=sixRingPhysicalExtendC i (rootAny_sixRingPhysicalC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h0 : k=sixRingFullEnds i 0
    · subst k
      change rootAny_sixRingPhysicalGlobalC p θ t (.inl (sixRingFullEnds i 0)) ⟨i,u⟩=_
      rw [rootAny_sixRingPhysicalGlobalC_terminal_entry _ _ _ hθ]
      simp [sixRingPhysicalExtendC]
    · by_cases h1 : k=sixRingFullEnds i 1
      · subst k
        change rootAny_sixRingPhysicalGlobalC p θ t (.inl (sixRingFullEnds i 1)) ⟨i,u⟩=_
        rw [rootAny_sixRingPhysicalGlobalC_terminal_entry _ _ _ hθ]
        simp [sixRingPhysicalExtendC,h0]
      · have hk : k∉Finset.univ.image (sixRingFullEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno := rootAny_sixRingPhysical_internal_port_missing p i k hk u
        simp [colBlock,sixRingPhysicalExtendC,rootAny_sixRingPhysicalGlobalC,rootAny_sixRingPhysicalGlobalShift,physicalShift,physicalAdj,
          rootAny_sixRingPhysicalGlobalPhysicalVertex,sixRingVertex,hno,h0,h1]
  · have hno := rootAny_sixRingPhysical_internal_center_noedge p i u k
    simp [colBlock,sixRingPhysicalExtendC,rootAny_sixRingPhysicalGlobalC,rootAny_sixRingPhysicalGlobalShift,physicalShift,physicalAdj,
      rootAny_sixRingPhysicalGlobalPhysicalVertex,sixRingVertex,hno]




end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalGlobalBlockMatrixActualOriginV2 fb40b5b2f8d2d88de04653826d9f5afd1f248a07; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix

/-- Exact full original retained block, including every physical
mixed-colour edge. Only the seven external interior blocks are eliminated. -/
theorem rootAny_loadedSixRingPhysicalGlobal_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : ∀ k,unloadedAt W r (sixRingCenter a b k))
    (hport : ∀ k,unloadedAt W r (sixRingPort a b k)) (t : ℝ) :
    loadedShift H θ W r (rootAny_sixRingPhysicalGlobalPhysicalVertex p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>rootAny_loadedSixRingPhysicalD p i θ W r t))
        (rootAny_sixRingPhysicalGlobalB p θ t) (rootAny_sixRingPhysicalGlobalC p θ t) (physicalShift H θ (sixRingVertex a b) t) := by
  classical
  have hcore (k : Fin 6 ⊕ Fin 6) : unloadedAt W r (rootAny_sixRingPhysicalGlobalPhysicalVertex p (.inr k)) := by
    rcases k with k|k
    · exact hport k
    · exact hc k
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,rootAny_loadedSixRingPhysicalD,
        loadedShift_as_weighted,loadedShift_as_weighted]
      simp only [WeightedDet.weightedPhaseMatrix,rootAny_sixRingPhysicalGlobalPhysicalVertex]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 7,rootAny_sixRingPhysicalInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh,rootAny_sixRingPhysical_internal_edge_iff p i u v.val]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 7=>rootAny_loadedSixRingPhysicalD p k θ W r t) u v h,loadedShift_as_weighted]
      have he : ¬IsEdge H u.val v.val := rootAny_sixRingPhysical_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 7,rootAny_sixRingPhysicalInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,rootAny_sixRingPhysicalGlobalPhysicalVertex,he,hh]
  · rw [loaded_unloaded_col H θ W r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    by_cases h : IsEdge H (sixRingVertex a b u) (sixRingVertex a b v) <;>
      simp [physicalShift,physicalAdj,rootAny_sixRingPhysicalGlobalPhysicalVertex,Matrix.one_apply,h]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalGlobalSchurActualBlockDiagonalOriginV2 67c8ccbf071d8781d27b64feaaa102da0627e65e; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior

theorem rootAny_loadedSixRingPhysicalGlobalSchur_sum {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    rootAny_sixRingPhysicalGlobalC p θ t*(Matrix.blockDiagonal' (fun i=>rootAny_loadedSixRingPhysicalD p i θ W r t))⁻¹*rootAny_sixRingPhysicalGlobalB p θ t =
      -((∑ i : Fin 7,sixRingPhysicalLiftSector i (rootAny_loadedSixRingPhysicalS p i θ W r t)) : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℂ) := by
  classical
  have hD (i : Fin 7) : IsUnit (rootAny_loadedSixRingPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedSixRingPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootAny_sixRingPhysicalGlobalC_colBlock p i θ hθ t,rootAny_sixRingPhysicalGlobalB_rowBlock p i θ t,sixRingPhysicalExtend_sector_mul]
  rw [←sixRingPhysicalLiftSector_neg,rootAny_loadedSixRingPhysicalS_eq]
  congr 1
  simp [Matrix.neg_mul]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalFullRetainedFactorActualSchurOriginV2 8fbec2937fb085d05b4062e452e3c423776073b3; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior

theorem rootAny_loaded_sixRingPhysical_full_det_factorization {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u)
    (hc : ∀ k,unloadedAt W r (sixRingCenter a b k))
    (hport : ∀ k,unloadedAt W r (sixRingPort a b k)) (t : ℝ) :
    (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).det =
      (∏ i : Fin 7,(rootAny_loadedSixRingPhysicalD p i θ W r t).det)*
        (sixRingPhysicalLoadRetained H a b θ t (fun i=>rootAny_loadedSixRingPhysicalS p i θ W r t)).det := by
  classical
  have hg' : (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).submatrix
      (rootAny_sixRingPhysicalGlobalEquiv p) (rootAny_sixRingPhysicalGlobalEquiv p)=loadedShift H θ W r (rootAny_sixRingPhysicalGlobalPhysicalVertex p) t := by
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    have hh : (rootAny_sixRingPhysicalGlobalEquiv p u).val=rootAny_sixRingPhysicalGlobalPhysicalVertex p u := rfl
    have hh' : (rootAny_sixRingPhysicalGlobalEquiv p v).val=rootAny_sixRingPhysicalGlobalPhysicalVertex p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh',(rootAny_sixRingPhysicalGlobalEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (rootAny_sixRingPhysicalGlobalEquiv p),hg',
    rootAny_loadedSixRingPhysicalGlobal_fromBlocks p θ hθ W r hc hport t]
  have hD (i : Fin 7) : IsUnit (rootAny_loadedSixRingPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedSixRingPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),det_dependent_block_diagonal,
    rootAny_loadedSixRingPhysicalGlobalSchur_sum p θ hθ W hW r hr t,sub_neg_eq_add,sixRingPhysicalLoadRetained]



end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalProtectionV3CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1BridgeSplitV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectRosterSplitV135TerminalOriginV1bffb4028c0 c2109923a8abe09527d822d2d9e5f230f5b8fc32; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

/-- All twelve selected physical vertices are safe for actual external
weighted loading inside any of the seven genuine smaller sectors. -/
theorem sixRingPhysical_sector_protected_safe {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (sixRingCluster a b))
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (i : Fin 7) (k : Fin 6 ⊕ Fin 6) :
    awayFromCores (p.part i) (sixRingVertex a b k) := by
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hnot (v : Vertex) (hv : v∈sixRingCluster a b) : ¬cellsOf v⊆p.part i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact sixRingPhysical_sector_selected_center_not_full p i j
  have H := closed_cluster_stars_away H (p.part i) (sixRingCluster a b) hC hsub hnot
  have center_safe (j : Fin 6) :
      awayFromCores (p.part i) (sixRingCenter a b j) ∧
        ∀ l,awayFromCores (p.part i) (terminal (sixRingCenter a b j).1
          (sixRingCenter a b j).2.1 (sixRingCenter a b j).2.2 l) := by
    have hj : sixRingCenter a b j∈sixRingCluster a b :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    generalize he : sixRingCenter a b j=v at hj ⊢
    obtain ⟨x,y,s⟩ := v
    exact H x y s hj
  rcases k with k|k
  · obtain ⟨j,hj⟩ := sixRing_port_is_terminal a b k
    change awayFromCores (p.part i) (sixRingPort a b k)
    rw [hj]
    exact (center_safe k).2 j
  · exact (center_safe k).1

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSelectedPairSectorSignFromGoodV1 761b73f3833f3297328f51c7cff28c647c2c43db; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior

/-- A same-colour Schur correction must have the zero-phase negative
real cross entry if even the rank-one load cancelling its cross entry
cannot improve the determinant over the positive real rank-one load.
This is the sign extraction needed from a strong zero-flux sector
comparison, independent of the number of interior cores in that sector. -/
theorem same_port_sign_from_cancelling_load (z : ℂ)
    (h : Complex.normSq (z+(‖z‖:ℂ))≤0) :
    z=-(‖z‖:ℂ) := by
  have h0 : Complex.normSq (z+(‖z‖:ℂ))=0 :=
    le_antisymm h (Complex.normSq_nonneg _)
  have he : z+(‖z‖:ℂ)=0 := Complex.normSq_eq_zero.mp h0
  calc
    z = (z+(‖z‖:ℂ))-(‖z‖:ℂ) := by ring
    _ = _ := by rw [he,zero_sub]

/-- For opposite colours, a three-edge chain has negative imaginary
cross load at zero phase. If alignment with the actual complex entry
cannot improve the determinant, the entry is already negative
imaginary. No assumptions on its argument are needed. -/
theorem opposite_port_sign_from_aligned_load (z : ℂ)
    (h : Complex.normSq (z+z)≤Complex.normSq (z-Complex.I*(‖z‖:ℂ))) :
    z= -Complex.I*(‖z‖:ℂ) := by
  let c := ‖z‖
  have hc : c^2=z.re*z.re+z.im*z.im := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq]
  change Complex.normSq (z+z)≤Complex.normSq (z-Complex.I*(c:ℂ)) at h
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,mul_zero,
    sub_zero,zero_add,add_zero] at h
  have hs : z.re^2+(z.im+c)^2≤0 := by nlinarith only [hc,h]
  have hx : z.re^2=0 := le_antisymm (by linarith only [hs,sq_nonneg (z.im+c)]) (sq_nonneg _)
  have hy : (z.im+c)^2=0 := le_antisymm (by linarith only [hs,sq_nonneg z.re]) (sq_nonneg _)
  have hx' : z.re=0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hx)
  have hy' : z.im+c=0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hy)
  apply Complex.ext
  · simp [hx']
  · simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,zero_add]
    change z.im= -0 * 0 + -1 * c
    linarith only [hy']

end Astra2.BenzenoidOneInterior

end
/- Exact own role source BenzenoidTwoAdjacentCrossInvariantsV2CurrentCommonCoreV1PhysicalRepairV1PurePolarV1 1e8343f3672d9ac3db84bac05f539dfdbc5d7954; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- Opposite-colour effective two-terminal Schur correction has real
nonnegative diagonal and skew-Hermitian off-diagonal; its determinant is
the plus-sign principal invariant. -/
theorem cross_two_det_formula (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det = (((S 0 0).re*(S 1 1).re+‖S 0 1‖^2:ℝ):ℂ) := by
  have H10 : S 1 0= -star (S 0 1) := by
    calc
      _ = star (star (S 1 0)) := by simp
      _ = _ := by rw [hskew,star_neg]
  rw [Matrix.det_fin_two,H10,mul_neg,sub_neg_eq_add,Complex.star_def,Complex.mul_conj,
    real_of_complex_nonneg _ (hdiag 0),real_of_complex_nonneg _ (hdiag 1),Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma cross_two_det_nonneg (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    0≤S.det := by
  rw [cross_two_det_formula S hdiag hskew]
  exact_mod_cast add_nonneg
    (mul_nonneg (RCLike.nonneg_iff.mp (hdiag 0)).1 (RCLike.nonneg_iff.mp (hdiag 1)).1)
    (sq_nonneg ‖S 0 1‖)

lemma cross_two_det_re (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det.re=(S 0 0).re*(S 1 1).re+‖S 0 1‖^2 := by
  rw [cross_two_det_formula S hdiag hskew,Complex.ofReal_re]

/-- Each of the four ordinary physical determinant norms and the genuine
    directed arc coefficient norm is exactly its scalar sector invariant.
    Thus their separate bounds give the five comparisons used by gluing. -/
theorem cross_invariant_comparison_from_norms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D' : Matrix ι ι ℂ) (B B' : Matrix ι (Fin 2) ℂ) (C C' : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) (hD' : IsUnit D') (hpos : 0≤D.det) (hpos' : 0≤D'.det)
    (hS : ∀ i,0≤(-C*D⁻¹*B) i i) (hS' : ∀ i,0≤(-C'*D'⁻¹*B') i i)
    (hskew : star ((-C*D⁻¹*B) 1 0) = -(-C*D⁻¹*B) 0 1)
    (hskew' : star ((-C'*D'⁻¹*B') 1 0) = -(-C'*D'⁻¹*B') 0 1)
    (h0 : ‖D.det‖≤‖D'.det‖)
    (h1 : ∀ k : Fin 2,
      ‖(Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1=>k))
        (C.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' (B'.submatrix id (fun _ : Fin 1=>k))
        (C'.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖)
    (h2 : ‖(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖)
    (h3 : ‖(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖) :
    CrossInvLE (dataOf D.det.re (-C*D⁻¹*B)) (dataOf D'.det.re (-C'*D'⁻¹*B')) := by
  rw [complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h0
  have h1' (k : Fin 2) := h1 k
  have hone (k : Fin 2) : D.det.re*((-C*D⁻¹*B) k k).re ≤
      D'.det.re*((-C'*D'⁻¹*B') k k).re := by
    have hh := h1' k
    rw [one_terminal_det _ _ _ hD,one_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ (hS k),
      complex_norm_eq_re_of_nonneg _ (hS' k)] at hh
    exact hh
  have htwo : D.det.re*(((-C*D⁻¹*B) 0 0).re*((-C*D⁻¹*B) 1 1).re+‖(-C*D⁻¹*B) 0 1‖^2) ≤
      D'.det.re*(((-C'*D'⁻¹*B') 0 0).re*((-C'*D'⁻¹*B') 1 1).re+‖(-C'*D'⁻¹*B') 0 1‖^2) := by
    rw [two_terminal_det _ _ _ hD,two_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ (cross_two_det_nonneg _ hS hskew),
      complex_norm_eq_re_of_nonneg _ (cross_two_det_nonneg _ hS' hskew'),cross_two_det_re _ hS hskew,cross_two_det_re _ hS' hskew'] at h2
    exact h2
  rw [interface_det_norm _ _ _ hD,interface_det_norm _ _ _ hD',
    complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h3
  exact ⟨h0,hone 0,hone 1,htwo,h3⟩


end Astra2.BenzenoidTwoAdjacent

end
/- Exact own role source BenzenoidSelectedPairZeroShapeOfLoadCompareV1CurrentCommonCoreV1GeometryOnlyV1PhysicalRepairV1EraseRepairV1PhaseRepairV1SignRepairV1CoulsonSplitV2SpectrumSplitV1IndepSpectrumV1PurePolarV1PureSectorsV2 89909e6133ea4d3f36100af6ac3d6564c92d5095; mathematical declarations retained. -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior
open scoped Matrix ComplexOrder

/-- Detected by the actual cancelled cross coupling, a zero-phase
same-colour physical sector must have its negative real cross sign.
This uses the comparison with the same weights on both sides. -/
theorem same_shape_of_self_load_compare (D : ℝ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (hcomp : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      D*(1+S+T).det.re ≤ D*(1+S+alignedSamePort T).det.re) :
    SameShape S (dataOf D S) 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,-1]
  let T := Jᴴ*S*J
  have hT : T.PosSemidef := hS.conjTranspose_mul_mul_same J
  have hT' : T=!![S 0 0,-S 0 1;-S 1 0,S 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T,J,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.diagonal_apply]
  obtain ⟨Q,h1,h2,hTQ,hdata,hdet⟩ := align_same_port_similarity T hT.isHermitian
  have hA : (alignedSamePort T).PosSemidef := by
    rw [hTQ]
    simpa using hT.conjTranspose_mul_mul_same Qᴴ
  have H := le_of_mul_le_mul_left (hcomp T hT) hD
  rw [psd_two_det_re _ ((Matrix.PosSemidef.one.add hS).add hT),
    psd_two_det_re _ ((Matrix.PosSemidef.one.add hS).add hA)] at H
  have Hn : ‖S 0 1+(‖S 0 1‖:ℂ)‖^2 ≤ 0 := by
    simp [hT',alignedSamePort,Matrix.one_apply,Matrix.add_apply] at H
    simp [H]
  have hz : S 0 1= -(‖S 0 1‖:ℂ) :=
    same_port_sign_from_cancelling_load _ (by rwa [Complex.normSq_eq_norm_sq])
  apply same_shape_zero D S hS
  rw [hz]
  exact neg_nonpos.mpr (by exact_mod_cast norm_nonneg (S 0 1))

/-- The opposite-colour comparison is tested with the background
sector itself as the outside load. The maximal cross magnitude
forces the actual zero-phase imaginary direction. -/
theorem cross_shape_of_self_load_compare (D : ℝ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : ∀ i,0 ≤ S i i) (hskew : star (S 1 0)= -S 0 1)
    (hcomp :
      D*(1+S+S).det.re ≤ D*(1+S+
        (!![S 0 0,-Complex.I*(‖S 0 1‖:ℂ);
          -Complex.I*(‖S 0 1‖:ℂ),S 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re) :
    CrossShape S (dataOf D S) 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![S 0 0,-Complex.I*(‖S 0 1‖:ℂ);
      -Complex.I*(‖S 0 1‖:ℂ),S 1 1]
  have hdiag (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : ∀ i,0 ≤ T i i) :
      ∀ i,0 ≤ (1+S+T) i i := by
    intro i
    simp only [Matrix.add_apply,Matrix.one_apply_eq]
    exact add_nonneg (add_nonneg zero_le_one (hs i)) (hT i)
  have hcross (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : star (T 1 0)= -T 0 1) :
      star ((1+S+T) 1 0)= -(1+S+T) 0 1 := by
    simp [Matrix.add_apply,hskew,hT,star_add,Matrix.one_apply] <;> ring
  have hAd : ∀ i,0 ≤ A i i := by
    intro i
    fin_cases i
    · simpa [A] using hs 0
    · simpa [A] using hs 1
  have hAk : star (A 1 0)= -A 0 1 := by
    simp [A,star_mul,star_neg,Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
  have H := le_of_mul_le_mul_left hcomp hD
  change (1+S+S).det.re ≤ (1+S+A).det.re at H
  rw [cross_two_det_re _ (hdiag S hs) (hcross S hskew),
    cross_two_det_re _ (hdiag A hAd) (hcross A hAk)] at H
  have Hn : Complex.normSq (S 0 1+S 0 1) ≤ 
      Complex.normSq (S 0 1-Complex.I*(‖S 0 1‖:ℂ)) := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    simpa [A,Matrix.add_apply,Matrix.one_apply,sub_eq_add_neg,neg_mul] using H
  have hz := opposite_port_sign_from_aligned_load (S 0 1) Hn
  exact cross_shape_zero D S hs hskew ⟨‖S 0 1‖,norm_nonneg _,hz⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidSixRingPhysicalWeightedJoinConditionalActualGaugeBinderV2 62555ea757ce795f168c96502515dbe6ac5e45c5; mathematical declarations retained. -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidSeparated Astra2.BenzenoidFourAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators
theorem good_loaded_selected_sixRingPhysical_join_conditional {H : Finset Cell}
    (hAlign : sixRingPhysicalScalarAlignClaim) (a b : ℤ)
    (hC : closedFullCluster H (sixRingCluster a b))
    (p : RootedSectorPartitionAny (sixRingAllRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i))
    (hgood : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hfull (k : Fin 6) : cellsOf (sixRingCenter a b k)⊆H :=
    sixRing_center_full hC k
  have protect (A : Vertex→Vertex→ℝ) (R : Vertex→ℝ) (h : coreProtected H A R) :
      (∀ k,unloadedAt A R (sixRingCenter a b k)) ∧
        ∀ k,unloadedAt A R (sixRingPort a b k) := by
    constructor
    · intro k
      have hk := hfull k
      generalize he : sixRingCenter a b k=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).1
    · intro k
      obtain ⟨j,hj⟩ := sixRing_port_is_terminal a b k
      rw [hj]
      have hk := hfull k
      generalize he : sixRingCenter a b k=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).2 j
  obtain ⟨hc,hm⟩ := protect W r hp
  obtain ⟨hc',hm'⟩ := protect W' r' hp'
  have hsub (i : Fin 7) : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hsafe (i : Fin 7) (u : Vertex) (hu' : u∈sixRingPhysicalGlobalSet a b) :
      awayFromCores (p.part i) u := by
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hu'
    exact sixRingPhysical_sector_protected_safe hC p i k
  let ψ := sixRingTreePhase a b θ
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hψ := pairGauge_antisymm θ (sixRingTreePotential a b θ) hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hgC := sixRingTreePhase_path_zero a b θ hθ
  have hgP := sixRingTreePhase_port_zero a b θ hθ
  have hr' (u : Vertex) : 1≤r' u := (hr u).trans (hrle u)
  have hn' (u v : Vertex) : 0≤W' u v := (hn u v).trans (hle u v)
  have hpos (φ : Vertex→Vertex→ℝ) (hφ : ∀ u v,φ v u= -φ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1≤R u) :
      0<(loadedShift H φ A R (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H φ A Subtype.val) _
      (fun z=>zero_lt_one.trans_le (hR z.val)) (fun u : verts H=>u.val.2.2) false
      (loadedAdj_hermitian H φ hφ A hA Subtype.val)
      (loadedAdj_same_color H φ A Subtype.val) t
  rw [←loadedShift_pairGauge_det H θ W r (sixRingTreePotential a b θ) Subtype.val t]
  change ‖(loadedShift H ψ W r Subtype.val t).det‖≤‖(loadedShift H θ₀ W' r' Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ W hW r hr).le,
    complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀ W' hW' r' hr').le,
    rootAny_loaded_sixRingPhysical_full_det_factorization p ψ hψ W hW r hr hc hm t,
    rootAny_loaded_sixRingPhysical_full_det_factorization p θ₀ hθ₀ W' hW' r' hr' hc' hm' t]
  let S (i : Fin 7) := rootAny_loadedSixRingPhysicalS p i ψ W r t
  let S' (i : Fin 7) := rootAny_loadedSixRingPhysicalS p i θ₀ W' r' t
  let e (i : Fin 7) := (rootAny_loadedSixRingPhysicalD p i ψ W r t).det.re
  let e' (i : Fin 7) := (rootAny_loadedSixRingPhysicalD p i θ₀ W' r' t).det.re
  let col (i : Fin 7) (j : Fin 2) := (sixRingVertex a b (sixRingPhysicalSectorRetainedEquiv i (.inl j))).2.2
  have hcol (i : Fin 7) : col i 0≠col i 1 := sixRingPhysical_all_port_colors a b i
  have he (i : Fin 7) : 0<e i :=
    (RCLike.pos_iff.mp (rootAny_loadedSixRingPhysicalD_pos p i ψ hψ W hW r hr t)).1
  have he' (i : Fin 7) : 0<e' i :=
    (RCLike.pos_iff.mp (rootAny_loadedSixRingPhysicalD_pos p i θ₀ hθ₀ W' hW' r' hr' t)).1
  have hdata (i : Fin 7) := sixRingPhysical_sector_real_data p hpart ψ hψ W hW r hr t i
  have hdata' (i : Fin 7) := sixRingPhysical_sector_real_data p hpart θ₀ hθ₀ W' hW' r' hr' t i
  have hS (i : Fin 7) : AnyPhysicalLoadValid (col i) (S i) := (hdata i).1
  have hS' (i : Fin 7) : AnyPhysicalLoadValid (col i) (S' i) := (hdata' i).1
  have hzero : sixRingPhysicalSectorShapes S' (fun i=>dataOf (e' i) (S' i)) 0 := by
    intro i
    by_cases hi:i=0
    · subst i
      simpa [sixRingPhysicalSectorShapes] using (sixRing_empty_data p (hpart 0) θ₀ W' r' t).2
    · simp only [hi,if_false]
      obtain ⟨hdiag,hskew⟩ := anyPhysicalLoad_cross_skew (col i) _ (hS' i) (hcol i)
      apply cross_shape_of_self_load_compare (e' i) (he' i) (S' i) hdiag hskew
      exact selected_sixRingPhysical_cross_load_compare p i hi (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
        (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl)
        (protected_restrict (hsub i) W' r' hp') (protected_restrict (hsub i) W' r' hp') hm' hm' t ht (S' i) hdiag hskew
  have hmid (i : Fin 7) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : AnyPhysicalLoadValid (col i) T) :
      e i*(1+S i+T).det.re≤e' i*(1+S' i+anyRetainedAlignedOutside (sixRingPhysicalKind i) T).det.re := by
    by_cases hi:i=0
    · subst i
      obtain ⟨he0,hS0⟩:=sixRing_empty_data p (hpart 0) ψ W r t
      obtain ⟨he1,hS1⟩:=sixRing_empty_data p (hpart 0) θ₀ W' r' t
      have hE : e 0=1 := by simp [e,he0]
      have hE' : e' 0=1 := by simp [e',he1]
      have H0 : S 0=0 := hS0
      have H1 : S' 0=0 := hS1
      obtain ⟨hdiag,hskew⟩:=anyPhysicalLoad_cross_skew (col 0) T hT (hcol 0)
      obtain ⟨Q,hq1,hq2,hTQ,hdat,hvalid,hdet⟩:=align_opposite_port_similarity T hskew
      have H := congrArg Complex.re (hdet (0 : Matrix (Fin 2) (Fin 2) ℂ))
      simpa [hE,hE',H0,H1,anyRetainedAlignedOutside,sixRingPhysicalKind] using H.symm.le
    · obtain ⟨hdiag,hskew⟩:=anyPhysicalLoad_cross_skew (col i) _ hT (hcol i)
      simpa [anyRetainedAlignedOutside,sixRingPhysicalKind,hi,alignedOppositePort] using selected_sixRingPhysical_cross_load_compare p i hi
        (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
        (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hdiag hskew
  have H := sixRingPhysical_compare_all_loaded_conditional hAlign hC ψ hψ hgC hgP t ht e e' S S' hS hS'
    (fun i=>(he i).le) (fun i=>(he' i).le) (fun i=>(hdata' i).2) hzero hmid
  have hprod (ϕ : Vertex→Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1≤R u) :
      ∏ i : Fin 7,(rootAny_loadedSixRingPhysicalD p i ϕ A R t).det =
        ((∏ i : Fin 7,(rootAny_loadedSixRingPhysicalD p i ϕ A R t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (rootAny_loadedSixRingPhysicalD_pos p i ϕ hϕ A hA R hR t).le
  rw [hprod ψ hψ W hW r hr,hprod θ₀ hθ₀ W' hW' r' hr']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end
/- Exact own role source BenzenoidOriginalSevenSectorRingWeightedJoinDirectLiteralScalarTransportV2 6b29edd41a8c427bb56c1061a018d447cca15449; mathematical declarations retained. -/
section
namespace Astra2.ClosedSixRingPhysicalLocalPartitionJoinCompact
open Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
/-- The actual weighted determinant comparison of the seven original
sectors, assuming the literal partition and the independent compact
scalar premise. Uses no closed-ring existential partition theorem. -/
theorem actual_original_ring_weighted_sector_join_H2 : H2 := by
  rw [exact_compact_literal_equiv]
  dsimp only [Astra2.ClosedSixRingPhysicalLocalPartitionJoin.H2]
  intro scalar H hb a b hC p hroot hcover hdisj hcross hB hG
  have hC' : closedFullCluster H (sixRingCluster a b) := by
    rw [sixRingCluster_literal]
    exact hC
  have hAlign:sixRingPhysicalScalarAlignClaim := by
    intro v φ hn hl hc
    have E (ψ:Fin 7→ℝ) :
        (Astra2.ClosedSixRingPhysicalWeightedSplit.blockMatrix v ψ).det =
        (Astra2.ClosedSixRingOrbit.ringMatrix v ψ).det := by
      calc
        _ = (Astra2.ClosedSixRingSchurLiteral.M12 v ψ).det :=
          Astra2.ClosedSixRingPhysicalWeightedSplit.blockMatrix_det_eq v ψ
        _ = _ := congrArg Matrix.det
          (show Astra2.ClosedSixRingSchurLiteral.M12 v ψ =
              Astra2.ClosedSixRingOrbit.ringMatrix v ψ from
            Astra2.ClosedSixRingCompactIndependent.compactMatrix_original v ψ)
    rw [←E φ,←E 0]
    exact scalar v φ hn (by simpa [Astra2.ClosedSixRingOrbit.lower] using hl)
      (by simpa [Astra2.ClosedSixRingOrbit.cap,Astra2.ClosedSixRingOrbit.unbounded] using hc)
  let P:RootedSectorPartitionAny (sixRingAllRoot a b) H:=⟨p,hroot,hcover,hdisj,hcross⟩
  change Astra2.ClosedSixRingPhysicalWeightedSplit.good H
  rw [Astra2.ClosedSixRingPhysicalWeightedSplit.good_eq]
  apply good_loaded_selected_sixRingPhysical_join_conditional hAlign a b hC' P hB
  intro i
  rw [←Astra2.ClosedSixRingPhysicalWeightedSplit.good_eq]
  exact hG i
end Astra2.ClosedSixRingPhysicalLocalPartitionJoinCompact
end


theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  exact Astra2.ClosedSixRingPhysicalLocalPartitionJoinCompact.actual_original_ring_weighted_sector_join_H2
