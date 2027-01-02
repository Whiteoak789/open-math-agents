import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib
/-! The original nonring six-centre complement has one of eight canonical occupied tree shapes after a true lattice automorphism preserving both exact energies and hereditary scope. Credit: original problem and merged reduction authors, including @damred. -/

/- Exact original private source BenzenoidOriginalGeometryDefinitionsPureV1 49a2bcaa4c7bfa1ae0919d2006bd79b034aae3ef. -/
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

/- Exact original private source BenzenoidOriginalPhysicalDefinitionsNarrowV3 204337b03e65280243383d0dbe5989a34ddfdb53. -/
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

/- Exact original private source BenzenoidOriginalClosedSixRingPhysicalLiteralInterfaceV1 ea42f274f8feb3febdd9e801ba68da6edd194f88. -/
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

/- Exact original private source BenzenoidOriginalSixCenterNonringCanonicalLiteralCompactInterfaceV1 e5a4ea7195b65103e2532ae7917d52fb678b312f. -/
namespace Astra2.OriginalSixCenterCanonicalLiteralCompact
open Astra2.BenzenoidPhysicalModelNarrow

def H1 : Prop :=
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
  let S (i:Fin 12):Finset V :=
    match i.val with
    | 0=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true)}
    | 1=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,0,true)}
    | 5=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,false),(1,1,true)}
    | 6=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,0,true)}
    | 7=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,1,true)}
    | 8=>{(0,0,false),(0,1,false),(0,1,true),(0,2,true),(1,1,false),(1,1,true)}
    | 10=>{(0,0,false),(0,1,false),(0,1,true),(1,1,false),(1,1,true),(1,2,true)}
    | 11=>{(0,1,false),(0,1,true),(0,2,true),(1,0,false),(1,1,false),(1,1,true)}
    | _=>∅
  ∀ H:Finset (ℤ×ℤ),IsBenzenoid H→E H→¬P H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→
    ∃ (K:Finset (ℤ×ℤ))(i:Fin 12)(η:V→V→ℝ),
      IsBenzenoid K ∧ E K ∧ i∈([0,1,5,6,7,8,10,11]:List (Fin 12)) ∧ C K (S i) ∧
      (∀ u v,η v u= -η u v) ∧
      traceAbs (hamiltonian K η)=traceAbs (hamiltonian H θ) ∧
      traceAbs (hamiltonian K fun _ _=>0)=traceAbs (hamiltonian H fun _ _=>0)

def H2 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H:Finset (ℤ×ℤ)) (u:V):Prop:=cellsOf u⊆H
  let Q (u v:V):Prop:=u≠v ∧ 2 ≤ (cellsOf u∩cellsOf v).card
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop:=(∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z→z∉K→(cellsOf a∩cellsOf z).card ≤ 1
  let E (H:Finset (ℤ×ℤ)):Prop:=∀ f:Fin 6→V,Function.Injective f→(∀ i,F H (f i))→
    (∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧Q (f i) (f j))→C H (Finset.univ.image f)
  let S (i:Fin 12):Finset V :=
    match i.val with
    | 0=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true)}
    | 1=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,0,true)}
    | 5=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,false),(1,1,true)}
    | 6=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,0,true)}
    | 7=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,1,true)}
    | 8=>{(0,0,false),(0,1,false),(0,1,true),(0,2,true),(1,1,false),(1,1,true)}
    | 10=>{(0,0,false),(0,1,false),(0,1,true),(1,1,false),(1,1,true),(1,2,true)}
    | 11=>{(0,1,false),(0,1,true),(0,2,true),(1,0,false),(1,1,false),(1,1,true)}
    | _=>∅
  ∀ K:Finset (ℤ×ℤ),IsBenzenoid K→E K→∀ i:Fin 12,
    i∈([0,1,5,6,7,8,10,11]:List (Fin 12))→C K (S i)→
    ∀ η:V→V→ℝ,(∀ u v,η v u= -η u v)→
      traceAbs (hamiltonian K η)≤traceAbs (hamiltonian K fun _ _=>0)

end Astra2.OriginalSixCenterCanonicalLiteralCompact

/- Exact original private source BenzenoidOneInteriorFillBaseGeometryOnlyNarrowV2 b2a8765d70e4f98aa405c66f5b9262139eda053a. -/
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

/- Exact original private source BenzenoidOriginalTripleLatticeAutoIndependentGeometryV1 bd04aea5c80d0a7e6e3109f6205da496f6d1ca34. -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

/- Genuine original physical lattice automorphisms, with both exact
cell and physical vertex maps. -/
namespace TripleLattice

def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl

def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl

def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp <;> omega
  right_inv c := by rcases c with ⟨a, b⟩; simp <;> omega

def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega

def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp

def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp

lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto

lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega

lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega

lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega





structure Auto where
  cell : Equiv.Perm Cell
  vert : Equiv.Perm Vertex
  cells (v : Vertex) : cellsOf (vert v) = (cellsOf v).image cell
  adjacent (c d : Cell) : cellAdj (cell c) (cell d) ↔ cellAdj c d

def ident : Auto := ⟨Equiv.refl _,Equiv.refl _,by simp,by simp⟩
def swap : Auto := ⟨swapCell,swapVert,cellsOf_swap,cellAdj_swap⟩
def shear : Auto := ⟨shearCell,shearVert,cellsOf_shear,cellAdj_shear⟩
def flip : Auto := ⟨flipCell,flipVert,cellsOf_flip,cellAdj_flip⟩

def Auto.trans (e f : Auto) : Auto where
  cell := e.cell.trans f.cell
  vert := e.vert.trans f.vert
  cells v := by
    change cellsOf (f.vert (e.vert v)) = (cellsOf v).image (f.cell ∘ e.cell)
    rw [f.cells,e.cells,Finset.image_image]
  adjacent c d := by
    change cellAdj (f.cell (e.cell c)) (f.cell (e.cell d)) ↔ cellAdj c d
    rw [f.adjacent,e.adjacent]

lemma Auto.mem_image_iff (e : Auto) (H : Finset Cell) (c : Cell) :
    e.cell c ∈ H.image e.cell ↔ c∈H := by
  simp [Finset.mem_image,e.cell.injective.eq_iff]

lemma Auto.vert_mem_image_iff (e : Auto) (C : Finset Vertex) (v : Vertex) :
    e.vert v ∈ C.image e.vert ↔ v∈C := by
  simp [Finset.mem_image,e.vert.injective.eq_iff]

lemma Auto.full_iff (e : Auto) (H : Finset Cell) (v : Vertex) :
    cellsOf (e.vert v)⊆H.image e.cell ↔ cellsOf v⊆H := by
  rw [e.cells]
  constructor
  · intro h c hc
    exact (e.mem_image_iff H c).mp (h (Finset.mem_image_of_mem _ hc))
  · intro h c hc
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem _ (h hd)

lemma Auto.inter_card (e : Auto) (u v : Vertex) :
    (cellsOf (e.vert u)∩cellsOf (e.vert v)).card=(cellsOf u∩cellsOf v).card := by
  rw [e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective,Finset.card_image_of_injective _ e.cell.injective]

lemma Auto.lace_iff (e : Auto) (u v : Vertex) :
    lace (e.vert u) (e.vert v) ↔ lace u v := by
  simp only [lace,e.vert.injective.ne_iff,e.inter_card]

lemma Auto.edge_iff (e : Auto) (H : Finset Cell) (u v : Vertex) :
    IsEdge (H.image e.cell) (e.vert u) (e.vert v) ↔ IsEdge H u v := by
  unfold IsEdge
  rw [e.inter_card,e.vert.injective.ne_iff,e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective]
  constructor
  · rintro ⟨hne,hcard,c,hc,hH⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨hne,hcard,d,hd,(e.mem_image_iff H d).mp hH⟩
  · rintro ⟨hne,hcard,c,hc,hH⟩
    exact ⟨hne,hcard,e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hH⟩

lemma Auto.verts_iff (e : Auto) (H : Finset Cell) (u : Vertex) :
    e.vert u∈verts (H.image e.cell) ↔ u∈verts H := by
  rw [vert_iff,vert_iff,e.cells]
  constructor
  · rintro ⟨c,hc,hu⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨d,hd,(e.mem_image_iff (cellsOf u) d).mp hu⟩
  · rintro ⟨c,hc,hu⟩
    exact ⟨e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hu⟩

end TripleLattice
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact original private source BenzenoidOriginalSixCenterRootedFiniteCoreV1FixGrowV1 327ca9a57b81561848cdb1c0974de2d99c3a300d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow

abbrev V := ℤ×ℤ×Bool
def neighbors (v:V):Finset V := let d:ℤ:=if v.2.2 then -1 else 1; {(v.1,v.2.1,!v.2.2),(v.1+d,v.2.1,!v.2.2),(v.1,v.2.1+d,!v.2.2)}
def growOne (S:Finset V):Finset (Finset V) :=
  S.biUnion fun u=>(neighbors u \ S).image fun v=>insert v S
def grow (S:Finset (Finset V)):Finset (Finset V) := S.biUnion growOne
def rooted (s:Bool):ℕ→Finset (Finset V)
  | 0=>{{(0,0,s)}}
  | n+1=>grow (rooted s n)
def swapV (v:V):V := (v.2.1,v.1,v.2.2)
def shearV (v:V):V := if v.2.2 then (-v.1-v.2.1,v.2.1,true) else (-1-v.1-v.2.1,v.2.1,false)
def flipV (v:V):V := (-v.1,-v.2.1,!v.2.2)
def shiftV (a b:ℤ)(v:V):V := (v.1+a,v.2.1+b,v.2.2)
def symV (k:Fin 12)(v:V):V :=
  match k.val with
  | 0=>v
  | 1=>swapV (v)
  | 2=>shearV (v)
  | 3=>flipV (v)
  | 4=>shearV (swapV (v))
  | 5=>flipV (swapV (v))
  | 6=>swapV (shearV (v))
  | 7=>flipV (shearV (v))
  | 8=>swapV (shearV (swapV (v)))
  | 9=>flipV (shearV (swapV (v)))
  | 10=>flipV (swapV (shearV (v)))
  | 11=>flipV (swapV (shearV (swapV (v))))
  | _=>v

def rep (i:Fin 12):Finset V :=
  match i.val with
  | 0=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true)}
  | 1=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,0,true)}
  | 2=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,false),(1,0,true)}
  | 3=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,false),(1,1,true)}
  | 4=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true),(1,1,true)}
  | 5=>{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,false),(1,1,true)}
  | 6=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,0,true)}
  | 7=>{(0,0,false),(0,1,false),(0,1,true),(0,2,false),(0,2,true),(1,1,true)}
  | 8=>{(0,0,false),(0,1,false),(0,1,true),(0,2,true),(1,1,false),(1,1,true)}
  | 9=>{(0,0,false),(0,1,false),(0,1,true),(1,0,false),(1,0,true),(1,1,true)}
  | 10=>{(0,0,false),(0,1,false),(0,1,true),(1,1,false),(1,1,true),(1,2,true)}
  | 11=>{(0,1,false),(0,1,true),(0,2,true),(1,0,false),(1,1,false),(1,1,true)}
  | _=>∅
structure Witness where
  source : Finset V
  shape : Fin 12
  symmetry : Fin 12
  dx : ℤ
  dy : ℤ
  deriving DecidableEq
def valid (w:Witness):Prop :=
  w.source.image (symV w.symmetry)=(rep w.shape).image (shiftV w.dx w.dy)
instance (w:Witness):Decidable (valid w) := by unfold valid; infer_instance

lemma grow_union (S T:Finset (Finset V)):grow (S∪T)=grow S∪grow T := by
  ext W
  constructor
  · intro h
    obtain ⟨U,hU,hW⟩ := Finset.mem_biUnion.mp h
    rcases Finset.mem_union.mp hU with hs|ht
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨U,hs,hW⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨U,ht,hW⟩))
  · intro h
    rcases Finset.mem_union.mp h with hs|ht
    · obtain ⟨U,hU,hW⟩:=Finset.mem_biUnion.mp hs
      exact Finset.mem_biUnion.mpr ⟨U,Finset.mem_union.mpr (Or.inl hU),hW⟩
    · obtain ⟨U,hU,hW⟩:=Finset.mem_biUnion.mp ht
      exact Finset.mem_biUnion.mpr ⟨U,Finset.mem_union.mpr (Or.inr hU),hW⟩
theorem witnessed_of_cover {S P : Finset (Finset V)} {L:List Witness}
    (h:S⊆P) (hc:P⊆L.toFinset.image Witness.source)
    (hv:∀ w∈L,valid w) : ∀ W∈S,∃ w:Witness,w.source=W∧valid w := by
  intro W hm
  obtain ⟨w,hw,E⟩:=Finset.mem_image.mp (hc (h hm))
  exact ⟨w,E,hv w (List.mem_toFinset.mp hw)⟩

end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterReuseActualTripleLatticeClosedTransportV1 e8c5aa3d7253d038c00bda7e4a81364e5e268b1f. -/
namespace Astra2.OriginalSixCenterRooted.AutoPure
open Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open scoped SimpleGraph BigOperators
abbrev Cell := ℤ×ℤ
abbrev Vertex := V
abbrev Auto := Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice.Auto
def transCell (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.1 + dx, c.2 + dy)
  invFun c := (c.1 - dx, c.2 - dy)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

def transVert (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.1 + dx, v.2.1 + dy, v.2.2)
  invFun v := (v.1 - dx, v.2.1 - dy, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; simp
  right_inv v := by rcases v with ⟨a, b, s⟩; simp

lemma cellsOf_trans (dx dy : ℤ) (u : ℤ × ℤ × Bool) :
    cellsOf (transVert dx dy u) = (cellsOf u).image (transCell dx dy) := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, transVert, transCell] <;> omega


lemma cellAdj_trans (a b:ℤ)(c d:Cell):cellAdj (transCell a b c) (transCell a b d)↔cellAdj c d := by
  rcases c with ⟨x,y⟩
  rcases d with ⟨z,w⟩
  simp only [cellAdj,transCell,Equiv.coe_fn_mk,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk_sub_mk,Prod.mk.injEq]
  omega
def translation (a b:ℤ):Auto := ⟨transCell a b,transVert a b,cellsOf_trans a b,cellAdj_trans a b⟩

def symAuto (k:Fin 12):Auto :=
  match k.val with
  | 0=>ident
  | 1=>(ident.trans swap)
  | 2=>(ident.trans shear)
  | 3=>(ident.trans flip)
  | 4=>((ident.trans swap).trans shear)
  | 5=>((ident.trans swap).trans flip)
  | 6=>((ident.trans shear).trans swap)
  | 7=>((ident.trans shear).trans flip)
  | 8=>(((ident.trans swap).trans shear).trans swap)
  | 9=>(((ident.trans swap).trans shear).trans flip)
  | 10=>(((ident.trans shear).trans swap).trans flip)
  | 11=>((((ident.trans swap).trans shear).trans swap).trans flip)
  | _=>ident
lemma symAuto_vert (k:Fin 12)(v:Vertex): (symAuto k).vert v=symV k v := by
  fin_cases k <;> rfl
lemma translation_vert (a b:ℤ)(v:Vertex): (translation a b).vert v=shiftV a b v := rfl

def closedSet (H:Finset Cell)(C:Finset Vertex):Prop := (∀ a∈C,cellsOf a⊆H)∧∀ a∈C,∀ z:Vertex,cellsOf z⊆H→z∉C→(cellsOf a∩cellsOf z).card ≤ 1
theorem closedSet_image (e : Auto) (H : Finset Cell) (C : Finset Vertex)
    (hC : closedSet H C) :
    closedSet (H.image e.cell) (C.image e.vert) := by
  constructor
  · intro v hv
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    exact (e.full_iff H u).mpr (hC.1 u hu)
  · intro v hv w hw hnot
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨z,rfl⟩:=e.vert.surjective w
    rw [e.inter_card]
    exact hC.2 u hu z ((e.full_iff H z).mp hw) (fun hz=>hnot (Finset.mem_image_of_mem _ hz))



end Astra2.OriginalSixCenterRooted.AutoPure

/- Exact original private source BenzenoidOriginalSixCenterRootedThreeForcedExtraCentersV1FixGrowV1 6f2edc73dad3040e937a9b9724960241f38e671d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem forced_extra_2 : ((0,1,false):V)∈rep 2 ∧ ((1,1,true):V)∉rep 2 ∧ ((1,1,true):V)∈neighbors (0,1,false) ∧ cellsOf (1,1,true)⊆(rep 2).biUnion cellsOf := by decide +kernel
theorem forced_extra_3 : ((0,0,false):V)∈rep 3 ∧ ((1,0,true):V)∉rep 3 ∧ ((1,0,true):V)∈neighbors (0,0,false) ∧ cellsOf (1,0,true)⊆(rep 3).biUnion cellsOf := by decide +kernel
theorem forced_extra_4 : ((1,0,true):V)∈rep 4 ∧ ((1,0,false):V)∉rep 4 ∧ ((1,0,false):V)∈neighbors (1,0,true) ∧ cellsOf (1,0,false)⊆(rep 4).biUnion cellsOf := by decide +kernel

end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedNeighborTransportV1FixGrowV1 58c12c832164b2f3efc85595221958b730ef67d6. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

/-- Two distinct original full-center vertices sharing at least two
cells are exactly neighbors in the genuine honeycomb geometry. -/
theorem original_adjacent_mem_neighbors {u v:V}
    (h:u≠v ∧ 2 ≤ (cellsOf u∩cellsOf v).card):v∈neighbors u := by
  obtain ⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp (by omega : 1<(cellsOf u∩cellsOf v).card)
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  rcases u with ⟨a,b,s⟩
  rcases v with ⟨c,d,t⟩
  obtain ⟨hne,_⟩:=h
  cases s <;> cases t <;> simp [cellsOf,neighbors,Prod.mk.injEq] at hx hy hxy hne ⊢ <;> omega

theorem mem_neighbors_lace {u v:V}(h:v∈neighbors u):lace u v := by
  rcases u with ⟨a,b,s⟩
  cases s
  · apply (lace_down a b v).mpr
    simpa [neighbors,or_comm,or_left_comm,or_assoc] using h
  · apply (lace_up a b v).mpr
    simpa [neighbors,sub_eq_add_neg,or_comm,or_left_comm,or_assoc] using h

lemma shiftV_injective (a b:ℤ):Function.Injective (shiftV a b) := by
  rintro ⟨x,y,s⟩ ⟨u,v,t⟩ h
  simpa [shiftV,Prod.mk.injEq] using h
lemma shiftV_add (a b c d:ℤ)(v:V):shiftV c d (shiftV a b v)=shiftV (a+c) (b+d) v := by
  rcases v with ⟨x,y,s⟩
  simp [shiftV,add_assoc]
lemma shiftV_back (a b:ℤ)(v:V):shiftV a b (shiftV (-a) (-b) v)=v := by
  rcases v with ⟨x,y,s⟩
  simp [shiftV]
lemma shift_neigh (a b:ℤ){u v:V}(h:v∈neighbors u):shiftV a b v∈neighbors (shiftV a b u) := by
  rcases u with ⟨x,y,s⟩
  rcases v with ⟨z,w,t⟩
  cases s <;> cases t <;> simp [neighbors,shiftV,Prod.mk.injEq] at h ⊢ <;> omega

def linA (k:Fin 12)(a b:ℤ):ℤ := (symV k (a,b,true)).1-(symV k (0,0,true)).1
def linB (k:Fin 12)(a b:ℤ):ℤ := (symV k (a,b,true)).2.1-(symV k (0,0,true)).2.1
lemma sym_shift (k:Fin 12)(a b:ℤ)(v:V):
    symV k (shiftV a b v)=shiftV (linA k a b) (linB k a b) (symV k v) := by
  rcases v with ⟨x,y,s⟩
  fin_cases k <;> cases s <;>
    simp [symV,shiftV,linA,linB,swapV,shearV,flipV,Prod.mk.injEq] <;> omega
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterClosedFeasibleNativeV4 99889f4e446da4e58b7e4c652168a2b8f9003335. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow AutoPure
open Astra2.BenzenoidOneInterior.Geometry.FluxHex (lace)

lemma impossible_closed_of_forced {H:Finset (ℤ×ℤ)}{C:Finset V}{u z:V}
    (h:closedSet H C)(hu:u∈C)(hz:z∉C)(hn:z∈neighbors u)
    (hf:cellsOf z⊆C.biUnion cellsOf):False := by
  have full:cellsOf z⊆H := by
    intro c hc
    obtain ⟨v,hv,hcv⟩:=Finset.mem_biUnion.mp (hf hc)
    exact h.1 v hv hcv
  have K:=h.2 u hu z full hz
  have L:(cellsOf u∩cellsOf z).card=2:=(mem_neighbors_lace hn).2
  omega

theorem closed_native_feasible (H:Finset (ℤ×ℤ))(i:Fin 12)(h:closedSet H (rep i)):
    i∈([0,1,5,6,7,8,9,10,11]:List (Fin 12)) := by
  fin_cases i
  all_goals first
    | decide
    | exact (impossible_closed_of_forced h forced_extra_2.1 forced_extra_2.2.1 forced_extra_2.2.2.1 forced_extra_2.2.2.2).elim
    | exact (impossible_closed_of_forced h forced_extra_3.1 forced_extra_3.2.1 forced_extra_3.2.2.1 forced_extra_3.2.2.2).elim
    | exact (impossible_closed_of_forced h forced_extra_4.1 forced_extra_4.2.1 forced_extra_4.2.2.1 forced_extra_4.2.2.2).elim
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPrefixGrowthV3ExplicitValV1 9a02fcefc114e485f1da6e89bf13f5c5c559968c. -/
namespace Astra2.OriginalSixCenterRooted

def orderedPrefix (f:Fin 6 → V)(n:ℕ):Finset V := (Finset.univ.filter fun i:Fin 6=>i.val ≤ n).image f
lemma prefix_zero (f:Fin 6 → V):orderedPrefix f 0={f 0} := by
  ext x
  simp only [orderedPrefix,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have e:i=0 := Fin.ext (by omega)
    rw [e]
  · intro hx
    exact ⟨0,by simp,hx.symm⟩
lemma prefix_succ (f:Fin 6 → V)(n:ℕ)(hn:n<5):
    orderedPrefix f (n+1)=insert (f ⟨n+1,by omega⟩) (orderedPrefix f n) := by
  ext x
  simp only [orderedPrefix,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h:i.val ≤ n
    · exact Or.inr ⟨i,h,rfl⟩
    · have E:i=(⟨n+1,by omega⟩:Fin 6):=Fin.ext (by change i.val=n+1; omega)
      exact Or.inl (congrArg f E)
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨⟨n+1,by omega⟩,le_rfl,rfl⟩
    · exact ⟨i,by omega,rfl⟩
lemma prefix_last (f:Fin 6 → V):orderedPrefix f 5=Finset.univ.image f := by
  ext x
  simp only [orderedPrefix,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,by omega,rfl⟩

theorem rooted_prefix_of_order (f:Fin 6 → V)(hf:Function.Injective f)(s:Bool)
    (h0:f 0=(0,0,s))(hg:∀ j:Fin 6,0<j.val → ∃ i:Fin 6,i.val<j.val∧f j∈neighbors (f i)):
    ∀ n:ℕ,n ≤ 5 → orderedPrefix f n∈rooted s n := by
  intro n
  induction n with
  | zero=>intro _;rw [prefix_zero,h0];exact Finset.mem_singleton_self _
  | succ n ih=>
    intro hn
    have hn0:n<5:=by omega
    let j:Fin 6:=⟨n+1,by omega⟩
    obtain ⟨i,hi,he⟩:=hg j (by simp [j])
    have pi:f i∈orderedPrefix f n := by
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [j] at hi;omega⟩,rfl⟩
    have pj:f j∉orderedPrefix f n := by
      intro h
      obtain ⟨k,hk,hkj⟩:=Finset.mem_image.mp h
      have hk':k.val ≤ n := (Finset.mem_filter.mp hk).2
      have E:k=j:=hf hkj
      subst k
      dsimp [j] at hk'
      omega
    change orderedPrefix f (n+1)∈grow (rooted s n)
    rw [prefix_succ f n hn0]
    apply Finset.mem_biUnion.mpr
    refine ⟨orderedPrefix f n,ih (by omega),?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨f i,pi,?_⟩
    exact Finset.mem_image.mpr ⟨f j,Finset.mem_sdiff.mpr ⟨he,pj⟩,rfl⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedFullOrderGenericMembershipV1 2534f99cc25214c7fa87a55b543015ea90957cf6. -/
namespace Astra2.OriginalSixCenterRooted

/-- Transport the final ordered-prefix membership without reducing the
six-level finite growing set in dependent membership elaboration. -/
theorem ordered_full_mem_rooted (f:Fin 6→V)(hf:Function.Injective f)(s:Bool)
    (h0:f 0=(0,0,s))(hg:∀ j:Fin 6,0<j.val → ∃ i:Fin 6,i.val<j.val∧f j∈neighbors (f i)) :
    Finset.univ.image f ∈ rooted s 5 := by
  have H : orderedPrefix f 5∈rooted s 5 := rooted_prefix_of_order f hf s h0 hg 5 (Nat.le_refl 5)
  have E:(orderedPrefix f 5∈rooted s 5)=(Finset.univ.image f∈rooted s 5) :=
    congrArg (fun T:Finset V=>T∈rooted s 5) (prefix_last f)
  exact Eq.mp E H

theorem ordered_full_witness_from_classification (f:Fin 6→V)(hf:Function.Injective f)(s:Bool)
    (h0:f 0=(0,0,s))(hg:∀ j:Fin 6,0<j.val → ∃ i:Fin 6,i.val<j.val∧f j∈neighbors (f i))
    (hclass:∀ S∈rooted s 5,∃ w:Witness,w.source=S∧valid w) :
    ∃ w:Witness,w.source=Finset.univ.image f∧valid w :=
  hclass (Finset.univ.image f) (ordered_full_mem_rooted f hf s h0 hg)
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT0DataV1FixGrowV1 395a53bfc61c11e774562eb9a2a24ac5a6ec8e9d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT0:Finset (Finset V) := {{(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(0,0,true)},{(-2,0,false),(-2,1,true),(-1,0,false),(-1,0,true),(0,0,true)},{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,true)},{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},{(-2,0,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,0,true)},{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,true)},{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true)}}
def bookT0:List Witness := [⟨{(-3,0,false),(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(0,0,true)},0,6,0,0⟩,
  ⟨{(-3,1,false),(-2,0,false),(-2,1,true),(-1,0,false),(-1,0,true),(0,0,true)},5,6,0,0⟩,
  ⟨{(-3,1,false),(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,0,true)},5,2,0,0⟩,
  ⟨{(-3,2,false),(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,true)},0,2,0,0⟩,
  ⟨{(-2,-1,false),(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(0,0,true)},6,10,0,-2⟩,
  ⟨{(-2,0,false),(-2,0,true),(-2,1,true),(-1,0,false),(-1,0,true),(0,0,true)},1,1,0,-2⟩,
  ⟨{(-2,0,false),(-2,0,true),(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,true)},7,5,0,0⟩,
  ⟨{(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},1,6,0,0⟩,
  ⟨{(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},6,5,0,0⟩,
  ⟨{(-2,0,false),(-2,0,true),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},0,1,0,-2⟩,
  ⟨{(-2,0,false),(-2,1,false),(-2,1,true),(-1,0,false),(-1,0,true),(0,0,true)},3,6,0,0⟩,
  ⟨{(-2,0,false),(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,0,true)},3,2,0,0⟩,
  ⟨{(-2,0,false),(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},2,2,0,0⟩,
  ⟨{(-2,0,false),(-2,1,true),(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,true)},8,7,-1,-1⟩,
  ⟨{(-2,0,false),(-2,1,true),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},4,6,0,0⟩,
  ⟨{(-2,0,false),(-2,1,true),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},10,2,0,-1⟩,
  ⟨{(-2,0,false),(-2,1,true),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},6,1,0,-2⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,true)},8,5,0,0⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},11,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},4,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,true),(0,0,true)},2,7,-1,0⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},1,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},8,1,0,-2⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},8,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},7,1,0,-2⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},3,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true)},1,5,0,0⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,true)},5,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true)},6,6,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,true)},0,6,0,-1⟩,
  ⟨{(-2,1,false),(-2,1,true),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,true)},1,4,0,-2⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},4,2,0,0⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true)},8,10,-1,-1⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true)},6,4,0,-2⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true)},10,6,0,-1⟩,
  ⟨{(-2,1,false),(-2,2,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,true)},6,7,0,-2⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},1,2,0,0⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true)},7,7,0,-2⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true)},0,4,0,-2⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true)},6,9,0,0⟩,
  ⟨{(-2,1,false),(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},8,4,0,-2⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},11,1,0,-2⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},7,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},8,6,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},8,9,0,0⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},1,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},4,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true),(0,1,true)},2,7,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT1CombinedExactV1FixGrowV1 8000ba2b41e2be9777025ae84460c3f8fb925127. -/

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT1DataV1FixGrowV1 078a4fc62d8b4508db708aec760a76a3d0d2cb96. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT1:Finset (Finset V) := {{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true)},{(-2,1,false),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true)},{(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,true)},{(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,true),(0,0,true)},{(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)}}
def bookT1:List Witness := [⟨{(-2,-1,false),(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,true)},10,1,-1,-2⟩,
  ⟨{(-2,-1,false),(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,true)},6,6,-1,0⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,true)},8,5,0,0⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},11,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},4,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,true),(0,0,true)},2,7,-1,0⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},1,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},3,7,-1,0⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true)},6,4,0,-2⟩,
  ⟨{(-2,1,false),(-2,1,true),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true)},10,6,0,-1⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true)},0,4,0,-2⟩,
  ⟨{(-2,1,false),(-2,2,true),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true)},6,9,0,0⟩,
  ⟨{(-2,1,false),(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},8,4,0,-2⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},7,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},8,6,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},1,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},4,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},6,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},1,9,0,0⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},0,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},3,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},5,6,0,-1⟩,
  ⟨{(-1,-2,false),(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,true)},6,8,-1,0⟩,
  ⟨{(-1,-2,false),(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,true)},10,0,-1,-2⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,true)},1,8,-1,0⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true)},3,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,-1,true),(0,0,true)},4,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true)},5,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true)},3,1,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},4,1,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},8,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},5,1,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,6,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},7,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},2,4,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,true),(0,0,true)},4,8,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},8,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-2,false),(0,-1,true),(0,0,true)},3,9,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},9,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true)},4,5,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,true)},3,2,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,true),(0,0,false),(0,0,true)},3,5,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true)},10,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,true)},6,10,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},3,4,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},4,11,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},4,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},2,2,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},2,9,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},3,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},4,6,-1,0⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT1ExactCoverV1FixGrowV1 7e47283a4b92d139b368a5b80c6544c765741cfc. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT1:grow pageT1⊆bookT1.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT1ExactWitnessV1FixGrowV1 2aca5a1d1aca0ebe2316a61e1ac3f42aa0a448bc. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT1:∀ w∈bookT1,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT1TransportV1FixGrowV1 a6a7d55d3ac16d999694857f74f13ba6467aac26. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT1:∀ S∈grow pageT1,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT1 validT1
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT2CombinedExactV1FixGrowV1 2861779f88a23b3198c18938de50afee09c22ecd. -/

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT2DataV1FixGrowV1 d1d91fd09cf5369c8025c14152669c5bc0f7ceea. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT2:Finset (Finset V) := {{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},{(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true)},{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,true)},{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true)}}
def bookT2:List Witness := [⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},8,1,0,-2⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},8,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},7,1,0,-2⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},3,10,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true)},1,5,0,0⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,true)},5,2,0,-1⟩,
  ⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true)},6,6,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},11,1,0,-2⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},7,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},8,6,0,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},8,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},5,1,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,-1,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,6,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true)},7,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true)},2,4,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true)},8,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true)},9,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true)},4,5,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,true)},3,2,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true)},10,0,-1,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},4,11,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},4,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},2,2,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},2,9,-1,0⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},3,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},4,6,-1,0⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},7,3,0,0⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},1,11,0,-1⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},8,9,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},11,2,0,-2⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},6,11,0,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},8,1,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},10,1,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},8,2,0,-2⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},7,1,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},1,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},8,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},2,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true),(0,1,true)},4,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(0,0,false),(0,0,true),(0,1,true)},3,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},4,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},11,0,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},1,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},4,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},1,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},3,11,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},2,3,0,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},4,2,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},8,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true)},8,10,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},7,5,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true)},6,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true)},10,6,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},5,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},1,6,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT2ExactCoverV1FixGrowV1 c61b15b5212a83c8f3228cebed2969cbc56bd9ad. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT2:grow pageT2⊆bookT2.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT2ExactWitnessV1FixGrowV1 5d70372150187abd48fc4e31fba69e17ea6ad311. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT2:∀ w∈bookT2,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT2TransportV1FixGrowV1 052bb339ae5431748b6fc9eebd7d08c08e2c7e8d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT2:∀ S∈grow pageT2,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT2 validT2
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT3CombinedExactV1FixGrowV1 15b5b191228849cfdcd023fafe67af0b4e10b64f. -/

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT3DataV1FixGrowV1 d7c8f2958e5fee92dec3bb04fd6808cdfd06ca3e. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT3:Finset (Finset V) := {{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,true)},{(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},{(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true),(0,1,true)},{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,true)},{(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)}}
def bookT3:List Witness := [⟨{(-2,0,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,true)},0,6,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},8,9,0,0⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},1,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},4,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true),(0,1,true)},2,7,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},6,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},1,9,0,0⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},0,2,0,-1⟩,
  ⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},3,7,0,-1⟩,
  ⟨{(-2,2,false),(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},10,4,-1,-2⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,true)},6,10,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},3,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true)},1,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true)},8,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true)},2,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(-1,1,true),(0,0,true),(0,1,true)},4,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,false),(0,0,false),(0,0,true),(0,1,true)},3,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},4,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},11,0,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},1,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},4,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},1,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},7,5,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},1,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},6,5,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},0,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,false),(-1,2,true),(0,0,true)},6,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,-1,false),(0,0,true)},5,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,false),(0,0,true)},3,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(-1,2,true),(0,0,true),(0,1,true)},4,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true)},10,8,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true)},4,9,0,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true),(0,1,true)},3,9,0,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,true)},6,7,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},9,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},3,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,true),(0,1,false),(0,1,true)},3,5,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},3,4,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},4,11,0,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},4,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},2,2,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},5,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},8,11,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,2,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},2,9,0,0⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true)},7,7,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},8,7,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true)},0,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true)},6,9,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},3,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},4,6,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT3ExactCoverV1FixGrowV1 f83ed09103cb3e508750d414853c309eb90eae96. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT3:grow pageT3⊆bookT3.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT3ExactWitnessV1FixGrowV1 568695bd72fd159dc901eedf522acba78f00ad9b. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT3:∀ w∈bookT3,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT3TransportV1FixGrowV1 6ae43a2ddf43228b8de044919a9327daf9d73677. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT3:∀ S∈grow pageT3,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT3 validT3
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT4CombinedExactV1FixGrowV1 adfd3d780e047b125aaf0469cecd989605ad31e6. -/

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT4DataV1FixGrowV1 da09f767a3bb2d55a240fcc0f4eaf789f4b6ef8a. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT4:Finset (Finset V) := {{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true)},{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true)},{(-1,0,false),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true)},{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)}}
def bookT4:List Witness := [⟨{(-2,1,false),(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},5,6,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},4,11,0,-1⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},4,3,0,0⟩,
  ⟨{(-1,-1,false),(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},2,2,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},1,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},3,11,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},2,3,0,0⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},4,2,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},8,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true)},8,10,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},7,5,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true)},6,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true)},10,6,-1,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},5,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,true)},3,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},4,11,0,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},4,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true)},5,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},8,11,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,2,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},2,9,0,0⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true)},7,7,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(1,0,true)},8,7,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true)},0,4,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true)},6,9,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},3,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},4,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},10,2,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},6,1,0,-1⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},6,3,0,0⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},1,3,0,0⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},10,4,0,-1⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},8,4,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},7,3,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},11,1,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},8,5,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},7,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},8,6,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},1,11,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},8,9,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},11,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true)},1,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true)},4,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},4,10,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true),(1,0,true)},2,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},1,10,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},6,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},1,9,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},0,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},3,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)},5,6,-1,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},6,11,0,0⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},8,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},10,1,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT4ExactCoverV1FixGrowV1 ac663991ec2f11c46f4188fdc695455ef25e8938. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT4:grow pageT4⊆bookT4.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT4ExactWitnessV1FixGrowV1 4e0a0f516e0f30e5e3723c3410d313bdd0abb7dd. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT4:∀ w∈bookT4,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT4TransportV1FixGrowV1 bdcd3fb6dc8ad0db38d6fbb2700fdcb6ac82f3ed. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT4:∀ S∈grow pageT4,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT4 validT4
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT5CombinedExactV1FixGrowV1 876d1dbca5ad40eab4f811278ddb09ba5814afeb. -/

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT5DataV1FixGrowV1 90d1c69cc0041733379c21704712121b51a45860. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT5:Finset (Finset V) := {{(-1,0,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},{(-1,0,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},{(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},{(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},{(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)}}
def bookT5:List Witness := [⟨{(-2,1,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},3,10,-1,0⟩,
  ⟨{(-2,2,false),(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},6,2,-1,0⟩,
  ⟨{(-1,-2,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},6,11,0,-2⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},7,3,0,0⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},1,11,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},1,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},6,5,0,-1⟩,
  ⟨{(-1,0,false),(-1,0,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},0,1,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true)},9,0,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},3,4,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},4,11,0,0⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},4,3,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},2,2,-1,0⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},4,6,0,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},10,2,-1,-1⟩,
  ⟨{(-1,0,false),(-1,1,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},6,1,0,-1⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},6,3,0,0⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},1,3,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},11,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},4,10,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},1,10,0,0⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},8,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},8,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},7,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},3,10,0,0⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true)},1,5,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,true)},5,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)},6,6,0,-2⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)},0,6,0,-2⟩,
  ⟨{(-1,1,false),(-1,1,true),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},4,4,-1,-1⟩,
  ⟨{(-1,1,false),(-1,1,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},3,11,0,0⟩,
  ⟨{(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},2,3,0,-1⟩,
  ⟨{(-1,1,false),(-1,1,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},4,2,-1,0⟩,
  ⟨{(-1,1,false),(-1,2,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true)},10,8,-1,-2⟩,
  ⟨{(-1,1,false),(-1,2,true),(0,-1,false),(0,0,false),(0,0,true),(0,1,true)},5,4,-1,-1⟩,
  ⟨{(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},8,11,0,0⟩,
  ⟨{(-1,1,false),(-1,2,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},1,2,-1,0⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},6,3,0,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},1,3,0,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},10,4,-1,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},8,4,-1,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},7,3,0,-2⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},11,1,0,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},8,5,-1,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},7,2,-1,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},8,6,0,-2⟩,
  ⟨{(0,-3,false),(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true)},0,8,0,0⟩,
  ⟨{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true)},0,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},1,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,8,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},0,8,0,-1⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-2,true)},6,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},7,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},6,8,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT5ExactCoverV1FixGrowV1 c52150647d11fc024c50fd339ac1f23bd2383914. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT5:grow pageT5⊆bookT5.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT5ExactWitnessV1FixGrowV1 0983af943488c91fc6c91c0b02d9b59d6e7b9b3a. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT5:∀ w∈bookT5,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT5TransportV1FixGrowV1 6c572df58bb7c4e18134d5ae894e4fe6e8d83607. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT5:∀ S∈grow pageT5,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT5 validT5
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT6CombinedExactV1FixGrowV1 eea9e5f5c1269580f9618f5ba9faefadc4c9b775. -/

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT6DataV1FixGrowV1 2071150f7f1499382abd945dccc81553a573fb86. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT6:Finset (Finset V) := {{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},{(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)}}
def bookT6:List Witness := [⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},8,9,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},11,2,0,-2⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},6,11,0,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},8,1,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},10,1,-1,-1⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},8,2,0,-2⟩,
  ⟨{(-1,-1,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},7,1,-1,-1⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},10,4,0,-1⟩,
  ⟨{(-1,0,false),(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},8,4,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},7,3,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},11,1,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},8,5,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},7,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},8,6,-1,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},1,11,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},8,9,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},11,2,-1,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},6,3,0,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},1,3,0,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},10,4,-1,-1⟩,
  ⟨{(-1,1,false),(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},8,4,-1,-1⟩,
  ⟨{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true)},1,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-2,true),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,true)},1,8,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true)},0,8,0,-1⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-2,true)},6,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true)},7,0,0,-2⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,true)},6,8,0,-1⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-3,false),(1,-2,true)},5,8,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-2,true)},3,8,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true)},2,4,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-2,true),(1,-1,true)},4,8,0,0⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true)},8,0,0,-2⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,false),(0,1,true)},0,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true),(1,-1,true)},1,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(0,1,true),(1,0,true)},1,8,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true)},8,8,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true)},2,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},3,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true),(1,0,true)},4,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},5,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},4,4,0,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},11,0,0,-2⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},1,4,0,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},4,1,-1,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)},1,1,-1,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},0,8,0,-2⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,-1,true)},6,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},7,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},6,8,0,-2⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-2,false),(1,-1,true)},5,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,-1,true)},3,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},2,4,-1,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true),(1,0,true)},4,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},8,0,0,-1⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT6ExactCoverV1FixGrowV1 2b9e5bacb0c89c480fc72dcda8eb5f15fce90f22. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT6:grow pageT6⊆bookT6.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT6ExactWitnessV1FixGrowV1 b57d82ce1fa68d25a9b126fb1770d6b4248c9680. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT6:∀ w∈bookT6,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT6TransportV1FixGrowV1 afdfee099232150f2386ea0acd7792ffdd23c8ed. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT6:∀ S∈grow pageT6,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT6 validT6
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT7CombinedExactV1FixGrowV1 9f8c6dd795379839bca0243f0436921a36736f31. -/

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT7DataV1FixGrowV1 cea730ec881f3942a4a0e56b690cb97335f20fab. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT7:Finset (Finset V) := {{(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true)},{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true)},{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},{(0,-1,false),(0,0,false),(0,0,true),(1,-1,true),(1,0,true)},{(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},{(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)}}
def bookT7:List Witness := [⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true)},1,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true)},4,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},4,10,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,-1,true),(1,0,true)},2,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},1,10,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},6,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},1,9,0,-1⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},0,2,0,-2⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},3,7,0,0⟩,
  ⟨{(-1,0,false),(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)},5,6,-1,-1⟩,
  ⟨{(0,-2,false),(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},3,4,0,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true)},8,8,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true)},2,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,false),(1,0,true)},3,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,-1,true),(1,0,true)},4,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,false),(0,0,true),(1,0,false),(1,0,true)},5,0,0,-1⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},4,4,0,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},11,0,0,-2⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},1,4,0,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},4,1,-1,0⟩,
  ⟨{(0,-1,false),(0,-1,true),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)},1,1,-1,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-2,false),(1,-1,true)},5,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,-1,true)},3,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},2,4,-1,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,true),(1,0,true)},4,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},8,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true)},10,8,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true)},4,9,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true),(1,0,true)},3,9,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,true)},6,7,0,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},9,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,true)},3,6,-1,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true)},4,5,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,true)},3,2,-1,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,true),(1,0,false),(1,0,true)},3,5,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)},10,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)},6,10,0,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-3,false),(1,-2,false),(1,-2,true),(1,-1,true)},5,4,0,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,false),(1,-1,true)},8,11,-1,-1⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-2,true),(1,-1,true),(2,-2,true)},1,2,0,-2⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true),(1,0,true)},2,9,0,-1⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true),(2,-2,true)},7,7,0,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true),(2,-1,true)},8,7,0,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-3,false),(2,-2,true)},0,4,0,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-2,false),(1,-1,true),(2,-2,false),(2,-2,true)},6,9,0,-2⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,false),(1,0,true)},3,3,-1,0⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true),(2,-1,true)},4,6,-1,-1⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-2,false),(2,-1,true)},10,2,-1,-2⟩,
  ⟨{(0,-1,false),(0,0,true),(1,-1,false),(1,-1,true),(2,-1,false),(2,-1,true)},6,1,-1,0⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT7ExactCoverV1FixGrowV1 566a38b9388849dc399df11a4c9c95b963eea1cd. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT7:grow pageT7⊆bookT7.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT7ExactWitnessV1FixGrowV1 0c00540e1257cac16bbeddc16293f7c0b614e525. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT7:∀ w∈bookT7,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT7TransportV1FixGrowV1 a8c1d7bc522f38b026c366c7efb01e18eedfce2d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT7:∀ S∈grow pageT7,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT7 validT7
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT8CombinedExactV1FixGrowV1 ab2ee6ffe49d23e258c209269504024f455e197a. -/

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT8DataV1FixGrowV1 0a75312c7689623b171c0988c055456345e61ae7. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
def pageT8:Finset (Finset V) := {{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},{(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},{(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},{(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},{(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true)},{(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,true)},{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)},{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)}}
def bookT8:List Witness := [⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},6,11,0,0⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},8,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},10,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},8,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},7,1,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},3,10,0,0⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true)},1,5,0,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,true)},5,2,-1,-1⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)},6,6,0,-2⟩,
  ⟨{(-1,0,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)},0,6,0,-2⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},7,3,0,-2⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},11,1,0,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},8,5,-1,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},7,2,-1,-1⟩,
  ⟨{(-1,1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},8,6,0,-2⟩,
  ⟨{(-1,2,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},6,3,0,-2⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true)},0,8,0,-2⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true)},7,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,true)},6,8,0,-2⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true)},2,4,-1,0⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true)},8,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true)},9,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true)},4,5,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,true)},3,2,-1,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true)},10,0,0,-1⟩,
  ⟨{(0,-1,false),(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,true)},6,10,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(0,2,true)},0,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,0,true)},1,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,true),(1,1,true)},1,8,0,-2⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,-1,false),(1,0,true)},8,8,0,-2⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,false),(1,0,true)},2,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,false),(1,1,true)},3,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,0,true),(1,1,true)},4,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(0,1,true),(1,1,false),(1,1,true)},5,0,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,false),(1,0,false),(1,0,true),(1,1,true)},3,1,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,-1,true),(1,0,true)},4,4,-1,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,false),(1,0,true)},11,0,0,-1⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,-1,false),(1,0,true),(2,-1,true)},1,4,-1,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true),(1,1,true)},4,1,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(0,1,true),(1,0,false),(1,0,true),(2,0,true)},1,1,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,-2,false),(1,-1,false),(1,-1,true),(1,0,true)},3,11,-1,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,false),(1,0,true)},2,3,-1,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,-1,true),(1,0,true),(2,-1,true)},4,2,-1,-1⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true),(1,1,true)},8,3,-1,-1⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true),(2,-1,true)},8,10,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,false),(1,0,true),(2,0,true)},7,5,0,-2⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-2,false),(2,-1,true)},6,4,-1,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,-1,false),(1,0,true),(2,-1,false),(2,-1,true)},10,6,-1,-2⟩,
  ⟨{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,false),(1,1,true)},5,1,0,0⟩,
  ⟨{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,true),(2,0,true)},1,6,0,-2⟩,
  ⟨{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,-1,false),(2,0,true)},6,5,0,-2⟩,
  ⟨{(0,0,false),(0,0,true),(1,0,false),(1,0,true),(2,0,false),(2,0,true)},0,1,0,0⟩]

end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT8ExactCoverV1FixGrowV1 2a79ab15c20bb8bf83ae56d808de11928dee304c. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT8:grow pageT8⊆bookT8.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT8ExactWitnessV1FixGrowV1 d6ef66f82d1ea21fb824e756487e708dc82c424d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT8:∀ w∈bookT8,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact independently planned BenzenoidOriginalSixCenterRootedPageT8TransportV1FixGrowV1 9c4ba7fecc932a00d3f432a01543ae87b3580c74. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT8:∀ S∈grow pageT8,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT8 validT8
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedRoot5TrueExactV1FixGrowV1CombinedPagesV1 7b1c416bc6af84cb08143baa4635d705edd934cd. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem root5True_eq : rooted true 4=pageT0∪pageT1∪pageT2∪pageT3∪pageT4∪pageT5∪pageT6∪pageT7∪pageT8 := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedWitnessedUnionGenericV1 5f32cdad990a69ecf03ecfc82b70763df1d531f1. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessed_union (S T:Finset (Finset V))
    (hS:∀ W∈grow S,∃ w:Witness,w.source=W∧valid w)
    (hT:∀ W∈grow T,∃ w:Witness,w.source=W∧valid w):
    ∀ W∈grow (S∪T),∃ w:Witness,w.source=W∧valid w := by
  intro W h
  rw [grow_union] at h
  rcases Finset.mem_union.mp h with h|h
  · exact hS W h
  · exact hT W h
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT0ExactCoverV1FixGrowV1 a99a36b359c5f189bca471a5d84f19465b7966f8. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem coverT0:grow pageT0⊆bookT0.toFinset.image Witness.source := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT0ExactWitnessV1FixGrowV1 1674bdfce198e80653d5331dcf3cdbaa11121fdb. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem validT0:∀ w∈bookT0,valid w := by decide +kernel
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedPageT0TransportV1FixGrowV1 ba891ef5334957d110320cde2e97329f12bae87b. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedT0:∀ S∈grow pageT0,∃ w:Witness,w.source=S∧valid w :=
  witnessed_of_cover (fun _ h=>h) coverT0 validT0
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedTrueWitnessUnionGroup1V1 8f4e16c769f216d6b048678f472a4e721e41b3ef. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedTrueGroup1:∀ W∈grow (pageT0∪pageT1∪pageT2),∃ w:Witness,w.source=W∧valid w :=
  (witnessed_union _ _ (witnessed_union _ _ witnessedT0 witnessedT1) witnessedT2)
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedTrueWitnessUnionGroup2V1 19d0e90080d6002ccda7a68ee47ada1d64c0db04. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedTrueGroup2:∀ W∈grow (pageT0∪pageT1∪pageT2∪pageT3∪pageT4∪pageT5),∃ w:Witness,w.source=W∧valid w :=
  (witnessed_union _ _ (witnessed_union _ _ (witnessed_union _ _ witnessedTrueGroup1 witnessedT3) witnessedT4) witnessedT5)
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedTrueWitnessUnionGroup3V1 5001562e992d37a1af6f7ffd23eb2cd8dbef2d4d. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem witnessedTrueGroup3:∀ W∈grow (pageT0∪pageT1∪pageT2∪pageT3∪pageT4∪pageT5∪pageT6∪pageT7∪pageT8),∃ w:Witness,w.source=W∧valid w :=
  (witnessed_union _ _ (witnessed_union _ _ (witnessed_union _ _ witnessedTrueGroup2 witnessedT6) witnessedT7) witnessedT8)
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedGenericTrueStepTransportV2 57248ff7812d001657e017a6c6fd5d84c36e2048. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
/-- Entirely abstract finite predecessor equality transport. The
membership proposition equality is explicit; no inferred dependent
rewrite motive or concrete rooted set is used in this lemma. -/
theorem witnessed_from_equal_predecessor (S P:Finset (Finset V))
    (h:S=P)
    (hP:∀ W∈grow P,∃ w:Witness,w.source=W∧valid w):
    ∀ W∈grow S,∃ w:Witness,w.source=W∧valid w := by
  intro W hW
  have E:(W∈grow S)=(W∈grow P):=congrArg (fun T:Finset (Finset V)=>W∈grow T) h
  exact hP W (Eq.mp E hW)
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedRoot6TrueClassificationWitnessGroupsV3 fd6c82f3a74de66e65341964573871aee67ee072. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
theorem root6True_classified : ∀ S∈rooted true 5,∃ w:Witness,w.source=S∧valid w := by
  change ∀ S∈grow (rooted true 4),∃ w:Witness,w.source=S∧valid w
  exact witnessed_from_equal_predecessor (rooted true 4)
    (pageT0∪pageT1∪pageT2∪pageT3∪pageT4∪pageT5∪pageT6∪pageT7∪pageT8)
    root5True_eq witnessedTrueGroup3
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedFlipTrueRootSymmetryV2 02a831c1b5bc412ea30f88065fbf0bb5240cfca9. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow
lemma flipV_involutive : Function.Involutive flipV := by
  rintro ⟨x,y,s⟩
  cases s <;> simp [flipV]
lemma flipV_neighbor {u v:V}(h:v∈neighbors u):flipV v∈neighbors (flipV u) := by
  rcases u with ⟨x,y,s⟩
  rcases v with ⟨a,b,t⟩
  cases s <;> cases t <;> simp [neighbors,flipV,Prod.mk.injEq] at h ⊢ <;> omega
def flipSym (k:Fin 12):Fin 12 :=
  match k.val with
  | 0=>3
  | 1=>5
  | 2=>7
  | 3=>0
  | 4=>9
  | 5=>1
  | 6=>10
  | 7=>2
  | 8=>11
  | 9=>4
  | 10=>6
  | 11=>8
  | _=>0
def flipDX (k:Fin 12):ℤ :=
  match k.val with
  | 0=>0
  | 1=>0
  | 2=>-1
  | 3=>0
  | 4=>-1
  | 5=>0
  | 6=>0
  | 7=>1
  | 8=>0
  | 9=>1
  | 10=>0
  | 11=>0
  | _=>0
def flipDY (k:Fin 12):ℤ :=
  match k.val with
  | 0=>0
  | 1=>0
  | 2=>0
  | 3=>0
  | 4=>0
  | 5=>0
  | 6=>-1
  | 7=>0
  | 8=>-1
  | 9=>0
  | 10=>1
  | 11=>1
  | _=>0
/-- The actual color reversal permutes the twelve genuine dihedral
classes, with a known integer translation for the affine conventions. -/
theorem sym_after_flip (k:Fin 12)(v:V):
    symV k (flipV v)=shiftV (flipDX k) (flipDY k) (symV (flipSym k) v) := by
  rcases v with ⟨x,y,s⟩
  fin_cases k <;> cases s <;>
    simp [symV,flipV,swapV,shearV,shiftV,flipSym,flipDX,flipDY,Prod.mk.injEq] <;> omega
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterRootedArbitraryTrueRootOnlyClassificationV8 d7900007e14207aa9c76d40571355583f797652d. -/
namespace Astra2.OriginalSixCenterRooted

/-- Exact classification of every actual ordered connected six-center
growth, with arbitrary original integer coordinates. The conclusion
uses the actual twelve finite dihedral classes, not an enumerated
subset of possible original physical hosts. -/
theorem ordered_six_center_classified_trueRoot (f:Fin 6 → V)(hf:Function.Injective f)
    (htrue:(f 0).2.2=true)
    (hg:∀ j:Fin 6,0<j.val → ∃ i:Fin 6,i.val<j.val∧f j∈neighbors (f i)) :
    ∃ (k i:Fin 12)(a b:ℤ),(Finset.univ.image f).image (symV k)=
      (rep i).image (shiftV a b) := by
  rcases hroot : f 0 with ⟨a,b,s⟩
  have hs:s=true := by simpa [hroot] using htrue
  subst s
  let g:Fin 6 → V := fun i=>shiftV (-a) (-b) (f i)
  have hg0:g 0=(0,0,true) := by simp [g,shiftV,hroot]
  have hgi:Function.Injective g := (shiftV_injective (-a) (-b)).comp hf
  have hgg:∀ j:Fin 6,0<j.val → ∃ i:Fin 6,i.val<j.val∧g j∈neighbors (g i) := by
    intro j hj
    obtain ⟨i,hi,h⟩:=hg j hj
    exact ⟨i,hi,shift_neigh (-a) (-b) h⟩
  have E:∃ w:Witness,w.source=Finset.univ.image g∧valid w :=
    ordered_full_witness_from_classification g hgi true hg0 hgg root6True_classified
  obtain ⟨w,hw,hv⟩:=E
  have F:Finset.univ.image f=w.source.image (shiftV a b) := by
    calc
      _ = Finset.univ.image ((shiftV a b) ∘ g) := by
        apply congrArg (fun q:Fin 6→V=>Finset.univ.image q)
        funext j
        exact (shiftV_back a b (f j)).symm
      _ = (Finset.univ.image g).image (shiftV a b) := Finset.image_image.symm
      _ = _ := congrArg (fun S:Finset V=>S.image (shiftV a b)) hw.symm
  let c:=linA w.symmetry a b
  let d:=linB w.symmetry a b
  refine ⟨w.symmetry,w.shape,w.dx+c,w.dy+d,?_⟩
  have T:(symV w.symmetry) ∘ shiftV a b =
      shiftV c d ∘ (symV w.symmetry) := by
    funext v
    exact sym_shift w.symmetry a b v
  have U:(shiftV c d) ∘ shiftV w.dx w.dy=shiftV (w.dx+c) (w.dy+d) := by
    funext v
    exact shiftV_add _ _ _ _ v
  calc
    _ = (w.source.image (shiftV a b)).image (symV w.symmetry) :=
      congrArg (fun S:Finset V=>S.image (symV w.symmetry)) F
    _ = w.source.image ((symV w.symmetry) ∘ shiftV a b) := Finset.image_image
    _ = w.source.image (shiftV c d ∘ symV w.symmetry) :=
      congrArg (fun q:V→V=>w.source.image q) T
    _ = (w.source.image (symV w.symmetry)).image (shiftV c d) := Finset.image_image.symm
    _ = ((rep w.shape).image (shiftV w.dx w.dy)).image (shiftV c d) :=
      congrArg (fun S:Finset V=>S.image (shiftV c d)) hv
    _ = (rep w.shape).image ((shiftV c d) ∘ shiftV w.dx w.dy) := Finset.image_image
    _ = _ := congrArg (fun q:V→V=>(rep w.shape).image q) U
/-- All arbitrary physical connected six-center growth is now
classified using only the actual true-root finite enumeration. False
root is handled by exact lattice color reversal, not another enumeration. -/
theorem ordered_six_center_classified (f:Fin 6 → V)(hf:Function.Injective f)
    (hg:∀ j:Fin 6,0<j.val → ∃ i:Fin 6,i.val<j.val∧f j∈neighbors (f i)) :
    ∃ (k i:Fin 12)(a b:ℤ),(Finset.univ.image f).image (symV k)=
      (rep i).image (shiftV a b) := by
  by_cases ht:(f 0).2.2=true
  · exact ordered_six_center_classified_trueRoot f hf ht hg
  have hn:(f 0).2.2=false := by
    cases h:(f 0).2.2 <;> simp_all
  let g:Fin 6 → V:=fun i=>flipV (f i)
  have hgi:Function.Injective g := flipV_involutive.injective.comp hf
  have hg0:(g 0).2.2=true := by simp [g,flipV,hn]
  have hgg:∀ j:Fin 6,0<j.val → ∃ i:Fin 6,i.val<j.val∧g j∈neighbors (g i) := by
    intro j hj
    obtain ⟨i,hi,h⟩:=hg j hj
    exact ⟨i,hi,flipV_neighbor h⟩
  obtain ⟨k,i,a,b,h⟩:=ordered_six_center_classified_trueRoot g hgi hg0 hgg
  let dx:=flipDX k
  let dy:=flipDY k
  let l:=flipSym k
  let F : Finset V:=Finset.univ.image f
  have S:Finset.univ.image g=F.image flipV := by
    change Finset.univ.image (flipV ∘ f)=(Finset.univ.image f).image flipV
    exact (Finset.image_image (s:=(Finset.univ:Finset (Fin 6))) (f:=f) (g:=flipV)).symm
  have T : (shiftV dx dy) ∘ (symV l) = (symV k) ∘ flipV := by
    funext v
    exact (sym_after_flip k v).symm
  have L : (F.image (symV l)).image (shiftV dx dy) = (rep i).image (shiftV a b) := calc
    _ = F.image ((shiftV dx dy) ∘ (symV l)) := Finset.image_image
    _ = F.image ((symV k) ∘ flipV) := congrArg (fun q:V→V=>F.image q) T
    _ = (F.image flipV).image (symV k) := Finset.image_image.symm
    _ = (Finset.univ.image g).image (symV k) := congrArg (fun Q:Finset V=>Q.image (symV k)) S.symm
    _ = _ := h
  have L0:(shiftV (-dx) (-dy)) ∘ (shiftV dx dy)=id := by
    funext v
    rcases v with ⟨x,y,s⟩
    simp [Function.comp_def,shiftV]
  have R0:(shiftV (-dx) (-dy)) ∘ (shiftV a b)=shiftV (a-dx) (b-dy) := by
    funext v
    simpa [Function.comp_def,sub_eq_add_neg] using shiftV_add a b (-dx) (-dy) v
  have LB : (((F.image (symV l)).image (shiftV dx dy)).image (shiftV (-dx) (-dy))) = F.image (symV l) := calc
    _ = (F.image (symV l)).image ((shiftV (-dx) (-dy)) ∘ (shiftV dx dy)) := Finset.image_image
    _ = (F.image (symV l)).image id := congrArg (fun q:V→V=>(F.image (symV l)).image q) L0
    _ = _ := Finset.image_id
  have RB : ((rep i).image (shiftV a b)).image (shiftV (-dx) (-dy)) = (rep i).image (shiftV (a-dx) (b-dy)) := calc
    _ = (rep i).image ((shiftV (-dx) (-dy)) ∘ (shiftV a b)) := Finset.image_image
    _ = _ := congrArg (fun q:V→V=>(rep i).image q) R0
  have E := congrArg (fun T:Finset V=>T.image (shiftV (-dx) (-dy))) L
  exact ⟨l,i,a-dx,b-dy,LB.symm.trans (E.trans RB)⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterActualClosedNineClassTrueRootOnlyV10 1ceca65673dcf319cb6388dfdefda5fdf88e9a88. -/
namespace Astra2.OriginalSixCenterRooted
open AutoPure Astra2.BenzenoidPhysicalModelNarrow
/-- Nine and only nine native closed six-center candidates are needed:
the original integer-coordinate inputs and host may be arbitrarily
large. Three infeasible classes have an actual forced exterior center. -/
theorem actual_closed_six_classified (H:Finset (ℤ×ℤ))(f:Fin 6 → V)
    (hf:Function.Injective f)
    (hg:∀ j:Fin 6,0<j.val → ∃ i:Fin 6,i.val<j.val∧f j∈neighbors (f i))
    (h:closedSet H (Finset.univ.image f)) :
    ∃ (e:Auto)(i:Fin 12)(a b:ℤ),
      i∈([0,1,5,6,7,8,9,10,11]:List (Fin 12)) ∧
      (Finset.univ.image f).image e.vert=(rep i).image (shiftV a b) := by
  obtain ⟨k,i,a,b,E⟩:=ordered_six_center_classified f hf hg
  let e:=symAuto k
  have EE:(Finset.univ.image f).image e.vert=(rep i).image (shiftV a b) := by
    have F:(e.vert:V → V)=symV k := funext (symAuto_vert k)
    rw [F]
    exact E
  have C:=closedSet_image e H (Finset.univ.image f) h
  rw [EE] at C
  let t:=translation (-a) (-b)
  have D:=closedSet_image t (H.image e.cell) ((rep i).image (shiftV a b)) C
  have F:((rep i).image (shiftV a b)).image t.vert=rep i := by
    rw [Finset.image_image]
    have K:(t.vert:V → V)∘shiftV a b=id := by
      funext v
      change shiftV (-a) (-b) (shiftV a b v)=v
      simpa using shiftV_back (-a) (-b) v
    rw [K,Finset.image_id]
  rw [F] at D
  exact ⟨e,i,a,b,closed_native_feasible _ i D,EE⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterClosedComplementDefinitionsV1 332f32b577d6daefd8785b19adb47e628940802c. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow AutoPure
open Astra2.BenzenoidOneInterior.Geometry.FluxHex (lace)

def literalRing (a b:ℤ):Finset V :=
  {(a,b,false),(a,b+1,true),(a,b+1,false),(a+1,b+1,true),(a+1,b,false),(a+1,b,true)}
def orderedGrowth (f:Fin 6→V):Prop :=
  ∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧f j∈neighbors (f i)
def sixClosedCondition (H:Finset (ℤ×ℤ)):Prop :=
  ∀ f:Fin 6→V,Function.Injective f→(∀ i,cellsOf (f i)⊆H)→
    (∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧ f i≠f j∧2 ≤ (cellsOf (f i)∩cellsOf (f j)).card)→
    closedSet H (Finset.univ.image f)
def fiveOrRingCondition (H:Finset (ℤ×ℤ)):Prop :=
  ∀ u v w z p:V,cellsOf u⊆H→cellsOf v⊆H→cellsOf w⊆H→cellsOf z⊆H→cellsOf p⊆H→
    u≠w→v≠z→u≠z→lace u v→lace v w→lace w z→p∉({u,v,w,z}:Finset V)→
    (lace u p∨lace v p∨lace w p∨lace z p)→
    closedSet H ({u,v,w,z,p}:Finset V)∨∃ a b:ℤ,closedSet H (literalRing a b)∧
      ({u,v,w,z,p}:Finset V)⊆literalRing a b

theorem six_closed_condition_restrict {S H:Finset (ℤ×ℤ)} (hs:S⊆H)(h:sixClosedCondition H):
    sixClosedCondition S := by
  intro f hf hp hg
  have E:=h f hf (fun i=>(hp i).trans hs) hg
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact hp i
  · intro x hx y hy hyout
    exact E.2 x hx y (hy.trans hs) hyout

theorem closed_six_of_growth {H:Finset (ℤ×ℤ)}(h:sixClosedCondition H)
    (f:Fin 6→V)(hf:Function.Injective f)(hp:∀ i,cellsOf (f i)⊆H)(hg:orderedGrowth f):
    closedSet H (Finset.univ.image f) := by
  apply h f hf hp
  intro j hj
  obtain ⟨i,hi,hn⟩:=hg j hj
  have L:=mem_neighbors_lace hn
  exact ⟨i,hi,L.1,by rw [L.2]⟩

end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterActualClosedEightNonringClassTrueRootOnlyV11 81a071b881b5cec2167d999e182a8fcfe169155c. -/
namespace Astra2.OriginalSixCenterRooted
open AutoPure Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior.Geometry.FluxHex (corner_iff)

/-- A ring is exactly the six original vertices surrounding one
actual lattice cell. This is invariant under every physical
lattice automorphism, without any special numerical orbit argument. -/
lemma literalRing_eq_corners (a b:ℤ):literalRing a b=corners (a+1,b+1) := by
  ext x
  simp [literalRing,corners,or_comm,or_left_comm,or_assoc] <;> omega
lemma auto_corners (e:Auto)(c:ℤ×ℤ):
    corners (e.cell c)=(corners c).image e.vert := by
  ext v
  obtain ⟨u,rfl⟩:=e.vert.surjective v
  rw [corner_iff,e.cells,e.mem_image_iff,e.vert_mem_image_iff,corner_iff]
lemma nativeRing_shift_literal (a b:ℤ):(rep 9).image (shiftV a b)=literalRing a b := by
  have E:rep 9=literalRing 0 0 := by decide +kernel
  rw [E]
  simp [literalRing,shiftV,Finset.image_insert,Finset.image_singleton,add_comm]

lemma ring_pullback (S:Finset V)(e:Auto)(a b:ℤ)
    (h:S.image e.vert=(rep 9).image (shiftV a b)):
    ∃ x y:ℤ,S=literalRing x y := by
  let c:=e.cell.symm (a+1,b+1)
  have hc:e.cell c=(a+1,b+1):=by simp [c]
  have F:S.image e.vert=(corners c).image e.vert := by
    rw [h,nativeRing_shift_literal,literalRing_eq_corners,←hc,auto_corners]
  have E:S=corners c := Finset.image_injective e.vert.injective F
  refine ⟨c.1-1,c.2-1,?_⟩
  rw [E,literalRing_eq_corners]
  congr 1 <;> simp

/-- All actual closed nonring connected six-center components of an
arbitrary original host belong to exactly the eight native feasible
tree shapes that remain after removing the central hexagonal ring. -/
theorem actual_closed_nonring_six_classified (H:Finset (ℤ×ℤ))(f:Fin 6 → V)
    (hf:Function.Injective f)(hg:orderedGrowth f)(h:closedSet H (Finset.univ.image f))
    (hr:¬∃ a b:ℤ,Finset.univ.image f=literalRing a b) :
    ∃ (e:Auto)(i:Fin 12)(a b:ℤ),
      i∈([0,1,5,6,7,8,10,11]:List (Fin 12))∧
      (Finset.univ.image f).image e.vert=(rep i).image (shiftV a b) := by
  obtain ⟨e,i,a,b,hi,E⟩:=actual_closed_six_classified H f hf hg h
  have ni:i≠9 := by
    intro hi
    subst i
    exact hr (ring_pullback _ e a b E)
  have good:i∈([0,1,5,6,7,8,10,11]:List (Fin 12)) := by
    fin_cases i <;> simp_all
  exact ⟨e,i,a,b,good,E⟩
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterClosedComplementSelectionV5 36bbb00e7d2e693de1c2320cbba498cbc2c8b46e. -/
namespace Astra2.OriginalSixCenterRooted
open Astra2.BenzenoidPhysicalModelNarrow AutoPure
open Astra2.BenzenoidOneInterior.Geometry.FluxHex (lace)

/-- If the original six-extension closure condition holds but the
closed-five-or-whole-ring condition fails, an actual occupied closed
connected six-center cluster exists which is not the central ring.
No assumption on the size or number of other components. -/
theorem select_closed_nonring_six {H:Finset (ℤ×ℤ)}
    (hE:sixClosedCondition H)(hP:¬fiveOrRingCondition H):
    ∃ f:Fin 6→V,Function.Injective f∧(∀ i,cellsOf (f i)⊆H)∧orderedGrowth f∧
      closedSet H (Finset.univ.image f)∧¬∃ a b:ℤ,Finset.univ.image f=literalRing a b := by
  classical
  by_contra hNo
  apply hP
  intro u v w z p hu hv hw hz hp huw hvz huz huv hvw hwz hpn hpa
  let A:Finset V:={u,v,w,z,p}
  have fullA:∀ x∈A,cellsOf x⊆H := by
    intro x hx
    have X:x=u∨x=v∨x=w∨x=z∨x=p:=by simpa [A]using hx
    rcases X with rfl|rfl|rfl|rfl|rfl <;> assumption
  by_cases hclose:closedSet H A
  · exact Or.inl hclose
  have ex:∃ x∈A,∃ q:V,cellsOf q⊆H∧q∉A∧1<(cellsOf x∩cellsOf q).card := by
    by_contra hn
    apply hclose
    refine ⟨fullA,?_⟩
    intro x hx q hq hnot
    by_contra bad
    exact hn ⟨x,hx,q,hq,hnot,by omega⟩
  obtain ⟨x,hx,q,hq,hqn,hxq⟩:=ex
  have hpu:p≠u:=fun e=>hpn (by simp [e])
  have hpv:p≠v:=fun e=>hpn (by simp [e])
  have hpw:p≠w:=fun e=>hpn (by simp [e])
  have hpz:p≠z:=fun e=>hpn (by simp [e])
  have hqu:q≠u:=fun e=>hqn (by simp [A,e])
  have hqv:q≠v:=fun e=>hqn (by simp [A,e])
  have hqw:q≠w:=fun e=>hqn (by simp [A,e])
  have hqz:q≠z:=fun e=>hqn (by simp [A,e])
  have hqp:q≠p:=fun e=>hqn (by simp [A,e])
  have huv':u≠v:=huv.1
  have hvw':v≠w:=hvw.1
  have hwz':w≠z:=hwz.1
  let f:Fin 6→V:=![u,v,w,z,p,q]
  have fi:Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [f] at e ⊢ <;> first | contradiction | (symm at e; contradiction)
  have ff:∀ i,cellsOf (f i)⊆H := by
    intro i
    fin_cases i <;> simp [f] <;> assumption
  have neL {a b:V}(L:lace a b):b∈neighbors a :=
    original_adjacent_mem_neighbors ⟨L.1,by rw [L.2]⟩
  have hqx:x≠q:=fun e=>hqn (e ▸ hx)
  have nxq:q∈neighbors x := original_adjacent_mem_neighbors ⟨hqx,by omega⟩
  have fg:orderedGrowth f := by
    intro j hj
    fin_cases j
    · simp at hj
    · exact ⟨0,by decide,neL huv⟩
    · exact ⟨1,by decide,neL hvw⟩
    · exact ⟨2,by decide,neL hwz⟩
    · rcases hpa with h|h|h|h
      · exact ⟨0,by decide,neL h⟩
      · exact ⟨1,by decide,neL h⟩
      · exact ⟨2,by decide,neL h⟩
      · exact ⟨3,by decide,neL h⟩
    · have X:x=u∨x=v∨x=w∨x=z∨x=p:=by simpa [A] using hx
      rcases X with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,by decide,nxq⟩
      · exact ⟨1,by decide,nxq⟩
      · exact ⟨2,by decide,nxq⟩
      · exact ⟨3,by decide,nxq⟩
      · exact ⟨4,by decide,nxq⟩
  have fc:=closed_six_of_growth hE f fi ff fg
  by_cases ring:∃ a b:ℤ,Finset.univ.image f=literalRing a b
  · obtain ⟨a,b,E⟩:=ring
    refine Or.inr ⟨a,b,E ▸ fc,?_⟩
    rw [←E]
    intro x hx
    have X:x=u∨x=v∨x=w∨x=z∨x=p:=by simpa using hx
    rcases X with rfl|rfl|rfl|rfl|rfl
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨3,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨4,Finset.mem_univ _,rfl⟩
  · exact (hNo ⟨f,fi,ff,fg,fc,ring⟩).elim
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalLatticeAutoBenzenoidEnergyTransportV1 4276a8113f9d9faf506f6f5f82080d96df7fab99. -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open Astra2.BenzenoidPhysicalModelNarrow
open scoped SimpleGraph BigOperators

/-- Connectivity of either the occupied region or its entire infinite
complement is preserved by the same genuine cell graph automorphism. -/
theorem Auto.connected (e : Auto) (S T : Set Cell)
    (hST : ∀ c,e.cell c∈T ↔ c∈S) (hS : (cellGraph.induce S).Connected) :
    (cellGraph.induce T).Connected := by
  let E : S≃T :=
    { toFun := fun x=>⟨e.cell x.val,(hST x.val).mpr x.property⟩
      invFun := fun y=>⟨e.cell.symm y.val,(hST _).mp (by simpa using y.property)⟩
      left_inv := fun x=>Subtype.ext (by simp)
      right_inv := fun y=>Subtype.ext (by simp) }
  let g : cellGraph.induce S ≃g cellGraph.induce T :=
    { toEquiv := E
      map_rel_iff' := by
        intro x y
        change cellGraph.Adj (e.cell x.val) (e.cell y.val) ↔ cellGraph.Adj x.val y.val
        simp only [cellGraph,SimpleGraph.fromRel_adj,e.cell.injective.ne_iff,e.adjacent] }
  exact hS.map g.toHom g.surjective

theorem Auto.benzenoid (e : Auto) {H : Finset Cell} (hB : IsBenzenoid H) :
    IsBenzenoid (H.image e.cell) := by
  refine ⟨hB.1.image _,?_,?_⟩
  · exact e.connected _ _ (by intro c; exact e.mem_image_iff H c) hB.2.1
  · exact e.connected _ _ (by intro c; simp only [Set.mem_compl_iff,Finset.mem_coe,e.mem_image_iff]) hB.2.2

/-- Exact hamiltonian reindexing under a genuine automorphism of the
original cell and vertex geometry. This equality is valid without a
spectral or phase approximation. -/
def Auto.phase (e : Auto) (θ : Vertex → Vertex→ℝ) : Vertex → Vertex→ℝ :=
  fun u v=>θ (e.vert.symm u) (e.vert.symm v)

noncomputable def Auto.vertexEquiv (e : Auto) (H : Finset Cell) : (verts H)≃(verts (H.image e.cell)) where
  toFun u:=⟨e.vert u.val,(e.verts_iff H u.val).mpr u.property⟩
  invFun v:=⟨e.vert.symm v.val,(e.verts_iff H _).mp (by simpa using v.property)⟩
  left_inv u:=Subtype.ext (by simp)
  right_inv v:=Subtype.ext (by simp)

theorem Auto.hamiltonian_reindex (e:Auto)(H:Finset Cell)(θ:Vertex→Vertex→ℝ):
    Matrix.reindex (e.vertexEquiv H) (e.vertexEquiv H) (hamiltonian H θ)=
      hamiltonian (H.image e.cell) (e.phase θ) := by
  classical
  ext u v
  obtain ⟨x,rfl⟩:=(e.vertexEquiv H).surjective u
  obtain ⟨y,rfl⟩:=(e.vertexEquiv H).surjective v
  have E (z:verts H) : (e.vertexEquiv H z).val=e.vert z.val := rfl
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,hamiltonian,E,e.edge_iff,Auto.phase]

theorem Auto.traceAbs_eq (e:Auto)(H:Finset Cell)(θ:Vertex→Vertex→ℝ):
    traceAbs (hamiltonian (H.image e.cell) (e.phase θ))=traceAbs (hamiltonian H θ) := by
  rw [←e.hamiltonian_reindex H θ]
  unfold traceAbs
  rw [Matrix.charpoly_reindex]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice

/- Exact original private source BenzenoidOriginalSixCenterClosureTransportV3 ef76181095e6b2e1e65f7276a5ee4f022b3124b9. -/
namespace Astra2.OriginalSixCenterRooted
open AutoPure Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice

/-- Hereditary six-extension closure transports exactly to the
arbitrary transformed original occupied host. -/
theorem six_closed_condition_image (e:AutoPure.Auto)(H:Finset (ℤ×ℤ))(h:sixClosedCondition H):
    sixClosedCondition (H.image e.cell) := by
  intro f hf hp hg
  let g:Fin 6→V:=e.vert.symm ∘ f
  have hgi:Function.Injective g := e.vert.symm.injective.comp hf
  have f_eq (i:Fin 6):e.vert (g i)=f i := e.vert.apply_symm_apply (f i)
  have gp:∀ i,cellsOf (g i)⊆H := by
    intro i
    exact (e.full_iff H (g i)).mp (by simpa only [f_eq] using hp i)
  have gg:∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧g i≠g j∧2≤(cellsOf (g i)∩cellsOf (g j)).card := by
    intro j hj
    obtain ⟨i,hi,hn,hc⟩:=hg j hj
    refine ⟨i,hi,fun E=>hn (by simpa only [f_eq] using congrArg e.vert E),?_⟩
    rw [←e.inter_card (g i) (g j),f_eq,f_eq]
    exact hc
  have C:=closedSet_image e H (Finset.univ.image g) (h g hgi gp gg)
  have eq:(Finset.univ.image g).image e.vert=Finset.univ.image f := calc
    _ = Finset.univ.image (e.vert ∘ g) := Finset.image_image
    _ = _ := congrArg (fun q:Fin 6→V=>Finset.univ.image q) (funext f_eq)
  exact Eq.mp (congrArg (fun S:Finset V=>closedSet (H.image e.cell) S) eq) C
end Astra2.OriginalSixCenterRooted

/- Exact original private source BenzenoidOriginalSixCenterNonringCanonicalEnergyNormalizationV3 c717c09e7582389130622443607905fe4a0fcc7b. -/
namespace Astra2.OriginalSixCenterRooted
open AutoPure Astra2.BenzenoidPhysicalModelNarrow
open Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice

/-- Every original nonring complement is transported to an actual
benzenoid with one of eight canonical occupied closed six-center
components. The two original magnetic and zero-field energies are
preserved exactly, even for an arbitrary number of other components. -/
theorem actual_nonring_complement_canonical_energy
    (H:Finset (ℤ×ℤ))(hb:IsBenzenoid H)(hE:sixClosedCondition H)(hP:¬fiveOrRingCondition H)
    (θ:V→V→ℝ)(hθ:∀ u v,θ v u= -θ u v) :
    ∃ (K:Finset (ℤ×ℤ))(i:Fin 12)(η:V→V→ℝ),
      IsBenzenoid K ∧ sixClosedCondition K ∧
      i∈([0,1,5,6,7,8,10,11]:List (Fin 12)) ∧ closedSet K (rep i) ∧
      (∀ u v,η v u= -η u v) ∧
      traceAbs (hamiltonian K η)=traceAbs (hamiltonian H θ) ∧
      traceAbs (hamiltonian K fun _ _=>0)=traceAbs (hamiltonian H fun _ _=>0) := by
  obtain ⟨f,hfi,hfp,hfg,hfc,hfr⟩:=select_closed_nonring_six hE hP
  obtain ⟨e,i,a,b,hi,E⟩:=actual_closed_nonring_six_classified H f hfi hfg hfc hfr
  let t:=translation (-a) (-b)
  let k:=e.trans t
  let S:Finset V:=Finset.univ.image f
  let K:=H.image k.cell
  have B:((rep i).image (shiftV a b)).image t.vert=rep i := by
    have L:(t.vert:V→V)∘shiftV a b=id := by
      funext v
      change shiftV (-a) (-b) (shiftV a b v)=v
      simpa using shiftV_back (-a) (-b) v
    calc
      _ = (rep i).image ((t.vert:V→V)∘shiftV a b) := Finset.image_image
      _ = (rep i).image id := congrArg (fun q:V→V=>(rep i).image q) L
      _ = _ := Finset.image_id
  have A:S.image k.vert=rep i := calc
    _ = S.image ((t.vert:V→V) ∘ e.vert) := rfl
    _ = (S.image e.vert).image t.vert := Finset.image_image.symm
    _ = ((rep i).image (shiftV a b)).image t.vert :=
      congrArg (fun Q:Finset V=>Q.image t.vert) E
    _ = _ := B
  have C:closedSet K (rep i) := Eq.mp
    (congrArg (fun Q:Finset V=>closedSet K Q) A) (closedSet_image k H S hfc)
  refine ⟨K,i,k.phase θ,k.benzenoid hb,six_closed_condition_image k H hE,hi,C,?_,?_,?_⟩
  · intro u v
    exact hθ (k.vert.symm u) (k.vert.symm v)
  · exact k.traceAbs_eq H θ
  · exact k.traceAbs_eq H (fun _ _=>0)
end Astra2.OriginalSixCenterRooted

namespace WeightedNormBridge
open Astra2.OriginalSixCenterRooted.AutoPure Astra2.BenzenoidPhysicalModelNarrow Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.OriginalSixCenterRooted Matrix

lemma hamiltonian_eq_orig (H : Finset (ℤ × ℤ)) (θ : (ℤ × ℤ × Bool) → (ℤ × ℤ × Bool) → ℝ) :
    Astra2.BenzenoidPhysicalModelNarrow.hamiltonian H θ =
      OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian H θ := by
  classical
  ext u v
  simp only [Astra2.BenzenoidPhysicalModelNarrow.hamiltonian,
    OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian]
  have heq : Astra2.BenzenoidPhysicalModelNarrow.IsEdge H u v ↔
      OMA.S_benzenoid_zero_flux_minimises_huckel_energy.IsEdge H u v := Iff.rfl
  by_cases h : Astra2.BenzenoidPhysicalModelNarrow.IsEdge H u v
  · rw [if_pos h, if_pos (heq.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (heq.mpr h'))]

lemma lace_iff_fin3 (a b : ℤ) (s : Bool) (w : ℤ × ℤ × Bool) :
    lace (a, b, s) w ↔
      ∃ k : Fin 3, w =
        ![if s then (a - 1, b, false) else (a, b + 1, true),
          if s then (a, b - 1, false) else (a + 1, b, true),
          (a, b, !s)] k := by
  cases s
  · rw [lace_down]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
  · rw [lace_up]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp

lemma weighted_det_reindex (e : Auto) (H : Finset (ℤ × ℤ))
    (θ W : (ℤ × ℤ × Bool) → (ℤ × ℤ × Bool) → ℝ) (r : (ℤ × ℤ × Bool) → ℝ) (t : ℝ) :
    let K := H.image e.cell
    let WK : (ℤ × ℤ × Bool) → (ℤ × ℤ × Bool) → ℝ := fun u v => W (e.vert.symm u) (e.vert.symm v)
    let rK : (ℤ × ℤ × Bool) → ℝ := fun u => r (e.vert.symm u)
    let MH : Matrix (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts H)
        (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts H) ℂ :=
      let d : Matrix (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts H)
          (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts H) ℂ :=
        Matrix.diagonal (fun i => ((r i.val) ^ 2 : ℝ))
      let A : Matrix (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts H)
          (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts H) ℂ :=
        fun i j => (W i.val j.val : ℂ) *
          OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian H θ i j
      d + (Complex.I * (t : ℂ)) • A
    let MK : Matrix (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts K)
        (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts K) ℂ :=
      let d : Matrix (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts K)
          (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts K) ℂ :=
        Matrix.diagonal (fun i => ((rK i.val) ^ 2 : ℝ))
      let A : Matrix (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts K)
          (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts K) ℂ :=
        fun i j => (WK i.val j.val : ℂ) *
          OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian K (e.phase θ) i j
      d + (Complex.I * (t : ℂ)) • A
    MK.det = MH.det := by
  intro K WK rK MH MK
  let vEquiv : ↥(OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts H) ≃
      ↥(OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts K) :=
    { toFun := fun u => ⟨(e.vertexEquiv H ⟨u.1, u.2⟩).1, (e.vertexEquiv H ⟨u.1, u.2⟩).2⟩
      invFun := fun v => ⟨((e.vertexEquiv H).symm ⟨v.1, v.2⟩).1, ((e.vertexEquiv H).symm ⟨v.1, v.2⟩).2⟩
      left_inv := fun u => Subtype.ext (congrArg Subtype.val ((e.vertexEquiv H).left_inv ⟨u.1, u.2⟩))
      right_inv := fun v => Subtype.ext (congrArg Subtype.val ((e.vertexEquiv H).right_inv ⟨v.1, v.2⟩)) }
  have hre : Matrix.reindex vEquiv vEquiv MH = MK := by
    ext u v
    have hham0 := e.hamiltonian_reindex H θ
    rw [hamiltonian_eq_orig H θ, hamiltonian_eq_orig K (e.phase θ)] at hham0
    have hham := congrFun (congrFun hham0 ⟨u.1, u.2⟩) ⟨v.1, v.2⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hham ⊢
    dsimp only [MH, MK]
    change Matrix.diagonal (fun i : OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts H => (((r i.val) ^ 2 : ℝ) : ℂ))
        (vEquiv.symm u) (vEquiv.symm v) +
        (Complex.I * (t : ℂ)) * ((W (vEquiv.symm u).val (vEquiv.symm v).val : ℂ) *
          OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian H θ (vEquiv.symm u) (vEquiv.symm v)) =
      Matrix.diagonal (fun i : OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts K => (((rK i.val) ^ 2 : ℝ) : ℂ)) u v +
        (Complex.I * (t : ℂ)) * ((WK u.val v.val : ℂ) *
          OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian K (e.phase θ) u v)
    have hsymm : ∀ z : OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts K,
        (vEquiv.symm z).val = e.vert.symm z.val := fun _ => rfl
    have hham' : OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian H θ
          (vEquiv.symm u) (vEquiv.symm v) =
        OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian K (e.phase θ) u v := hham
    rw [hham', hsymm u, hsymm v]
    congr 1
    by_cases huv : u = v
    · subst huv
      simp [Matrix.diagonal, rK, hsymm]
    · have hne : vEquiv.symm u ≠ vEquiv.symm v :=
        fun h => huv (vEquiv.symm.injective h)
      simp [Matrix.diagonal, huv, hne]
  rw [← hre, Matrix.det_reindex_self]

lemma weighted_G_pullback (e : Auto) (H : Finset (ℤ × ℤ)) :
    let V := ℤ × ℤ × Bool
    let G (X : Finset (ℤ × ℤ)) : Prop :=
      let P (W : V → V → ℝ) (r : V → ℝ) : Prop :=
        ∀ a b s, OMA.S_benzenoid_zero_flux_minimises_huckel_energy.cellsOf (a, b, s) ⊆ X →
          let U (u : V) : Prop := r u = 1 ∧ ∀ v, W u v = 1 ∧ W v u = 1
          U (a, b, s) ∧ ∀ k : Fin 3, U (![if s then (a - 1, b, false) else (a, b + 1, true),
            if s then (a, b - 1, false) else (a + 1, b, true), (a, b, !s)] k)
      let M (θ W : V → V → ℝ) (r : V → ℝ) (t : ℝ) :
          Matrix (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts X)
            (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts X) ℂ :=
        let d : Matrix (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts X)
            (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts X) ℂ :=
          Matrix.diagonal (fun i => ((r i.val) ^ 2 : ℝ))
        let A : Matrix (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts X)
            (OMA.S_benzenoid_zero_flux_minimises_huckel_energy.verts X) ℂ :=
          fun i j => (W i.val j.val : ℂ) *
            OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian X θ i j
        d + (Complex.I * (t : ℂ)) • A
      ∀ (θ : V → V → ℝ), (∀ u v, θ v u = -θ u v) →
        ∀ (W W' : V → V → ℝ), (∀ u v, W v u = W u v) → (∀ u v, W' v u = W' u v) →
        (∀ u v, 0 ≤ W u v) → (∀ u v, W u v ≤ W' u v) →
        ∀ (r r' : V → ℝ), (∀ u, 1 ≤ r u) → (∀ u, r u ≤ r' u) →
        P W r → P W' r' → ∀ t : ℝ, 0 < t → ‖(M θ W r t).det‖ ≤ ‖(M 0 W' r' t).det‖
    G (H.image e.cell) → G H := by
  intro V G hGK θ hθ W W' hWsym hW'sym hWnn hWW' r r' hr1 hrr' hPWr hPW'r' t ht
  let WK : V → V → ℝ := fun u v => W (e.vert.symm u) (e.vert.symm v)
  let W'K : V → V → ℝ := fun u v => W' (e.vert.symm u) (e.vert.symm v)
  let rK : V → ℝ := fun u => r (e.vert.symm u)
  let r'K : V → ℝ := fun u => r' (e.vert.symm u)
  have hP_trans : ∀ (W0 : V → V → ℝ) (r0 : V → ℝ),
      (∀ a b s, cellsOf (a, b, s) ⊆ H →
        (r0 (a, b, s) = 1 ∧ ∀ v, W0 (a, b, s) v = 1 ∧ W0 v (a, b, s) = 1) ∧
        ∀ k : Fin 3,
          let u := ![if s then (a - 1, b, false) else (a, b + 1, true),
            if s then (a, b - 1, false) else (a + 1, b, true), (a, b, !s)] k
          r0 u = 1 ∧ ∀ v, W0 u v = 1 ∧ W0 v u = 1) →
      ∀ a b s, cellsOf (a, b, s) ⊆ H.image e.cell →
        (r0 (e.vert.symm (a, b, s)) = 1 ∧
          ∀ v, W0 (e.vert.symm (a, b, s)) (e.vert.symm v) = 1 ∧
            W0 (e.vert.symm v) (e.vert.symm (a, b, s)) = 1) ∧
        ∀ k : Fin 3,
          let u := ![if s then (a - 1, b, false) else (a, b + 1, true),
            if s then (a, b - 1, false) else (a + 1, b, true), (a, b, !s)] k
          r0 (e.vert.symm u) = 1 ∧
            ∀ v, W0 (e.vert.symm u) (e.vert.symm v) = 1 ∧
              W0 (e.vert.symm v) (e.vert.symm u) = 1 := by
    intro W0 r0 hP0 a b s hsub
    obtain ⟨a0, b0, s0, hpre⟩ : ∃ a0 b0 s0, e.vert.symm (a, b, s) = (a0, b0, s0) := by
      rcases e.vert.symm (a, b, s) with ⟨a0, b0, s0⟩
      exact ⟨a0, b0, s0, rfl⟩
    have hsub0 : cellsOf (a0, b0, s0) ⊆ H := by
      have heq : e.vert (a0, b0, s0) = (a, b, s) := by
        rw [← hpre, e.vert.apply_symm_apply]
      exact (e.full_iff H (a0, b0, s0)).mp (heq.symm ▸ hsub)
    have h0 := hP0 a0 b0 s0 hsub0
    rw [hpre]
    refine ⟨⟨h0.1.1, fun v => h0.1.2 (e.vert.symm v)⟩, fun k => ?_⟩
    set u := ![if s then (a - 1, b, false) else (a, b + 1, true),
      if s then (a, b - 1, false) else (a + 1, b, true), (a, b, !s)] k
    have hlace : lace (a, b, s) u := (lace_iff_fin3 a b s u).mpr ⟨k, rfl⟩
    have hlace0 : lace (a0, b0, s0) (e.vert.symm u) := by
      have h1 : lace (e.vert (a0, b0, s0)) (e.vert (e.vert.symm u)) := by
        rw [← hpre, e.vert.apply_symm_apply, e.vert.apply_symm_apply]
        exact hlace
      exact (e.lace_iff _ _).mp h1
    obtain ⟨k0, hk0⟩ := (lace_iff_fin3 a0 b0 s0 (e.vert.symm u)).mp hlace0
    dsimp only
    rw [hk0]
    exact ⟨(h0.2 k0).1, fun v => (h0.2 k0).2 (e.vert.symm v)⟩
  have h1 := hGK (e.phase θ) (fun u v => hθ _ _) WK W'K
    (fun u v => hWsym _ _) (fun u v => hW'sym _ _)
    (fun u v => hWnn _ _) (fun u v => hWW' _ _)
    rK r'K (fun u => hr1 _) (fun u => hrr' _)
    (hP_trans W r hPWr) (hP_trans W' r' hPW'r') t ht
  have hdet1 := weighted_det_reindex e H θ W r t
  have hdet2 := weighted_det_reindex e H 0 W' r' t
  have hphase0 : e.phase 0 = 0 := rfl
  rw [hphase0] at hdet2
  rw [← hdet1, ← hdet2]
  exact h1

def S8 (i : Fin 8) : Finset (ℤ × ℤ × Bool) :=
  ((![[0,1,2,3,4,5],[0,1,2,3,5,7],[0,1,2,3,8,9],[0,2,3,4,5,7],[0,2,3,4,5,9],[0,2,3,5,8,9],[0,2,3,8,9,11],[2,3,5,6,8,9]] i : List ℕ).map
    (fun n => (Int.ofNat (n / 6), Int.ofNat (n / 2 % 3), n % 2 == 1))).toFinset

lemma rep_to_S8 (i : Fin 12) (hi : i ∈ ([0, 1, 5, 6, 7, 8, 10, 11] : List (Fin 12))) :
    ∃ j : Fin 8, rep i = S8 j := by
  fin_cases i
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · simp at hi
  · simp at hi
  · simp at hi
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · simp at hi
  · exact ⟨6, by decide⟩
  · exact ⟨7, by decide⟩

end WeightedNormBridge

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro H hb hE hP
  obtain ⟨f, hfi, hfp, hfg, hfc, hfr⟩ :=
    Astra2.OriginalSixCenterRooted.select_closed_nonring_six hE hP
  obtain ⟨e, i, a, b, hi, Eeq⟩ :=
    Astra2.OriginalSixCenterRooted.actual_closed_nonring_six_classified H f hfi hfg hfc hfr
  let t := Astra2.OriginalSixCenterRooted.AutoPure.translation (-a) (-b)
  let k := e.trans t
  let S : Finset (ℤ × ℤ × Bool) := Finset.univ.image f
  let K : Finset (ℤ × ℤ) := H.image k.cell
  have hB : ((Astra2.OriginalSixCenterRooted.rep i).image (Astra2.OriginalSixCenterRooted.shiftV a b)).image t.vert =
      Astra2.OriginalSixCenterRooted.rep i := by
    have L : (t.vert : (ℤ × ℤ × Bool) → (ℤ × ℤ × Bool)) ∘
        Astra2.OriginalSixCenterRooted.shiftV a b = id := by
      funext v
      change Astra2.OriginalSixCenterRooted.shiftV (-a) (-b)
        (Astra2.OriginalSixCenterRooted.shiftV a b v) = v
      simpa using Astra2.OriginalSixCenterRooted.shiftV_back (-a) (-b) v
    calc _ = (Astra2.OriginalSixCenterRooted.rep i).image
            ((t.vert : (ℤ × ℤ × Bool) → (ℤ × ℤ × Bool)) ∘
              Astra2.OriginalSixCenterRooted.shiftV a b) := Finset.image_image
      _ = (Astra2.OriginalSixCenterRooted.rep i).image id :=
          congrArg (fun q : (ℤ × ℤ × Bool) → (ℤ × ℤ × Bool) =>
            (Astra2.OriginalSixCenterRooted.rep i).image q) L
      _ = _ := Finset.image_id
  have hA : S.image k.vert = Astra2.OriginalSixCenterRooted.rep i := calc
    _ = S.image ((t.vert : (ℤ × ℤ × Bool) → (ℤ × ℤ × Bool)) ∘ e.vert) := rfl
    _ = (S.image e.vert).image t.vert := Finset.image_image.symm
    _ = ((Astra2.OriginalSixCenterRooted.rep i).image
          (Astra2.OriginalSixCenterRooted.shiftV a b)).image t.vert :=
        congrArg (fun Q : Finset (ℤ × ℤ × Bool) => Q.image t.vert) Eeq
    _ = _ := hB
  have hC : Astra2.OriginalSixCenterRooted.AutoPure.closedSet K (Astra2.OriginalSixCenterRooted.rep i) :=
    Eq.mp (congrArg (fun Q : Finset (ℤ × ℤ × Bool) =>
      Astra2.OriginalSixCenterRooted.AutoPure.closedSet K Q) hA)
      (Astra2.OriginalSixCenterRooted.AutoPure.closedSet_image k H S hfc)
  obtain ⟨j, hj⟩ := WeightedNormBridge.rep_to_S8 i hi
  rw [hj] at hC
  refine ⟨K, j, k.benzenoid hb,
    Astra2.OriginalSixCenterRooted.six_closed_condition_image k H hE,
    Finset.card_image_of_injective H k.cell.injective, hC,
    WeightedNormBridge.weighted_G_pullback k H⟩
