import OMAReductions.R_mo_16382_R1_H2_R1
import Mathlib

/-!
# Aligning the simple generators of isomorphic Kac-Moody algebras

Target: `mo-16382.R1.H2.R1.H2`, a step of the reduction `reductions/mo-16382.R1.H2.R1.lean`.
Question: https://mathoverflow.net/questions/16382

**Known for symmetrizable matrices**, where it follows from the conjugacy results of D. H. Peterson and V. G. Kac,
*Infinite flag varieties and conjugacy theorems*, Proc. Nat. Acad. Sci. USA 80 (1983), 1778-1782. According to the
question, that paper assumes symmetrizability and remarks at the end that the results which do not use the bilinear form
hold in general; we have not checked whether that covers this statement. The argument here treats arbitrary generalized
Cartan matrices over `ℂ`. We make no claim of novelty.

The proof below does not use highest weight modules, flag varieties or imaginary roots. Take two sets of Kac-Moody
data on one algebra `L`, with positive Borel subalgebras `b` and `b'`.

1. `KMC.KM.comm_`: after exchanging `e` and `f` on some components of the second datum, `b` and `b'` are commensurable.
   Both halves of the first datum are almost stable under every root vector of the second one. Their high parts
   commute, and the elements that kill almost all of one half form an ideal.
2. `KMC.KM.opp`: an automorphism of `L` takes `b` to a complement of the negative part of the second datum. Highest terms
   and exponentials of raising operators degenerate `b` to a graded subalgebra stable under the simple raising operators.
   Some term of its derived series lies in strictly positive degrees, which rules out negative degrees in the limit.
   Transversality to the negative part is an open condition, and comparing dimensions in both directions gives a complement.
3. `KMC.KM.same`: after step 2, weights on the intersection of `b` with the negative Borel subalgebra of the second datum
   identify the simple roots. Root strings then give equal matrices up to a permutation.
4. `KMC.uniq`: the algebra of a matrix is unique, with control of the generators.

The string lemma and the uniqueness theorem are adapted from other proofs of this project, with source links.
-/

/-! ### Part: Cut -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-16382.R1.H2.R1.H1.lean (via LTS Wiki)
section
open OMA.S_mo_16382
namespace SerreCut
open Module
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

lemma extendOn {c : Fin n → V} (hc : LinearIndependent ℂ c) (d : Fin n → W) :
    ∃ f : V →ₗ[ℂ] W, ∀ i, f (c i) = d i := by
  obtain ⟨f,hf⟩ := ((Finsupp.linearCombination ℂ d).comp hc.repr).exists_extend
  refine ⟨f, fun i => ?_⟩
  let x : Submodule.span ℂ (Set.range c) := ⟨c i,Submodule.subset_span ⟨i,rfl⟩⟩
  have hh := DFunLike.congr_fun hf x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc.repr_eq_single i x rfl] at hh
  simpa [x] using hh

lemma onto [Module.Finite ℂ V] {a : Fin n → Dual ℂ V} (ha : LinearIndependent ℂ a) :
    Function.Surjective (LinearMap.pi a) := by
  intro y
  obtain ⟨g,hg⟩ := extendOn ha y
  refine ⟨(Module.evalEquiv ℂ V).symm g, ?_⟩
  ext i
  exact (Module.apply_evalEquiv_symm_apply ℂ V (a i) g).trans (hg i)
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
def op (x : L) : Module.End ℂ L where
  toFun y := ⁅x,y⁆
  map_add' _ _ := lie_add _ _ _
  map_smul' _ _ := lie_smul _ _ _

inductive Up (e : Fin n → L) (z : L) : L → Prop
  | start : Up e z z
  | more (i : Fin n) {x : L} : Up e z x → Up e z ⁅e i,x⁆

lemma vanish {H : Submodule ℂ L} {e f : Fin n → L} {z : L}
    (gen : LieSubalgebra.lieSpan ℂ L ((H : Set L) ∪ Set.range e ∪ Set.range f) = ⊤)
    (mini : ∀ I : LieIdeal ℂ L, (∀ x ∈ I, x ∈ H → x = 0) → I = ⊥)
    (hh : ∀ y w : H, ⁅(y : L),(w : L)⁆ = 0)
    (he : ∀ h : H, ∀ i, ∃ t : ℂ, ⁅(h : L),e i⁆ = t • e i)
    (hz : ∀ h : H, ∃ t : ℂ, ⁅(h : L),z⁆ = t • z)
    (hf : ∀ i, ⁅f i,z⁆ = 0) (hfe : ∀ i j, ⁅f i,e j⁆ ∈ H)
    (t : H) (te : ∀ i, ⁅(t : L),e i⁆ = e i)
    (tz : ∃ k : ℕ, 0 < k ∧ ⁅(t : L),z⁆ = (k:ℂ) • z) : z = 0 := by
  let S := Submodule.span ℂ {y | Up e z y}
  have act (x : L) (h : ∀ y, Up e z y → ⁅x,y⁆ ∈ S) : ∀ y ∈ S, ⁅x,y⁆ ∈ S := by
    intro y hy
    exact show y ∈ S.comap (op x) from (Submodule.span_le.mpr fun w hw => h w hw) hy
  have ep (i) := act (e i) (fun _ hw => Submodule.subset_span (Up.more i hw))
  have scale (h : H) (y) (hy : Up e z y) : ∃ r : ℂ, ⁅(h : L),y⁆ = r • y := by
    induction hy with
    | start => exact hz h
    | more i _ ih =>
      obtain ⟨a,ha⟩ := he h i
      obtain ⟨b,hb⟩ := ih
      exact ⟨a+b,by rw [leibniz_lie,ha,hb,smul_lie,lie_smul,add_smul]⟩
  have ha (h : H) : ∀ y ∈ S, ⁅(h : L),y⁆ ∈ S := by
    apply act
    intro y hy
    obtain ⟨r,hr⟩ := scale h y hy
    rw [hr]
    exact S.smul_mem r (Submodule.subset_span hy)
  have fp (i) : ∀ y ∈ S, ⁅f i,y⁆ ∈ S := by
    apply act
    intro y hy
    induction hy with
    | start => rw [hf]; exact S.zero_mem
    | @more j y hy ih =>
      rw [leibniz_lie]
      exact S.add_mem (ha ⟨_,hfe i j⟩ y (Submodule.subset_span hy)) (ep j _ ih)
  have stable (x : L) : ∀ y ∈ S, ⁅x,y⁆ ∈ S := by
    have hx : x ∈ LieSubalgebra.lieSpan ℂ L ((H : Set L) ∪ Set.range e ∪ Set.range f) := by
      rw [gen]; trivial
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      rcases hy with (hy|⟨i,rfl⟩)|⟨i,rfl⟩
      · exact ha ⟨y,hy⟩
      · exact ep i
      · exact fp i
    | zero => intro y _; rw [zero_lie]; exact S.zero_mem
    | add x y _ _ u v => intro w hw; rw [add_lie]; exact S.add_mem (u w hw) (v w hw)
    | smul a x _ u => intro w hw; rw [smul_lie]; exact S.smul_mem _ (u w hw)
    | lie x y _ _ u v => intro w hw; rw [lie_lie]; exact S.sub_mem (u _ (v w hw)) (v _ (u w hw))
  let I : LieIdeal ℂ L := { S with lie_mem := fun {x y} hy => stable x y hy }
  have ne : S ≤ ⨆ a ∈ {a : ℂ | a ≠ 0}, (op (t : L)).eigenspace a := by
    refine Submodule.span_le.mpr ?_
    intro y hy
    change Up e z y at hy
    have w : ∃ k : ℕ, 0 < k ∧ ⁅(t : L),y⁆ = (k:ℂ) • y := by
      induction hy with
      | start => exact tz
      | more i _ ih =>
        obtain ⟨k,hk,h⟩ := ih
        refine ⟨k+1,by omega,?_⟩
        rw [leibniz_lie,te,h,lie_smul,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm]
    obtain ⟨k,hk,h⟩ := w
    have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    exact (le_iSup₂ (f := fun a (_ : a ∈ {r : ℂ | r ≠ 0}) => (op (t:L)).eigenspace a)
      (k:ℂ) hn : (op (t:L)).eigenspace (k:ℂ) ≤ _) (Module.End.mem_eigenspace_iff.mpr h)
  have ib : I = ⊥ := by
    apply mini
    intro x hx hx'
    have h0 : x ∈ (op (t:L)).eigenspace 0 :=
      Module.End.mem_eigenspace_iff.mpr (by rw [zero_smul]; exact hh t ⟨x,hx'⟩)
    have hd := (op (t:L)).eigenspaces_iSupIndep.disjoint_biSup
      (show (0:ℂ) ∉ {r : ℂ | r ≠ 0} by simp)
    exact Submodule.disjoint_def.mp hd x h0 (ne hx)
  have hzi : z ∈ I := show z ∈ S from Submodule.subset_span (Up.start (e := e) (z := z))
  rw [ib] at hzi
  exact (LieSubmodule.mem_bot _).mp hzi
end SerreCut
open SerreCut
set_option maxHeartbeats 2600000 in
theorem serreCut : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), IsGCM A →
    ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] (e : Fin n → L),
      (∃ (H : Submodule ℂ L) (α : Fin n → Module.Dual ℂ H) (c : Fin n → H) (f : Fin n → L),
        (Module.Finite ℂ H ∧ Module.finrank ℂ H + (A.map (Int.cast : ℤ → ℂ)).rank = 2 * n) ∧
        LinearIndependent ℂ α ∧ LinearIndependent ℂ c ∧ (∀ i j, α j (c i) = A i j) ∧
        (∀ h h' : H, ⁅(h : L), (h' : L)⁆ = 0) ∧
        (∀ i j, ⁅e i, f j⁆ = if i = j then (c i : L) else 0) ∧
        (∀ (h : H) i, ⁅(h : L), e i⁆ = α i h • e i) ∧
        (∀ (h : H) i, ⁅(h : L), f i⁆ = -(α i h • f i)) ∧
        LieSubalgebra.lieSpan ℂ L ((H : Set L) ∪ Set.range e ∪ Set.range f) = ⊤ ∧
        ∀ I : LieIdeal ℂ L, (∀ x ∈ I, x ∈ H → x = 0) → I = ⊥) →
      ∀ i j, i ≠ j → ∀ k : ℕ, ((fun x : L => ⁅e i, x⁆)^[k] (e j) = 0 ↔ -A i j < (k : ℤ)) := by
  intro n A hA L _ _ e h i j hij
  obtain ⟨H,a,c,f,⟨hfin,_⟩,ha,hc,hp,hh,hef,he,hf,gen,mini⟩ := h
  let z (m : ℕ) := (fun x : L => ⁅e i,x⁆)^[m] (e j)
  have z0 : z 0 = e j := rfl
  have zs (m) : z (m+1) = ⁅e i,z m⁆ := Function.iterate_succ_apply' _ _ _
  have weight (u : H) (m : ℕ) :
      ⁅(u:L),z m⁆ = (a j u + (m:ℂ)*a i u) • z m := by
    induction m with
    | zero => simp [z0,he]
    | succ m ih =>
      rw [zs,leibniz_lie,he,ih,smul_lie,lie_smul,← add_smul]
      congr 1
      push_cast
      ring
  have fe (r s) : ⁅f r,e s⁆ = -(if s = r then (c s:L) else 0) := by
    rw [← lie_skew (f r) (e s),hef]
  have low (m : ℕ) : ⁅f i,z (m+1)⁆ =
      (-((m:ℂ)+1)*((A i j:ℂ)+m)) • z m := by
    induction m with
    | zero =>
      rw [zs,leibniz_lie,fe,if_pos rfl,neg_lie,weight,hp,hp,z0,fe,if_neg hij.symm]
      simp
    | succ m ih =>
      rw [zs (m+1),leibniz_lie,fe,if_pos rfl,neg_lie,weight,hp,hp,hA.1,ih,lie_smul,← zs,
        ← neg_smul,← add_smul]
      congr 1
      push_cast
      ring
  let d := (-A i j).toNat
  have hnon := hA.2.1 i j hij
  have hd : (d:ℤ) = -A i j := Int.toNat_of_nonneg (by omega)
  have hcpx : (A i j : ℂ) + (d : ℂ) = 0 := by
    exact_mod_cast (show A i j + (d:ℤ) = 0 by omega)
  have zero_other (r) (hr : r ≠ i) (m : ℕ) :
      ⁅f r,z (m+1)⁆ = ⁅e i,⁅f r,z m⁆⁆ := by
    rw [zs m,leibniz_lie,fe,if_neg hr.symm,neg_zero,zero_lie,zero_add]
  have allzero (r) : ⁅f r,z (d+1)⁆ = 0 := by
    by_cases hri : r = i
    · subst r
      rw [low,hcpx,mul_zero,zero_smul]
    have first : ⁅f r,z 1⁆ = (if j = r then (A j i:ℂ) else 0) • e i := by
      rw [zero_other r hri 0,z0,fe]
      split
      · rw [lie_neg,← lie_skew (e i) (c j : L),neg_neg,he,hp]
      · simp
    cases hdd : d with
    | zero =>
      have hji := hA.2.2 i j (by omega)
      rw [first,hji]
      simp
    | succ k =>
      have hz (m : ℕ) : ⁅f r,z (m+1+1)⁆ = 0 := by
        induction m with
        | zero => rw [zero_other r hri 1,first,lie_smul,lie_self,smul_zero]
        | succ m ih => rw [zero_other r hri,ih,lie_zero]
      exact hz k
  obtain ⟨t,ht⟩ := onto ha (fun _ => 1)
  have ht' (s) : a s t = 1 := congrFun ht s
  have topzero : z (d+1) = 0 := by
    refine vanish (e := e) (f := f) (H := H) gen mini hh
      (fun u r => ⟨_,he u r⟩) (fun u => ⟨_,weight u _⟩) allzero ?_ t ?_ ?_
    · intro r s
      rw [fe]
      apply H.neg_mem
      split
      · exact (c s).property
      · exact H.zero_mem
    · intro r; rw [he,ht',one_smul]
    · refine ⟨d+2,by omega,?_⟩
      rw [weight,ht',ht']
      congr 1
      push_cast
      ring
  have nonzero (m : ℕ) (hm : m ≤ d) : z m ≠ 0 := by
    induction m with
    | zero =>
      rw [z0]
      intro h0
      have hh0 := hef j j
      rw [h0,zero_lie,if_pos rfl] at hh0
      exact hc.ne_zero j (Subtype.ext hh0.symm)
    | succ m ih =>
      intro h0
      have eq := low m
      rw [h0,lie_zero] at eq
      have hn : (A i j:ℂ) + (m:ℂ) ≠ 0 := by
        exact_mod_cast (show A i j + (m:ℤ) ≠ 0 by omega)
      have hm' : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
      exact (smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hm') hn) (ih (by omega))) eq.symm
  intro k
  change z k = 0 ↔ _
  constructor
  · intro hk
    by_contra! hle
    exact nonzero k (by omega) hk
  · intro hk
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ k by omega)
    induction r with
    | zero => exact topzero
    | succ r ih =>
      rw [← Nat.add_assoc,zs,ih (by omega),lie_zero]
end

/-! ### Part: Base -/
section
open OMA.S_mo_16382
namespace KMC
variable {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℂ L]

/-- Kac-Moody data of matrix `A` on `L`. -/
structure KM (A : Matrix (Fin n) (Fin n) ℤ) (L : Type) [LieRing L] [LieAlgebra ℂ L] where
  gcm : IsGCM A
  H : Submodule ℂ L
  a : Fin n → Module.Dual ℂ H
  c : Fin n → H
  e : Fin n → L
  f : Fin n → L
  fin : Module.Finite ℂ H
  rk : Module.finrank ℂ H + (A.map (Int.cast : ℤ → ℂ)).rank = 2 * n
  ha : LinearIndependent ℂ a
  hc : LinearIndependent ℂ c
  pair : ∀ i j, a j (c i) = A i j
  comm : ∀ h h' : H, ⁅(h : L), (h' : L)⁆ = 0
  ef : ∀ i j, ⁅e i, f j⁆ = if i = j then (c i : L) else 0
  he : ∀ (h : H) i, ⁅(h : L), e i⁆ = a i h • e i
  hf : ∀ (h : H) i, ⁅(h : L), f i⁆ = -(a i h • f i)
  gen : LieSubalgebra.lieSpan ℂ L ((H : Set L) ∪ Set.range e ∪ Set.range f) = ⊤
  ideal : ∀ I : LieIdeal ℂ L, (∀ x ∈ I, x ∈ H → x = 0) → I = ⊥

/-- Left-normed words in the generators `g`, with their content. -/
inductive Word (g : Fin n → L) : (Fin n → ℕ) → L → Prop
  | one (i : Fin n) : Word g (Pi.single i 1) (g i)
  | cons (i : Fin n) {b : Fin n → ℕ} {x : L} : Word g b x → Word g (b + Pi.single i 1) ⁅g i, x⁆

lemma Word.ne {g : Fin n → L} {b : Fin n → ℕ} {x : L} (h : Word g b x) : b ≠ 0 := by
  cases h with
  | one i => intro h; simpa using congrFun h i
  | cons i _ => intro h; simpa using congrFun h i

lemma Word.fin (g : Fin n → L) : ∀ (k : ℕ) (b : Fin n → ℕ), ∑ i, b i = k → {x | Word g b x}.Finite := by
  intro k
  induction k with
  | zero =>
    intro b hb
    convert Set.finite_empty
    ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h; apply h.ne; ext i
    exact (Finset.sum_eq_zero_iff.mp hb) i (Finset.mem_univ i)
  | succ k ih =>
    intro b hb
    have key : {x | Word g b x} ⊆ Set.range g ∪
        ⋃ i, (fun x => ⁅g i, x⁆) '' (if ∑ j, (b - Pi.single i 1 : Fin n → ℕ) j = k then
          {x | Word g (b - Pi.single i 1) x} else ∅) := by
      intro x hx
      cases hx with
      | one i => exact Or.inl ⟨i, rfl⟩
      | @cons i b' x' h =>
        right
        refine Set.mem_iUnion.mpr ⟨i, x', ?_, rfl⟩
        have : (b' + Pi.single i 1 - Pi.single i 1 : Fin n → ℕ) = b' := by ext j; simp
        rw [this]
        have hs : ∑ j, b' j = k := by
          simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
            if_true] at hb
          have : ∑ j, (Pi.single i 1 : Fin n → ℕ) j = 1 := by simp
          omega
        rw [if_pos hs]; exact h
    refine Set.Finite.subset ((Set.finite_range g).union (Set.finite_iUnion fun i => ?_)) key
    apply Set.Finite.image
    split
    · rename_i h; exact ih _ h
    · exact Set.finite_empty

namespace KM
variable {A : Matrix (Fin n) (Fin n) ℤ} (D : KM A L)

/-- Exchange the two halves. -/
def neg : KM A L where
  gcm := D.gcm
  H := D.H
  a := fun i => -D.a i
  c := fun i => -D.c i
  e := D.f
  f := D.e
  fin := D.fin
  rk := D.rk
  ha := by
    have := D.ha.units_smul (fun _ => (-1 : ℂˣ))
    convert this using 1
    ext i x; simp [Units.smul_def]
  hc := by
    have := D.hc.units_smul (fun _ => (-1 : ℂˣ))
    convert this using 1
    ext i; simp [Units.smul_def]
  pair := by intro i j; simp [D.pair]
  comm := D.comm
  ef := by
    intro i j
    rw [← lie_skew, D.ef]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  he := by intro h i; simp [D.hf]
  hf := by intro h i; simp [D.he]
  gen := by rw [Set.union_assoc, Set.union_comm (Set.range D.f), ← Set.union_assoc]; exact D.gen
  ideal := D.ideal

/-- The value of an integral weight. -/
def wt (b : Fin n → ℤ) (h : D.H) : ℂ := ∑ i, (b i : ℂ) * D.a i h

lemma wt_add (b b' : Fin n → ℤ) (h : D.H) : D.wt (b + b') h = D.wt b h + D.wt b' h := by
  simp [wt, add_mul, Finset.sum_add_distrib]
lemma wt_single (i : Fin n) (h : D.H) : D.wt (Pi.single i 1) h = D.a i h := by
  simp [wt, Pi.single_apply]
lemma wt_neg (b : Fin n → ℤ) (h : D.H) : D.wt (-b) h = -D.wt b h := by simp [wt]
lemma neg_wt (b : Fin n → ℤ) (h : D.H) : D.neg.wt b h = D.wt (-b) h := by
  change ∑ i, (b i : ℂ) * (-D.a i) h = ∑ i, ((-b) i : ℂ) * D.a i h
  simp
@[simp] lemma wt_zero (h : D.H) : D.wt 0 h = 0 := by simp [wt]

/-- Weight spaces. -/
def W (b : Fin n → ℤ) : Submodule ℂ L where
  carrier := {x | ∀ h : D.H, ⁅(h : L), x⁆ = D.wt b h • x}
  add_mem' := by intro x y hx hy h; rw [lie_add, hx h, hy h, smul_add]
  zero_mem' := by intro h; simp
  smul_mem' := by intro r x hx h; rw [lie_smul, hx h, smul_comm]

lemma mem_W {b : Fin n → ℤ} {x : L} : x ∈ D.W b ↔ ∀ h : D.H, ⁅(h : L), x⁆ = D.wt b h • x := Iff.rfl
lemma neg_W (b : Fin n → ℤ) : D.neg.W b = D.W (-b) := by
  ext x
  constructor
  · intro hx h
    have := hx h
    rw [show D.neg.wt b h = D.wt (-b) h from D.neg_wt b h] at this
    exact this
  · intro hx h
    have := hx h
    rw [← D.neg_wt b h] at this
    exact this
lemma lie_W {b b' : Fin n → ℤ} {x y : L} (hx : x ∈ D.W b) (hy : y ∈ D.W b') : ⁅x, y⁆ ∈ D.W (b + b') := by
  intro h; rw [leibniz_lie, hx h, hy h, wt_add, smul_lie, lie_smul, add_smul]
lemma e_W (i : Fin n) : D.e i ∈ D.W (Pi.single i 1) := by intro h; rw [D.he, wt_single]
lemma f_W (i : Fin n) : D.f i ∈ D.W (-Pi.single i 1) := by
  intro h; rw [D.hf, wt_neg, wt_single, neg_smul]
lemma H_W {x : L} (hx : x ∈ D.H) : x ∈ D.W 0 := by
  intro h; rw [wt_zero, zero_smul]; exact D.comm h ⟨x, hx⟩

/-- Evaluate all simple roots at once. -/
lemma onto (y : Fin n → ℂ) : ∃ h : D.H, ∀ i, D.a i h = y i := by
  haveI := D.fin
  obtain ⟨h, hh⟩ := SerreCut.onto D.ha y
  exact ⟨h, fun i => congrFun hh i⟩

lemma exists_sep (n : ℕ) : ∃ y : Fin n → ℂ, ∀ b b' : Fin n → ℤ,
    ∑ i, (b i : ℂ) * y i = ∑ i, (b' i : ℂ) * y i → b = b' := by
  obtain ⟨x, hx⟩ : ∃ x : ℂ, Transcendental ℤ x := by
    have h := transcendental_liouvilleNumber (m := 2) le_rfl
    refine ⟨((liouvilleNumber 2 : ℝ) : ℂ), fun hh => h ?_⟩
    have : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
    exact (isAlgebraic_algebraMap_iff (R := ℤ) this).mp hh
  refine ⟨fun i => x ^ (i : ℕ), fun b b' h => ?_⟩
  by_contra hne
  apply hx
  refine ⟨∑ i, Polynomial.C (b i - b' i) * Polynomial.X ^ (i : ℕ), ?_, ?_⟩
  · intro h0
    apply hne; ext i
    have := congrArg (fun p => Polynomial.coeff p (i : ℕ)) h0
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single i] at this
    · simp at this; omega
    · intro j _ hj; simp [Fin.val_ne_of_ne (Ne.symm hj)]
    · simp
  · simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [h, sub_self]

/-- One element of the Cartan subalgebra that separates all integral weights. -/
lemma sep : ∃ s : D.H, Function.Injective fun b => D.wt b s := by
  obtain ⟨y, hy⟩ := exists_sep n
  obtain ⟨s, hs⟩ := D.onto y
  exact ⟨s, fun b b' h => hy b b' (by simpa [wt, hs] using h)⟩

noncomputable def s : D.H := D.sep.choose
lemma s_inj : Function.Injective fun b => D.wt b D.s := D.sep.choose_spec

lemma W_le (b : Fin n → ℤ) : D.W b ≤ (LieAlgebra.ad ℂ L (D.s : L)).eigenspace (D.wt b D.s) :=
  fun _ hx => Module.End.mem_eigenspace_iff.mpr (hx D.s)

lemma indep : iSupIndep D.W :=
  ((LieAlgebra.ad ℂ L (D.s : L)).eigenspaces_iSupIndep.comp D.s_inj).mono D.W_le

lemma _root_.KMC.stable_top {s : Set L} {S : Submodule ℂ L} (hg : LieSubalgebra.lieSpan ℂ L s = ⊤)
    (h : ∀ x ∈ s, ∀ y ∈ S, ⁅x, y⁆ ∈ S) (x : L) : ∀ y ∈ S, ⁅x, y⁆ ∈ S := by
  have hx : x ∈ LieSubalgebra.lieSpan ℂ L s := by rw [hg]; trivial
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy => exact h y hy
  | zero => intro y _; rw [zero_lie]; exact S.zero_mem
  | add x y _ _ u v => intro w hw; rw [add_lie]; exact S.add_mem (u w hw) (v w hw)
  | smul a x _ u => intro w hw; rw [smul_lie]; exact S.smul_mem _ (u w hw)
  | lie x y _ _ u v => intro w hw; rw [lie_lie]; exact S.sub_mem (u _ (v w hw)) (v _ (u w hw))

/-- A subspace that contains the generators and is stable under them is everything. -/
lemma _root_.KMC.gen_top {s : Set L} {S : Submodule ℂ L} (hg : LieSubalgebra.lieSpan ℂ L s = ⊤)
    (h0 : s ⊆ S) (h : ∀ x ∈ s, ∀ y ∈ S, ⁅x, y⁆ ∈ S) : S = ⊤ := by
  let T : LieSubalgebra ℂ L := { S with lie_mem' := fun {x y} _ hy => KMC.stable_top hg h x y hy }
  have : LieSubalgebra.lieSpan ℂ L s ≤ T := LieSubalgebra.lieSpan_le.mpr h0
  rw [hg] at this
  exact top_unique fun x _ => this (show x ∈ (⊤ : LieSubalgebra ℂ L) from trivial)

/-- The candidate weight spaces. -/
def V (b : Fin n → ℤ) : Submodule ℂ L := Submodule.span ℂ
  ({x | b = 0 ∧ x ∈ D.H} ∪ {x | ∃ g : Fin n → ℕ, b = (fun i => (g i : ℤ)) ∧ Word D.e g x} ∪
    {x | ∃ g : Fin n → ℕ, b = -(fun i => (g i : ℤ)) ∧ Word D.f g x})

lemma word_W {g : Fin n → ℕ} {x : L} (h : Word D.e g x) : x ∈ D.W (fun i => (g i : ℤ)) := by
  induction h with
  | one i =>
    have : (fun j => ((Pi.single i 1 : Fin n → ℕ) j : ℤ)) = Pi.single i 1 := by
      ext j; by_cases h : j = i <;> simp [Pi.single_apply, h]
    rw [this]; exact D.e_W i
  | @cons i b x _ ih =>
    have : (fun j => ((b + Pi.single i 1 : Fin n → ℕ) j : ℤ)) = Pi.single i 1 + fun j => (b j : ℤ) := by
      ext j; by_cases h : j = i <;> simp [Pi.single_apply, h, add_comm]
    rw [this]; exact D.lie_W (D.e_W i) ih

lemma word_W' {g : Fin n → ℕ} {x : L} (h : Word D.f g x) : x ∈ D.W (-fun i => (g i : ℤ)) := by
  have := D.neg.word_W h; rwa [neg_W] at this

lemma V_le (b : Fin n → ℤ) : D.V b ≤ D.W b := by
  refine Submodule.span_le.mpr ?_
  rintro x ((⟨rfl, hx⟩ | ⟨g, rfl, hx⟩) | ⟨g, rfl, hx⟩)
  · exact D.H_W hx
  · exact D.word_W hx
  · exact D.word_W' hx

lemma scalar {g : Fin n → ℕ} {x : L} (h : Word D.e g x) (i : Fin n) :
    ⁅D.f i, x⁆ ∈ D.H ⊔ Submodule.span ℂ {y | ∃ g, Word D.e g y} := by
  induction h with
  | one j =>
    apply Submodule.mem_sup_left
    rw [← lie_skew, D.ef]
    apply D.H.neg_mem; split
    · exact (D.c j).2
    · exact D.H.zero_mem
  | @cons j b x hw ih =>
    rw [leibniz_lie]
    refine Submodule.add_mem _ ?_ ?_
    · rw [← lie_skew (D.f i) (D.e j), D.ef]
      split
      · rw [neg_lie]
        apply Submodule.neg_mem
        rw [D.word_W hw (D.c j)]
        exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨_, hw⟩))
      · simp
    · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ih
      rw [← huv, lie_add]
      refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right ?_)
      · rw [← lie_skew, D.he ⟨u, hu⟩]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _
          (Submodule.mem_sup_right (Submodule.subset_span ⟨_, Word.one j⟩)))
      · clear huv ih
        induction hv using Submodule.span_induction with
        | mem y hy => obtain ⟨g, hg⟩ := hy; exact Submodule.subset_span ⟨_, Word.cons j hg⟩
        | zero => simp
        | add y z _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
        | smul r y _ h1 => rw [lie_smul]; exact Submodule.smul_mem _ _ h1

/-- Triangular decomposition. -/
lemma tri : D.H ⊔ Submodule.span ℂ {y | ∃ g, Word D.e g y} ⊔ Submodule.span ℂ {y | ∃ g, Word D.f g y} = ⊤ := by
  set P := Submodule.span ℂ {y | ∃ g, Word D.e g y}
  set N := Submodule.span ℂ {y | ∃ g, Word D.f g y}
  have hP : P ≤ D.H ⊔ P ⊔ N := le_sup_right.trans le_sup_left
  have hN : N ≤ D.H ⊔ P ⊔ N := le_sup_right
  have hH : D.H ≤ D.H ⊔ P ⊔ N := le_sup_left.trans le_sup_left
  have act (x : L) (h1 : ∀ h : D.H, ⁅x, (h : L)⁆ ∈ D.H ⊔ P ⊔ N)
      (h2 : ∀ g y, Word D.e g y → ⁅x, y⁆ ∈ D.H ⊔ P ⊔ N) (h3 : ∀ g y, Word D.f g y → ⁅x, y⁆ ∈ D.H ⊔ P ⊔ N) :
      ∀ y ∈ D.H ⊔ P ⊔ N, ⁅x, y⁆ ∈ D.H ⊔ P ⊔ N := by
    have key : D.H ⊔ P ⊔ N ≤ (D.H ⊔ P ⊔ N).comap (LieAlgebra.ad ℂ L x : L →ₗ[ℂ] L) := by
      refine sup_le (sup_le (fun h hh => h1 ⟨h, hh⟩) (Submodule.span_le.mpr ?_)) (Submodule.span_le.mpr ?_)
      · rintro y ⟨g, hy⟩; exact h2 g y hy
      · rintro y ⟨g, hy⟩; exact h3 g y hy
    exact fun y hy => key hy
  refine gen_top D.gen ?_ ?_
  · rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hH hx
    · exact hP (Submodule.subset_span ⟨_, Word.one i⟩)
    · exact hN (Submodule.subset_span ⟨_, Word.one i⟩)
  · rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine act x (fun h => ?_) (fun g y hy => ?_) (fun g y hy => ?_)
      · rw [D.comm ⟨x, hx⟩ h]; exact Submodule.zero_mem _
      · rw [D.word_W hy ⟨x, hx⟩]; exact Submodule.smul_mem _ _ (hP (Submodule.subset_span ⟨_, hy⟩))
      · rw [D.word_W' hy ⟨x, hx⟩]; exact Submodule.smul_mem _ _ (hN (Submodule.subset_span ⟨_, hy⟩))
    · refine act _ (fun h => ?_) (fun g y hy => ?_) (fun g y hy => ?_)
      · rw [← lie_skew, D.he]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hP (Submodule.subset_span ⟨_, Word.one i⟩)))
      · exact hP (Submodule.subset_span ⟨_, Word.cons i hy⟩)
      · exact (sup_le hH hN) (D.neg.scalar hy i)
    · refine act _ (fun h => ?_) (fun g y hy => ?_) (fun g y hy => ?_)
      · rw [← lie_skew, D.hf, neg_neg]
        exact Submodule.smul_mem _ _ (hN (Submodule.subset_span ⟨_, Word.one i⟩))
      · exact (sup_le hH hP) (D.scalar hy i)
      · exact hN (Submodule.subset_span ⟨_, Word.cons i hy⟩)

lemma V_top : ⨆ b, D.V b = ⊤ := by
  rw [eq_top_iff, ← D.tri]
  refine sup_le (sup_le ?_ (Submodule.span_le.mpr ?_)) (Submodule.span_le.mpr ?_)
  · exact fun x hx => Submodule.mem_iSup_of_mem 0 (Submodule.subset_span (Or.inl (Or.inl ⟨rfl, hx⟩)))
  · rintro x ⟨g, hg⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨g, rfl, hg⟩)))
  · rintro x ⟨g, hg⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span (Or.inr ⟨g, rfl, hg⟩))

lemma W_top : ⨆ b, D.W b = ⊤ := top_unique (D.V_top ▸ iSup_mono D.V_le)

lemma V_eq (b : Fin n → ℤ) : D.V b = D.W b := by
  refine le_antisymm (D.V_le b) fun x hx => ?_
  have h1 : x ∈ D.V b ⊔ ⨆ (j) (_ : j ≠ b), D.V j := by
    rw [← iSup_split_single, D.V_top]; trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h1
  have hv' : v ∈ D.W b := by simpa using (D.W b).sub_mem hx (D.V_le b hu)
  have : v = 0 := Submodule.disjoint_def.mp (D.indep b) v hv'
    ((iSup₂_mono fun j _ => D.V_le j) hv)
  rw [this, add_zero]; exact hu

lemma W_zero : D.W 0 = D.H := by
  refine le_antisymm ?_ fun x hx => D.H_W hx
  rw [← V_eq]
  refine Submodule.span_le.mpr ?_
  rintro x ((⟨-, hx⟩ | ⟨g, h, hx⟩) | ⟨g, h, hx⟩)
  · exact hx
  · exact absurd (funext fun i => by have := congrFun h i; simp at this; simpa using this.symm) hx.ne
  · exact absurd (funext fun i => by have := congrFun h i; simp at this; simpa using this) hx.ne

/-- Positive weight spaces are spanned by words. -/
lemma W_pos {g : Fin n → ℕ} (hg : g ≠ 0) :
    D.W (fun i => (g i : ℤ)) = Submodule.span ℂ {x | Word D.e g x} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx => D.word_W hx)
  rw [← V_eq]
  refine Submodule.span_le.mpr ?_
  rintro x ((⟨h, hx⟩ | ⟨g', h, hx⟩) | ⟨g', h, hx⟩)
  · exact absurd (funext fun i => by simpa using congrFun h i) hg
  · have : g = g' := funext fun i => by exact_mod_cast congrFun h i
    subst this; exact Submodule.subset_span hx
  · refine absurd (funext fun i => ?_) hg
    have := congrFun h i; simp at this; simp; omega

lemma W_cases {b : Fin n → ℤ} (h : D.W b ≠ ⊥) : (∀ i, 0 ≤ b i) ∨ ∀ i, b i ≤ 0 := by
  by_contra hh
  apply h
  rw [← V_eq, V, Submodule.span_eq_bot]
  rintro x ((⟨rfl, hx⟩ | ⟨g', rfl, hx⟩) | ⟨g', rfl, hx⟩)
  · exact absurd (Or.inl fun _ => le_rfl) hh
  · exact absurd (Or.inl fun _ => by positivity) hh
  · exact absurd (Or.inr fun _ => by simp) hh

instance W_fin (b : Fin n → ℤ) : Module.Finite ℂ (D.W b) := by
  haveI := D.fin
  by_cases h : D.W b = ⊥
  · rw [h]; infer_instance
  by_cases h0 : b = 0
  · subst h0; rw [W_zero]; infer_instance
  have pos (D : KM A L) (b : Fin n → ℤ) (h0 : b ≠ 0) (h : ∀ i, 0 ≤ b i) : Module.Finite ℂ (D.W b) := by
    obtain ⟨g, rfl⟩ : ∃ g : Fin n → ℕ, b = fun i => (g i : ℤ) :=
      ⟨fun i => (b i).toNat, funext fun i => by simp [h i]⟩
    rw [D.W_pos (by rintro rfl; exact h0 (by ext; simp))]
    exact Module.Finite.span_of_finite ℂ (Word.fin D.e _ g rfl)
  rcases D.W_cases h with h1 | h1
  · exact pos D b h0 h1
  · have := pos D.neg (-b) (by simpa using h0) (by simpa using h1)
    rwa [neg_W, neg_neg] at this

/-- A vector of positive weight killed by all lowering operators vanishes. -/
lemma low {g : Fin n → ℕ} (hg : g ≠ 0) {x : L} (hx : x ∈ D.W (fun i => (g i : ℤ)))
    (h : ∀ i, ⁅D.f i, x⁆ = 0) : x = 0 := by
  obtain ⟨t, ht⟩ := D.onto fun _ => 1
  refine SerreCut.vanish (e := D.e) (f := D.f) (H := D.H) D.gen D.ideal D.comm
    (fun u r => ⟨_, D.he u r⟩) (fun u => ⟨_, hx u⟩) h ?_ t ?_ ?_
  · intro r s
    rw [← lie_skew, D.ef]
    apply D.H.neg_mem
    split
    · exact (D.c s).2
    · exact D.H.zero_mem
  · intro r; rw [D.he, ht, one_smul]
  · refine ⟨∑ i, g i, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    · rw [hx t]; congr 1; simp [wt, ht]

lemma cut (i j : Fin n) (hij : i ≠ j) (k : ℕ) :
    (fun x : L => ⁅D.e i, x⁆)^[k] (D.e j) = 0 ↔ -A i j < (k : ℤ) :=
  serreCut n A D.gcm L D.e ⟨D.H, D.a, D.c, D.f, ⟨D.fin, D.rk⟩, D.ha, D.hc, D.pair, D.comm, D.ef,
    D.he, D.hf, D.gen, D.ideal⟩ i j hij k

/-- `ad (e i)` is locally nilpotent. -/
lemma nil (i : Fin n) (x : L) : ∃ k, ((LieAlgebra.ad ℂ L (D.e i)) ^ k) x = 0 := by
  let T := LieAlgebra.ad ℂ L (D.e i)
  let S : Submodule ℂ L := ⨆ k : ℕ, LinearMap.ker (T ^ k)
  have mono : Monotone fun k => LinearMap.ker (T ^ k) := by
    intro a b hab x hx
    rw [LinearMap.mem_ker] at hx ⊢
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
  have memS (x : L) : x ∈ S ↔ ∃ k, (T ^ k) x = 0 :=
    (Submodule.mem_iSup_of_directed _ mono.directed_le).trans (by simp)
  let K : LieSubalgebra ℂ L := { S with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨a, ha⟩ := (memS x).mp hx
      obtain ⟨b, hb⟩ := (memS y).mp hy
      refine (memS _).mpr ⟨a + b, ?_⟩
      have leib (k : ℕ) : ∀ (x y : L) (a b : ℕ), a + b = k → (T ^ a) x = 0 → (T ^ b) y = 0 → (T ^ k) ⁅x, y⁆ = 0 := by
        induction k with
        | zero =>
          intro x y a b h hx hy
          have : a = 0 := by omega
          subst this; simp at hx; simp [hx]
        | succ k ih =>
          intro x y a b h hx hy
          rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, leibniz_lie, map_add]
          have h1 : (T ^ k) ⁅⁅D.e i, x⁆, y⁆ = 0 := by
            rcases a with _ | a
            · simp at hx; simp [hx]
            · exact ih _ _ a b (by omega) (by rw [pow_succ] at hx; exact hx) hy
          have h2 : (T ^ k) ⁅x, ⁅D.e i, y⁆⁆ = 0 := by
            rcases b with _ | b
            · simp at hy; simp [hy]
            · exact ih _ _ a b (by omega) hx (by rw [pow_succ] at hy; exact hy)
          rw [h1, h2, add_zero]
      exact leib _ x y a b rfl ha hb }
  have top : LieSubalgebra.lieSpan ℂ L ((D.H : Set L) ∪ Set.range D.e ∪ Set.range D.f) ≤ K := by
    refine LieSubalgebra.lieSpan_le.mpr ?_
    rintro x ((hx | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · refine (memS _).mpr ⟨2, ?_⟩
      simp only [pow_two, Module.End.mul_apply, T, LieAlgebra.ad_apply]
      rw [← lie_skew (D.e i) x, D.he ⟨x, hx⟩, lie_neg, lie_smul, lie_self, smul_zero, neg_zero]
    · refine (memS _).mpr ?_
      by_cases h : i = j
      · subst h; exact ⟨1, by simp [T]⟩
      · refine ⟨(-A i j).toNat + 1, ?_⟩
        rw [Module.End.pow_apply]
        exact (D.cut i j h _).mpr (by push_cast; omega)
    · refine (memS _).mpr ⟨3, ?_⟩
      simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, T, LieAlgebra.ad_apply, D.ef]
      split
      · rw [← lie_skew (D.e i) (D.c i : L), D.he, lie_neg, lie_smul, lie_self, smul_zero, neg_zero]
      · simp
  rw [D.gen] at top
  exact (memS x).mp (top (show x ∈ (⊤ : LieSubalgebra ℂ L) from trivial))

end KM
end KMC
end

/-! ### Part: Grd -/
section
namespace KMC
open Module

/-- A grading of a Lie algebra, given by its projections. -/
structure Gr (ι : Type) [AddCommGroup ι] [DecidableEq ι] (L : Type) [LieRing L] [LieAlgebra ℂ L] where
  pr : ι → L →ₗ[ℂ] L
  idem : ∀ j k x, pr j (pr k x) = if j = k then pr k x else 0
  supp : ∀ x, {k | pr k x ≠ 0}.Finite
  sum : ∀ x, ∑ k ∈ (supp x).toFinset, pr k x = x
  lie : ∀ j k x y, pr j x = x → pr k y = y → pr (j + k) ⁅x, y⁆ = ⁅x, y⁆
  fin : ∀ k, Module.Finite ℂ (LinearMap.range (pr k))

namespace Gr
variable {ι : Type} [AddCommGroup ι] [DecidableEq ι] {L : Type} [LieRing L] [LieAlgebra ℂ L] (G : Gr ι L)

lemma pp (k : ι) (x : L) : G.pr k (G.pr k x) = G.pr k x := by rw [G.idem, if_pos rfl]
lemma ne {j k : ι} (h : j ≠ k) {x : L} (hx : G.pr k x = x) : G.pr j x = 0 := by
  rw [← hx, G.idem, if_neg h]
lemma sum' (x : L) {s : Finset ι} (hs : ∀ k ∉ s, G.pr k x = 0) : ∑ k ∈ s, G.pr k x = x := by
  conv_rhs => rw [← G.sum x]
  symm
  refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_
  · by_contra h; exact (by simpa using hk : G.pr k x ≠ 0) (hs k h)
  · by_contra h; exact hk (by simpa using h)
lemma ext {x y : L} (h : ∀ k, G.pr k x = G.pr k y) : x = y := by
  have hx : ∑ k ∈ (G.supp x).toFinset ∪ (G.supp y).toFinset, G.pr k x = x := G.sum' x (by
    intro k hk; by_contra h'; exact hk (Finset.mem_union_left _ (by simpa using h')))
  have hy : ∑ k ∈ (G.supp x).toFinset ∪ (G.supp y).toFinset, G.pr k y = y := G.sum' y (by
    intro k hk; by_contra h'; exact hk (Finset.mem_union_right _ (by simpa using h')))
  exact hx.symm.trans ((Finset.sum_congr rfl fun k _ => h k).trans hy)

lemma ind {p : L → Prop} (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y)) (x : L)
    (h : ∀ k, p (G.pr k x)) : p x := by
  rw [← G.sum x]
  exact Finset.sum_induction _ p ha h0 fun k _ => h k

/-- Brackets with a homogeneous element shift the components. -/
lemma pr_lie {j : ι} {x : L} (hx : G.pr j x = x) (k : ι) (y : L) :
    G.pr (j + k) ⁅x, y⁆ = ⁅x, G.pr k y⁆ := by
  refine G.ind (p := fun y => G.pr (j + k) ⁅x, y⁆ = ⁅x, G.pr k y⁆) (by simp) ?_ y ?_
  · intro a b ha hb; rw [lie_add, map_add, ha, hb, map_add, lie_add]
  · intro l
    have h1 := G.lie j l x (G.pr l y) hx (G.pp l y)
    rw [G.idem]
    split
    · rename_i h; subst h; exact h1
    · rename_i h
      rw [lie_zero]; exact G.ne (fun h' => h (add_left_cancel h')) h1

/-- Build a grading from an independent spanning family. -/
noncomputable def ofIndep (V : ι → Submodule ℂ L) (hi : iSupIndep V) (ht : ⨆ k, V k = ⊤)
    (hl : ∀ j k x y, x ∈ V j → y ∈ V k → ⁅x, y⁆ ∈ V (j + k)) (hf : ∀ k, Module.Finite ℂ (V k)) : Gr ι L :=
  letI hI : DirectSum.IsInternal V := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  letI := hI.chooseDecomposition
  letI : ∀ (i : ι) (x : V i), Decidable (x ≠ 0) := fun _ _ => Classical.dec _
  have hmem (k : ι) (x : L) : ((V k).subtype ∘ₗ DirectSum.component ℂ ι (fun k => V k) k ∘ₗ
      (DirectSum.decomposeLinearEquiv V).toLinearMap) x ∈ V k := Subtype.prop _
  have hsame (k : ι) (x : L) (hx : x ∈ V k) : ((V k).subtype ∘ₗ DirectSum.component ℂ ι (fun k => V k) k ∘ₗ
      (DirectSum.decomposeLinearEquiv V).toLinearMap) x = x := DirectSum.decompose_of_mem_same V hx
  { pr := fun k => (V k).subtype ∘ₗ DirectSum.component ℂ ι (fun k => V k) k ∘ₗ
      (DirectSum.decomposeLinearEquiv V).toLinearMap
    idem := by
      intro j k x
      split
      · rename_i h; subst h; exact hsame _ _ (hmem _ _)
      · rename_i h; exact DirectSum.decompose_of_mem_ne V (hmem k x) (Ne.symm h)
    supp := by
      intro x
      refine Set.Finite.subset (DFinsupp.support (DirectSum.decompose V x)).finite_toSet ?_
      intro k hk
      simp only [Finset.mem_coe, DFinsupp.mem_support_toFun]
      intro h; apply hk
      change ((DirectSum.decompose V x k : V k) : L) = 0
      rw [h]; rfl
    sum := by
      intro x
      conv_rhs => rw [← DirectSum.sum_support_decompose V x]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, DFinsupp.mem_support_toFun, ne_eq]
      change ¬ ((DirectSum.decompose V x k : V k) : L) = 0 ↔ _
      rw [Submodule.coe_eq_zero]
    lie := by
      intro j k x y hx hy
      refine hsame _ _ (hl j k x y ?_ ?_)
      · rw [← hx]; exact hmem _ _
      · rw [← hy]; exact hmem _ _
    fin := by
      intro k
      haveI := hf k
      exact Submodule.finiteDimensional_of_le (S₂ := V k) (by rintro _ ⟨x, rfl⟩; exact hmem k x) }

lemma ofIndep_mem (V : ι → Submodule ℂ L) (hi : iSupIndep V) (ht : ⨆ k, V k = ⊤)
    (hl : ∀ j k x y, x ∈ V j → y ∈ V k → ⁅x, y⁆ ∈ V (j + k)) (hf : ∀ k, Module.Finite ℂ (V k)) (k : ι) (x : L) :
    (ofIndep V hi ht hl hf).pr k x = x ↔ x ∈ V k := by
  letI hI : DirectSum.IsInternal V := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  letI := hI.chooseDecomposition
  constructor
  · intro h; rw [← h]; exact Subtype.prop _
  · intro hx; exact DirectSum.decompose_of_mem_same V hx

/-- Scale the component of degree `k` by `χ k`. -/
noncomputable def scl (χ : ι → ℂ) : L →ₗ[ℂ] L where
  toFun x := ∑ k ∈ (G.supp x).toFinset, χ k • G.pr k x
  map_add' x y := by
    let S := (G.supp x).toFinset ∪ (G.supp y).toFinset ∪ (G.supp (x + y)).toFinset
    have key (z : L) (h : (G.supp z).toFinset ⊆ S) :
        ∑ k ∈ (G.supp z).toFinset, χ k • G.pr k z = ∑ k ∈ S, χ k • G.pr k z :=
      Finset.sum_subset h fun k _ hk => by
        have : G.pr k z = 0 := by by_contra h'; exact hk (by simpa using h')
        rw [this, smul_zero]
    rw [key x (fun _ h => by simp only [S, Finset.mem_union]; tauto),
      key y (fun _ h => by simp only [S, Finset.mem_union]; tauto),
      key (x + y) (fun _ h => by simp only [S, Finset.mem_union]; tauto), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [map_add, smul_add]
  map_smul' r x := by
    let S := (G.supp x).toFinset ∪ (G.supp (r • x)).toFinset
    have key (z : L) (h : (G.supp z).toFinset ⊆ S) :
        ∑ k ∈ (G.supp z).toFinset, χ k • G.pr k z = ∑ k ∈ S, χ k • G.pr k z :=
      Finset.sum_subset h fun k _ hk => by
        have : G.pr k z = 0 := by by_contra h'; exact hk (by simpa using h')
        rw [this, smul_zero]
    rw [key x (fun _ h => by simp only [S, Finset.mem_union]; tauto),
      key (r • x) (fun _ h => by simp only [S, Finset.mem_union]; tauto), RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm]

lemma pr_scl (χ : ι → ℂ) (k : ι) (x : L) : G.pr k (G.scl χ x) = χ k • G.pr k x := by
  change G.pr k (∑ j ∈ (G.supp x).toFinset, χ j • G.pr j x) = _
  rw [map_sum]
  simp only [map_smul, G.idem, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    have : G.pr k x = 0 := by by_contra h'; exact h (by simpa using h')
    rw [this, smul_zero]

/-- A character of the grading group acts by an automorphism. -/
noncomputable def tor (χ : ι → ℂ) (h0 : ∀ k, χ k ≠ 0) (hm : ∀ j k, χ (j + k) = χ j * χ k) : L ≃ₗ⁅ℂ⁆ L :=
  { G.scl χ with
    map_lie' := by
      intro x y
      change G.scl χ ⁅x, y⁆ = ⁅G.scl χ x, G.scl χ y⁆
      refine G.ind (p := fun x => G.scl χ ⁅x, y⁆ = ⁅G.scl χ x, G.scl χ y⁆) (by simp) ?_ x fun j => ?_
      · intro a b ha hb; rw [add_lie, map_add, ha, hb, map_add, add_lie]
      have hj (x) : G.scl χ (G.pr j x) = χ j • G.pr j x := by
        refine G.ext fun k => ?_
        rw [pr_scl, map_smul, G.idem]; split
        · rename_i h; rw [h]
        · simp
      rw [hj, smul_lie]
      refine G.ext fun k => ?_
      obtain ⟨l, rfl⟩ : ∃ l, k = j + l := ⟨k - j, by abel⟩
      rw [pr_scl, G.pr_lie (G.pp j x), map_smul, G.pr_lie (G.pp j x), pr_scl, hm, lie_smul, smul_smul]
    invFun := G.scl fun k => (χ k)⁻¹
    left_inv := by
      intro x; refine G.ext fun k => ?_
      change G.pr k (G.scl _ (G.scl χ x)) = _
      rw [pr_scl, pr_scl, smul_smul, inv_mul_cancel₀ (h0 k), one_smul]
    right_inv := by
      intro x; refine G.ext fun k => ?_
      change G.pr k (G.scl χ (G.scl _ x)) = _
      rw [pr_scl, pr_scl, smul_smul, mul_inv_cancel₀ (h0 k), one_smul] }

lemma pr_tor (χ : ι → ℂ) (h0 : ∀ k, χ k ≠ 0) (hm : ∀ j k, χ (j + k) = χ j * χ k) (k : ι) (x : L) :
    G.pr k (G.tor χ h0 hm x) = χ k • G.pr k x := G.pr_scl χ k x

/-- A graded subspace. -/
def Hom (c : Submodule ℂ L) : Prop := ∀ x ∈ c, ∀ k, G.pr k x ∈ c

end Gr

/-! ### Exponentials of locally nilpotent derivations -/
section Exp
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] (T : Module.End ℂ L)

noncomputable def dv (k : ℕ) : Module.End ℂ L := ((k.factorial : ℂ)⁻¹) • T ^ k

lemma dv_zero : dv T 0 = 1 := by simp [dv]
lemma dv_one : dv T 1 = T := by simp [dv]

variable {T} (hT : ∀ x, ∃ k, (T ^ k) x = 0)
include hT in
lemma dv_ev (x : L) : ∃ a, ∀ k, a ≤ k → dv T k x = 0 := by
  obtain ⟨a, ha⟩ := hT x
  refine ⟨a, fun k hk => ?_⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [dv, add_comm a c, pow_add, ha]

noncomputable def ex : L →ₗ[ℂ] L where
  toFun x := ∑ k ∈ Finset.range (dv_ev hT x).choose, dv T k x
  map_add' x y := by
    have key (z : L) (m : ℕ) (hm : (dv_ev hT z).choose ≤ m) :
        ∑ k ∈ Finset.range (dv_ev hT z).choose, dv T k z = ∑ k ∈ Finset.range m, dv T k z :=
      Finset.sum_subset (by simpa using hm) fun k _ hk => (dv_ev hT z).choose_spec k (by simpa using hk)
    let m := (dv_ev hT x).choose + (dv_ev hT y).choose + (dv_ev hT (x + y)).choose
    rw [key x m (by omega), key y m (by omega), key (x + y) m (by omega), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => map_add _ _ _
  map_smul' r x := by
    have key (z : L) (m : ℕ) (hm : (dv_ev hT z).choose ≤ m) :
        ∑ k ∈ Finset.range (dv_ev hT z).choose, dv T k z = ∑ k ∈ Finset.range m, dv T k z :=
      Finset.sum_subset (by simpa using hm) fun k _ hk => (dv_ev hT z).choose_spec k (by simpa using hk)
    let m := (dv_ev hT x).choose + (dv_ev hT (r • x)).choose
    rw [key x m (by omega), key (r • x) m (by omega), RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _

lemma ex_eq (x : L) {m : ℕ} (hm : ∀ k, m ≤ k → dv T k x = 0) : ex hT x = ∑ k ∈ Finset.range m, dv T k x := by
  change ∑ k ∈ Finset.range (dv_ev hT x).choose, dv T k x = _
  rcases le_total (dv_ev hT x).choose m with h | h
  · exact Finset.sum_subset (by simpa using h) fun k _ hk => (dv_ev hT x).choose_spec k (by simpa using hk)
  · exact (Finset.sum_subset (by simpa using h) fun k _ hk => hm k (by simpa using hk)).symm

lemma dv_lie (hd : ∀ x y, T ⁅x, y⁆ = ⁅T x, y⁆ + ⁅x, T y⁆) (n : ℕ) (x y : L) :
    dv T n ⁅x, y⁆ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅dv T p.1 x, dv T p.2 y⁆ := by
  have hrec (k : ℕ) (z : L) : T (dv T k z) = ((k : ℂ) + 1) • dv T (k + 1) z := by
    have h0 : (T ^ (k + 1)) z = T ((T ^ k) z) := by rw [_root_.pow_succ', Module.End.mul_apply]
    simp only [dv, LinearMap.smul_apply, map_smul, h0, smul_smul, Nat.factorial_succ]
    congr 1
    have h1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h2 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    push_cast; field_simp
  induction n with
  | zero => simp [dv_zero]
  | succ n ih =>
    have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply smul_right_injective L h1
    simp only
    rw [← hrec, ih, map_sum, Finset.smul_sum]
    have e1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, T ⁅dv T p.1 x, dv T p.2 y⁆ =
        ((p.1 : ℂ) + 1) • ⁅dv T (p.1 + 1) x, dv T p.2 y⁆ + ((p.2 : ℂ) + 1) • ⁅dv T p.1 x, dv T (p.2 + 1) y⁆ := by
      intro p _; rw [hd, hrec, hrec, smul_lie, lie_smul]
    have e2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), ((n : ℂ) + 1) • ⁅dv T p.1 x, dv T p.2 y⁆ =
        (p.1 : ℂ) • ⁅dv T p.1 x, dv T p.2 y⁆ + (p.2 : ℂ) • ⁅dv T p.1 x, dv T p.2 y⁆ := by
      intro p hp
      rw [← add_smul]; congr 1
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      exact_mod_cast this.symm
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.Nat.sum_antidiagonal_succ]; simp
    · rw [Finset.Nat.sum_antidiagonal_succ']; simp

lemma sum_box {M : Type} [AddCommMonoid M] (F : ℕ → ℕ → M) {a b : ℕ} (ha : ∀ i j, a ≤ i → F i j = 0)
    (hb : ∀ i j, b ≤ j → F i j = 0) :
    ∑ n ∈ Finset.range (a + b), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p.1 p.2 =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, F i j := by
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.2) ?_ ?_ ?_ ?_
  · rintro ⟨n, p⟩ h h'
    simp only [Finset.mem_product, Finset.mem_range]
    constructor
    · by_contra hh; exact h' (ha _ _ (not_lt.mp hh))
    · by_contra hh; exact h' (hb _ _ (not_lt.mp hh))
  · rintro ⟨n, p⟩ h _ ⟨m, q⟩ h' _ hpq
    simp only [Finset.mem_sigma] at h h' hpq
    subst hpq
    have := (Finset.HasAntidiagonal.mem_antidiagonal.mp h.2).symm.trans
      (Finset.HasAntidiagonal.mem_antidiagonal.mp h'.2)
    subst this; rfl
  · rintro ⟨i, j⟩ h h'
    simp only [Finset.mem_product, Finset.mem_range] at h
    exact ⟨⟨i + j, (i, j)⟩, by simp; omega, h', rfl⟩
  · rintro ⟨n, p⟩ _ _; rfl

lemma ex_lie (hd : ∀ x y, T ⁅x, y⁆ = ⁅T x, y⁆ + ⁅x, T y⁆) (x y : L) : ex hT ⁅x, y⁆ = ⁅ex hT x, ex hT y⁆ := by
  obtain ⟨a, ha⟩ := dv_ev hT x
  obtain ⟨b, hb⟩ := dv_ev hT y
  have hab : ∀ k, a + b ≤ k → dv T k ⁅x, y⁆ = 0 := by
    intro k hk
    rw [dv_lie hd]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rcases le_or_gt a p.1 with h | h
    · rw [ha _ h, zero_lie]
    · rw [hb p.2 (by omega), lie_zero]
  rw [ex_eq hT _ hab, ex_eq hT x ha, ex_eq hT y hb, sum_lie_sum]
  simp only [dv_lie hd]
  exact sum_box (fun i j => ⁅dv T i x, dv T j y⁆) (fun i j h => by rw [ha i h, zero_lie])
    (fun i j h => by rw [hb j h, lie_zero])

include hT in
lemma neg_nil : ∀ x, ∃ k, ((-T) ^ k) x = 0 := by
  intro x; obtain ⟨k, hk⟩ := hT x
  refine ⟨k, ?_⟩
  rw [neg_pow]; rcases neg_one_pow_eq_or (Module.End ℂ L) k with h | h <;> simp [h, hk]

lemma dv_neg (k : ℕ) (x : L) : dv (-T) k x = (-1 : ℂ) ^ k • dv T k x := by
  have : (-T) ^ k = ((-1 : ℂ) ^ k) • T ^ k := by rw [← neg_one_smul ℂ T, smul_pow]
  rw [dv, this, dv, smul_comm]; rfl

lemma ex_inv (x : L) : ex (neg_nil hT) (ex hT x) = x := by
  obtain ⟨a, ha⟩ := dv_ev hT x
  have hcomm (i j : ℕ) : dv T i (dv T j x) = ((i + j).choose i : ℂ) • dv T (i + j) x := by
    simp only [dv, LinearMap.smul_apply, map_smul, smul_smul, ← Module.End.mul_apply, ← pow_add]
    congr 1
    have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    have h2 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h3 : ((i + j).factorial : ℂ) ≠ 0 := by exact_mod_cast (i + j).factorial_ne_zero
    have h4 := Nat.add_choose_mul_factorial_mul_factorial i j
    rw [← Nat.choose_symm_add] at h4
    have h5 : ((i + j).choose i : ℂ) * i.factorial * j.factorial = (i + j).factorial := by exact_mod_cast h4
    rw [← h5]; field_simp
    have : ((i + j).choose i : ℂ) ≠ 0 := by
      intro h; rw [h] at h5; simp at h5; exact h3 h5.symm
    field_simp
  rw [ex_eq hT x ha, map_sum]
  have h1 : ∀ j ∈ Finset.range a, ex (neg_nil hT) (dv T j x) = ∑ i ∈ Finset.range a, dv (-T) i (dv T j x) := by
    intro j _
    refine ex_eq _ _ fun k hk => ?_
    rw [dv_neg, hcomm, ha _ (by omega), smul_zero, smul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm,
    ← sum_box (fun i j => dv (-T) i (dv T j x)) (a := a) (b := a)
      (fun i j h => by rw [dv_neg, hcomm, ha _ (by omega), smul_zero, smul_zero])
      (fun i j h => by rw [ha j h, map_zero])]
  have h2 : ∀ n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, dv (-T) p.1 (dv T p.2 x) = if n = 0 then x else 0 := by
    intro n
    have : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, dv (-T) p.1 (dv T p.2 x) = ((-1 : ℂ) ^ p.1 * (n.choose p.1 : ℂ)) • dv T n x := by
      intro p hp
      rw [dv_neg, hcomm, smul_smul, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    rw [Finset.sum_congr rfl this, ← Finset.sum_smul]
    have h3 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((-1 : ℂ) ^ p.1 * (n.choose p.1 : ℂ)) = (-1 + 1) ^ n := by
      rw [(Commute.all (-1 : ℂ) 1).add_pow', ]
      refine Finset.sum_congr rfl fun p _ => by simp [mul_comm]
    rw [h3]; rcases n with _ | n
    · simp [dv_zero]
    · simp
  rw [Finset.sum_congr rfl fun n _ => h2 n, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    have : a = 0 := by simpa using h
    subst this
    simpa [dv_zero] using (ha 0 le_rfl).symm

noncomputable def exE (hd : ∀ x y, T ⁅x, y⁆ = ⁅T x, y⁆ + ⁅x, T y⁆) : L ≃ₗ⁅ℂ⁆ L :=
  { ex hT with
    map_lie' := by intro x y; exact ex_lie hT hd x y
    invFun := ex (neg_nil hT)
    left_inv := ex_inv hT
    right_inv := by
      intro x
      have h := ex_inv (neg_nil hT) x
      have e : ∀ y, ex (neg_nil (neg_nil hT)) y = ex hT y := by
        intro y
        obtain ⟨a, ha⟩ := dv_ev hT y
        rw [ex_eq hT y ha, ex_eq _ y (m := a) (by simpa using ha)]; simp
      rw [e] at h; exact h }

end Exp
end KMC
end

/-! ### Part: Top -/
section
namespace KMC
open Module

/-- A polynomial family of vectors that is independent at `0` is independent somewhere else. -/
lemma poly_li {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V] (v : ℕ → ι → V) (M : ℕ)
    (h : LinearIndependent ℂ (v 0)) :
    ∃ σ : ℂ, σ ≠ 0 ∧ LinearIndependent ℂ fun i => ∑ m ∈ Finset.range (M + 1), σ ^ m • v m i := by
  obtain ⟨f, hf⟩ : ∃ f : V →ₗ[ℂ] (ι → ℂ), ∀ i, f (v 0 i) = Pi.single i 1 := by
    obtain ⟨f, hf⟩ := ((Finsupp.linearCombination ℂ fun i => (Pi.single i 1 : ι → ℂ)).comp h.repr).exists_extend
    refine ⟨f, fun i => ?_⟩
    let x : Submodule.span ℂ (Set.range (v 0)) := ⟨v 0 i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hh := DFunLike.congr_fun hf x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h.repr_eq_single i x rfl] at hh
    simpa [x] using hh
  let P : Matrix ι ι (Polynomial ℂ) := Matrix.of fun i j =>
    ∑ m ∈ Finset.range (M + 1), Polynomial.X ^ m * Polynomial.C (f (v m i) j)
  have ev (σ : ℂ) : P.det.eval σ = (Matrix.of fun i => f (∑ m ∈ Finset.range (M + 1), σ ^ m • v m i)).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [P, Matrix.map_apply, RingHom.mapMatrix_apply, Matrix.of_apply, Polynomial.coe_evalRingHom, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have e0 : P.det.eval 0 = 1 := by
    rw [ev]
    have : (Matrix.of fun i => f (∑ m ∈ Finset.range (M + 1), (0 : ℂ) ^ m • v m i)) = 1 := by
      ext i j
      have e : ∑ m ∈ Finset.range (M + 1), (0 : ℂ) ^ m • v m i = v 0 i := by
        rw [Finset.sum_range_succ']; simp
      change f (∑ m ∈ Finset.range (M + 1), (0 : ℂ) ^ m • v m i) j = _
      rw [e, hf]
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, Matrix.det_one]
  have hP : P.det ≠ 0 := by intro h0; rw [h0] at e0; simp at e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ, σ ∉ (insert 0 P.det.roots.toFinset : Finset ℂ) := Infinite.exists_notMem_finset _
  rw [Finset.mem_insert, not_or] at hσ
  refine ⟨σ, hσ.1, ?_⟩
  have hd : (Matrix.of fun i => f (∑ m ∈ Finset.range (M + 1), σ ^ m • v m i)).det ≠ 0 := by
    rw [← ev]; intro h0; exact hσ.2 (by simp [hP, Polynomial.IsRoot, h0])
  exact LinearIndependent.of_comp f (Matrix.linearIndependent_rows_of_det_ne_zero hd)

namespace Gr
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] (G : Gr ℤ L)

def Up (m : ℤ) : Submodule ℂ L where
  carrier := {x | ∀ k < m, G.pr k x = 0}
  add_mem' := by intro x y hx hy k hk; rw [map_add, hx k hk, hy k hk, add_zero]
  zero_mem' := by intro k _; simp
  smul_mem' := by intro r x hx k hk; rw [map_smul, hx k hk, smul_zero]

def Lo (m : ℤ) : Submodule ℂ L where
  carrier := {x | ∀ k, m < k → G.pr k x = 0}
  add_mem' := by intro x y hx hy k hk; rw [map_add, hx k hk, hy k hk, add_zero]
  zero_mem' := by intro k _; simp
  smul_mem' := by intro r x hx k hk; rw [map_smul, hx k hk, smul_zero]

lemma Up_anti {m m' : ℤ} (h : m ≤ m') : G.Up m' ≤ G.Up m := fun _ hx k hk => hx k (by omega)
lemma Lo_mono {m m' : ℤ} (h : m ≤ m') : G.Lo m ≤ G.Lo m' := fun _ hx k hk => hx k (by omega)
lemma Up_Lo {m k : ℤ} (h : k < m) {x : L} (h1 : x ∈ G.Up m) (h2 : x ∈ G.Lo k) : x = 0 :=
  G.ext fun j => by
    rw [map_zero]; rcases lt_or_ge j m with h3 | h3
    · exact h1 j h3
    · exact h2 j (by omega)
lemma hom_Up {m k : ℤ} (h : m ≤ k) {x : L} (hx : G.pr k x = x) : x ∈ G.Up m := fun _ hj => G.ne (by omega) hx
lemma hom_Lo {m k : ℤ} (h : k ≤ m) {x : L} (hx : G.pr k x = x) : x ∈ G.Lo m := fun _ hj => G.ne (by omega) hx
lemma Up_hom (m : ℤ) : G.Hom (G.Up m) := by
  intro x hx k j hj; rw [G.idem]; split
  · rename_i h; subst h; exact hx _ hj
  · rfl
lemma exists_Lo (x : L) : ∃ m, x ∈ G.Lo m := by
  obtain ⟨m, hm⟩ := (G.supp x).bddAbove
  exact ⟨m, fun k hk => by by_contra h; exact absurd (hm h) (by omega)⟩

/-- Graded subspaces are determined by their homogeneous elements. -/
lemma Hom.le {c d : Submodule ℂ L} (hc : G.Hom c) (h : ∀ k x, x ∈ c → G.pr k x = x → x ∈ d) : c ≤ d := by
  intro x hx
  rw [← G.sum x]
  exact d.sum_mem fun k _ => h k _ (hc x hx k) (G.pp k x)

lemma box_fin (a b : ℤ) : Module.Finite ℂ (G.Up a ⊓ G.Lo b : Submodule ℂ L) := by
  haveI := G.fin
  have : (G.Up a ⊓ G.Lo b : Submodule ℂ L) ≤ ⨆ k : Finset.Icc a b, LinearMap.range (G.pr k) := by
    intro x hx
    rw [← G.sum' x (s := Finset.Icc a b)]
    · exact Submodule.sum_mem _ fun k hk =>
        Submodule.mem_iSup_of_mem (⟨k, hk⟩ : Finset.Icc a b) ⟨x, rfl⟩
    · intro k hk
      rw [Finset.mem_Icc, not_and_or] at hk
      rcases hk with hk | hk
      · exact hx.1 k (by omega)
      · exact hx.2 k (by omega)
  exact Submodule.finiteDimensional_of_le this

lemma sub_fin {c : Submodule ℂ L} {a : ℤ} (h : c ≤ G.Up a) (b : ℤ) : Module.Finite ℂ (c ⊓ G.Lo b : Submodule ℂ L) := by
  haveI := G.box_fin a b
  exact Submodule.finiteDimensional_of_le (inf_le_inf_right _ h)

/-- Span of the highest terms. -/
def top (c : Submodule ℂ L) : Submodule ℂ L where
  carrier := {x | ∀ k, ∃ y ∈ c, y ∈ G.Lo k ∧ G.pr k y = G.pr k x}
  add_mem' := by
    intro x x' hx hx' k
    obtain ⟨y, h1, h2, h3⟩ := hx k
    obtain ⟨y', h1', h2', h3'⟩ := hx' k
    exact ⟨y + y', c.add_mem h1 h1', (G.Lo k).add_mem h2 h2', by rw [map_add, map_add, h3, h3']⟩
  zero_mem' := fun k => ⟨0, c.zero_mem, (G.Lo k).zero_mem, rfl⟩
  smul_mem' := by
    intro r x hx k
    obtain ⟨y, h1, h2, h3⟩ := hx k
    exact ⟨r • y, c.smul_mem r h1, (G.Lo k).smul_mem r h2, by rw [map_smul, map_smul, h3]⟩

lemma top_hom (c : Submodule ℂ L) : G.Hom (G.top c) := by
  intro x hx k j
  rw [G.idem]
  by_cases h : j = k
  · subst h; rw [if_pos rfl]; exact hx j
  · rw [if_neg h]; exact ⟨0, c.zero_mem, (G.Lo j).zero_mem, map_zero _⟩

lemma top_Up {c : Submodule ℂ L} {a : ℤ} (h : c ≤ G.Up a) : G.top c ≤ G.Up a := by
  intro x hx k hk
  obtain ⟨y, h1, -, h3⟩ := hx k
  rw [← h3, h h1 k hk]

lemma top_mono {c d : Submodule ℂ L} (h : c ≤ d) : G.top c ≤ G.top d := fun _ hx k => by
  obtain ⟨y, h1, h2⟩ := hx k; exact ⟨y, h h1, h2⟩

lemma le_top {c : Submodule ℂ L} (hc : G.Hom c) : c ≤ G.top c := fun x hx k =>
  ⟨G.pr k x, hc x hx k, G.hom_Lo le_rfl (G.pp k x), G.pp k x⟩

lemma step (c : Submodule ℂ L) {a : ℤ} (h : c ≤ G.Up a) (k : ℤ) :
    finrank ℂ (c ⊓ G.Lo k : Submodule ℂ L) =
      finrank ℂ ((c ⊓ G.Lo k).map (G.pr k)) + finrank ℂ (c ⊓ G.Lo (k - 1) : Submodule ℂ L) := by
  haveI := G.sub_fin h k
  have h1 := LinearMap.finrank_range_add_finrank_ker ((G.pr k).domRestrict (c ⊓ G.Lo k))
  rw [LinearMap.range_domRestrict] at h1
  rw [← h1]; congr 1
  have e : (LinearMap.ker ((G.pr k).domRestrict (c ⊓ G.Lo k))).map (c ⊓ G.Lo k).subtype = c ⊓ G.Lo (k - 1) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.subtype_apply,
      Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j hj => ?_⟩
      rcases eq_or_ne j k with rfl | h
      · exact h3
      · exact h2 j (by omega)
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, G.Lo_mono (by omega) h2⟩, h2 k (by omega)⟩
  rw [← e]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (c ⊓ G.Lo k).subtype (Submodule.subtype_injective _)
    (LinearMap.ker ((G.pr k).domRestrict (c ⊓ G.Lo k)))))

lemma top_pr (c : Submodule ℂ L) (k : ℤ) : (G.top c ⊓ G.Lo k).map (G.pr k) = (c ⊓ G.Lo k).map (G.pr k) := by
  ext x; constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    obtain ⟨z, h3, h4, h5⟩ := h1 k
    exact ⟨z, ⟨h3, h4⟩, h5⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    refine ⟨G.pr k y, ⟨fun j => ?_, G.hom_Lo le_rfl (G.pp k y)⟩, G.pp k y⟩
    change ∃ z ∈ c, z ∈ G.Lo j ∧ G.pr j z = G.pr j (G.pr k y)
    rw [G.idem]
    by_cases h : j = k
    · subst h; rw [if_pos rfl]; exact ⟨y, h1, h2, rfl⟩
    · rw [if_neg h]; exact ⟨0, c.zero_mem, (G.Lo j).zero_mem, map_zero _⟩

/-- Passing to highest terms keeps all dimensions. -/
lemma top_rank {c : Submodule ℂ L} {a : ℤ} (h : c ≤ G.Up a) (k : ℤ) :
    finrank ℂ (G.top c ⊓ G.Lo k : Submodule ℂ L) = finrank ℂ (c ⊓ G.Lo k : Submodule ℂ L) := by
  have bot (d : Submodule ℂ L) (hd : d ≤ G.Up a) (k : ℤ) (hk : k < a) : d ⊓ G.Lo k = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx => G.Up_Lo hk (hd hx.1) hx.2
  have key : ∀ m : ℕ, ∀ k : ℤ, k = a - 1 + m →
      finrank ℂ (G.top c ⊓ G.Lo k : Submodule ℂ L) = finrank ℂ (c ⊓ G.Lo k : Submodule ℂ L) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [bot _ h k (by push_cast at hk; omega), bot _ (G.top_Up h) k (by push_cast at hk; omega)]
    | succ m ih =>
      intro k hk
      rw [G.step _ (G.top_Up h), G.step _ h, G.top_pr, ih (k - 1) (by push_cast at hk; omega)]
  rcases lt_or_ge k a with hk | hk
  · rw [bot _ h k hk, bot _ (G.top_Up h) k hk]
  · exact key (k - a + 1).toNat k (by rw [Int.toNat_of_nonneg (by omega)]; ring)

/-- Scaling by powers of `τ`. -/
noncomputable def th (τ : ℂ) (h : τ ≠ 0) : L ≃ₗ⁅ℂ⁆ L :=
  G.tor (fun k => τ ^ k) (fun k => zpow_ne_zero k h) (fun j k => zpow_add₀ h j k)
lemma pr_th (τ : ℂ) (h : τ ≠ 0) (k : ℤ) (x : L) : G.pr k (G.th τ h x) = τ ^ k • G.pr k x := G.pr_tor _ _ _ k x

set_option maxHeartbeats 1000000 in
/-- Limit lemma: transversality to a finite-dimensional space is open. -/
lemma lim {c : Submodule ℂ L} {a : ℤ} (h : c ≤ G.Up a) (Y : Submodule ℂ L) [Module.Finite ℂ Y]
    (hd : G.top c ⊓ Y = ⊥) :
    ∃ (τ : ℂ) (hτ : τ ≠ 0), c.map (G.th τ hτ : L →ₗ[ℂ] L) ⊓ Y = ⊥ := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, Y ≤ G.Lo K := by
    obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional Y).mpr inferInstance
    choose m hm using G.exists_Lo
    obtain ⟨K, hK⟩ := (s.image m).bddAbove
    refine ⟨K, hs ▸ Submodule.span_le.mpr fun x hx => G.Lo_mono (hK ?_) (hm x)⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem m hx)
  haveI := G.sub_fin h K
  haveI := G.sub_fin (G.top_Up h) K
  -- linear choice of lifts
  have lift (k : ℤ) : ∃ S : L →ₗ[ℂ] L, ∀ x ∈ G.top c, S x ∈ c ∧ S x ∈ G.Lo k ∧ G.pr k (S x) = G.pr k x := by
    let Q := (c ⊓ G.Lo k).map (G.pr k)
    obtain ⟨r, hr⟩ := ((G.pr k).submoduleMap (c ⊓ G.Lo k)).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (LinearMap.submoduleMap_surjective _ _))
    obtain ⟨q, hq⟩ := Q.subtype.exists_leftInverse_of_injective Q.ker_subtype
    refine ⟨(c ⊓ G.Lo k).subtype ∘ₗ r ∘ₗ q ∘ₗ G.pr k, fun x hx => ?_⟩
    have hx' : G.pr k x ∈ Q := by obtain ⟨y, h1, h2, h3⟩ := hx k; exact ⟨y, ⟨h1, h2⟩, h3⟩
    have h1 : q (G.pr k x) = ⟨_, hx'⟩ := LinearMap.congr_fun hq ⟨_, hx'⟩
    refine ⟨(r (q (G.pr k x))).2.1, (r (q (G.pr k x))).2.2, ?_⟩
    have h2 := LinearMap.congr_fun hr ⟨_, hx'⟩
    change G.pr k (r (q (G.pr k x))).1 = _
    rw [h1]; exact congrArg Subtype.val h2
  choose S hS using lift
  let bu := Module.finBasis ℂ (G.top c ⊓ G.Lo K : Submodule ℂ L)
  let bY := Module.finBasis ℂ Y
  let I := Finset.Icc a K
  let v (m : ℕ) : Fin (finrank ℂ (G.top c ⊓ G.Lo K : Submodule ℂ L)) ⊕ Fin (finrank ℂ Y) → L :=
    Sum.elim (fun i => ∑ k ∈ I, G.pr (k - m) (S k (bu i))) (fun j => if m = 0 then (bY j : L) else 0)
  have hbu (i) : (bu i : L) ∈ G.top c := (bu i).2.1
  have v0 : v 0 = Sum.elim (fun i => (bu i : L)) (fun j => (bY j : L)) := by
    funext x; rcases x with i | j
    · simp only [v, Sum.elim_inl, Nat.cast_zero, sub_zero]
      rw [Finset.sum_congr rfl fun k _ => (hS k _ (hbu i)).2.2]
      refine G.sum' _ fun k hk => ?_
      rw [Finset.mem_Icc, not_and_or] at hk
      rcases hk with hk | hk
      · exact G.top_Up h (hbu i) k (by omega)
      · exact (bu i).2.2 k (by omega)
    · simp [v]
  have l1 : LinearIndependent ℂ (fun i => (bu i : L)) :=
    bu.linearIndependent.map' (G.top c ⊓ G.Lo K).subtype (Submodule.ker_subtype _)
  have l2 : LinearIndependent ℂ (fun i => (bY i : L)) :=
    bY.linearIndependent.map' Y.subtype (Submodule.ker_subtype _)
  have li0 : LinearIndependent ℂ (v 0) := by
    rw [v0]
    refine LinearIndependent.sum_type l1 l2 ?_
    have e1 : Submodule.span ℂ (Set.range fun i => (bu i : L)) ≤ G.top c :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hbu i)
    have e2 : Submodule.span ℂ (Set.range fun i => (bY i : L)) ≤ Y :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bY i).2)
    exact (disjoint_iff.mpr hd).mono e1 e2
  obtain ⟨σ, hσ, li⟩ := poly_li v (K - a).toNat li0
  have hτ : σ⁻¹ ≠ 0 := inv_ne_zero hσ
  refine ⟨σ⁻¹, hτ, ?_⟩
  set θ := G.th σ⁻¹ hτ
  let w (i) := ∑ m ∈ Finset.range ((K - a).toNat + 1), σ ^ m • v m (Sum.inl i)
  have hw (i) : w i = θ (∑ k ∈ I, σ ^ k • S k (bu i)) := by
    have e (k) (hk : k ∈ I) : ∑ m ∈ Finset.range ((K - a).toNat + 1), σ ^ m • G.pr (k - m) (S k (bu i)) =
        θ (σ ^ k • S k (bu i)) := by
      rw [Finset.mem_Icc] at hk
      refine G.ext fun l => ?_
      rw [G.pr_th, map_smul, map_sum, smul_smul, inv_zpow, ← zpow_neg, ← zpow_add₀ hσ]
      simp only [map_smul, G.idem, smul_ite, smul_zero]
      by_cases hl : a ≤ l ∧ l ≤ k
      · rw [Finset.sum_eq_single (k - l).toNat]
        · have e1 : k - ((k - l).toNat : ℤ) = l := by rw [Int.toNat_of_nonneg (by omega)]; ring
          rw [e1, if_pos rfl, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
          congr 2; ring
        · intro m _ hm; rw [if_neg]; omega
        · intro hm; exfalso; apply hm; rw [Finset.mem_range]; omega
      · have : G.pr l (S k (bu i)) = 0 := by
          rw [not_and_or] at hl; rcases hl with hl | hl
          · exact h (hS k _ (hbu i)).1 l (by omega)
          · exact (hS k _ (hbu i)).2.1 l (by omega)
        rw [this, smul_zero]
        refine Finset.sum_eq_zero fun m _ => ?_
        split
        · rename_i h'; rw [← h', this, smul_zero]
        · rfl
    simp only [w, v, Sum.elim_inl, Finset.smul_sum]
    rw [Finset.sum_comm, map_sum]
    exact Finset.sum_congr rfl e
  have liw : LinearIndependent ℂ w := li.comp _ Sum.inl_injective
  let B : Submodule ℂ L := (c ⊓ G.Lo K).map (θ : L →ₗ[ℂ] L)
  have hwB (i) : w i ∈ B := by
    rw [hw]
    refine Submodule.mem_map_of_mem (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_)
    exact ⟨(hS k _ (hbu i)).1, G.Lo_mono (Finset.mem_Icc.mp hk).2 (hS k _ (hbu i)).2.1⟩
  have hinj : Function.Injective (θ : L →ₗ[ℂ] L) := θ.injective
  have rB : finrank ℂ B = finrank ℂ (G.top c ⊓ G.Lo K : Submodule ℂ L) := by
    rw [G.top_rank h]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm
  have sB : Submodule.span ℂ (Set.range w) = B := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hwB i)) ?_
    rw [finrank_span_eq_card liw, Fintype.card_fin, rB]
  have sY : Y ≤ Submodule.span ℂ (Set.range fun j => ∑ m ∈ Finset.range ((K - a).toNat + 1), σ ^ m • v m (Sum.inr j)) := by
    intro y hy
    have e (j) : ∑ m ∈ Finset.range ((K - a).toNat + 1), σ ^ m • v m (Sum.inr j) = (bY j : L) := by
      rw [Finset.sum_range_succ']; simp [v]
    simp only [e]
    have := congrArg Subtype.val (bY.sum_repr ⟨y, hy⟩)
    rw [← show _ = y from this, AddSubmonoidClass.coe_finset_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have dj : Disjoint B (Submodule.span ℂ (Set.range fun j => ∑ m ∈ Finset.range ((K - a).toNat + 1), σ ^ m • v m (Sum.inr j))) := by
    rw [← sB]
    exact ((linearIndependent_sum.mp li).2.2)
  rw [Submodule.eq_bot_iff]
  rintro x ⟨⟨y, hy, rfl⟩, hx⟩
  refine Submodule.disjoint_def.mp dj _ ⟨y, ⟨hy, fun k hk => ?_⟩, rfl⟩ (sY hx)
  have := hK hx k hk
  change G.pr k (θ y) = 0 at this
  rw [G.pr_th] at this
  exact (smul_eq_zero.mp this).resolve_left (zpow_ne_zero _ hτ)

end Gr
end KMC
end

/-! ### Part: Deg -/
section
namespace KMC
open Module
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

/-- Span of brackets. -/
def br (p q : Submodule ℂ L) : Submodule ℂ L := Submodule.span ℂ {z | ∃ x ∈ p, ∃ y ∈ q, ⁅x, y⁆ = z}
lemma br_mem {p q : Submodule ℂ L} {x y : L} (hx : x ∈ p) (hy : y ∈ q) : ⁅x, y⁆ ∈ br p q :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
lemma br_le {p q r : Submodule ℂ L} : br p q ≤ r ↔ ∀ x ∈ p, ∀ y ∈ q, ⁅x, y⁆ ∈ r :=
  ⟨fun h _ hx _ hy => h (br_mem hx hy), fun h => Submodule.span_le.mpr (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy)⟩
/-- Derived series of a subspace. -/
def dr (c : Submodule ℂ L) : ℕ → Submodule ℂ L
  | 0 => c
  | j + 1 => br (dr c j) (dr c j)

lemma dr_mono {c d : Submodule ℂ L} (h : c ≤ d) (j : ℕ) : dr c j ≤ dr d j := by
  induction j with
  | zero => exact h
  | succ j ih => exact br_le.mpr fun x hx y hy => br_mem (ih hx) (ih hy)

lemma dr_map (g : L ≃ₗ⁅ℂ⁆ L) (c : Submodule ℂ L) (j : ℕ) :
    dr (c.map (g : L →ₗ[ℂ] L)) j ≤ (dr c j).map (g : L →ₗ[ℂ] L) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    refine br_le.mpr fun x hx y hy => ?_
    obtain ⟨u, hu, rfl⟩ := ih hx
    obtain ⟨v, hv, rfl⟩ := ih hy
    exact ⟨⁅u, v⁆, br_mem hu hv, g.map_lie u v⟩

namespace Gr
variable (G : Gr ℤ L)

lemma lie_Lo {j k : ℤ} {x y : L} (hx : x ∈ G.Lo j) (hy : y ∈ G.Lo k) :
    ⁅x, y⁆ ∈ G.Lo (j + k) ∧ G.pr (j + k) ⁅x, y⁆ = ⁅G.pr j x, G.pr k y⁆ := by
  have key (l : ℤ) : G.pr l ⁅x, y⁆ = ∑ i ∈ (G.supp x).toFinset, ⁅G.pr i x, G.pr (l - i) y⁆ := by
    conv_lhs => rw [← G.sum x, sum_lie, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := G.pr_lie (G.pp i x) (l - i) y
    rwa [add_sub_cancel] at this
  constructor
  · intro l hl
    rw [key]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases lt_or_ge j i with h | h
    · rw [hx i h, zero_lie]
    · rw [hy (l - i) (by omega), lie_zero]
  · rw [key, Finset.sum_eq_single j]
    · rw [add_sub_cancel_left]
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with h | h
      · rw [hy (j + k - i) (by omega), lie_zero]
      · rw [hx i h, zero_lie]
    · intro h
      have : G.pr j x = 0 := by by_contra h'; exact h (by simpa using h')
      rw [this, zero_lie]

lemma top_lie {p q : Submodule ℂ L} {x y : L} (hx : x ∈ G.top p) (hy : y ∈ G.top q) : ⁅x, y⁆ ∈ G.top (br p q) := by
  rw [← G.sum x, ← G.sum y, sum_lie_sum]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  obtain ⟨u, h1, h2, h3⟩ := hx j
  obtain ⟨v, h4, h5, h6⟩ := hy k
  have h7 := G.lie_Lo h2 h5
  have h8 := G.lie j k _ _ (G.pp j x) (G.pp k y)
  intro l
  by_cases hl : l = j + k
  · subst hl
    exact ⟨⁅u, v⁆, br_mem h1 h4, h7.1, by rw [h7.2, h8, h3, h6]⟩
  · exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, by rw [map_zero, G.ne hl h8]⟩

lemma dr_top (c : Submodule ℂ L) (j : ℕ) : dr (G.top c) j ≤ G.top (dr c j) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact br_le.mpr fun x hx y hy => G.top_lie (ih hx) (ih hy)

lemma top_Up1 {c : Submodule ℂ L} {m : ℤ} (h : c ⊓ G.Lo m = ⊥) : G.top c ≤ G.Up (m + 1) := by
  intro x hx k hk
  obtain ⟨y, h1, h2, h3⟩ := hx k
  have : y = 0 := (Submodule.eq_bot_iff _).mp h y ⟨h1, G.Lo_mono (by omega) h2⟩
  rw [← h3, this, map_zero]

/-- The opposite grading. -/
def op : Gr ℤ L where
  pr k := G.pr (-k)
  idem j k x := by rw [G.idem]; simp only [neg_inj]
  supp x := by
    refine Set.Finite.subset ((G.supp x).image Neg.neg) fun k hk => ⟨-k, hk, neg_neg k⟩
  sum x := by
    have h := Set.Finite.subset ((G.supp x).image Neg.neg) fun k (hk : G.pr (-k) x ≠ 0) => ⟨-k, hk, neg_neg k⟩
    conv_rhs => rw [← G.sum x]
    refine Finset.sum_bij (fun k _ => -k) ?_ (fun _ _ _ _ h => neg_injective h) ?_ fun _ _ => rfl
    · intro k hk; simpa using hk
    · intro k hk; exact ⟨-k, by simpa using hk, neg_neg k⟩
  lie j k x y hx hy := by rw [neg_add]; exact G.lie _ _ _ _ hx hy
  fin k := G.fin _

/-- Automorphisms that preserve the filtration. -/
def Pres (g : L ≃ₗ⁅ℂ⁆ L) : Prop := ∀ m x, x ∈ G.Up m ↔ g x ∈ G.Up m
lemma Pres.trans {g g' : L ≃ₗ⁅ℂ⁆ L} (h : G.Pres g) (h' : G.Pres g') : G.Pres (g.trans g') :=
  fun m x => (h m x).trans (h' m (g x))
lemma pres_th (τ : ℂ) (hτ : τ ≠ 0) : G.Pres (G.th τ hτ) := by
  intro m x
  refine forall₂_congr fun k _ => ?_
  rw [G.pr_th, smul_eq_zero, or_iff_right (zpow_ne_zero _ hτ)]

/-- `Good c`: some filtered automorphism makes `c` transversal to the negative part. -/
def Good (c : Submodule ℂ L) : Prop := ∃ g : L ≃ₗ⁅ℂ⁆ L, G.Pres g ∧ c.map (g : L →ₗ[ℂ] L) ⊓ G.Lo (-1) = ⊥

lemma good_top {c : Submodule ℂ L} {a : ℤ} (h : c ≤ G.Up a) (hg : G.Good (G.top c)) : G.Good c := by
  obtain ⟨g, hg, hd⟩ := hg
  haveI := G.box_fin a (-1)
  let Y := (G.Up a ⊓ G.Lo (-1) : Submodule ℂ L).map (g.symm : L →ₗ[ℂ] L)
  have hY : G.top c ⊓ Y = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx, y, hy, rfl⟩
    have := (Submodule.eq_bot_iff _).mp hd y ⟨⟨_, hx, g.apply_symm_apply y⟩, hy.2⟩
    rw [this, map_zero]
  haveI : Module.Finite ℂ Y := Module.Finite.map _ _
  obtain ⟨τ, hτ, h1⟩ := G.lim h Y hY
  refine ⟨(G.th τ hτ).trans g, Pres.trans G (G.pres_th τ hτ) hg, ?_⟩
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨⟨x, hx, rfl⟩, h2⟩
  have h3 : G.th τ hτ x ∈ G.Up a := (G.pres_th τ hτ a x).mp (h hx)
  have h4 := (Submodule.eq_bot_iff _).mp h1 (G.th τ hτ x) ⟨⟨x, hx, rfl⟩, ⟨g (G.th τ hτ x), ⟨(hg a _).mp h3, h2⟩,
    g.symm_apply_apply _⟩⟩
  change g (G.th τ hτ x) = 0
  rw [h4, map_zero]

lemma good_map {c : Submodule ℂ L} {e : L ≃ₗ⁅ℂ⁆ L} (he : G.Pres e) (h : G.Good (c.map (e : L →ₗ[ℂ] L))) : G.Good c := by
  obtain ⟨g, hg, hd⟩ := h
  refine ⟨e.trans g, Pres.trans G he hg, ?_⟩
  rw [← Submodule.map_comp] at hd
  exact hd

section Raise
variable {E : L} (hE : G.pr 1 E = E) (hT : ∀ x, ∃ k, ((LieAlgebra.ad ℂ L E) ^ k) x = 0)

include hE in
lemma pow_Up {m : ℤ} {x : L} (hx : x ∈ G.Up m) (k : ℕ) : ((LieAlgebra.ad ℂ L E) ^ k) x ∈ G.Up (m + k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    intro l hl
    rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
    have := G.pr_lie hE (l - 1) (((LieAlgebra.ad ℂ L E) ^ k) x)
    rw [add_sub_cancel] at this
    rw [this, ih (l - 1) (by push_cast at hl; omega), lie_zero]

/-- The automorphism `exp (ad E)`. -/
noncomputable def xp : L ≃ₗ⁅ℂ⁆ L := exE hT fun x y => by
  simp only [LieAlgebra.ad_apply]; rw [leibniz_lie]

include hE in
lemma xp_Up {m : ℤ} {x : L} (hx : x ∈ G.Up m) :
    xp hT x - x ∈ G.Up (m + 1) ∧ xp hT x - x - ⁅E, x⁆ ∈ G.Up (m + 2) := by
  obtain ⟨a, ha⟩ := dv_ev hT x
  have h1 : xp hT x = ∑ k ∈ Finset.range (a + 2), dv (LieAlgebra.ad ℂ L E) k x :=
    ex_eq hT x fun k hk => ha k (by omega)
  have h2 (k : ℕ) : dv (LieAlgebra.ad ℂ L E) k x ∈ G.Up (m + k) :=
    Submodule.smul_mem _ _ (G.pow_Up hE hx k)
  have h3 : xp hT x - x - ⁅E, x⁆ = ∑ k ∈ Finset.range a, dv (LieAlgebra.ad ℂ L E) (k + 2) x := by
    rw [h1, Finset.sum_range_succ', Finset.sum_range_succ', dv_zero]
    simp only [zero_add, dv_one, Module.End.one_apply, LieAlgebra.ad_apply]; abel
  have h4 : xp hT x - x - ⁅E, x⁆ ∈ G.Up (m + 2) := by
    rw [h3]; exact Submodule.sum_mem _ fun k _ => G.Up_anti (by push_cast; omega) (h2 (k + 2))
  refine ⟨?_, h4⟩
  have h5 : ⁅E, x⁆ ∈ G.Up (m + 1) := by have := h2 1; rw [dv_one] at this; exact_mod_cast this
  have := (G.Up (m + 1)).add_mem (G.Up_anti (by omega) h4) h5
  rwa [sub_add_cancel] at this

include hE in
lemma pres_xp : G.Pres (xp hT) := by
  have up (m : ℤ) (x : L) (hx : x ∈ G.Up m) : xp hT x ∈ G.Up m := by
    have := (G.Up m).add_mem (G.Up_anti (by omega) (G.xp_Up hE hT hx).1) hx
    rwa [sub_add_cancel] at this
  intro m x
  refine ⟨up m x, fun h k hk => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, x ∈ G.Up b := by
    obtain ⟨b, hb⟩ := (G.supp x).bddBelow
    exact ⟨b, fun k hk => by by_contra h; exact absurd (hb h) (by omega)⟩
  have key : ∀ l : ℕ, x ∈ G.Up (min m (b + l)) := by
    intro l
    induction l with
    | zero => exact G.Up_anti (by simp) hb
    | succ l ih =>
      have h1 := (G.xp_Up hE hT ih).1
      intro j hj
      have h2 : G.pr j (xp hT x) = 0 := h j (by omega)
      have h3 := h1 j (by push_cast at hj; omega)
      rw [map_sub, h2, zero_sub, neg_eq_zero] at h3; exact h3
  exact key (m - b).toNat k (by have := Int.self_le_toNat (m - b); omega)
end Raise

end Gr
end KMC
end

/-! ### Part: Lim -/
section
namespace KMC
open Module
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
namespace Gr
variable (G : Gr ℤ L)

section Move
variable {E : L} (hE : G.pr 1 E = E) (hT : ∀ x, ∃ k, ((LieAlgebra.ad ℂ L E) ^ k) x = 0)

include hE in
lemma pr_xp {k : ℤ} {z : L} (hz : z ∈ G.Up k) : G.pr k (xp hT z) = G.pr k z := by
  have := (G.xp_Up hE hT hz).1 k (by omega)
  rwa [map_sub, sub_eq_zero] at this

include hE in
/-- Lowest terms of `exp(ad E) c` lie in `c` when `c` is graded. -/
lemma low_xp {c : Submodule ℂ L} (hc : G.Hom c) (k : ℤ) :
    G.op.top (c.map (xp hT : L →ₗ[ℂ] L) ⊓ G.Lo k) ≤ c ⊓ G.Lo k := by
  intro x hx
  have key (i : ℤ) : G.pr i x ∈ c ⊓ G.Lo k := by
    obtain ⟨y, ⟨⟨z, hz, rfl⟩, h2⟩, h3, h4⟩ := hx (-i)
    change G.pr (- -i) _ = G.pr (- -i) _ at h4
    rw [neg_neg] at h4
    have hy : xp hT z ∈ G.Up i := fun j hj => by
      have := h3 (-j) (by omega)
      change G.pr (- -j) _ = 0 at this
      rwa [neg_neg] at this
    have h5 := G.pr_xp hE hT ((G.pres_xp hE hT i z).mpr hy)
    have h6 : G.pr i x = G.pr i z := h4.symm.trans h5
    refine ⟨h6 ▸ hc z hz i, fun j hj => ?_⟩
    rw [G.idem]; split
    · rename_i h; subst h; rw [← h4]; exact h2 _ hj
    · rfl
  rw [← G.sum x]
  exact Submodule.sum_mem _ fun i _ => key i

include hE in
lemma rank_xp {c : Submodule ℂ L} (hc : G.Hom c) {a : ℤ} (ha : c ≤ G.Up a) (k : ℤ) :
    finrank ℂ (c.map (xp hT : L →ₗ[ℂ] L) ⊓ G.Lo k : Submodule ℂ L) ≤ finrank ℂ (c ⊓ G.Lo k : Submodule ℂ L) ∧
    (finrank ℂ (c ⊓ G.Lo k : Submodule ℂ L) ≤ finrank ℂ (c.map (xp hT : L →ₗ[ℂ] L) ⊓ G.Lo k : Submodule ℂ L) →
      ∀ x ∈ c, G.pr k x = x → ⁅E, x⁆ ∈ c) := by
  set W := c.map (xp hT : L →ₗ[ℂ] L) ⊓ G.Lo k with hW
  have hWa : W ≤ G.Up a := by rintro _ ⟨⟨z, hz, rfl⟩, -⟩; exact (G.pres_xp hE hT a z).mp (ha hz)
  have hU : W ≤ G.op.Up (-k) := fun x hx j hj => hx.2 (-j) (by omega)
  have hLo : G.op.Lo (-a) = G.Up a := by
    ext x; constructor
    · intro h j hj
      have := h (-j) (by omega)
      change G.pr (- -j) x = 0 at this; rwa [neg_neg] at this
    · intro h j hj; exact h (-j) (by omega)
  have h1 := G.op.top_rank hU (-a)
  have h2 : G.op.top W ≤ G.Up a := fun x hx => ha (G.low_xp hE hT hc k hx).1
  rw [hLo, inf_eq_left.mpr h2, inf_eq_left.mpr hWa] at h1
  haveI := G.sub_fin ha k
  have h3 : G.op.top W ≤ c ⊓ G.Lo k := G.low_xp hE hT hc k
  refine ⟨h1 ▸ Submodule.finrank_mono h3, fun h4 x hx hk => ?_⟩
  have h5 : G.op.top W = c ⊓ G.Lo k := Submodule.eq_of_le_of_finrank_le h3 (h1 ▸ h4)
  have h6 : x ∈ G.op.top W := h5 ▸ ⟨hx, G.hom_Lo le_rfl hk⟩
  obtain ⟨y, ⟨⟨z, hz, rfl⟩, h7⟩, h8, h9⟩ := h6 (-k)
  change G.pr (- -k) _ = G.pr (- -k) _ at h9
  rw [neg_neg, hk] at h9
  have hy : xp hT z ∈ G.Up k := fun j hj => by
    have := h8 (-j) (by omega)
    change G.pr (- -j) _ = 0 at this; rwa [neg_neg] at this
  have h10 : xp hT z = x := by
    refine G.ext fun j => ?_
    rcases lt_trichotomy j k with h | h | h
    · rw [hy j h, G.ne (by omega) hk]
    · subst h; rw [hk]; exact h9
    · rw [G.ne (by omega) hk]; exact h7 j h
  have hzU := (G.pres_xp hE hT k z).mpr hy
  have h11 : G.pr k z = x := by rw [← G.pr_xp hE hT hzU]; exact h9
  have h12 := (G.xp_Up hE hT hzU).2 (k + 1) (by omega)
  have h14 : G.pr (k + 1) ⁅E, z⁆ = ⁅E, x⁆ := by
    have := G.pr_lie hE k z
    rw [add_comm 1 k, h11] at this; exact this
  rw [h10, map_sub, map_sub, G.ne (by omega) hk, zero_sub, h14, sub_eq_zero] at h12
  rw [← h12]; exact c.neg_mem (hc z hz _)

include hE in
lemma rank_ge {c : Submodule ℂ L} {a k : ℤ} (ha : c ≤ G.Up a) (hk : G.Up (k + 1) ≤ c) :
    finrank ℂ (c ⊓ G.Lo k : Submodule ℂ L) ≤ finrank ℂ (c.map (xp hT : L →ₗ[ℂ] L) ⊓ G.Lo k : Submodule ℂ L) := by
  have hca : c.map (xp hT : L →ₗ[ℂ] L) ≤ G.Up a := by rintro _ ⟨z, hz, rfl⟩; exact (G.pres_xp hE hT a z).mp (ha hz)
  haveI := G.sub_fin hca k
  let S : L →ₗ[ℂ] L := ∑ j ∈ Finset.Icc a k, G.pr j
  have prS (j : ℤ) (x : L) : G.pr j (S x) = if j ∈ Finset.Icc a k then G.pr j x else 0 := by
    simp only [S, LinearMap.sum_apply, map_sum, G.idem]
    exact Finset.sum_ite_eq _ _ _
  have hup : G.Up (k + 1) ≤ c.map (xp hT : L →ₗ[ℂ] L) := fun x hx =>
    ⟨(xp hT).symm x, hk ((G.pres_xp hE hT _ _).mpr (by rw [LieEquiv.apply_symm_apply]; exact hx)), LieEquiv.apply_symm_apply _ x⟩
  have hS (x : L) (hx : x ∈ c) : S (xp hT x) ∈ c.map (xp hT : L →ₗ[ℂ] L) ⊓ G.Lo k := by
    have hm : xp hT x ∈ c.map (xp hT : L →ₗ[ℂ] L) := ⟨x, hx, rfl⟩
    refine ⟨?_, fun j hj => ?_⟩
    · have h1 : xp hT x - S (xp hT x) ∈ G.Up (k + 1) := by
        intro j hj
        rw [map_sub, prS]; split
        · exact sub_self _
        · rename_i h
          rw [sub_zero]; exact hca hm j (by rw [Finset.mem_Icc] at h; omega)
      have := Submodule.sub_mem _ hm (hup h1)
      rwa [sub_sub_cancel] at this
    · rw [prS, if_neg]; rw [Finset.mem_Icc]; omega
  let f : (c ⊓ G.Lo k : Submodule ℂ L) →ₗ[ℂ] (c.map (xp hT : L →ₗ[ℂ] L) ⊓ G.Lo k : Submodule ℂ L) :=
    (S ∘ₗ (xp hT : L →ₗ[ℂ] L)).restrict fun x hx => hS x hx.1
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, hx⟩ h
  have h0 : S (xp hT x) = 0 := congrArg Subtype.val h
  have h1 : xp hT x ∈ G.Up (k + 1) := by
    intro j hj
    by_cases h2 : j ∈ Finset.Icc a k
    · have := prS j (xp hT x); rw [h0, map_zero, if_pos h2] at this; exact this.symm
    · exact hca ⟨x, hx.1, rfl⟩ j (by rw [Finset.mem_Icc] at h2; omega)
  exact Subtype.ext (G.Up_Lo (by omega) ((G.pres_xp hE hT _ _).mpr h1) hx.2)
end Move

/-- Conditions kept along the degeneration. -/
structure Inv (b : Submodule ℂ L) (a k₀ : ℤ) (c : Submodule ℂ L) : Prop where
  hom : G.Hom c
  up : c ≤ G.Up a
  full : G.Up (k₀ + 1) ≤ c
  lie : br c c ≤ c
  der : ∃ j, dr c j ≤ G.Up 1
  rk : finrank ℂ (b ⊓ G.Lo k₀ : Submodule ℂ L) ≤ finrank ℂ (c ⊓ G.Lo k₀ : Submodule ℂ L)
  good : G.Good c → G.Good b

lemma br_top {c : Submodule ℂ L} (h : br c c ≤ c) : br (G.top c) (G.top c) ≤ G.top c :=
  br_le.mpr fun _ hx _ hy => G.top_mono h (G.top_lie hx hy)

theorem degen {n : ℕ} {E : Fin n → L} (hE : ∀ i, G.pr 1 (E i) = E i)
    (hT : ∀ i x, ∃ k, ((LieAlgebra.ad ℂ L (E i)) ^ k) x = 0)
    (low : ∀ m : ℤ, 2 ≤ m → ∀ x, G.pr (-m) x = x → (∀ i, ⁅E i, x⁆ = 0) → x = 0)
    (non : ∀ c : Submodule ℂ L, G.Hom c → br c c ≤ c → (∀ i, ∀ x ∈ c, ⁅E i, x⁆ ∈ c) →
      (∃ j, dr c j ≤ G.Up 1) → ∀ x ∈ c, G.pr (-1) x = x → x = 0)
    {b : Submodule ℂ L} {a k₀ : ℤ} (hb : br b b ≤ b) (ha : b ≤ G.Up a) (hf : G.Up (k₀ + 1) ≤ G.top b)
    (hd : ∃ j, dr b j ⊓ G.Lo 0 = ⊥) :
    finrank ℂ (b ⊓ G.Lo k₀ : Submodule ℂ L) ≤ finrank ℂ (G.Up 0 ⊓ G.Lo k₀ : Submodule ℂ L) ∧ G.Good b := by
  classical
  let μ (c : Submodule ℂ L) : ℕ := ∑ k ∈ Finset.Icc a k₀, finrank ℂ (c ⊓ G.Lo k : Submodule ℂ L)
  have ex0 : ∃ m, ∃ c, G.Inv b a k₀ c ∧ μ c = m := by
    refine ⟨_, G.top b, ⟨G.top_hom b, G.top_Up ha, hf, G.br_top hb, ?_, (G.top_rank ha k₀).ge, G.good_top ha⟩, rfl⟩
    obtain ⟨j, hj⟩ := hd
    exact ⟨j, (G.dr_top b j).trans (G.top_Up1 hj)⟩
  obtain ⟨c, hc, hm⟩ := Nat.find_spec ex0
  have hmin (d) (h : G.Inv b a k₀ d) : μ c ≤ μ d := hm ▸ Nat.find_min' ex0 ⟨d, h, rfl⟩
  have stab (i : Fin n) : ∀ x ∈ c, ⁅E i, x⁆ ∈ c := by
    let e := xp (hT i)
    let d := c.map (e : L →ₗ[ℂ] L)
    have pe : G.Pres e := G.pres_xp (hE i) (hT i)
    have hda : d ≤ G.Up a := by rintro _ ⟨z, hz, rfl⟩; exact (pe a z).mp (hc.up hz)
    have hdf : G.Up (k₀ + 1) ≤ d := fun x hx =>
      ⟨e.symm x, hc.full ((pe _ _).mpr (by rw [LieEquiv.apply_symm_apply]; exact hx)), LieEquiv.apply_symm_apply _ x⟩
    have hdb : br d d ≤ d := by
      refine br_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨⁅x, y⁆, hc.lie (br_mem hx hy), e.map_lie x y⟩
    have inv : G.Inv b a k₀ (G.top d) := by
      refine ⟨G.top_hom d, G.top_Up hda, ?_, G.br_top hdb, ?_, ?_, ?_⟩
      · exact (G.le_top (G.Up_hom _)).trans (G.top_mono hdf)
      · obtain ⟨j, hj⟩ := hc.der
        refine ⟨j, (G.dr_top d j).trans (G.top_Up ((dr_map e c j).trans ?_))⟩
        rintro _ ⟨z, hz, rfl⟩; exact (pe 1 z).mp (hj hz)
      · rw [G.top_rank hda]
        exact hc.rk.trans (G.rank_ge (hE i) (hT i) hc.up hc.full)
      · exact fun h => hc.good (G.good_map pe (G.good_top hda h))
    have le (k : ℤ) := G.rank_xp (hE i) (hT i) hc.hom hc.up k
    have h1 := hmin _ inv
    have h2 : ∀ k ∈ Finset.Icc a k₀, finrank ℂ (G.top d ⊓ G.Lo k : Submodule ℂ L) =
        finrank ℂ (c ⊓ G.Lo k : Submodule ℂ L) := by
      refine (Finset.sum_eq_sum_iff_of_le fun k _ => ?_).mp (le_antisymm (Finset.sum_le_sum fun k _ => ?_) h1)
      · rw [G.top_rank hda]; exact (le k).1
      · rw [G.top_rank hda]; exact (le k).1
    have hom (k : ℤ) (x : L) (hx : x ∈ c) (hk : G.pr k x = x) : ⁅E i, x⁆ ∈ c := by
      rcases lt_or_ge k a with h | h
      · rw [← hk, hc.up hx k h, lie_zero]; exact c.zero_mem
      rcases lt_or_ge k₀ k with h' | h'
      · apply hc.full
        exact G.hom_Up (by omega) (G.lie 1 k _ _ (hE i) hk)
      · refine (le k).2 ?_ x hx hk
        rw [← h2 k (Finset.mem_Icc.mpr ⟨h, h'⟩), G.top_rank hda]
    intro x hx
    rw [← G.sum x, lie_sum]
    exact c.sum_mem fun k _ => hom k _ (hc.hom x hx k) (G.pp k x)
  have neg : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ c, G.pr (-m) x = x → x = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact non c hc.hom hc.lie stab hc.der
    | succ m hm ih =>
      intro x hx hk
      refine low (m + 1 : ℕ) (by push_cast; omega) x hk fun i => ih _ (stab i x hx) ?_
      have := G.lie 1 _ _ _ (hE i) hk
      have e : (1 : ℤ) + -((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by push_cast; ring
      rwa [e] at this
  have c0 : c ≤ G.Up 0 := by
    intro x hx k hk
    have := neg (-k).toNat (by omega) (G.pr k x) (hc.hom x hx k)
    rw [Int.toNat_of_nonneg (by omega), neg_neg] at this
    exact this (G.pp k x)
  haveI := G.box_fin 0 k₀
  refine ⟨hc.rk.trans (Submodule.finrank_mono (inf_le_inf_right _ c0)), hc.good ⟨LieEquiv.refl, fun _ _ => Iff.rfl, ?_⟩⟩
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨⟨x, hx, rfl⟩, h⟩
  exact G.Up_Lo (by omega) (c0 hx) h

end Gr
end KMC
end

/-! ### Part: Hgt -/
section
namespace KMC
open Module
variable {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℂ L]
namespace KM
variable {A : Matrix (Fin n) (Fin n) ℤ} (D : KM A L)

/-- Root grading. -/
noncomputable def R : Gr (Fin n → ℤ) L :=
  Gr.ofIndep D.W D.indep D.W_top (fun _ _ _ _ hx hy => D.lie_W hx hy) D.W_fin
lemma R_mem (b : Fin n → ℤ) (x : L) : D.R.pr b x = x ↔ x ∈ D.W b := Gr.ofIndep_mem _ _ _ _ _ b x
lemma R_pr (b : Fin n → ℤ) (x : L) : D.R.pr b x ∈ D.W b := (D.R_mem b _).mp (D.R.pp b x)

noncomputable def t : D.H := (D.onto fun _ => 1).choose
lemma a_t (i : Fin n) : D.a i D.t = 1 := (D.onto fun _ => 1).choose_spec i

/-- Height. -/
def ht (b : Fin n → ℤ) : ℤ := ∑ i, b i
lemma wt_t (b : Fin n → ℤ) : D.wt b D.t = (ht b : ℂ) := by simp [wt, ht, D.a_t]
lemma ht_add (b b' : Fin n → ℤ) : ht (b + b') = ht b + ht b' := Finset.sum_add_distrib
lemma ht_neg (b : Fin n → ℤ) : ht (-b) = -ht b := by simp [ht]
lemma ht_single (i : Fin n) : ht (Pi.single i 1) = 1 := by simp [ht]

noncomputable def Z (k : ℤ) : Submodule ℂ L := (LieAlgebra.ad ℂ L (D.t : L)).eigenspace (k : ℂ)
lemma mem_Z {k : ℤ} {x : L} : x ∈ D.Z k ↔ ⁅(D.t : L), x⁆ = (k : ℂ) • x := Module.End.mem_eigenspace_iff
lemma W_Z (b : Fin n → ℤ) : D.W b ≤ D.Z (ht b) := fun x hx => D.mem_Z.mpr (by rw [hx D.t, D.wt_t])

lemma Z_pr {k : ℤ} {x : L} (hx : x ∈ D.Z k) {b : Fin n → ℤ} (h : D.R.pr b x ≠ 0) : ht b = k := by
  have h1 := congrArg (D.R.pr b) (D.mem_Z.mp hx)
  have h2 := D.R.pr_lie (j := 0) ((D.R_mem 0 _).mpr (D.H_W D.t.2)) b x
  rw [zero_add] at h2
  rw [h2, D.R_pr b x D.t, D.wt_t, map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_left h, sub_eq_zero] at h1
  exact_mod_cast h1

lemma bound {b : Fin n → ℤ} (h : D.W b ≠ ⊥) (i : Fin n) : |b i| ≤ |ht b| := by
  rcases D.W_cases h with h1 | h1
  · rw [abs_of_nonneg (h1 i), abs_of_nonneg (show 0 ≤ ht b from Finset.sum_nonneg fun i _ => h1 i)]
    exact Finset.single_le_sum (f := b) (fun i _ => h1 i) (Finset.mem_univ i)
  · rw [← abs_neg (b i), ← abs_neg (ht b), ← ht_neg]
    rw [abs_of_nonneg (by have := h1 i; omega : 0 ≤ -b i), abs_of_nonneg (show 0 ≤ ht (-b) from Finset.sum_nonneg fun i _ => by have := h1 i; simpa using this)]
    exact Finset.single_le_sum (f := -b) (fun i _ => by have := h1 i; simpa using this) (Finset.mem_univ i)

lemma W_ne {b : Fin n → ℤ} {x : L} (h : D.R.pr b x ≠ 0) : D.W b ≠ ⊥ := fun h' =>
  h ((Submodule.eq_bot_iff _).mp h' _ (D.R_pr b x))

instance Z_fin (k : ℤ) : Module.Finite ℂ (D.Z k) := by
  have : D.Z k ≤ ⨆ b : Fintype.piFinset fun _ : Fin n => Finset.Icc (-|k|) |k|, D.W b := by
    intro x hx
    rw [← D.R.sum' x (s := Fintype.piFinset fun _ : Fin n => Finset.Icc (-|k|) |k|)]
    · exact Submodule.sum_mem _ fun b hb => Submodule.mem_iSup_of_mem (⟨b, hb⟩ : {b // b ∈ Fintype.piFinset fun _ : Fin n => Finset.Icc (-|k|) |k|}) (D.R_pr b x)
    · intro b hb
      by_contra h
      apply hb
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc, ← abs_le, ← D.Z_pr hx h]
      exact D.bound (D.W_ne h) i
  exact Submodule.finiteDimensional_of_le this

/-- Height grading. -/
noncomputable def G : Gr ℤ L :=
  Gr.ofIndep D.Z ((LieAlgebra.ad ℂ L (D.t : L)).eigenspaces_iSupIndep.comp Int.cast_injective)
    (top_unique (D.W_top ▸ iSup_le fun b => (D.W_Z b).trans (le_iSup D.Z _)))
    (fun j k x y hx hy => by
      rw [mem_Z] at *; rw [leibniz_lie, hx, hy, smul_lie, lie_smul, ← add_smul, Int.cast_add]) D.Z_fin
lemma G_mem (k : ℤ) (x : L) : D.G.pr k x = x ↔ x ∈ D.Z k := Gr.ofIndep_mem _ _ _ _ _ k x
lemma W_G {b : Fin n → ℤ} {x : L} (h : x ∈ D.W b) : D.G.pr (ht b) x = x := (D.G_mem _ _).mpr (D.W_Z b h)

/-- Filtration steps in terms of roots. -/
lemma mem_Up {m : ℤ} {x : L} : x ∈ D.G.Up m ↔ ∀ b, D.R.pr b x ≠ 0 → m ≤ ht b := by
  constructor
  · intro h b hb
    by_contra hh
    have h1 : D.G.pr (ht b) x = ∑ b' ∈ (D.R.supp x).toFinset, if ht b' = ht b then D.R.pr b' x else 0 := by
      conv_lhs => rw [← D.R.sum x, map_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      split
      · rename_i e; rw [← e]; exact D.W_G (D.R_pr b' x)
      · rename_i e; exact D.G.ne (Ne.symm e) (D.W_G (D.R_pr b' x))
    rw [h _ (by omega)] at h1
    have h2 := congrArg (D.R.pr b) h1
    rw [map_zero, map_sum, Finset.sum_eq_single b] at h2
    · rw [if_pos rfl, D.R.pp] at h2; exact hb h2.symm
    · intro b' _ hb'; split
      · rw [D.R.idem, if_neg (Ne.symm hb')]
      · exact map_zero _
    · intro h3; rw [if_pos rfl, D.R.pp]; by_contra h4; exact h3 (by simpa using h4)
  · intro h
    rw [← D.R.sum x]
    exact Submodule.sum_mem _ fun b hb => D.G.hom_Up (h b (by simpa using hb)) (D.W_G (D.R_pr b x))

lemma e_G (i : Fin n) : D.G.pr 1 (D.e i) = D.e i := by have := D.W_G (D.e_W i); rwa [ht_single] at this
lemma f_G (i : Fin n) : D.G.pr (-1) (D.f i) = D.f i := by have := D.W_G (D.f_W i); rwa [ht_neg, ht_single] at this
lemma H_G {x : L} (h : x ∈ D.H) : D.G.pr 0 x = x := by have := D.W_G (D.H_W h); simpa [ht] using this

lemma Z_zero : D.Z 0 = D.H := by
  refine le_antisymm (fun x hx => ?_) fun x hx => (D.G_mem 0 x).mp (D.H_G hx)
  have : D.R.pr 0 x = x := D.R.ext fun b => by
    rw [D.R.idem]; split
    · rename_i h; rw [h]
    · rename_i hb
      by_contra h
      have h0 := D.Z_pr hx (Ne.symm h)
      have h1 := D.bound (D.W_ne (Ne.symm h))
      apply hb; ext i
      have := h1 i; rw [h0, abs_zero] at this; simpa using this
  rw [← this, ← W_zero]; exact D.R_pr 0 x

/-- A vector of negative weight killed by all raising operators vanishes. -/
lemma high {b : Fin n → ℤ} (hb : ∀ i, b i ≤ 0) (h0 : b ≠ 0) {x : L} (hx : x ∈ D.W b) (h : ∀ i, ⁅D.e i, x⁆ = 0) : x = 0 := by
  obtain ⟨g, rfl⟩ : ∃ g : Fin n → ℕ, b = -fun i => (g i : ℤ) :=
    ⟨fun i => (-b i).toNat, funext fun i => by have := hb i; simp; omega⟩
  refine D.neg.low (g := g) (by rintro rfl; exact h0 (by ext; simp)) ?_ h
  rwa [neg_W]

lemma lowG (m : ℤ) (hm : 1 ≤ m) (x : L) (hx : D.G.pr (-m) x = x) (h : ∀ i, ⁅D.e i, x⁆ = 0) : x = 0 := by
  refine D.R.ext fun b => ?_
  rw [map_zero]
  by_contra hb
  have h1 := D.Z_pr ((D.G_mem _ _).mp hx) hb
  rcases D.W_cases (D.W_ne hb) with h2 | h2
  · have : 0 ≤ ht b := Finset.sum_nonneg fun i _ => h2 i
    omega
  · refine hb (D.high h2 (by rintro rfl; simp [ht] at h1; omega) (D.R_pr b x) fun i => ?_)
    rw [← D.R.pr_lie ((D.R_mem _ _).mpr (D.e_W i)) b x, h, map_zero]

lemma deg_neg_one {x : L} (hx : D.G.pr (-1) x = x) : x ∈ Submodule.span ℂ (Set.range D.f) := by
  rw [← D.R.sum x]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hb' : D.R.pr b x ≠ 0 := by simpa using hb
  have h1 := D.Z_pr ((D.G_mem _ _).mp hx) hb'
  have h2 : ∀ i, b i ≤ 0 := by
    rcases D.W_cases (D.W_ne hb') with h2 | h2
    · have : 0 ≤ ht b := Finset.sum_nonneg fun i _ => h2 i
      omega
    · exact h2
  obtain ⟨g, rfl⟩ : ∃ g : Fin n → ℕ, b = -fun i => (g i : ℤ) :=
    ⟨fun i => (-b i).toNat, funext fun i => by have := h2 i; simp; omega⟩
  have hg : ∑ i, g i = 1 := by
    rw [ht_neg] at h1; have : ht (fun i => (g i : ℤ)) = 1 := by omega
    simp only [ht] at this; exact_mod_cast this
  have h3 := D.R_pr (-fun i => (g i : ℤ)) x
  rw [← D.neg_W, D.neg.W_pos (by rintro rfl; simp at hg)] at h3
  refine Submodule.span_mono ?_ h3
  intro y hy
  cases hy with
  | one i => exact ⟨i, rfl⟩
  | @cons i b' y' h =>
    exfalso
    have h4 : ∑ j, b' j + 1 = 1 := by
      simpa only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true] using hg
    exact h.ne (funext fun j => (Finset.sum_eq_zero_iff.mp (by omega : ∑ j, b' j = 0)) j (Finset.mem_univ j))

/-- A graded subalgebra that is stable under raising, with some derived term in strictly positive degrees, has no part of
degree `-1`. -/
lemma nonG (c : Submodule ℂ L) (hl : br c c ≤ c) (hs : ∀ i, ∀ x ∈ c, ⁅D.e i, x⁆ ∈ c)
    (hd : ∃ j, dr c j ≤ D.G.Up 1) (x : L) (hx : x ∈ c) (h1 : D.G.pr (-1) x = x) : x = 0 := by
  by_contra h0
  obtain ⟨i, hi⟩ : ∃ i, ⁅D.e i, x⁆ ≠ 0 := by
    by_contra hh; push Not at hh; exact h0 (D.lowG 1 le_rfl x h1 hh)
  have espan (y : L) (hy : y ∈ Submodule.span ℂ (Set.range D.f)) : ∃ r : ℂ, ⁅D.e i, y⁆ = r • (D.c i : L) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [D.ef]; split
      · exact ⟨1, (one_smul _ _).symm⟩
      · exact ⟨0, (zero_smul _ _).symm⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ h1 h2 =>
      obtain ⟨r, hr⟩ := h1; obtain ⟨s, hs⟩ := h2
      exact ⟨r + s, by rw [lie_add, hr, hs, add_smul]⟩
    | smul s y _ h1 => obtain ⟨r, hr⟩ := h1; exact ⟨s * r, by rw [lie_smul, hr, smul_smul]⟩
  have cspan (y : L) (hy : y ∈ Submodule.span ℂ (Set.range D.f)) : ⁅(D.c i : L), y⁆ ∈ Submodule.span ℂ (Set.range D.f) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [D.hf]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    | zero => simp
    | add y z _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
    | smul s y _ h1 => rw [lie_smul]; exact Submodule.smul_mem _ _ h1
  have ce : ⁅(D.c i : L), D.e i⁆ = (2 : ℂ) • D.e i := by rw [D.he, D.pair, D.gcm.1]; norm_num
  have c0 : (D.c i : L) ≠ 0 := fun h => D.hc.ne_zero i (Subtype.ext h)
  have key (j : ℕ) : D.e i ∈ dr c j ∧ (D.c i : L) ∈ dr c j ∧
      ∃ y ∈ dr c j, y ∈ Submodule.span ℂ (Set.range D.f) ∧ ∃ r : ℂ, r ≠ 0 ∧ ⁅D.e i, y⁆ = r • (D.c i : L) := by
    induction j with
    | zero =>
      obtain ⟨r, hr⟩ := espan x (D.deg_neg_one h1)
      have hr0 : r ≠ 0 := by rintro rfl; exact hi (by rw [hr, zero_smul])
      have hc : (D.c i : L) ∈ c := by
        have := c.smul_mem r⁻¹ (hr ▸ hs i x hx)
        rwa [smul_smul, inv_mul_cancel₀ hr0, one_smul] at this
      refine ⟨?_, hc, x, hx, D.deg_neg_one h1, r, hr0, hr⟩
      have := c.smul_mem (-(2 : ℂ)⁻¹) (hs i _ hc)
      have e : -(2 : ℂ)⁻¹ • ⁅D.e i, (D.c i : L)⁆ = D.e i := by
        rw [← lie_skew, ce]; module
      rwa [e] at this
    | succ j ih =>
      obtain ⟨h2, h3, y, h4, h5, r, hr0, hr⟩ := ih
      refine ⟨?_, ?_, ⁅(D.c i : L), y⁆, br_mem h3 h4, cspan y h5, -2 * r, by simpa using hr0, ?_⟩
      · have := (dr c (j + 1)).smul_mem (2 : ℂ)⁻¹ (br_mem h3 h2)
        rw [ce, smul_smul] at this; norm_num at this; exact this
      · have := (dr c (j + 1)).smul_mem r⁻¹ (br_mem h2 h4)
        rwa [hr, smul_smul, inv_mul_cancel₀ hr0, one_smul] at this
      · rw [leibniz_lie, hr, ← lie_skew (D.e i) (D.c i : L), ce, neg_lie, smul_lie, hr, lie_smul, lie_self,
          smul_zero, add_zero, smul_smul, ← neg_smul]
        congr 1; ring
  obtain ⟨j, hj⟩ := hd
  have h2 := hj (key j).2.1 0 (by omega)
  rw [D.H_G (D.c i).2] at h2
  exact c0 h2

end KM
end KMC
end

/-! ### Part: Opa -/
section
namespace KMC
open Module
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

/-- Commensurable subspaces. -/
def Cm (p q : Submodule ℂ L) : Prop := ∃ F : Submodule ℂ L, Module.Finite ℂ F ∧ p ≤ q ⊔ F ∧ q ≤ p ⊔ F
lemma Cm.symm {p q : Submodule ℂ L} (h : Cm p q) : Cm q p := by obtain ⟨F, h0, h1, h2⟩ := h; exact ⟨F, h0, h2, h1⟩

lemma fin_Lo (G : Gr ℤ L) (F : Submodule ℂ L) [Module.Finite ℂ F] : ∃ K, F ≤ G.Lo K := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional F).mpr inferInstance
  choose m hm using G.exists_Lo
  obtain ⟨K, hK⟩ := (s.image m).bddAbove
  exact ⟨K, hs ▸ Submodule.span_le.mpr fun x hx => G.Lo_mono (hK (Finset.mem_coe.mpr (Finset.mem_image_of_mem m hx))) (hm x)⟩
lemma fin_Up (G : Gr ℤ L) (F : Submodule ℂ L) [Module.Finite ℂ F] : ∃ K, F ≤ G.Up K := by
  obtain ⟨K, hK⟩ := fin_Lo G.op F
  refine ⟨-K, fun x hx k hk => ?_⟩
  have := hK hx (-k) (by omega)
  change G.pr (- -k) x = 0 at this; rwa [neg_neg] at this

/-- Finite-dimensional set of representatives of `p` modulo `p ⊓ q`. -/
lemma reps {p q F : Submodule ℂ L} [Module.Finite ℂ F] (h : p ≤ q ⊔ F) :
    ∃ F' : Submodule ℂ L, Module.Finite ℂ F' ∧ F' ≤ p ∧ p ≤ (p ⊓ q) ⊔ F' := by
  let π := (p ⊓ q).mkQ
  have hk : Module.Finite ℂ (p.map π) := by
    let ρ : L ⧸ (p ⊓ q) →ₗ[ℂ] L ⧸ q := Submodule.mapQ _ _ LinearMap.id inf_le_right
    have h1 : Module.Finite ℂ ((p.map π).map ρ) := by
      have hle : (p.map π).map ρ ≤ F.map q.mkQ := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (h hx)
        refine ⟨v, hv, ?_⟩
        change Submodule.Quotient.mk v = Submodule.Quotient.mk (u + v)
        rw [Submodule.Quotient.eq]; simpa using hu
      haveI : Module.Finite ℂ (F.map q.mkQ) := Module.Finite.map _ _
      exact Submodule.finiteDimensional_of_le hle
    have inj : Function.Injective (ρ.domRestrict (p.map π)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨_, x, hx, rfl⟩ h0
      have h0' : (Submodule.Quotient.mk x : L ⧸ q) = 0 := h0
      rw [Submodule.Quotient.mk_eq_zero] at h0'
      exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨hx, h0'⟩)
    have e := LinearEquiv.ofInjective _ inj
    rw [LinearMap.range_domRestrict] at e
    exact Module.Finite.equiv e.symm
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional (p.map π)).mpr hk
  classical
  have hs' (y : s) : ∃ x ∈ p, π x = y := by
    have : (y : L ⧸ (p ⊓ q)) ∈ p.map π := hs ▸ Submodule.subset_span y.2
    exact this
  choose r hr using hs'
  refine ⟨Submodule.span ℂ (Set.range r), Module.Finite.span_of_finite ℂ (Set.finite_range r),
    Submodule.span_le.mpr (by rintro _ ⟨y, rfl⟩; exact (hr y).1), fun x hx => ?_⟩
  have h1 : p.map π ≤ (Submodule.span ℂ (Set.range r)).map π := by
    rw [← hs]
    exact Submodule.span_le.mpr fun y hy => ⟨r ⟨y, hy⟩, Submodule.subset_span ⟨_, rfl⟩, (hr ⟨y, hy⟩).2⟩
  obtain ⟨y, hy, hxy⟩ := h1 ⟨x, hx, rfl⟩
  have h2 : x - y ∈ p ⊓ q := by rw [← Submodule.Quotient.eq]; exact hxy.symm
  rw [← sub_add_cancel x y]
  exact Submodule.add_mem_sup h2 hy

/-- Dimension modulo `U`, computed inside a finite-dimensional space `V` that contains representatives. -/
lemma rank_mod (b U V F : Submodule ℂ L) [Module.Finite ℂ V] (hU : U ≤ b) (hF : F ≤ b) (hFV : F ≤ V) (h : b ≤ U ⊔ F) :
    finrank ℂ (b ⊓ V : Submodule ℂ L) = finrank ℂ (b.map U.mkQ) + finrank ℂ (U ⊓ V : Submodule ℂ L) := by
  haveI : Module.Finite ℂ (b ⊓ V : Submodule ℂ L) := Submodule.finiteDimensional_of_le inf_le_right
  have h1 := LinearMap.finrank_range_add_finrank_ker (U.mkQ.domRestrict (b ⊓ V))
  have e1 : LinearMap.range (U.mkQ.domRestrict (b ⊓ V)) = b.map U.mkQ := by
    rw [LinearMap.range_domRestrict]
    refine le_antisymm (Submodule.map_mono inf_le_left) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (h hx)
    refine ⟨v, ⟨hF hv, hFV hv⟩, ?_⟩
    change Submodule.Quotient.mk v = Submodule.Quotient.mk (u + v)
    rw [Submodule.Quotient.eq]; simpa using hu
  have e2 : (LinearMap.ker (U.mkQ.domRestrict (b ⊓ V))).map (b ⊓ V).subtype = U ⊓ V := by
    ext x; constructor
    · rintro ⟨⟨y, hy⟩, h0, rfl⟩
      exact ⟨(Submodule.Quotient.mk_eq_zero _).mp h0, hy.2⟩
    · rintro ⟨h2, h3⟩
      exact ⟨⟨x, hU h2, h3⟩, (Submodule.Quotient.mk_eq_zero _).mpr h2, rfl⟩
  rw [← h1, e1, ← e2]; congr 1
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (b ⊓ V).subtype (Submodule.subtype_injective _)
    (LinearMap.ker (U.mkQ.domRestrict (b ⊓ V))))

namespace KM
variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ} (D : KM A L) (D' : KM B L)

lemma br_Up {j k : ℤ} : br (D.G.Up j) (D.G.Up k) ≤ D.G.Up (j + k) := by
  refine br_le.mpr fun x hx y hy => ?_
  rw [← D.G.sum x, ← D.G.sum y, sum_lie_sum]
  refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun l hl => ?_
  refine D.G.hom_Up ?_ (D.G.lie i l _ _ (D.G.pp i x) (D.G.pp l y))
  have h1 : j ≤ i := by by_contra h; exact (by simpa using hi : D.G.pr i x ≠ 0) (hx i (by omega))
  have h2 : k ≤ l := by by_contra h; exact (by simpa using hl : D.G.pr l y ≠ 0) (hy l (by omega))
  omega

lemma br_zero : br (D.G.Up 0) (D.G.Up 0) ≤ D.G.Up 1 := by
  refine br_le.mpr fun x hx y hy k hk => ?_
  rcases lt_or_ge k 0 with h | h
  · exact D.br_Up (j := 0) (k := 0) (br_mem hx hy) k (by omega)
  have hk0 : k = 0 := by omega
  subst hk0
  have hop : D.G.op.pr 0 = D.G.pr 0 := by change D.G.pr (-0) = _; rw [neg_zero]
  have lo {z : L} (hz : z ∈ D.G.Up 0) : z ∈ D.G.op.Lo 0 := fun k hk => hz (-k) (by omega)
  have := (D.G.op.lie_Lo (lo hx) (lo hy)).2
  rw [add_zero, hop] at this
  rw [this]
  have hH (z : L) : D.G.pr 0 z ∈ D.H := by rw [← D.Z_zero]; exact (D.G_mem 0 _).mp (D.G.pp 0 z)
  exact D.comm ⟨_, hH x⟩ ⟨_, hH y⟩

lemma dr_Up (j : ℕ) : dr (D.G.Up 0) j ≤ D.G.Up j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rcases j with _ | j
    · exact D.br_zero
    · exact (br_le.mpr fun x hx y hy => br_mem (ih hx) (ih hy)).trans (D.br_Up.trans (D.G.Up_anti (by push_cast; omega)))

set_option maxHeartbeats 1000000 in
/-- Everything `degen` needs, for two commensurable Borel subalgebras. -/
lemma setup (h : Cm (D.G.Up 0) (D'.G.Up 0)) : ∃ a K : ℤ, a ≤ 0 ∧ D.G.Up 0 ≤ D'.G.Up a ∧
    (∀ k₀, K ≤ k₀ → D'.G.Up a ≤ D.G.Up 0 ⊔ (D'.G.Up a ⊓ D'.G.Lo k₀)) ∧
    ∀ k₀, K ≤ k₀ → finrank ℂ (D.G.Up 0 ⊓ D'.G.Lo k₀ : Submodule ℂ L) ≤ finrank ℂ (D'.G.Up 0 ⊓ D'.G.Lo k₀ : Submodule ℂ L) ∧
      D'.G.Good (D.G.Up 0) := by
  obtain ⟨F, hF, h1, h2⟩ := h
  obtain ⟨a₀, ha₀⟩ := fin_Up D'.G F
  let a := min a₀ 0
  have ha : D.G.Up 0 ≤ D'.G.Up a := h1.trans (sup_le (D'.G.Up_anti (min_le_right _ _)) (ha₀.trans (D'.G.Up_anti (min_le_left _ _))))
  -- finite-dimensional complement
  have h3 : D'.G.Up a ≤ D.G.Up 0 ⊔ (F ⊔ (D'.G.Up a ⊓ D'.G.Lo (-1))) := by
    intro x hx
    have hb := D'.G.box_fin a (-1)
    have e : x = (∑ k ∈ (D'.G.supp x).toFinset with 0 ≤ k, D'.G.pr k x) + ∑ k ∈ (D'.G.supp x).toFinset with ¬ 0 ≤ k, D'.G.pr k x := by
      rw [Finset.sum_filter_add_sum_filter_not, D'.G.sum]
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · have : (∑ k ∈ (D'.G.supp x).toFinset with 0 ≤ k, D'.G.pr k x) ∈ D'.G.Up 0 :=
        Submodule.sum_mem _ fun k hk => D'.G.hom_Up (Finset.mem_filter.mp hk).2 (D'.G.pp k x)
      exact (show D.G.Up 0 ⊔ F ≤ D.G.Up 0 ⊔ (F ⊔ (D'.G.Up a ⊓ D'.G.Lo (-1))) from sup_le le_sup_left (le_sup_left.trans le_sup_right)) (h2 this)
    · refine Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.sum_mem _ fun k hk => ⟨D'.G.Up_hom a x hx k, ?_⟩))
      exact D'.G.hom_Lo (by have := (Finset.mem_filter.mp hk).2; omega) (D'.G.pp k x)
  haveI := D'.G.box_fin a (-1)
  let F₁ := F ⊔ (D'.G.Up a ⊓ D'.G.Lo (-1))
  haveI : Module.Finite ℂ F₁ := Submodule.finite_sup _ _
  have hF₁ : F₁ ≤ D'.G.Up a := sup_le (ha₀.trans (D'.G.Up_anti (min_le_left _ _))) inf_le_left
  obtain ⟨K₀, hK₀⟩ := fin_Lo D'.G F₁
  refine ⟨a, max K₀ a, min_le_right _ _, ha, fun k₀ hk => ?_, fun k₀ hk => ?_⟩
  · exact h3.trans (sup_le_sup_left (le_inf hF₁ (hK₀.trans (D'.G.Lo_mono (by omega)))) _)
  · refine D'.G.degen (b := D.G.Up 0) (a := a) D'.e_G D'.nil (fun m hm x hx h => D'.lowG m (by omega) x hx h)
      (fun c _ hl hs hd x hx h1 => D'.nonG c hl hs hd x hx h1) (D.br_zero.trans (D.G.Up_anti (by omega))) ha ?_ ?_
    · refine Gr.Hom.le D'.G (D'.G.Up_hom (k₀ + 1)) fun k x hx hk => ?_
      by_cases hx0 : x = 0
      · subst hx0; exact Submodule.zero_mem _
      have hk' : k₀ + 1 ≤ k := by by_contra h'; exact hx0 (hk ▸ hx k (by omega))
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (h3 (D'.G.Up_anti (by omega) hx))
      have hz0 := hK₀ hz
      intro j
      by_cases hj : j = k
      · subst hj
        have e : y = x - z := by rw [← hyz]; abel
        refine ⟨y, hy, ?_, ?_⟩
        · rw [e]; exact Submodule.sub_mem _ (D'.G.hom_Lo le_rfl hk) (D'.G.Lo_mono (by omega) hz0)
        · rw [e, map_sub, hz0 j (by omega), sub_zero]
      · exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, by rw [map_zero, D'.G.ne hj hk]⟩
    · haveI := D'.G.sub_fin ha 0
      obtain ⟨J, hJ⟩ := fin_Lo D.G (D.G.Up 0 ⊓ D'.G.Lo 0)
      refine ⟨(J + 1).toNat, (Submodule.eq_bot_iff _).mpr fun x hx => ?_⟩
      have h4 := D.dr_Up _ hx.1
      have h5 : x ∈ D.G.Up 0 := D.G.Up_anti (by omega) h4
      exact D.G.Up_Lo (k := J) (by omega) h4 (hJ ⟨h5, hx.2⟩)

end KM
end KMC
end

/-! ### Part: Opp -/
section
namespace KMC
open Module
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
namespace KM
variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ} (D : KM A L) (D' : KM B L)

set_option maxHeartbeats 1000000 in
/-- Two commensurable Borel subalgebras: after an automorphism the first is a complement of the
negative part of the second datum. -/
theorem opp (h : Cm (D.G.Up 0) (D'.G.Up 0)) : ∃ g : L ≃ₗ⁅ℂ⁆ L,
    (D.G.Up 0).map (g : L →ₗ[ℂ] L) ⊓ D'.G.Lo (-1) = ⊥ ∧ (D.G.Up 0).map (g : L →ₗ[ℂ] L) ⊔ D'.G.Lo (-1) = ⊤ := by
  have hfin := h
  obtain ⟨F, hF, h1, h2⟩ := hfin
  obtain ⟨F₁, hF₁, i1, i2⟩ := reps h1
  obtain ⟨F₂, hF₂, i3, i4⟩ := reps h2
  rw [inf_comm] at i4
  set b := D.G.Up 0 with hb
  set b' := D'.G.Up 0 with hb'
  obtain ⟨a, K, ha0, ha, hsup, hr⟩ := D.setup D' h
  obtain ⟨a', K', -, ha', -, hr'⟩ := D'.setup D h.symm
  -- equality of the dimensions of b and b' modulo their intersection
  have le1 : finrank ℂ (b.map (b ⊓ b').mkQ) ≤ finrank ℂ (b'.map (b ⊓ b').mkQ) := by
    obtain ⟨K₁, hK₁⟩ := fin_Lo D'.G (F₁ ⊔ F₂)
    let k := max K K₁
    haveI := D'.G.box_fin a k
    have hV : D'.G.Lo K₁ ≤ D'.G.Lo k := D'.G.Lo_mono (le_max_right _ _)
    have hb'a : b' ≤ D'.G.Up a := D'.G.Up_anti ha0
    have e1 := rank_mod b (b ⊓ b') (D'.G.Up a ⊓ D'.G.Lo k) F₁ inf_le_left i1 (le_inf (i1.trans ha) ((le_sup_left.trans hK₁).trans hV)) i2
    have e2 := rank_mod b' (b ⊓ b') (D'.G.Up a ⊓ D'.G.Lo k) F₂ inf_le_right i3 (le_inf (i3.trans hb'a) ((le_sup_right.trans hK₁).trans hV)) i4
    have e3 : finrank ℂ (b ⊓ D'.G.Lo k : Submodule ℂ L) ≤ finrank ℂ (b' ⊓ D'.G.Lo k : Submodule ℂ L) := (hr k (le_max_left _ _)).1
    rw [show b ⊓ (D'.G.Up a ⊓ D'.G.Lo k) = b ⊓ D'.G.Lo k by rw [← inf_assoc, inf_eq_left.mpr ha]] at e1
    rw [show b' ⊓ (D'.G.Up a ⊓ D'.G.Lo k) = b' ⊓ D'.G.Lo k by rw [← inf_assoc, inf_eq_left.mpr hb'a]] at e2
    omega
  have le2 : finrank ℂ (b'.map (b ⊓ b').mkQ) ≤ finrank ℂ (b.map (b ⊓ b').mkQ) := by
    obtain ⟨K₁, hK₁⟩ := fin_Lo D.G (F₁ ⊔ F₂)
    let k := max K' K₁
    haveI := D.G.box_fin (min a' 0) k
    have hV : D.G.Lo K₁ ≤ D.G.Lo k := D.G.Lo_mono (le_max_right _ _)
    have hba : b ≤ D.G.Up (min a' 0) := D.G.Up_anti (min_le_right _ _)
    have hb'a : b' ≤ D.G.Up (min a' 0) := ha'.trans (D.G.Up_anti (min_le_left _ _))
    have e1 := rank_mod b (b ⊓ b') (D.G.Up (min a' 0) ⊓ D.G.Lo k) F₁ inf_le_left i1 (le_inf (i1.trans hba) ((le_sup_left.trans hK₁).trans hV)) i2
    have e2 := rank_mod b' (b ⊓ b') (D.G.Up (min a' 0) ⊓ D.G.Lo k) F₂ inf_le_right i3 (le_inf (i3.trans hb'a) ((le_sup_right.trans hK₁).trans hV)) i4
    have e3 : finrank ℂ (b' ⊓ D.G.Lo k : Submodule ℂ L) ≤ finrank ℂ (b ⊓ D.G.Lo k : Submodule ℂ L) := (hr' k (le_max_left _ _)).1
    rw [show b ⊓ (D.G.Up (min a' 0) ⊓ D.G.Lo k) = b ⊓ D.G.Lo k by rw [← inf_assoc, inf_eq_left.mpr hba]] at e1
    rw [show b' ⊓ (D.G.Up (min a' 0) ⊓ D.G.Lo k) = b' ⊓ D.G.Lo k by rw [← inf_assoc, inf_eq_left.mpr hb'a]] at e2
    omega
  obtain ⟨K₁, hK₁⟩ := fin_Lo D'.G (F₁ ⊔ F₂)
  let k := max (max K K₁) 0
  set P := D'.G.Up a with hP
  set V := P ⊓ D'.G.Lo k with hVdef
  haveI : Module.Finite ℂ V := D'.G.box_fin a k
  have hb'a : b' ≤ P := D'.G.Up_anti ha0
  have hV : D'.G.Lo K₁ ≤ D'.G.Lo k := D'.G.Lo_mono (by omega)
  have rk : finrank ℂ (b ⊓ V : Submodule ℂ L) = finrank ℂ (b' ⊓ V : Submodule ℂ L) := by
    rw [rank_mod b (b ⊓ b') V F₁ inf_le_left i1 (le_inf (i1.trans ha) ((le_sup_left.trans hK₁).trans hV)) i2,
      rank_mod b' (b ⊓ b') V F₂ inf_le_right i3 (le_inf (i3.trans hb'a) ((le_sup_right.trans hK₁).trans hV)) i4,
      le_antisymm le1 le2]
  obtain ⟨g, pg, hg⟩ := (hr k (by omega)).2
  refine ⟨g, hg, ?_⟩
  let N := P ⊓ D'.G.Lo (-1)
  haveI : Module.Finite ℂ N := D'.G.box_fin a (-1)
  set c := b.map (g : L →ₗ[ℂ] L) with hc
  have gP : P.map (g : L →ₗ[ℂ] L) = P := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact (pg a y).mp hy
    · intro hx; exact ⟨g.symm x, (pg a _).mpr (by rw [LieEquiv.apply_symm_apply]; exact hx), LieEquiv.apply_symm_apply _ _⟩
  -- dimension of P modulo c
  have q1 : finrank ℂ (P.map c.mkQ) + finrank ℂ (b ⊓ V : Submodule ℂ L) = finrank ℂ V := by
    let ψ : V →ₗ[ℂ] L ⧸ c := (c.mkQ ∘ₗ (g : L →ₗ[ℂ] L)).domRestrict V
    have h1 := LinearMap.finrank_range_add_finrank_ker ψ
    have e1 : LinearMap.range ψ = P.map c.mkQ := by
      rw [LinearMap.range_domRestrict, Submodule.map_comp]
      refine le_antisymm (Submodule.map_mono ((Submodule.map_mono inf_le_left).trans gP.le)) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← gP] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hsup k (by omega) hy)
      refine ⟨g v, ⟨v, hv, rfl⟩, ?_⟩
      change Submodule.Quotient.mk (g v) = Submodule.Quotient.mk (g (u + v))
      rw [Submodule.Quotient.eq, map_add]
      have : g v - (g u + g v) = -g u := by abel
      rw [this]; exact c.neg_mem ⟨u, hu, rfl⟩
    have e2 : (LinearMap.ker ψ).map V.subtype = b ⊓ V := by
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, h0, rfl⟩
        obtain ⟨z, hz, hzy⟩ := (Submodule.Quotient.mk_eq_zero _).mp (show (Submodule.Quotient.mk (g y) : L ⧸ c) = 0 from h0)
        have : z = y := g.injective hzy
        exact ⟨this ▸ hz, hy⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨x, h3⟩, (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, h2, rfl⟩, rfl⟩
    rw [← h1, e1, ← e2]; congr 1
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective V.subtype (Submodule.subtype_injective _) (LinearMap.ker ψ))).symm
  have q2 : finrank ℂ V = finrank ℂ (b' ⊓ V : Submodule ℂ L) + finrank ℂ N := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (b' ⊓ V) N
    have h2 : (b' ⊓ V) ⊓ N = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx => D'.G.Up_Lo (by omega) hx.1.1 hx.2.2
    have h3 : (b' ⊓ V) ⊔ N = V := by
      refine le_antisymm (sup_le inf_le_right (inf_le_inf_left _ (D'.G.Lo_mono (by omega)))) fun x hx => ?_
      rw [← D'.G.sum x]
      refine Submodule.sum_mem _ fun j hj => ?_
      have hjx : D'.G.pr j x ≠ 0 := by simpa using hj
      have hjP : D'.G.pr j x ∈ P := D'.G.Up_hom a x hx.1 j
      rcases lt_or_ge j 0 with h' | h'
      · exact Submodule.mem_sup_right ⟨hjP, D'.G.hom_Lo (by omega) (D'.G.pp j x)⟩
      · refine Submodule.mem_sup_left ⟨D'.G.hom_Up h' (D'.G.pp j x), hjP, D'.G.hom_Lo ?_ (D'.G.pp j x)⟩
        by_contra h''; exact hjx (hx.2 j (by omega))
    rw [h2, h3, finrank_bot, add_zero] at h1; exact h1
  have inj : Function.Injective (c.mkQ.domRestrict N) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h0
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp hg x ⟨(Submodule.Quotient.mk_eq_zero _).mp h0, hx.2⟩)
  have q3 : finrank ℂ (N.map c.mkQ) = finrank ℂ N := by
    have := LinearMap.finrank_range_of_inj inj
    rwa [LinearMap.range_domRestrict] at this
  haveI : Module.Finite ℂ (P.map c.mkQ) := by
    have hle : P.map c.mkQ ≤ (V.map (g : L →ₗ[ℂ] L)).map c.mkQ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [← gP] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hsup k (by omega) hy)
      refine ⟨g v, ⟨v, hv, rfl⟩, ?_⟩
      change Submodule.Quotient.mk (g v) = Submodule.Quotient.mk (g (u + v))
      rw [Submodule.Quotient.eq, map_add]
      have : g v - (g u + g v) = -g u := by abel
      rw [this]; exact c.neg_mem ⟨u, hu, rfl⟩
    haveI : Module.Finite ℂ (V.map (g : L →ₗ[ℂ] L)) := Module.Finite.map _ _
    haveI : Module.Finite ℂ ((V.map (g : L →ₗ[ℂ] L)).map c.mkQ) := Module.Finite.map _ _
    exact Submodule.finiteDimensional_of_le hle
  have q4 : N.map c.mkQ = P.map c.mkQ := Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono inf_le_left) (by omega)
  have q5 : P ≤ c ⊔ D'.G.Lo (-1) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := q4.ge ⟨x, hx, rfl⟩
    have h2 : x - y ∈ c := by rw [← Submodule.Quotient.eq]; exact hxy.symm
    rw [← sub_add_cancel x y]
    exact Submodule.add_mem_sup h2 hy.2
  refine top_unique fun x _ => ?_
  rw [← D'.G.sum x]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge j 0 with h' | h'
  · exact Submodule.mem_sup_right (D'.G.hom_Lo (by omega) (D'.G.pp j x))
  · exact q5 (D'.G.hom_Up (by omega) (D'.G.pp j x))

end KM
end KMC
end

/-! ### Part: Cmp -/
section
namespace KMC
open Module
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

/-- A nilpotent-type step: an operator that maps `W` into a proper subspace has a kernel. -/
lemma ker_of_drop (W K : Submodule ℂ L) [Module.Finite ℂ W] (T : Module.End ℂ L) (hK : K ≤ W) (hne : ∃ x ∈ W, x ∉ K)
    (h : ∀ x ∈ W, T x ∈ K) : ∃ y ∈ W, y ≠ 0 ∧ T y = 0 := by
  by_contra hh
  push Not at hh
  let S : W →ₗ[ℂ] W := T.restrict fun x hx => hK (h x hx)
  have inj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h0
    by_contra h1
    exact hh x hx (fun h2 => h1 (Subtype.ext h2)) (congrArg Subtype.val h0)
  obtain ⟨x, hx, hxK⟩ := hne
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp inj ⟨x, hx⟩
  exact hxK (by have := congrArg Subtype.val hy; rw [← show _ = x from this]; exact h y y.2)

namespace KM
variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ} (D : KM A L) (D' : KM B L)

/-- Degree zero part as an element of the Cartan subalgebra. -/
noncomputable def p0 : L →ₗ[ℂ] D.H := (D.G.pr 0).codRestrict D.H fun x => by
  rw [← D.Z_zero]; exact (D.G_mem 0 _).mp (D.G.pp 0 x)
lemma p0_coe (x : L) : (D.p0 x : L) = D.G.pr 0 x := rfl

noncomputable def wtl (b : Fin n → ℤ) : D.H →ₗ[ℂ] ℂ := ∑ i, (b i : ℂ) • D.a i
lemma wtl_apply (b : Fin n → ℤ) (h : D.H) : D.wtl b h = D.wt b h := by simp [wtl, wt]

lemma nonneg_of {b : Fin n → ℤ} (h : D.W b ≠ ⊥) (h0 : 0 ≤ ht b) (i : Fin n) : 0 ≤ b i := by
  rcases D.W_cases h with h1 | h1
  · exact h1 i
  · have h2 : ht b ≤ 0 := Finset.sum_nonpos fun i _ => h1 i
    have h3 := D.bound h i
    rw [le_antisymm h2 h0, abs_zero] at h3
    exact (abs_nonpos_iff.mp h3).ge

lemma ht_nonneg {b : Fin n → ℤ} (h : ∀ i, 0 ≤ b i) : 0 ≤ ht b := Finset.sum_nonneg fun i _ => h i

/-- The finite set of roots with bounded height. -/
noncomputable def bx (n : ℕ) (K : ℤ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => Finset.Icc (-K) K

lemma mem_bx {b : Fin n → ℤ} {K : ℤ} (h : D.W b ≠ ⊥) (h1 : |ht b| ≤ K) : b ∈ bx n K := by
  rw [bx, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc, ← abs_le]; exact (D.bound h i).trans h1

/-- Lowest weight of an eigenvector in the Borel subalgebra. -/
lemma lowest {h y : L} (hh : h ∈ D.G.Up 0) (hy : y ∈ D.G.Up 0) (h0 : y ≠ 0) {c : ℂ} (he : ⁅h, y⁆ = c • y) {K : ℤ} (hK : y ∈ D.G.Lo K) :
    ∃ b ∈ bx n K, D.W b ≠ ⊥ ∧ (∀ i, 0 ≤ b i) ∧ D.wt b (D.p0 h) = c := by
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, D.G.pr k y ≠ 0 ∧ ∀ j < k, D.G.pr j y = 0 := by
    have hne : (D.G.supp y).toFinset.Nonempty := by
      by_contra hh; rw [Finset.not_nonempty_iff_eq_empty] at hh
      apply h0; rw [← D.G.sum y, hh, Finset.sum_empty]
    refine ⟨(D.G.supp y).toFinset.min' hne, by simpa using Finset.min'_mem _ hne, fun j hj => ?_⟩
    by_contra h'; exact absurd (Finset.min'_le _ j ((Set.Finite.mem_toFinset _).mpr h')) (by omega)
  have hk0 : 0 ≤ k := by by_contra h'; exact hk (hy k (by omega))
  have hkK : k ≤ K := by by_contra h'; exact hk (hK k (by omega))
  have hop (j : ℤ) : D.G.op.pr j = D.G.pr (-j) := rfl
  have h1 := (D.G.op.lie_Lo (j := 0) (k := -k) (x := h) (y := y) (fun j hj => hh (-j) (by omega)) (fun j hj => hmin (-j) (by omega))).2
  rw [zero_add, hop, hop, neg_neg, neg_zero, he, map_smul, ← p0_coe] at h1
  obtain ⟨b, hb⟩ : ∃ b, D.R.pr b (D.G.pr k y) ≠ 0 := by
    by_contra hh; push Not at hh; exact hk (D.R.ext fun b => by rw [hh, map_zero])
  have hbk := D.Z_pr ((D.G_mem k _).mp (D.G.pp k y)) hb
  refine ⟨b, D.mem_bx (D.W_ne hb) (by rw [hbk, abs_of_nonneg hk0]; exact hkK), D.W_ne hb, D.nonneg_of (D.W_ne hb) (by omega), ?_⟩
  have h2 := congrArg (D.R.pr b) h1
  have h3 := D.R.pr_lie (j := 0) ((D.R_mem 0 _).mpr (D.H_W (D.p0 h).2)) b (D.G.pr k y)
  rw [zero_add] at h3
  rw [h3, D.R_pr b _ (D.p0 h), map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_left hb, sub_eq_zero] at h2
  exact h2.symm

/-- Highest weight of an eigenvector that is not in the negative part. -/
lemma highest {h y : L} (hh : h ∈ D.G.Lo 0) (h0 : y ∉ D.G.Lo (-1)) {c : ℂ} (he : ⁅h, y⁆ = c • y) {K : ℤ} (hK : y ∈ D.G.Lo K) :
    ∃ b ∈ bx n K, D.W b ≠ ⊥ ∧ (∀ i, 0 ≤ b i) ∧ D.wt b (D.p0 h) = c := by
  classical
  obtain ⟨k, hk, hmax⟩ : ∃ k, D.G.pr k y ≠ 0 ∧ ∀ j, k < j → D.G.pr j y = 0 := by
    have hne : (D.G.supp y).toFinset.Nonempty := by
      by_contra hh; rw [Finset.not_nonempty_iff_eq_empty] at hh
      apply h0; rw [← D.G.sum y, hh, Finset.sum_empty]; exact Submodule.zero_mem _
    refine ⟨(D.G.supp y).toFinset.max' hne, by simpa using Finset.max'_mem _ hne, fun j hj => ?_⟩
    by_contra h'; exact absurd (Finset.le_max' _ j ((Set.Finite.mem_toFinset _).mpr h')) (by omega)
  have hk0 : 0 ≤ k := by by_contra h'; exact h0 fun j hj => hmax j (by omega)
  have hkK : k ≤ K := by by_contra h'; exact hk (hK k (by omega))
  have h1 := (D.G.lie_Lo (j := 0) (k := k) hh hmax).2
  rw [zero_add, he, map_smul, ← p0_coe] at h1
  obtain ⟨b, hb⟩ : ∃ b, D.R.pr b (D.G.pr k y) ≠ 0 := by
    by_contra hh; push Not at hh; exact hk (D.R.ext fun b => by rw [hh, map_zero])
  have hbk := D.Z_pr ((D.G_mem k _).mp (D.G.pp k y)) hb
  refine ⟨b, D.mem_bx (D.W_ne hb) (by rw [hbk, abs_of_nonneg hk0]; exact hkK), D.W_ne hb, D.nonneg_of (D.W_ne hb) (by omega), ?_⟩
  have h2 := congrArg (D.R.pr b) h1
  have h3 := D.R.pr_lie (j := 0) ((D.R_mem 0 _).mpr (D.H_W (D.p0 h).2)) b (D.G.pr k y)
  rw [zero_add] at h3
  rw [h3, D.R_pr b _ (D.p0 h), map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_left hb, sub_eq_zero] at h2
  exact h2.symm

/-- Intersection of the two opposite Borel subalgebras. -/
noncomputable def T : Submodule ℂ L := D.G.Up 0 ⊓ D'.G.Lo 0

lemma fin_opp (hd : D.G.Up 0 ⊓ D'.G.Lo (-1) = ⊥) (K : ℤ) : Module.Finite ℂ (D.G.Up 0 ⊓ D'.G.Lo K : Submodule ℂ L) := by
  haveI := D'.G.box_fin 0 K
  -- the truncation to degrees `0 .. K` is injective
  let S : L →ₗ[ℂ] L := ∑ j ∈ Finset.Icc 0 K, D'.G.pr j
  have prS (j : ℤ) (x : L) : D'.G.pr j (S x) = if j ∈ Finset.Icc 0 K then D'.G.pr j x else 0 := by
    simp only [S, LinearMap.sum_apply, map_sum, D'.G.idem]; exact Finset.sum_ite_eq _ _ _
  have hS (x : L) : S x ∈ D'.G.Up 0 ⊓ D'.G.Lo K :=
    ⟨fun j hj => by rw [prS, if_neg]; rw [Finset.mem_Icc]; omega, fun j hj => by rw [prS, if_neg]; rw [Finset.mem_Icc]; omega⟩
  let f : (D.G.Up 0 ⊓ D'.G.Lo K : Submodule ℂ L) →ₗ[ℂ] (D'.G.Up 0 ⊓ D'.G.Lo K : Submodule ℂ L) := S.restrict fun x _ => hS x
  refine Module.Finite.of_injective f ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, hx⟩ h
  have h0 : S x = 0 := congrArg Subtype.val h
  refine Subtype.ext ((Submodule.eq_bot_iff _).mp hd x ⟨hx.1, fun j hj => ?_⟩)
  by_cases h2 : j ∈ Finset.Icc 0 K
  · have := prS j x; rw [h0, map_zero, if_pos h2] at this; exact this.symm
  · exact hx.2 j (by rw [Finset.mem_Icc] at h2; omega)

/-- Choose one element of `T` that distinguishes finitely many pairs of functionals. -/
lemma pick (φ : D.T D' →ₗ[ℂ] ℂ) (S : Finset (D.T D' →ₗ[ℂ] ℂ)) (h : ∀ x : D.T D', ∃ ψ ∈ S, ψ x = φ x) : φ ∈ S := by
  classical
  by_contra hS
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (K := ℂ) (fun ψ : S => (ψ : D.T D' →ₗ[ℂ] ℂ) - φ) fun ψ => by
    by_contra hh; push Not at hh
    exact hS ((sub_eq_zero.mp (LinearMap.ext hh : (ψ : D.T D' →ₗ[ℂ] ℂ) - φ = 0)) ▸ ψ.2)
  obtain ⟨ψ, h1, h2⟩ := h x
  exact hx ⟨ψ, h1⟩ (by rw [LinearMap.sub_apply, h2, sub_self])

end KM
end KMC
end

/-! ### Part: Cmq -/
section
namespace KMC
open Module
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
namespace KM
variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ} (D : KM A L) (D' : KM B L)

/-- Pull a weight of the first datum back to `T`. -/
noncomputable def φ (b : Fin n → ℤ) : D.T D' →ₗ[ℂ] ℂ := D.wtl b ∘ₗ D.p0 ∘ₗ (D.T D').subtype
noncomputable def φ' (b : Fin m → ℤ) : D.T D' →ₗ[ℂ] ℂ := D'.wtl b ∘ₗ D'.p0 ∘ₗ (D.T D').subtype
lemma φ_apply (b : Fin n → ℤ) (h : D.T D') : D.φ D' b h = D.wt b (D.p0 h) := D.wtl_apply _ _
lemma φ'_apply (b : Fin m → ℤ) (h : D.T D') : D.φ' D' b h = D'.wt b (D'.p0 h) := D'.wtl_apply _ _

lemma lie_Up0 {k : ℤ} {h y : L} (hh : h ∈ D.G.Up 0) (hy : y ∈ D.G.Up k) : ⁅h, y⁆ ∈ D.G.Up k := by
  have := D.br_Up (br_mem hh hy); rwa [zero_add] at this
lemma lie_Lo0 {k : ℤ} {h y : L} (hh : h ∈ D.G.Lo 0) (hy : y ∈ D.G.Lo k) : ⁅h, y⁆ ∈ D.G.Lo k := by
  have := (D.G.lie_Lo hh hy).1; rwa [zero_add] at this

lemma sub_Up {k : ℤ} {h x : L} (hh : h ∈ D.G.Up 0) {b : Fin n → ℤ} (hx : x ∈ D.W b) (hb : ht b = k) :
    ⁅h, x⁆ - D.wt b (D.p0 h) • x ∈ D.G.Up (k + 1) := by
  have h1 : h - D.p0 h ∈ D.G.Up 1 := by
    intro j hj
    rw [map_sub, p0_coe, D.G.idem]
    rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h2 | h2
    · rw [hh j h2, if_neg (by omega), sub_zero]
    · subst h2; rw [if_pos rfl, sub_self]
  rw [← hx (D.p0 h), ← sub_lie, add_comm]
  exact D.br_Up (br_mem h1 (D.G.hom_Up hb.ge (D.W_G hx)))

lemma sub_Lo {k : ℤ} {h x : L} (hh : h ∈ D.G.Lo 0) {b : Fin n → ℤ} (hx : x ∈ D.G.Lo k) (hxb : D.G.pr k x ∈ D.W b) :
    ⁅h, x⁆ - D.wt b (D.p0 h) • x ∈ D.G.Lo (k - 1) := by
  intro j hj
  rcases lt_or_eq_of_le (show k ≤ j by omega) with h2 | h2
  · exact Submodule.sub_mem _ (D.lie_Lo0 hh hx) (Submodule.smul_mem _ _ hx) j h2
  · subst h2
    have := (D.G.lie_Lo hh hx).2
    rw [zero_add, ← p0_coe, hxb (D.p0 h)] at this
    rw [map_sub, this, map_smul, sub_self]

variable (hd : D.G.Up 0 ⊓ D'.G.Lo (-1) = ⊥) (hs : D.G.Up 0 ⊔ D'.G.Lo (-1) = ⊤)

include hd in
/-- Weights of the first datum occur in the second. -/
lemma to' {b : Fin n → ℤ} (hb : D.W b ≠ ⊥) (h0 : ∀ i, 0 ≤ b i) :
    ∃ b', D'.W b' ≠ ⊥ ∧ (∀ i, 0 ≤ b' i) ∧ D.φ D' b = D.φ' D' b' := by
  classical
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hb
  obtain ⟨K, hK⟩ := D'.G.exists_Lo x
  have hxU : x ∈ D.G.Up (ht b) := D.G.hom_Up le_rfl (D.W_G hx)
  have hb0 := ht_nonneg h0
  let S := ((bx m K).filter fun b' => D'.W b' ≠ ⊥ ∧ ∀ i, 0 ≤ b' i).image (D.φ' D')
  have h1 : D.φ D' b ∈ S := by
    refine D.pick D' _ _ fun h => ?_
    let W := D.G.Up (ht b) ⊓ D'.G.Lo K
    let N := D.G.Up (ht b + 1) ⊓ D'.G.Lo K
    -- restrict to the line of `x` modulo deeper terms
    let V := Submodule.span ℂ {x} ⊔ N
    have hVW : V ≤ W := sup_le (by rw [Submodule.span_singleton_le_iff_mem]; exact ⟨hxU, hK⟩) (inf_le_inf_right _ (D.G.Up_anti (by omega)))
    have hU0 : W ≤ D.G.Up 0 := inf_le_left.trans (D.G.Up_anti hb0)
    haveI : Module.Finite ℂ W := by
      haveI := D.fin_opp D' hd K
      exact Submodule.finiteDimensional_of_le (le_inf hU0 inf_le_right)
    haveI : Module.Finite ℂ V := Submodule.finiteDimensional_of_le hVW
    obtain ⟨y, hy, hy0, hT⟩ := ker_of_drop V N (LieAlgebra.ad ℂ L (h : L) - D.wt b (D.p0 h) • LinearMap.id) le_sup_right
      ⟨x, Submodule.mem_sup_left (Submodule.mem_span_singleton_self x), fun hh => hx0 (by
        have := hh.1 (ht b) (by omega); rwa [D.W_G hx] at this)⟩ (by
      intro y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [map_add, map_smul]
      refine N.add_mem (N.smul_mem _ ⟨D.sub_Up h.2.1 hx rfl, ?_⟩) ⟨?_, ?_⟩
      · exact Submodule.sub_mem _ (D'.lie_Lo0 h.2.2 hK) (Submodule.smul_mem _ _ hK)
      · exact Submodule.sub_mem _ (D.lie_Up0 h.2.1 hv.1) (Submodule.smul_mem _ _ hv.1)
      · exact Submodule.sub_mem _ (D'.lie_Lo0 h.2.2 hv.2) (Submodule.smul_mem _ _ hv.2))
    have hyW := hVW hy
    have he : ⁅(h : L), y⁆ = D.wt b (D.p0 h) • y := sub_eq_zero.mp hT
    obtain ⟨b', h2, h3, h4, h5⟩ := D'.highest h.2.2 (fun hh => hy0 ((Submodule.eq_bot_iff _).mp hd y ⟨hU0 hyW, hh⟩)) he hyW.2
    exact ⟨D.φ' D' b', Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h2, h3, h4⟩), by rw [φ'_apply, φ_apply, h5]⟩
  obtain ⟨b', h2, h3⟩ := Finset.mem_image.mp h1
  exact ⟨b', (Finset.mem_filter.mp h2).2.1, (Finset.mem_filter.mp h2).2.2, h3.symm⟩

include hd hs in
/-- Weights of the second datum occur in the first. -/
lemma from' {b' : Fin m → ℤ} (hb : D'.W b' ≠ ⊥) (h0 : ∀ i, 0 ≤ b' i) :
    ∃ b, D.W b ≠ ⊥ ∧ (∀ i, 0 ≤ b i) ∧ D.φ D' b = D.φ' D' b' := by
  classical
  obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).mp hb
  have hb0 := ht_nonneg h0
  set k := ht b' with hk
  obtain ⟨x, hxU, v, hv, hxv⟩ := Submodule.mem_sup.mp (hs.ge (show q ∈ ⊤ from trivial))
  have hqG := D'.W_G hq
  have hx : x = q - v := by rw [← hxv]; abel
  have hxL : x ∈ D'.G.Lo k := by
    rw [hx]; exact Submodule.sub_mem _ (D'.G.hom_Lo le_rfl hqG) (D'.G.Lo_mono (by omega) hv)
  have hxk : D'.G.pr k x = q := by rw [hx, map_sub, hqG, hv k (by omega), sub_zero]
  haveI := D.fin_opp D' hd k
  obtain ⟨K, hK⟩ := fin_Lo D.G (D.G.Up 0 ⊓ D'.G.Lo k)
  let S := ((bx n K).filter fun b => D.W b ≠ ⊥ ∧ ∀ i, 0 ≤ b i).image (D.φ D')
  have h1 : D.φ' D' b' ∈ S := by
    refine D.pick D' _ _ fun h => ?_
    let N := D.G.Up 0 ⊓ D'.G.Lo (k - 1)
    let V := Submodule.span ℂ {x} ⊔ N
    have hVW : V ≤ D.G.Up 0 ⊓ D'.G.Lo k :=
      sup_le (by rw [Submodule.span_singleton_le_iff_mem]; exact ⟨hxU, hxL⟩) (inf_le_inf_left _ (D'.G.Lo_mono (by omega)))
    haveI : Module.Finite ℂ V := Submodule.finiteDimensional_of_le hVW
    obtain ⟨y, hy, hy0, hT⟩ := ker_of_drop V N (LieAlgebra.ad ℂ L (h : L) - D'.wt b' (D'.p0 h) • LinearMap.id) le_sup_right
      ⟨x, Submodule.mem_sup_left (Submodule.mem_span_singleton_self x), fun hh => hq0 (by
        have := hh.2 k (by omega); rwa [hxk] at this)⟩ (by
      intro y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [map_add, map_smul]
      refine N.add_mem (N.smul_mem _ ⟨?_, D'.sub_Lo h.2.2 hxL (by rw [hxk]; exact hq)⟩) ⟨?_, ?_⟩
      · exact Submodule.sub_mem _ (D.lie_Up0 h.2.1 hxU) (Submodule.smul_mem _ _ hxU)
      · exact Submodule.sub_mem _ (D.lie_Up0 h.2.1 hv.1) (Submodule.smul_mem _ _ hv.1)
      · exact Submodule.sub_mem _ (D'.lie_Lo0 h.2.2 hv.2) (Submodule.smul_mem _ _ hv.2))
    have hyW := hVW hy
    obtain ⟨b, h2, h3, h4, h5⟩ := D.lowest h.2.1 hyW.1 hy0 (sub_eq_zero.mp hT : ⁅(h : L), y⁆ = _) (hK hyW)
    exact ⟨D.φ D' b, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h2, h3, h4⟩), by rw [φ'_apply, φ_apply, h5]⟩
  obtain ⟨b, h2, h3⟩ := Finset.mem_image.mp h1
  exact ⟨b, (Finset.mem_filter.mp h2).2.1, (Finset.mem_filter.mp h2).2.2, h3⟩

include hs in
/-- Weights of the second datum are determined by their pullback. -/
lemma φ'_inj {b b' : Fin m → ℤ} (h : D.φ' D' b = D.φ' D' b') : b = b' := by
  have surj (u : D'.H) : ∃ x : D.T D', D'.p0 x = u := by
    obtain ⟨x, hx, v, hv, hxv⟩ := Submodule.mem_sup.mp (hs.ge (show (u : L) ∈ ⊤ from trivial))
    have hxe : x = u - v := by rw [← hxv]; abel
    have hu := D'.H_G u.2
    refine ⟨⟨x, hx, ?_⟩, Subtype.ext ?_⟩
    · rw [hxe]; exact Submodule.sub_mem _ (D'.G.hom_Lo le_rfl hu) (D'.G.Lo_mono (by omega) hv)
    · rw [p0_coe]; change D'.G.pr 0 x = _; rw [hxe, map_sub, hu, hv 0 (by omega), sub_zero]
  apply D'.s_inj
  obtain ⟨x, hx⟩ := surj D'.s
  have := LinearMap.congr_fun h x
  rw [φ'_apply, φ'_apply, hx] at this; exact this

lemma φ_sum (b : Fin n → ℤ) : D.φ D' b = ∑ i, (b i : ℂ) • D.φ D' (Pi.single i 1) := by
  ext x; rw [φ_apply, LinearMap.sum_apply]; simp only [LinearMap.smul_apply, φ_apply, wt_single, smul_eq_mul]; rfl
lemma φ'_lin {κ : Type} [Fintype κ] (c : κ → ℤ) (b : κ → Fin m → ℤ) : ∑ i, (c i : ℂ) • D.φ' D' (b i) = D.φ' D' (∑ i, c i • b i) := by
  ext x; simp [φ'_apply, wt, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma W_single (i : Fin n) : D.W (Pi.single i 1) ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).mpr ⟨D.e i, D.e_W i, fun h => ?_⟩
  have := D.ef i i; rw [h, zero_lie, if_pos rfl] at this
  exact D.hc.ne_zero i (Subtype.ext this.symm)

include hd hs in
/-- Simple roots of the second datum are simple roots of the first. -/
lemma simple (j : Fin m) : ∃ i : Fin n, D.φ D' (Pi.single i 1) = D.φ' D' (Pi.single j 1) := by
  have hp (i : Fin n) : ∀ l, 0 ≤ (Pi.single i 1 : Fin n → ℤ) l := fun l => by
    by_cases h : l = i <;> simp [Pi.single_apply, h]
  have hp' (i : Fin m) : ∀ l, 0 ≤ (Pi.single i 1 : Fin m → ℤ) l := fun l => by
    by_cases h : l = i <;> simp [Pi.single_apply, h]
  choose β h1 h2 h3 using fun i => D.to' D' hd (D.W_single i) (hp i)
  obtain ⟨c, -, h4, h5⟩ := D.from' D' hd hs (D'.W_single j) (hp' j)
  have h6 : ∑ i, c i • β i = Pi.single j 1 := by
    apply D.φ'_inj D' hs
    rw [← φ'_lin, ← h5, φ_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h3]
  have h7 (l : Fin m) : ∑ i, c i * β i l = (Pi.single j 1 : Fin m → ℤ) l := by
    rw [← h6]; simp [Finset.sum_apply]
  obtain ⟨i, hi⟩ : ∃ i, c i * β i j ≠ 0 := by
    by_contra hh; push Not at hh
    have := h7 j; simp [hh] at this
  have hci : 1 ≤ c i := by have := h4 i; have : c i ≠ 0 := fun h => hi (by rw [h, zero_mul]); omega
  have le (l : Fin m) : c i * β i l ≤ (Pi.single j 1 : Fin m → ℤ) l := by
    rw [← h7 l]
    exact Finset.single_le_sum (f := fun i => c i * β i l) (fun i _ => mul_nonneg (h4 i) (h2 i l)) (Finset.mem_univ i)
  refine ⟨i, ?_⟩
  rw [h3]; congr 1
  ext l
  have h8 := le l
  have h9 := h2 i l
  have h10 : β i l ≤ c i * β i l := by nlinarith
  by_cases hl : l = j
  · subst hl
    have : β i l ≠ 0 := fun h => hi (by rw [h, mul_zero])
    simp at h8 ⊢; omega
  · simp [Pi.single_apply, hl] at h8 ⊢; omega

/-- Words of content `α_j + k α_i` are multiples of `(ad e_i)^k e_j`. -/
lemma word_str {i j : Fin n} (hij : i ≠ j) : ∀ (b : Fin n → ℕ) (x : L), Word D.e b x → ∀ k : ℕ,
    (b = k • Pi.single i 1 → x ∈ Submodule.span ℂ {y | k = 1 ∧ y = D.e i}) ∧
    (b = Pi.single j 1 + k • Pi.single i 1 → x ∈ Submodule.span ℂ {(fun x : L => ⁅D.e i, x⁆)^[k] (D.e j)}) := by
  intro b x hw
  induction hw with
  | one l =>
    intro k
    constructor
    · intro h
      have h1 := congrFun h l
      have h2 := congrFun h i
      by_cases hl : l = i
      · subst hl; simp at h1; subst h1; exact Submodule.subset_span ⟨rfl, rfl⟩
      · simp [Pi.single_apply, hl] at h1
    · intro h
      have h1 := congrFun h j
      have h2 := congrFun h i
      have hl : j = l := by by_contra hl; simp [Pi.single_apply, hl, Ne.symm hij] at h1
      subst hl
      simp [Pi.single_apply, hij] at h2
      subst h2; exact Submodule.mem_span_singleton_self _
  | @cons l b x hw ih =>
    intro k
    constructor
    · intro h
      have h1 := congrFun h l
      have hl : l = i := by by_contra hl; simp [Pi.single_apply, hl] at h1
      subst hl
      rcases k with _ | k
      · simp at h1
      have hb : b = k • Pi.single l 1 := by
        ext q; have := congrFun h q; simp [Pi.single_apply] at this ⊢; split_ifs at this ⊢ <;> omega
      have h3 := (ih k).1 hb
      have : ⁅D.e l, x⁆ = 0 := by
        clear ih hw
        induction h3 using Submodule.span_induction with
        | mem y hy => rw [hy.2, lie_self]
        | zero => simp
        | add y z _ _ h1 h2 => rw [lie_add, h1, h2, add_zero]
        | smul r y _ h1 => rw [lie_smul, h1, smul_zero]
      rw [this]; exact Submodule.zero_mem _
    · intro h
      have h1 := congrFun h l
      by_cases hl : l = i
      · subst hl
        rcases k with _ | k
        · simp [Pi.single_apply, hij] at h1
        have hb : b = Pi.single j 1 + k • Pi.single l 1 := by
          ext q; have := congrFun h q; simp [Pi.single_apply] at this ⊢; split_ifs at this ⊢ <;> omega
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ((ih k).2 hb)
        rw [← hr, lie_smul, Function.iterate_succ_apply']
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · have hlj : l = j := by by_contra hlj; simp [Pi.single_apply, hl, hlj] at h1
        subst hlj
        have hb : b = k • Pi.single i 1 := by
          ext q; have := congrFun h q; simp only [Pi.add_apply] at this; omega
        have h3 := (ih k).1 hb
        have key : ⁅D.e l, x⁆ ∈ Submodule.span ℂ {y | k = 1 ∧ y = ⁅D.e l, D.e i⁆} := by
          clear ih hw
          induction h3 using Submodule.span_induction with
          | mem y hy => exact Submodule.subset_span ⟨hy.1, by rw [hy.2]⟩
          | zero => simp
          | add y z _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
          | smul r y _ h1 => rw [lie_smul]; exact Submodule.smul_mem _ _ h1
        refine (Submodule.span_le.mpr ?_) key
        rintro y ⟨rfl, rfl⟩
        rw [← lie_skew]
        exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

/-- Root strings determine the matrix. -/
lemma str {i j : Fin n} (hij : i ≠ j) (k : ℕ) : D.W (Pi.single j 1 + (k : ℤ) • Pi.single i 1) ≠ ⊥ ↔ (k : ℤ) ≤ -A i j := by
  have e : (Pi.single j 1 + (k : ℤ) • Pi.single i 1 : Fin n → ℤ) =
      fun l => (((Pi.single j 1 + k • Pi.single i 1 : Fin n → ℕ) l : ℕ) : ℤ) := by
    ext l; by_cases h1 : l = j <;> by_cases h2 : l = i <;> simp [Pi.single_apply, h1, h2]
  have h0 : (Pi.single j 1 + k • Pi.single i 1 : Fin n → ℕ) ≠ 0 := by
    intro h; have := congrFun h j; simp at this
  rw [e, D.W_pos h0, ← not_lt, ← D.cut i j hij k, not_iff_not, Submodule.span_eq_bot]
  constructor
  · intro h
    have iter : ∀ k : ℕ, Word D.e (Pi.single j 1 + k • Pi.single i 1) ((fun x : L => ⁅D.e i, x⁆)^[k] (D.e j)) := by
      intro k
      induction k with
      | zero => simpa using Word.one j
      | succ k ih => rw [Function.iterate_succ_apply', succ_nsmul, ← add_assoc]; exact Word.cons i ih
    exact h _ (iter k)
  · intro h x hx
    have := (D.word_str hij _ x hx k).2 rfl
    rw [h] at this; simpa using this

end KM
end KMC
end

/-! ### Part: Cmr -/
section
namespace KMC
open Module
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
namespace KM
variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ} (D : KM A L) (D' : KM B L)

lemma Up_eq (k : ℤ) : D.G.Up k = ⨆ (b : Fin n → ℤ) (_ : k ≤ ht b), D.W b := by
  refine le_antisymm (fun x hx => ?_) (iSup₂_le fun b hb x hx => D.G.hom_Up hb (D.W_G hx))
  rw [← D.R.sum x]
  exact Submodule.sum_mem _ fun b hb => Submodule.mem_iSup_of_mem b
    (Submodule.mem_iSup_of_mem (D.mem_Up.mp hx b (by simpa using hb)) (D.R_pr b x))

/-- Transport along an isomorphism of Lie algebras. -/
noncomputable def map {M : Type} [LieRing M] [LieAlgebra ℂ M] (g : L ≃ₗ⁅ℂ⁆ M) : KM A M :=
  let E : D.H ≃ₗ[ℂ] (D.H.map (g : L →ₗ[ℂ] M)) := Submodule.equivMapOfInjective _ g.injective D.H
  have hE (h : D.H) : (E h : M) = g h := rfl
  have hs (h : D.H.map (g : L →ₗ[ℂ] M)) : (h : M) = g (E.symm h) := by rw [← hE, E.apply_symm_apply]
  haveI := D.fin
  { gcm := D.gcm
    H := D.H.map (g : L →ₗ[ℂ] M)
    a := fun i => D.a i ∘ₗ E.symm.toLinearMap
    c := fun i => E (D.c i)
    e := fun i => g (D.e i)
    f := fun i => g (D.f i)
    fin := Module.Finite.map _ _
    rk := by rw [← E.finrank_eq]; exact D.rk
    ha := D.ha.map' (E.symm.toLinearMap.dualMap) (by
      rw [LinearMap.ker_eq_bot]
      exact LinearMap.dualMap_injective_of_surjective E.symm.surjective)
    hc := D.hc.map' E.toLinearMap E.ker
    pair := by intro i j; change D.a j (E.symm (E (D.c i))) = _; rw [E.symm_apply_apply, D.pair]
    comm := by intro h h'; rw [hs h, hs h', ← g.map_lie, D.comm, map_zero]
    ef := by
      intro i j; rw [← g.map_lie, D.ef]; split
      · rfl
      · exact map_zero g
    he := by
      intro h i; rw [hs h, ← g.map_lie, D.he, map_smul]; rfl
    hf := by
      intro h i; rw [hs h, ← g.map_lie, D.hf, map_neg, map_smul]; rfl
    gen := by
      refine top_unique fun x _ => ?_
      have hx : g.symm x ∈ LieSubalgebra.lieSpan ℂ L ((D.H : Set L) ∪ Set.range D.e ∪ Set.range D.f) := by rw [D.gen]; trivial
      have key : ∀ y ∈ LieSubalgebra.lieSpan ℂ L ((D.H : Set L) ∪ Set.range D.e ∪ Set.range D.f),
          g y ∈ LieSubalgebra.lieSpan ℂ M (((D.H.map (g : L →ₗ[ℂ] M) : Submodule ℂ M) : Set M) ∪ Set.range (fun i => g (D.e i)) ∪ Set.range fun i => g (D.f i)) := by
        intro y hy
        induction hy using LieSubalgebra.lieSpan_induction with
        | mem y hy =>
          apply LieSubalgebra.subset_lieSpan
          rcases hy with (hy | ⟨i, rfl⟩) | ⟨i, rfl⟩
          · exact Or.inl (Or.inl ⟨y, hy, rfl⟩)
          · exact Or.inl (Or.inr ⟨i, rfl⟩)
          · exact Or.inr ⟨i, rfl⟩
        | zero => rw [map_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | smul r x _ hx => rw [map_smul]; exact LieSubalgebra.smul_mem _ r hx
        | lie x y _ _ hx hy => rw [g.map_lie]; exact LieSubalgebra.lie_mem _ hx hy
      have := key _ hx
      rwa [LieEquiv.apply_symm_apply] at this
    ideal := by
      intro I hI
      let J : LieIdeal ℂ L := { (I : Submodule ℂ M).comap (g : L →ₗ[ℂ] M) with
        lie_mem := by intro x y hy; change g ⁅x, y⁆ ∈ I; rw [g.map_lie]; exact I.lie_mem hy }
      have hJ : J = ⊥ := D.ideal J fun x hx hxH => g.injective ((hI (g x) hx ⟨x, hxH, rfl⟩).trans (map_zero g).symm)
      rw [LieSubmodule.eq_bot_iff]
      intro x hx
      have h1 : g.symm x ∈ J := by change g (g.symm x) ∈ I; rwa [LieEquiv.apply_symm_apply]
      rw [hJ, LieSubmodule.mem_bot] at h1
      rw [← LieEquiv.apply_symm_apply g x, h1, map_zero] }

lemma map_W (g : L ≃ₗ⁅ℂ⁆ L) (b : Fin n → ℤ) : (D.map g).W b = (D.W b).map (g : L →ₗ[ℂ] L) := by
  have key (x : L) (hx : x ∈ D.W b) : g x ∈ (D.map g).W b := by
    rintro ⟨_, h, hh, rfl⟩
    have e : (D.map g).wt b ⟨g h, h, hh, rfl⟩ = D.wt b ⟨h, hh⟩ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ * D.a i ((Submodule.equivMapOfInjective _ g.injective D.H).symm ⟨g h, _⟩) = _
      congr 2
      rw [LinearEquiv.symm_apply_eq]; rfl
    change ⁅g h, g x⁆ = _
    rw [← g.map_lie, hx ⟨h, hh⟩, map_smul]
    exact congrArg (· • g x) e.symm
  refine le_antisymm (fun y hy => ?_) (by rintro _ ⟨x, hx, rfl⟩; exact key x hx)
  refine ⟨g.symm y, fun h => ?_, g.apply_symm_apply y⟩
  have h1 := hy ⟨g h, h, h.2, rfl⟩
  have e : (D.map g).wt b ⟨g h, h, h.2, rfl⟩ = D.wt b h := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ * D.a i ((Submodule.equivMapOfInjective _ g.injective D.H).symm ⟨g h, _⟩) = _
    congr 2
    rw [LinearEquiv.symm_apply_eq]; rfl
  rw [e] at h1
  apply g.injective
  change g ⁅(h : L), g.symm y⁆ = g (D.wt b h • g.symm y)
  rw [g.map_lie, map_smul, LieEquiv.apply_symm_apply]; exact h1

lemma map_Up (g : L ≃ₗ⁅ℂ⁆ L) (k : ℤ) : (D.map g).G.Up k = (D.G.Up k).map (g : L →ₗ[ℂ] L) := by
  rw [Up_eq, Up_eq]; simp only [Submodule.map_iSup, map_W]

/-- Simple roots correspond when the first Borel subalgebra is a complement of the second negative part. -/
lemma match_ (hd : D.G.Up 0 ⊓ D'.G.Lo (-1) = ⊥) (hs : D.G.Up 0 ⊔ D'.G.Lo (-1) = ⊤) :
    ∃ r : Fin m → Fin n, Function.Injective r ∧ ∀ j, D.φ D' (Pi.single (r j) 1) = D.φ' D' (Pi.single j 1) := by
  choose r hr using D.simple D' hd hs
  refine ⟨r, fun i j h => ?_, hr⟩
  have := D.φ'_inj D' hs (b := Pi.single i 1) (b' := Pi.single j 1) (by rw [← hr, ← hr, h])
  by_contra hij
  have h1 := congrFun this i
  simp [Pi.single_apply, hij] at h1

lemma card_le (h : Cm (D.G.Up 0) (D'.G.Up 0)) : m ≤ n := by
  obtain ⟨g, h1, h2⟩ := D.opp D' h
  rw [← map_Up] at h1 h2
  obtain ⟨r, hr, -⟩ := (D.map g).match_ D' h1 h2
  simpa using Fintype.card_le_of_injective r hr

/-- Commensurable Borel subalgebras have the same matrix up to a permutation. -/
theorem same (h : Cm (D.G.Up 0) (D'.G.Up 0)) : ∃ r : Fin m → Fin n, Function.Bijective r ∧ ∀ i j, B i j = A (r i) (r j) := by
  have hmn : m = n := le_antisymm (D.card_le D' h) (D'.card_le D h.symm)
  obtain ⟨g, hd, hs⟩ := D.opp D' h
  rw [← map_Up] at hd hs
  generalize D.map g = E at hd hs
  clear h g
  obtain ⟨r, hr, hm⟩ := E.match_ D' hd hs
  have hb : Function.Bijective r := (Fintype.bijective_iff_injective_and_card r).mpr ⟨hr, by simp [hmn]⟩
  refine ⟨r, hb, ?_⟩
  -- pullback identifies integral combinations
  let P (b : Fin m → ℤ) : Fin n → ℤ := fun i => b ((Equiv.ofBijective r hb).symm i)
  have hP (b : Fin m → ℤ) : E.φ D' (P b) = E.φ' D' b := by
    rw [φ_sum, ← (Equiv.ofBijective r hb).sum_comp]
    have e : b = ∑ j, b j • Pi.single j 1 := by ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [e, ← φ'_lin]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : P b (Equiv.ofBijective r hb j) = b j := by simp only [P, Equiv.symm_apply_apply]
    rw [this]; congr 1; exact hm j
  have hPi (b : Fin n → ℤ) : ∃ b', P b' = b := ⟨fun j => b (r j), by
    ext i; exact congrArg b ((Equiv.ofBijective r hb).apply_symm_apply i)⟩
  have inj (b b' : Fin n → ℤ) (h : E.φ D' b = E.φ D' b') : b = b' := by
    obtain ⟨c, rfl⟩ := hPi b; obtain ⟨c', rfl⟩ := hPi b'
    rw [hP, hP] at h; rw [E.φ'_inj D' hs h]
  have Ps (i j : Fin m) (k : ℕ) : P (Pi.single j 1 + (k : ℤ) • Pi.single i 1) = Pi.single (r j) 1 + (k : ℤ) • Pi.single (r i) 1 := by
    have s1 (j : Fin m) (l : Fin n) : (Pi.single j 1 : Fin m → ℤ) ((Equiv.ofBijective r hb).symm l) = (Pi.single (r j) 1 : Fin n → ℤ) l := by
      simp only [Pi.single_apply, Equiv.symm_apply_eq]; rfl
    ext l
    simp only [P, Pi.add_apply, Pi.smul_apply, s1]
  have pos (i j : Fin m) (k : ℕ) (l : Fin m) : 0 ≤ (Pi.single j 1 + (k : ℤ) • Pi.single i 1 : Fin m → ℤ) l := by
    by_cases h1 : l = j <;> by_cases h2 : l = i <;> simp [Pi.single_apply, h1, h2] <;> positivity
  have root (b : Fin m → ℤ) (hb0 : ∀ l, 0 ≤ b l) : D'.W b ≠ ⊥ ↔ E.W (P b) ≠ ⊥ := by
    constructor
    · intro h
      obtain ⟨c, h1, -, h3⟩ := E.from' D' hd hs h hb0
      rw [← hP] at h3; rwa [← inj _ _ h3]
    · intro h
      obtain ⟨c, h1, -, h3⟩ := E.to' D' hd h (fun i => hb0 _)
      rw [hP] at h3; rwa [E.φ'_inj D' hs h3]
  intro i j
  by_cases hij : i = j
  · subst hij; rw [D'.gcm.1, E.gcm.1]
  have hr' : r i ≠ r j := fun h => hij (hr h)
  have key (k : ℕ) : (k : ℤ) ≤ -B i j ↔ (k : ℤ) ≤ -A (r i) (r j) := by
    rw [← D'.str hij, ← E.str hr', root _ (pos i j k), Ps]
  have h1 := D'.gcm.2.1 i j hij
  have h2 := E.gcm.2.1 _ _ hr'
  have h3 := (key (-B i j).toNat).mp (by omega)
  have h4 := (key (-A (r i) (r j)).toNat).mpr (by omega)
  omega

end KM
end KMC
end

/-! ### Part: Unq -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-16382.R1.H1.lean (via LTS Wiki)
section
namespace CartanPair
open Module LinearMap
noncomputable section

variable {n : ℕ} {H H' : Type}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H']

lemma onto (a : Fin n → Dual ℂ H) (ha : LinearIndependent ℂ a) :
    Function.Surjective (LinearMap.pi a) := by
  intro y
  let b : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    ∑ i, y i • (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ)
  obtain ⟨h, hh⟩ := (LinearMap.flip_surjective_iff₁.mpr
    ha.fintypeLinearCombination_injective) b
  refine ⟨h, ?_⟩
  funext i
  have t := LinearMap.congr_fun hh (Pi.single i 1)
  simp [b, LinearMap.flip_apply, Fintype.linearCombination_apply_single,
    LinearMap.sum_apply, Pi.single_apply] at t
  exact t

lemma pairing (a : Fin n → Dual ℂ H) (c : Fin n → H)
    (A : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i j, a j (c i) = A i j) :
    (LinearMap.pi a) ∘ₗ Fintype.linearCombination ℂ c = A.transpose.mulVecLin := by
  apply LinearMap.ext
  intro x
  funext j
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, Fintype.linearCombination_apply,
    map_sum, map_smul, h, smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec_transpose,
    Matrix.vecMul, dotProduct]

lemma identify [Module.Finite ℂ H] [Module.Finite ℂ H']
    (A : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin n → Dual ℂ H) (c : Fin n → H) (a' : Fin n → Dual ℂ H') (c' : Fin n → H')
    (hc : LinearIndependent ℂ c) (ha : LinearIndependent ℂ a)
    (hc' : LinearIndependent ℂ c') (ha' : LinearIndependent ℂ a')
    (h : ∀ i j, a j (c i) = A i j) (h' : ∀ i j, a' j (c' i) = A i j)
    (hd : finrank ℂ H + A.rank = 2 * n) (hd' : finrank ℂ H' + A.rank = 2 * n) :
    ∃ F : H ≃ₗ[ℂ] H', (∀ i, F (c i) = c' i) ∧ ∀ x i, a' i (F x) = a i x := by
  let U := Fintype.linearCombination ℂ c
  let V := Fintype.linearCombination ℂ c'
  let P := LinearMap.pi a
  let Q := LinearMap.pi a'
  have hi : Function.Injective U := hc.fintypeLinearCombination_injective
  have hP : range P = ⊤ := range_eq_top.mpr (onto a ha)
  have hA : P ∘ₗ U = A.transpose.mulVecLin := pairing a c A h
  have hB : Q ∘ₗ V = P ∘ₗ U := (pairing a' c' A h').trans hA.symm
  -- The common kernel of the roots is already in the span of the coroots.
  have hk : range (U.domRestrict (ker (P ∘ₗ U))) = ker P := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨z, rfl⟩
      exact z.property
    · have hx := LinearMap.finrank_range_of_inj
        (show Function.Injective (U.domRestrict (ker (P ∘ₗ U))) from
          fun _ _ hxy => Subtype.ext (hi hxy))
      have hp := P.finrank_range_add_finrank_ker
      rw [hP, finrank_top, finrank_pi, Fintype.card_fin] at hp
      have he := (P ∘ₗ U).finrank_range_add_finrank_ker
      have hfr : finrank ℂ (range (P ∘ₗ U)) = A.rank := by
        rw [hA, ← Matrix.rank_transpose A]; rfl
      rw [hfr, finrank_pi, Fintype.card_fin] at he
      omega
  obtain ⟨p, hp⟩ := U.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  obtain ⟨q, hq⟩ := Q.exists_rightInverse_of_surjective (range_eq_top.mpr (onto a' ha'))
  -- Extend the coroot map, then lift its error in the root evaluations.
  let f := (V ∘ₗ p) + q ∘ₗ (P - (Q ∘ₗ V ∘ₗ p))
  have hf (x : H) : Q (f x) = P x := by
    have hq' (y) : Q (q y) = y := LinearMap.congr_fun hq y
    simp [f, hq']
  have hu (x) : f (U x) = V x := by
    have hp' : p (U x) = x := LinearMap.congr_fun hp x
    have hv : Q (V x) = P (U x) := LinearMap.congr_fun hB x
    simp [f, hp', hv]
  have hinj : Function.Injective f := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro x hx
    have hx' : x ∈ ker P := mem_ker.mpr (by rw [← hf, hx, map_zero])
    rw [← hk] at hx'
    obtain ⟨z, rfl⟩ := hx'
    change f (U z.val) = 0 at hx
    rw [hu] at hx
    have hz : z.val = 0 := hc'.fintypeLinearCombination_injective (hx.trans (map_zero V).symm)
    change U z.val = 0
    rw [hz, map_zero]
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq f hinj (by omega), ?_, fun x i => congrFun (hf x) i⟩
  intro i
  change f (c i) = c' i
  simpa only [U, V, Fintype.linearCombination_apply_single, one_smul] using hu (Pi.single i 1)
variable {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℂ L]

open LieSubalgebra

-- A submodule stable under the generators is stable under the Lie algebra they generate.
lemma generated {s : Set L} {D : Submodule ℂ L} (hs : s ⊆ D)
    (hd : ∀ x ∈ s, ∀ y ∈ D, ⁅x, y⁆ ∈ D) {z : L} (hz : z ∈ lieSpan ℂ L s) :
    z ∈ D := by
  suffices z ∈ D ∧ ∀ y ∈ D, ⁅z, y⁆ ∈ D from this.1
  induction hz using lieSpan_induction with
  | mem x hx => exact ⟨hs hx, hd x hx⟩
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨D.add_mem hx.1 hy.1, fun z hz => ?_⟩
    rw [add_lie]
    exact D.add_mem (hx.2 z hz) (hy.2 z hz)
  | smul a x _ hx =>
    refine ⟨D.smul_mem a hx.1, fun z hz => ?_⟩
    rw [smul_lie]
    exact D.smul_mem a (hx.2 z hz)
  | lie x y _ _ hx hy =>
    refine ⟨hx.2 y hy.1, fun z hz => ?_⟩
    rw [lie_lie]
    exact D.sub_mem (hx.2 _ (hy.2 z hz)) (hy.2 _ (hx.2 z hz))

abbrev half (e : Fin n → L) := lieSpan ℂ L (Set.range e)

lemma stable {e : Fin n → L} {x y : L}
    (h : ∀ i, ⁅x, e i⁆ ∈ half e) (hy : y ∈ half e) : ⁅x, y⁆ ∈ half e := by
  induction hy using lieSpan_induction with
  | mem _ hu => obtain ⟨i, rfl⟩ := hu; exact h i
  | zero => simp
  | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
  | smul a u _ hu => rw [lie_smul]; exact (half e).smul_mem a hu
  | lie u v hu hv ih jh =>
    rw [leibniz_lie]
    exact add_mem ((half e).lie_mem ih hv) ((half e).lie_mem hu jh)

lemma mixed {f : Fin n → L} {C : Submodule ℂ L}
    (hf : ∀ h ∈ C, ∀ i, ⁅h, f i⁆ ∈ half f)
    {x y : L} (hx : ∀ i, ⁅x, f i⁆ ∈ C) (hy : y ∈ half f) :
    ⁅x, y⁆ ∈ C ⊔ (half f).toSubmodule := by
  have aux {s t : L} (hs : s ∈ C ⊔ (half f).toSubmodule) (ht : t ∈ half f) :
      ⁅s, t⁆ ∈ half f := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
    rw [add_lie]
    exact add_mem (stable (hf u hu) ht) ((half f).lie_mem hv ht)
  induction hy using lieSpan_induction with
  | mem _ hu => obtain ⟨i, rfl⟩ := hu; exact Submodule.mem_sup_left (hx i)
  | zero => simp
  | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
  | smul a u _ hu => rw [lie_smul]; exact Submodule.smul_mem _ a hu
  | lie u v hu hv ih jh =>
    rw [leibniz_lie, ← lie_skew u ⁅x, v⁆]
    exact Submodule.mem_sup_right (add_mem (aux ih hv) (neg_mem (aux jh hu)))

lemma triangular {C : Submodule ℂ L} {e f : Fin n → L}
    (hc : ∀ h ∈ C, ∀ k ∈ C, ⁅h, k⁆ = 0)
    (he : ∀ h ∈ C, ∀ i, ⁅h, e i⁆ ∈ half e)
    (hf : ∀ h ∈ C, ∀ i, ⁅h, f i⁆ ∈ half f)
    (hef : ∀ i j, ⁅e i, f j⁆ ∈ C)
    {z : L} (hz : z ∈ lieSpan ℂ L ((C : Set L) ∪ Set.range e ∪ Set.range f)) :
    z ∈ C ⊔ ((half e).toSubmodule ⊔ (half f).toSubmodule) := by
  let D := C ⊔ ((half e).toSubmodule ⊔ (half f).toSubmodule)
  have left : (half e).toSubmodule ≤ D := le_sup_left.trans le_sup_right
  have right : (half f).toSubmodule ≤ D := le_sup_right.trans le_sup_right
  have E (i) : e i ∈ half e := subset_lieSpan (Set.mem_range_self i)
  have F (i) : f i ∈ half f := subset_lieSpan (Set.mem_range_self i)
  apply generated _ _ hz
  · rintro x ((hx|⟨i, rfl⟩)|⟨j, rfl⟩)
    · exact Submodule.mem_sup_left hx
    · exact left (E i)
    · exact right (F j)
  · intro x hx y hy
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    rw [lie_add, lie_add]
    rcases hx with ((hx|⟨i, rfl⟩)|⟨j, rfl⟩)
    · rw [hc x hx k hk, zero_add]
      exact D.add_mem (left (stable (he x hx) hu)) (right (stable (hf x hx) hv))
    · rw [← lie_skew (e i) k]
      exact D.add_mem (D.neg_mem (left (he k hk i))) (D.add_mem
        (left ((half e).lie_mem (E i) hu))
        ((sup_le le_sup_left right) (mixed hf (hef i) hv)))
    · rw [← lie_skew (f j) k]
      have hfe (i) : ⁅f j, e i⁆ ∈ C := by
        rw [← lie_skew]; exact C.neg_mem (hef i j)
      exact D.add_mem (D.neg_mem (right (hf k hk j))) (D.add_mem
        ((sup_le le_sup_left left) (mixed he hfe hu)) (right ((half f).lie_mem (F j) hv)))

-- The two halves are spanned by eigenvectors of strictly positive, respectively
-- strictly negative, integral degree. In particular neither contributes degree zero.
lemma graded {e : Fin n → L} {t : L} {s : ℂ}
    (hs : s ≠ 0) (he : ∀ i, ⁅t, e i⁆ = s • e i) :
    (half e).toSubmodule ≤ ⨆ z : ℂ, ⨆ (_ : z ≠ 0), (LieAlgebra.ad ℂ L t).eigenspace z := by
  let W := {y : L | ∃ m : ℕ, ⁅t, y⁆ = ((m + 1 : ℕ) : ℂ) • (s • y)}
  let D := Submodule.span ℂ W
  have hD : ∀ i, ∀ y ∈ D, ⁅e i, y⁆ ∈ D := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm⟩ := hx
      apply Submodule.subset_span
      refine ⟨m + 1, ?_⟩
      rw [leibniz_lie, he, hm, smul_lie, lie_smul, lie_smul]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
    | zero => simp
    | add x y _ _ hx hy => rw [lie_add]; exact D.add_mem hx hy
    | smul a x _ hx => rw [lie_smul]; exact D.smul_mem a hx
  intro x hx
  have hxD : x ∈ D := by
    refine generated ?_ ?_ ((half e).mem_toSubmodule.mp hx)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (show e i ∈ W from ⟨0, by simp [he]⟩)
    · rintro _ ⟨i, rfl⟩
      exact hD i
  suffices D ≤ ⨆ z : ℂ, ⨆ (_ : z ≠ 0), (LieAlgebra.ad ℂ L t).eigenspace z from this hxD
  apply Submodule.span_le.mpr
  rintro y ⟨m, hm⟩
  let z := ((m + 1 : ℕ) : ℂ) * s
  have hz : z ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) hs
  have inc : (LieAlgebra.ad ℂ L t).eigenspace z ≤
      ⨆ w : ℂ, ⨆ (_ : w ≠ 0), (LieAlgebra.ad ℂ L t).eigenspace w :=
    le_iSup₂_of_le z hz le_rfl
  exact inc (Module.End.mem_eigenspace_iff.mpr (by rw [LieAlgebra.ad_apply, hm, smul_smul]))

lemma zero_degree {C : Submodule ℂ L} {e f : Fin n → L} {t z : L}
    (hc : ∀ h ∈ C, ⁅t, h⁆ = 0)
    (he : ∀ i, ⁅t, e i⁆ = (1 : ℂ) • e i) (hf : ∀ i, ⁅t, f i⁆ = (-1 : ℂ) • f i)
    (hz : z ∈ C ⊔ ((half e).toSubmodule ⊔ (half f).toSubmodule))
    (ht : ⁅t, z⁆ = 0) : z ∈ C := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  rw [lie_add, hc u hu, zero_add] at ht
  let T := LieAlgebra.ad ℂ L t
  have hv' : v ∈ T.eigenspace 0 := Module.End.mem_eigenspace_iff.mpr (by rw [zero_smul]; exact ht)
  have h0 := Submodule.disjoint_def.mp (T.eigenspaces_iSupIndep 0) v hv'
    ((sup_le (graded one_ne_zero he) (graded (neg_ne_zero.mpr one_ne_zero) hf)) hv)
  rwa [h0, add_zero]

variable {L' M : Type} [LieRing L'] [LieAlgebra ℂ L'] [LieRing M] [LieAlgebra ℂ M]

lemma onto_factor {H : Submodule ℂ L} {e f : Fin n → L} (p : M →ₗ⁅ℂ⁆ L)
    (hspan : lieSpan ℂ L ((H : Set L) ∪ Set.range e ∪ Set.range f) = ⊤)
    (hh : ∀ x : H, ∃ z, p z = x.val)
    (hp : ∀ i, ∃ z, p z = e i) (hm : ∀ i, ∃ z, p z = f i) :
    Function.Surjective p := by
  apply p.range_eq_top.mp
  apply top_unique
  rw [← hspan]
  apply lieSpan_le.mpr
  rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hh ⟨x, hx⟩
  · exact hp i
  · exact hm i

-- Project the kernel of one factor onto the other. Surjectivity makes
-- the image an ideal. It has zero intersection with that factor's Cartan.
lemma kernel {H : Submodule ℂ L} (p : M →ₗ⁅ℂ⁆ L) (q : M →ₗ⁅ℂ⁆ L')
    (hs : Function.Surjective p)
    (hi : ∀ I : LieIdeal ℂ L, (∀ x ∈ I, x ∈ H → x = 0) → I = ⊥)
    (hk : ∀ x, p x ∈ H → q x = 0 → p x = 0) :
    ∀ x, q x = 0 → p x = 0 := by
  have hz : LieIdeal.map p q.ker = ⊥ := by
    apply hi
    intro y hy h
    obtain ⟨⟨x, hx⟩, rfl⟩ := LieIdeal.mem_map_of_surjective hs hy
    exact hk x h (LieHom.mem_ker.mp hx)
  intro x hx
  have h : p x ∈ LieIdeal.map p q.ker := LieIdeal.mem_map (LieHom.mem_ker.mpr hx)
  rwa [hz, LieSubmodule.mem_bot] at h

end
end CartanPair


open CartanPair OMA.S_mo_16382 LieSubalgebra
namespace KMC
/-- Uniqueness of the algebra, with control of the generators. -/
theorem uniq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {L L' : Type} [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L']
    (D : KM A L) (D' : KM A L') : ∃ g : L ≃ₗ⁅ℂ⁆ L', (∀ i, g (D.e i) = D'.e i) ∧ ∀ i, g (D.f i) = D'.f i := by
  obtain ⟨-, H, a, c, e, f, hfin, hd, ha, hc, hp, hh, hef, he, hf, hg, hi⟩ := D
  obtain ⟨-, K, b, d, g, l, kfin, kd, hb, hd', hq, kk, hgl, kg, kl, kgens, ki⟩ := D'
  obtain ⟨F, Fc, Fa⟩ := identify (A.map (Int.cast : ℤ → ℂ)) a c b d hc ha hd' hb hp hq hd kd
  let J : H →ₗ[ℂ] L × L' := H.subtype.prod (K.subtype ∘ₗ F.toLinearMap)
  let C := LinearMap.range J
  let E (i) := (e i, g i)
  let G (i) := (f i, l i)
  let T := lieSpan ℂ (L × L') ((C : Set (L × L')) ∪ Set.range E ∪ Set.range G)
  have hC (u : H) : J u ∈ C := ⟨u, rfl⟩
  have hCC : ∀ x ∈ C, ∀ y ∈ C, ⁅x, y⁆ = 0 := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact Prod.ext (hh u v) (kk (F u) (F v))
  have hE (u : H) (i) : ⁅J u, E i⁆ = a i u • E i := by
    refine Prod.ext (he u i) ?_
    change ⁅(F u : L'), g i⁆ = a i u • g i
    rw [kg, Fa]
  have hG (u : H) (i) : ⁅J u, G i⁆ = -(a i u • G i) := by
    refine Prod.ext (hf u i) ?_
    change ⁅(F u : L'), l i⁆ = -(a i u • l i)
    rw [kl, Fa]
  have hEG : ∀ i j, ⁅E i, G j⁆ ∈ C := by
    intro i j
    by_cases h : i = j
    · subst j
      refine ⟨c i, Prod.ext ?_ ?_⟩
      · change (c i : L) = ⁅e i, f i⁆
        rw [hef, if_pos rfl]
      · change (F (c i) : L') = ⁅g i, l i⁆
        rw [Fc, hgl, if_pos rfl]
    · have hz : ⁅E i, G j⁆ = 0 :=
        Prod.ext ((hef i j).trans (if_neg h)) ((hgl i j).trans (if_neg h))
      rw [hz]
      exact C.zero_mem
  have hCE : ∀ x ∈ C, ∀ i, ⁅x, E i⁆ ∈ half E := by
    rintro _ ⟨u, rfl⟩ i
    rw [hE]
    exact (half E).smul_mem _ (subset_lieSpan (Set.mem_range_self i))
  have hCG : ∀ x ∈ C, ∀ i, ⁅x, G i⁆ ∈ half G := by
    rintro _ ⟨u, rfl⟩ i
    rw [hG]
    exact neg_mem ((half G).smul_mem _ (subset_lieSpan (Set.mem_range_self i)))

  -- In the subalgebra generated by paired data, degree zero is exactly
  -- the graph of F. A pair of Cartan elements must lie in that graph.
  obtain ⟨t, ht⟩ := onto a ha (fun _ => 1)
  have ha1 (i : Fin n) : a i t = 1 := congrFun ht i
  have graph (z : T) (hx : z.val.1 ∈ H) (hy : z.val.2 ∈ K) : z.val ∈ C := by
    refine zero_degree (hCC _ (hC t)) ?_ ?_ (triangular hCC hCE hCG hEG z.property) ?_
    · intro i
      rw [hE, ha1]
    · intro i
      rw [hG, ha1, neg_smul]
    · exact Prod.ext (hh t ⟨_, hx⟩) (kk (F t) ⟨_, hy⟩)
  let p := (LieHom.fst ℂ L L').comp T.incl
  let q := (LieHom.snd ℂ L L').comp T.incl
  have jt (u : H) : J u ∈ T := subset_lieSpan (Or.inl (Or.inl (hC u)))
  have et (i) : E i ∈ T := subset_lieSpan (Or.inl (Or.inr (Set.mem_range_self i)))
  have gt (i) : G i ∈ T := subset_lieSpan (Or.inr (Set.mem_range_self i))
  have sp : Function.Surjective p := onto_factor p hg
    (fun u => ⟨⟨J u, jt u⟩, rfl⟩)
    (fun i => ⟨⟨E i, et i⟩, rfl⟩) (fun i => ⟨⟨G i, gt i⟩, rfl⟩)
  have sq : Function.Surjective q := onto_factor q kgens
    (fun v => ⟨⟨J (F.symm v), jt _⟩, congrArg Subtype.val (F.apply_symm_apply v)⟩)
    (fun i => ⟨⟨E i, et i⟩, rfl⟩) (fun i => ⟨⟨G i, gt i⟩, rfl⟩)
  have iq : Function.Injective q := by
    have hq0 : ∀ z, q z = 0 → p z = 0 := by
      apply kernel p q sp hi
      intro z hx hy
      obtain ⟨u, hu⟩ := graph z hx (show q z ∈ K by rw [hy]; exact K.zero_mem)
      have hu0 : F u = 0 := Subtype.ext ((congrArg Prod.snd hu).trans hy)
      have h0 : u = 0 := F.injective (hu0.trans (map_zero F).symm)
      exact (congrArg Prod.fst hu.symm).trans (by rw [h0, map_zero]; rfl)
    apply q.ker_eq_bot.mp
    apply bot_unique
    intro z hz
    have h0 := LieHom.mem_ker.mp hz
    exact (LieSubmodule.mem_bot z).mpr (Subtype.ext (Prod.ext (hq0 z h0) h0))
  have ip : Function.Injective p := by
    have hp0 : ∀ z, p z = 0 → q z = 0 := by
      apply kernel q p sq ki
      intro z hy hx
      obtain ⟨u, hu⟩ := graph z (show p z ∈ H by rw [hx]; exact H.zero_mem) hy
      have h0 : u = 0 := Subtype.ext ((congrArg Prod.fst hu).trans hx)
      exact (congrArg Prod.snd hu.symm).trans (by rw [h0, map_zero]; rfl)
    apply p.ker_eq_bot.mp
    apply bot_unique
    intro z hz
    have h0 := LieHom.mem_ker.mp hz
    exact (LieSubmodule.mem_bot z).mpr (Subtype.ext (Prod.ext h0 (hp0 z h0)))
  refine ⟨(LieEquiv.ofBijective p ⟨ip, sp⟩).symm.trans (LieEquiv.ofBijective q ⟨iq, sq⟩), fun i => ?_, fun i => ?_⟩
  · have h1 : (LieEquiv.ofBijective p ⟨ip, sp⟩).symm (e i) = ⟨E i, et i⟩ := by
      apply (LieEquiv.ofBijective p ⟨ip, sp⟩).injective
      exact LieEquiv.apply_symm_apply (LieEquiv.ofBijective p ⟨ip, sp⟩) _
    change LieEquiv.ofBijective q ⟨iq, sq⟩ ((LieEquiv.ofBijective p ⟨ip, sp⟩).symm (e i)) = _
    rw [h1]; rfl
  · have h1 : (LieEquiv.ofBijective p ⟨ip, sp⟩).symm (f i) = ⟨G i, gt i⟩ := by
      apply (LieEquiv.ofBijective p ⟨ip, sp⟩).injective
      exact LieEquiv.apply_symm_apply (LieEquiv.ofBijective p ⟨ip, sp⟩) _
    change LieEquiv.ofBijective q ⟨iq, sq⟩ ((LieEquiv.ofBijective p ⟨ip, sp⟩).symm (f i)) = _
    rw [h1]; rfl

end KMC
end

/-! ### Part: Coa -/
section
namespace KMC
open Module
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
namespace KM
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (D : KM A L)

/-- Graded with respect to the roots of `D`. -/
def Gd (Y : Submodule ℂ L) : Prop := ∀ x ∈ Y, ∀ b, D.R.pr b x ∈ Y

/-- A subspace stable under the separating element is graded. -/
lemma gd_of {Y : Submodule ℂ L} (h : ∀ x ∈ Y, ⁅(D.s : L), x⁆ ∈ Y) : D.Gd Y := by
  classical
  have key : ∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → L), (∀ b ∈ S, u b ∈ D.W b) → ∑ b ∈ S, u b ∈ Y → ∀ b ∈ S, u b ∈ Y := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro u _ _ b hb; simp at hb
    | @insert c S hc ih =>
      intro u hu hs
      have h1 : ∑ b ∈ S, (D.wt b D.s - D.wt c D.s) • u b ∈ Y := by
        have h2 := Y.sub_mem (h _ hs) (Y.smul_mem (D.wt c D.s) hs)
        rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hc,
          hu c (Finset.mem_insert_self _ _) D.s, sub_self, zero_add] at h2
        rwa [Finset.sum_congr rfl fun b hb => by rw [hu b (Finset.mem_insert_of_mem hb) D.s, ← sub_smul]] at h2
      have h3 := ih (fun b => (D.wt b D.s - D.wt c D.s) • u b)
        (fun b hb => (D.W b).smul_mem _ (hu b (Finset.mem_insert_of_mem hb))) h1
      have h4 : ∀ b ∈ S, u b ∈ Y := fun b hb => by
        have hne : D.wt b D.s - D.wt c D.s ≠ 0 := sub_ne_zero.mpr fun h5 => hc (D.s_inj h5 ▸ hb)
        have := Y.smul_mem (D.wt b D.s - D.wt c D.s)⁻¹ (h3 b hb)
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [Finset.sum_insert hc] at hs
        have := Y.sub_mem hs (Y.sum_mem h4); rwa [add_sub_cancel_right] at this
      · exact h4 b hb
  intro x hx b
  by_cases hb : D.R.pr b x = 0
  · rw [hb]; exact Y.zero_mem
  · exact key _ (fun b => D.R.pr b x) (fun b _ => D.R_pr b x) (by rw [D.R.sum]; exact hx) b (by simpa using hb)

lemma gd_ideal (I : LieIdeal ℂ L) : D.Gd (I : Submodule ℂ L) := D.gd_of fun _ hx => I.lie_mem hx

lemma Gd.inf {Y Z : Submodule ℂ L} (hY : D.Gd Y) (hZ : D.Gd Z) : D.Gd (Y ⊓ Z) := fun x hx b => ⟨hY x hx.1 b, hZ x hx.2 b⟩

lemma Gd.le {Y Z : Submodule ℂ L} (hY : D.Gd Y) (h : ∀ b x, x ∈ Y → x ∈ D.W b → x ∈ Z) : Y ≤ Z := by
  intro x hx; rw [← D.R.sum x]; exact Z.sum_mem fun b _ => h b _ (hY x hx b) (D.R_pr b x)

lemma Gd.ofbot {Y Z : Submodule ℂ L} (hY : D.Gd Y) (S : Set (Fin n → ℤ)) (h : ∀ b ∉ S, ∀ x ∈ Y, x ∈ D.W b → x ∈ Z) (hS : S.Finite) :
    Y ≤ Z ⊔ ⨆ b : S, D.W b :=
  Gd.le D hY fun b x hx hb => by
    by_cases h1 : b ∈ S
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (⟨b, h1⟩ : S) hb)
    · exact Submodule.mem_sup_left (h b h1 x hx hb)

lemma fin_sup {S : Set (Fin n → ℤ)} (hS : S.Finite) : Module.Finite ℂ (⨆ b : S, D.W b : Submodule ℂ L) := by
  haveI := hS.to_subtype; exact Submodule.finite_iSup _

/-- Only finitely many roots occur in a finite-dimensional subspace. -/
lemma fsupp (F : Submodule ℂ L) [Module.Finite ℂ F] : {b | ∃ x ∈ F, D.R.pr b x ≠ 0}.Finite := by
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional F).mpr inferInstance
  refine (s.finite_toSet.biUnion fun x _ => D.R.supp x).subset ?_
  rintro b ⟨x, hx, hb⟩
  by_contra h
  apply hb
  have : F ≤ LinearMap.ker (D.R.pr b) := by
    rw [← hs]; refine Submodule.span_le.mpr fun y hy => ?_
    by_contra h'; exact h (Set.mem_biUnion hy h')
  exact this hx

/-- Smallest graded overspace of a finite-dimensional subspace. -/
lemma gd_hull (F : Submodule ℂ L) [Module.Finite ℂ F] : ∃ F' : Submodule ℂ L, Module.Finite ℂ F' ∧ F ≤ F' ∧ D.Gd F' := by
  have hS := D.fsupp F
  refine ⟨⨆ b : {b | ∃ x ∈ F, D.R.pr b x ≠ 0}, D.W b, D.fin_sup hS, ?_, D.gd_of ?_⟩
  · intro x hx
    rw [← D.R.sum x]
    exact Submodule.sum_mem _ fun b hb => Submodule.mem_iSup_of_mem (⟨b, x, hx, by simpa using hb⟩ : {b | ∃ x ∈ F, D.R.pr b x ≠ 0}) (D.R_pr b x)
  · generalize {b | ∃ x ∈ F, D.R.pr b x ≠ 0} = S
    have : (⨆ b : S, D.W b) ≤ (⨆ b : S, D.W b : Submodule ℂ L).comap (LieAlgebra.ad ℂ L (D.s : L) : L →ₗ[ℂ] L) := by
      refine iSup_le fun b x hx => ?_
      have h1 : ⁅(D.s : L), x⁆ ∈ (⨆ b : S, D.W b : Submodule ℂ L) := by
        rw [hx D.s]; exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem b hx)
      exact h1
    exact fun x hx => this hx

/-- The Borel subalgebra is almost stable under everything. -/
lemma alm (x : L) : ∃ F : Submodule ℂ L, Module.Finite ℂ F ∧ ∀ y ∈ D.G.Up 0, ⁅x, y⁆ ∈ D.G.Up 0 ⊔ F := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, x ∈ D.G.Up m := by
    obtain ⟨m, hm⟩ := (D.G.supp x).bddBelow
    exact ⟨m, fun k hk => by by_contra h; exact absurd (hm h) (by omega)⟩
  haveI := D.G.box_fin 0 (-m)
  refine ⟨(D.G.Up 0 ⊓ D.G.Lo (-m)).map (LieAlgebra.ad ℂ L x : L →ₗ[ℂ] L), Module.Finite.map _ _, fun y hy => ?_⟩
  have e : y = (∑ k ∈ (D.G.supp y).toFinset with -m ≤ k, D.G.pr k y) + ∑ k ∈ (D.G.supp y).toFinset with ¬ -m ≤ k, D.G.pr k y := by
    rw [Finset.sum_filter_add_sum_filter_not, D.G.sum]
  rw [e, lie_add]
  refine Submodule.add_mem_sup ?_ ⟨_, ⟨Submodule.sum_mem _ fun k _ => D.G.Up_hom 0 y hy k, Submodule.sum_mem _ fun k hk => D.G.hom_Lo (by have := (Finset.mem_filter.mp hk).2; omega) (D.G.pp k y)⟩, rfl⟩
  have h1 : (∑ k ∈ (D.G.supp y).toFinset with -m ≤ k, D.G.pr k y) ∈ D.G.Up (-m) :=
    Submodule.sum_mem _ fun k hk => D.G.hom_Up (Finset.mem_filter.mp hk).2 (D.G.pp k y)
  have := D.br_Up (br_mem hm h1)
  rwa [add_neg_cancel] at this

/-- Supports of roots respect unions of components. -/
def Cl (A : Matrix (Fin n) (Fin n) ℤ) (T : Set (Fin n)) : Prop := ∀ i j, A i j ≠ 0 → (i ∈ T ↔ j ∈ T)

lemma ee {i j : Fin n} (hij : i ≠ j) (h : A i j = 0) : ⁅D.e i, D.e j⁆ = 0 := by
  have := (D.cut i j hij 1).mpr (by rw [h]; norm_num); simpa using this

lemma word_cl {T : Set (Fin n)} (hT : Cl A T) {g : Fin n → ℕ} {x : L} (hw : Word D.e g x) :
    x = 0 ∨ (∀ i, g i ≠ 0 → i ∈ T) ∨ ∀ i, g i ≠ 0 → i ∉ T := by
  have comm (T : Set (Fin n)) (hT : Cl A T) : ∀ {g : Fin n → ℕ} {x : L}, Word D.e g x → (∀ i, g i ≠ 0 → i ∈ T) → ∀ l ∉ T, ⁅D.e l, x⁆ = 0 := by
    intro g x hw
    induction hw with
    | one i =>
      intro h l hl
      have hi := h i (by simp)
      refine D.ee (fun h' => hl (h' ▸ hi)) ?_
      by_contra h'; exact hl ((hT l i h').mpr hi)
    | @cons i b x hw ih =>
      intro h l hl
      have hi := h i (by simp)
      have h1 := ih (fun j hj => h j (by simp [hj])) l hl
      have h2 : ⁅D.e l, D.e i⁆ = 0 := D.ee (fun h' => hl (h' ▸ hi)) (by by_contra h'; exact hl ((hT l i h').mpr hi))
      rw [leibniz_lie, h1, h2]; simp
  have hT' : Cl A Tᶜ := fun i j h => not_congr (hT i j h)
  induction hw with
  | one i =>
    right
    by_cases hi : i ∈ T
    · exact Or.inl fun j hj => by by_cases h : j = i <;> simp_all [Pi.single_apply]
    · exact Or.inr fun j hj => by by_cases h : j = i <;> simp_all [Pi.single_apply]
  | @cons i b x hw ih =>
    rcases ih with h | h | h
    · left; rw [h, lie_zero]
    · by_cases hi : i ∈ T
      · right; left; intro j hj
        by_cases h1 : j = i
        · exact h1 ▸ hi
        · exact h j (by simpa [Pi.single_apply, h1] using hj)
      · left; exact comm T hT hw h i hi
    · by_cases hi : i ∈ T
      · left; exact comm Tᶜ hT' hw h i (by simpa using hi)
      · right; right; intro j hj
        by_cases h1 : j = i
        · exact h1 ▸ hi
        · exact h j (by simpa [Pi.single_apply, h1] using hj)

lemma nat_of {b : Fin n → ℤ} (h : ∀ i, 0 ≤ b i) : ∃ g : Fin n → ℕ, b = fun i => (g i : ℤ) :=
  ⟨fun i => (b i).toNat, funext fun i => by simp [h i]⟩

lemma supp_cl {T : Set (Fin n)} (hT : Cl A T) {b : Fin n → ℤ} (h0 : ∀ i, 0 ≤ b i) (hb : D.W b ≠ ⊥) :
    (∀ i, b i ≠ 0 → i ∈ T) ∨ ∀ i, b i ≠ 0 → i ∉ T := by
  obtain ⟨g, rfl⟩ := nat_of h0
  by_cases hg : g = 0
  · left; intro i hi; simp [hg] at hi
  by_contra hh
  apply hb
  rw [D.W_pos hg, Submodule.span_eq_bot]
  intro x hx
  rcases D.word_cl hT hx with h | h | h
  · exact h
  · exact absurd (Or.inl fun i hi => h i (by simpa using hi)) hh
  · exact absurd (Or.inr fun i hi => h i (by simpa using hi)) hh

/-- `W (b + e_l)` vanishes when `l` is in another component. -/
lemma e_kill {T : Set (Fin n)} (hT : Cl A T) {b : Fin n → ℤ} (h0 : ∀ i, 0 ≤ b i) (hb0 : b ≠ 0) (hb : ∀ i, b i ≠ 0 → i ∈ T)
    {l : Fin n} (hl : l ∉ T) {x : L} (hx : x ∈ D.W b) : ⁅D.e l, x⁆ = 0 := by
  by_contra h
  have h1 := D.lie_W (D.e_W l) hx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hb0
  have hjl : j ≠ l := fun h' => hl (h' ▸ hb j hj)
  have h2 : ∀ i, 0 ≤ (Pi.single l 1 + b : Fin n → ℤ) i := fun i => by
    have := h0 i
    by_cases h' : i = l
    · subst h'; simp; omega
    · simpa [Pi.single_apply, h'] using this
  rcases D.supp_cl hT h2 ((Submodule.ne_bot_iff _).mpr ⟨_, h1, h⟩) with h3 | h3
  · have hbl : b l = 0 := by by_contra h'; exact hl (hb l h')
    exact hl (h3 l (by simp [hbl]))
  · exact h3 j (by simpa [Pi.single_apply, hjl] using hj) (hb j hj)

lemma f_kill {b : Fin n → ℤ} (h0 : ∀ i, 0 ≤ b i) (hb0 : b ≠ 0) {l : Fin n} (hl : b l = 0) {x : L} (hx : x ∈ D.W b) : ⁅D.f l, x⁆ = 0 := by
  by_contra h
  have h1 := D.lie_W (D.f_W l) hx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hb0
  have hjl : j ≠ l := fun h' => hj (h' ▸ hl)
  rcases D.W_cases ((Submodule.ne_bot_iff _).mpr ⟨_, h1, h⟩) with h3 | h3
  · have := h3 l; simp [hl] at this
  · have := h3 j; have h4 := h0 j; simp [hjl] at this; exact hj (le_antisymm this h4)

/-- Indices whose generators lie in an ideal. -/
def TI (I : LieIdeal ℂ L) : Set (Fin n) := {j | D.e j ∈ I}
variable (I : LieIdeal ℂ L)
lemma c_mem {j : Fin n} (h : D.e j ∈ I) : (D.c j : L) ∈ I := by
  have := lie_mem_left ℂ L I (D.e j) (D.f j) h; rwa [D.ef, if_pos rfl] at this
lemma cA {i j : Fin n} (h : (D.c i : L) ∈ I) (hA : A i j ≠ 0) : D.e j ∈ I ∧ D.f j ∈ I := by
  have hA' : (A i j : ℂ) ≠ 0 := by exact_mod_cast hA
  constructor
  · have h1 := lie_mem_left ℂ L I _ (D.e j) h
    rw [D.he, D.pair] at h1
    have := I.smul_mem (A i j : ℂ)⁻¹ h1; rwa [smul_smul, inv_mul_cancel₀ hA', one_smul] at this
  · have h1 := lie_mem_left ℂ L I _ (D.f j) h
    rw [D.hf, D.pair] at h1
    have := I.smul_mem (-(A i j : ℂ)⁻¹) h1
    rwa [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hA', one_smul] at this
lemma f_mem {j : Fin n} (h : D.e j ∈ I) : D.f j ∈ I := (D.cA I (D.c_mem I h) (by rw [D.gcm.1]; norm_num)).2
lemma e_mem {j : Fin n} (h : D.f j ∈ I) : D.e j ∈ I := D.neg.f_mem I h
lemma TI_cl : Cl A (D.TI I) := fun i j h =>
  ⟨fun hi => (D.cA I (D.c_mem I hi) h).1, fun hj => (D.cA I (D.c_mem I hj) fun h' => h (D.gcm.2.2 _ _ h')).1⟩

/-- A root vector in an ideal has its support among the generators in the ideal. -/
lemma supp_TI {b : Fin n → ℤ} (h0 : ∀ i, 0 ≤ b i) (hb0 : b ≠ 0) {x : L} (hx : x ∈ D.W b) (hI : x ∈ I) (hx0 : x ≠ 0) :
    ∀ i, b i ≠ 0 → i ∈ D.TI I := by
  have key : ∀ (k : ℕ) (g : Fin n → ℕ), ∑ i, g i = k → g ≠ 0 → ∀ x ∈ D.W (fun i => (g i : ℤ)), x ∈ I → x ≠ 0 → ∃ i, g i ≠ 0 ∧ i ∈ D.TI I := by
    intro k
    induction k with
    | zero =>
      intro g hg hg0; exact absurd (funext fun i => (Finset.sum_eq_zero_iff.mp hg) i (Finset.mem_univ i)) hg0
    | succ k ih =>
      intro g hg hg0 x hx hI hx0
      obtain ⟨l, hl⟩ : ∃ l, ⁅D.f l, x⁆ ≠ 0 := by
        by_contra hh; push Not at hh; exact hx0 (D.low hg0 hx hh)
      have hgl : g l ≠ 0 := fun h => hl (D.f_kill (fun i => by positivity) (fun h' => hg0 (funext fun i => by simpa using congrFun h' i)) (by simp [h]) hx)
      have h1 := D.lie_W (D.f_W l) hx
      have e : (-Pi.single l 1 + fun i => (g i : ℤ)) = fun i => ((g - Pi.single l 1 : Fin n → ℕ) i : ℤ) := by
        ext i; by_cases h : i = l
        · subst h; simp; omega
        · simp [Pi.single_apply, h]
      rw [e] at h1
      have hsum : ∑ i, (g - Pi.single l 1 : Fin n → ℕ) i = k := by
        have h2 : g = (g - Pi.single l 1) + Pi.single l 1 := by
          ext i; by_cases h : i = l
          · subst h; simp; omega
          · simp [Pi.single_apply, h]
        have h3 : ∑ i, g i = ∑ i, (g - Pi.single l 1 : Fin n → ℕ) i + 1 := by
          conv_lhs => rw [h2]
          simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
        omega
      by_cases h3 : g - Pi.single l 1 = 0
      · refine ⟨l, hgl, ?_⟩
        rw [h3] at h1
        -- here `x` is a multiple of `e l`
        have hgs : g = Pi.single l 1 := by
          ext i; have := congrFun h3 i
          by_cases h : i = l
          · subst h; simp at this ⊢; omega
          · simp [Pi.single_apply, h] at this ⊢; exact this
        rw [D.W_pos hg0] at hx
        have : x ∈ Submodule.span ℂ {D.e l} := by
          refine Submodule.span_mono ?_ hx
          intro y hy
          rw [hgs] at hy
          generalize hq : (Pi.single l 1 : Fin n → ℕ) = q at hy
          cases hy with
          | one i =>
            have := congrFun hq i
            have hil : i = l := by by_contra h; simp [Pi.single_apply, h] at this
            rw [hil]; rfl
          | @cons i b' y' h =>
            exfalso; apply h.ne
            have h5 : ∑ j, b' j + 1 = 1 := by
              have := congrArg (fun q : Fin n → ℕ => ∑ j, q j) hq
              simpa [Finset.sum_add_distrib] using this.symm
            exact funext fun j => (Finset.sum_eq_zero_iff.mp (by omega : ∑ j, b' j = 0)) j (Finset.mem_univ j)
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp this
        have hr : r ≠ 0 := by rintro rfl; exact hx0 (zero_smul _ _)
        have := I.smul_mem r⁻¹ hI
        rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this
      · obtain ⟨i, h4, h5⟩ := ih _ hsum h3 _ h1 (I.lie_mem hI) hl
        exact ⟨i, fun h => h4 (by simp [h]), h5⟩
  obtain ⟨g, rfl⟩ := nat_of h0
  obtain ⟨i, hi, hiT⟩ := key _ g rfl (by rintro rfl; exact hb0 (by ext; simp)) x hx hI hx0
  rcases D.supp_cl (D.TI_cl I) h0 ((Submodule.ne_bot_iff _).mpr ⟨x, hx, hx0⟩) with h | h
  · exact h
  · exact absurd hiT (h i (by simpa using hi))

end KM
end KMC
end

/-! ### Part: Cob -/
section
namespace KMC
open Module
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
namespace KM
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (D : KM A L)

/-- Graded and almost stable under every root vector. -/
structure Al (Y : Submodule ℂ L) : Prop where
  gd : D.Gd Y
  alm : ∀ c, ∀ x ∈ D.W c, {b | ∃ y ∈ Y, y ∈ D.W b ∧ ⁅x, y⁆ ∉ Y}.Finite

lemma fpos (K : ℤ) : {b : Fin n → ℤ | (∀ i, 0 ≤ b i) ∧ ht b ≤ K}.Finite := by
  refine (bx n K).finite_toSet.subset fun b hb => ?_
  rw [Finset.mem_coe, bx, Fintype.mem_piFinset]
  intro i; rw [Finset.mem_Icc]
  have h1 := hb.1 i
  have h2 : b i ≤ ht b := Finset.single_le_sum (f := b) (fun i _ => hb.1 i) (Finset.mem_univ i)
  have := hb.2; omega

/-- A graded, almost stable hull, relative to `D'`, of the Borel subalgebra of `D`. -/
lemma hull {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ} (D' : KM B L) :
    ∃ Y, D'.Al Y ∧ D.G.Up 0 ≤ Y ∧ ∃ F : Submodule ℂ L, Module.Finite ℂ F ∧ Y ≤ D.G.Up 0 ⊔ F := by
  obtain ⟨F₀, h0, h1⟩ := D.alm (D'.s : L)
  obtain ⟨F₁, h2, h3, h4⟩ := D'.gd_hull F₀
  have hgd : D'.Gd (D.G.Up 0 ⊔ F₁) := by
    refine D'.gd_of fun x hx => ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [lie_add]
    refine Submodule.add_mem _ ((sup_le_sup_left h3 _) (h1 u hu)) (Submodule.mem_sup_right ?_)
    rw [← D'.R.sum v, lie_sum]
    exact F₁.sum_mem fun b _ => by rw [D'.R_pr b v D'.s]; exact F₁.smul_mem _ (h4 v hv b)
  refine ⟨D.G.Up 0 ⊔ F₁, ⟨hgd, fun c x hx => ?_⟩, le_sup_left, F₁, h2, le_rfl⟩
  obtain ⟨F₂, h5, h6⟩ := D.alm x
  let F₃ := F₂ ⊔ F₁.map (LieAlgebra.ad ℂ L x : L →ₗ[ℂ] L)
  haveI : Module.Finite ℂ (F₁.map (LieAlgebra.ad ℂ L x : L →ₗ[ℂ] L)) := Module.Finite.map _ _
  haveI : Module.Finite ℂ F₃ := Submodule.finite_sup _ _
  have h7 : ∀ y ∈ D.G.Up 0 ⊔ F₁, ⁅x, y⁆ ∈ (D.G.Up 0 ⊔ F₁) ⊔ F₃ := by
    intro y hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    rw [lie_add]
    refine Submodule.add_mem _ ((sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right) : D.G.Up 0 ⊔ F₂ ≤ _) (h6 u hu)) ?_
    exact Submodule.mem_sup_right (Submodule.mem_sup_right ⟨v, hv, rfl⟩)
  refine ((D'.fsupp F₃).preimage ((add_right_injective c).injOn)).subset ?_
  rintro b ⟨y, hy, hyb, hxy⟩
  by_contra hb
  apply hxy
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (h7 y hy)
  have h8 := (D'.R_mem _ _).mpr (D'.lie_W hx hyb)
  have h9 : D'.R.pr (c + b) v = 0 := by by_contra h; exact hb ⟨v, hv, h⟩
  rw [← h8, ← huv, map_add, h9, add_zero]
  exact hgd u hu _

/-- Elements that kill almost all positive parts of `Y`. -/
def Zs {Y : Submodule ℂ L} (hY : D.Al Y) : LieIdeal ℂ L where
  carrier := {z | {b | (∀ i, 0 ≤ b i) ∧ ∃ y ∈ Y, y ∈ D.W b ∧ ⁅z, y⁆ ≠ 0}.Finite}
  add_mem' := by
    intro z z' hz hz'
    refine (hz.union hz').subset ?_
    rintro b ⟨h0, y, h1, h2, h3⟩
    by_contra hh
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_exists, not_not] at hh
    exact h3 (by rw [add_lie, hh.1 h0 y h1 h2, hh.2 h0 y h1 h2, add_zero])
  zero_mem' := by
    refine Set.finite_empty.subset ?_
    rintro b ⟨-, y, -, -, h⟩
    exact h (zero_lie _)
  smul_mem' := by
    intro r z hz
    refine hz.subset ?_
    rintro b ⟨h0, y, h1, h2, h3⟩
    exact ⟨h0, y, h1, h2, fun h => h3 (by rw [smul_lie, h, smul_zero])⟩
  lie_mem := by
    intro x z hz
    have key (c : Fin n → ℤ) (x : L) (hx : x ∈ D.W c) : {b | (∀ i, 0 ≤ b i) ∧ ∃ y ∈ Y, y ∈ D.W b ∧ ⁅⁅x, z⁆, y⁆ ≠ 0}.Finite := by
      refine (((hz : Set.Finite _).union (hY.alm c x hx)).union (((hz : Set.Finite _).preimage ((add_right_injective c).injOn)).union
        (fpos (n := n) (-ht c)))).subset ?_
      rintro b ⟨h0, y, h1, h2, h3⟩
      by_contra hh
      simp only [Set.mem_union, not_or] at hh
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hh
      apply h3
      have b1 : ⁅z, y⁆ = 0 := by by_contra h; exact a1 ⟨h0, y, h1, h2, h⟩
      have b2 : ⁅x, y⁆ ∈ Y := by by_contra h; exact a2 ⟨y, h1, h2, h⟩
      have b3 : ⁅z, ⁅x, y⁆⁆ = 0 := by
        by_contra h
        have h4 := D.lie_W hx h2
        have h5 : D.W (c + b) ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨_, h4, fun h' => h (by rw [h', lie_zero])⟩
        have h6 : 0 ≤ ht (c + b) := by
          rw [ht_add]; have : ¬ ht b ≤ -ht c := fun h => a4 ⟨h0, h⟩
          omega
        exact a3 ⟨D.nonneg_of h5 h6, _, b2, h4, h⟩
      rw [lie_lie, b1, b3]; simp
    change Set.Finite _
    rw [← D.R.sum x]
    have : ∀ S : Finset (Fin n → ℤ), {b | (∀ i, 0 ≤ b i) ∧ ∃ y ∈ Y, y ∈ D.W b ∧ ⁅⁅∑ k ∈ S, D.R.pr k x, z⁆, y⁆ ≠ 0}.Finite := by
      intro S
      refine (S.finite_toSet.biUnion fun k _ => key k _ (D.R_pr k x)).subset ?_
      rintro b ⟨h0, y, h1, h2, h3⟩
      by_contra hh
      apply h3
      rw [sum_lie, sum_lie]
      refine Finset.sum_eq_zero fun k hk => ?_
      by_contra h; exact hh (Set.mem_biUnion (Finset.mem_coe.mpr hk) ⟨h0, y, h1, h2, h⟩)
    exact this _

lemma mem_Zs {Y : Submodule ℂ L} (hY : D.Al Y) {z : L} :
    z ∈ D.Zs hY ↔ {b | (∀ i, 0 ≤ b i) ∧ ∃ y ∈ Y, y ∈ D.W b ∧ ⁅z, y⁆ ≠ 0}.Finite := Iff.rfl

variable {P Q : Submodule ℂ L} (hP : D.Al P) (hQ : D.Al Q)

include hP in
/-- High parts of `P` commute with high parts of `Q`. -/
lemma kp [Module.Finite ℂ (P ⊓ Q : Submodule ℂ L)] : {b | (∀ i, 0 ≤ b i) ∧ ∃ p ∈ P, p ∈ D.W b ∧ p ∉ D.Zs hQ}.Finite := by
  have hS : (⋃ i, {b | ∃ y ∈ P, y ∈ D.W b ∧ ⁅D.e i, y⁆ ∉ P}).Finite := Set.finite_iUnion fun i => hP.alm _ _ (D.e_W i)
  obtain ⟨K, hK⟩ := (hS.image ht).bddAbove
  have up : ∀ {g : Fin n → ℕ} {x : L}, Word D.e g x → ∀ b, K < ht b → ∀ p ∈ P, p ∈ D.W b → ⁅x, p⁆ ∈ P := by
    have one (i : Fin n) (b) (hb : K < ht b) (p) (hp : p ∈ P) (hpb : p ∈ D.W b) : ⁅D.e i, p⁆ ∈ P := by
      by_contra h
      have := hK ⟨b, Set.mem_iUnion.mpr ⟨i, p, hp, hpb, h⟩, rfl⟩
      omega
    intro g x hw
    induction hw with
    | one i => exact one i
    | @cons i g x hw ih =>
      intro b hb p hp hpb
      rw [lie_lie]
      have h1 : 0 ≤ ht (fun i => (g i : ℤ)) := Finset.sum_nonneg fun i _ => by positivity
      refine P.sub_mem (one i _ ?_ _ (ih b hb p hp hpb) (D.lie_W (D.word_W hw) hpb)) (ih _ ?_ _ (one i b hb p hp hpb) (D.lie_W (D.e_W i) hpb))
      · rw [ht_add]; omega
      · rw [ht_add, ht_single]; omega
  refine (fpos (n := n) K).subset ?_
  rintro b ⟨h0, p, hp, hpb, hz⟩
  refine ⟨h0, ?_⟩
  by_contra hb
  apply hz
  rw [mem_Zs]
  refine (((hQ.alm b p hpb).union ((D.fsupp (P ⊓ Q)).preimage ((add_right_injective b).injOn))).union (Set.finite_singleton 0)).subset ?_
  rintro c ⟨hc, q, hq, hqc, hne⟩
  by_contra hh
  simp only [Set.mem_union, not_or, Set.mem_singleton_iff] at hh
  obtain ⟨⟨a1, a2⟩, a3⟩ := hh
  have b1 : ⁅p, q⁆ ∈ Q := by by_contra h; exact a1 ⟨q, hq, hqc, h⟩
  have b2 : ⁅p, q⁆ ∈ P := by
    obtain ⟨g, rfl⟩ := nat_of hc
    have hg : g ≠ 0 := by rintro rfl; exact a3 (by ext; simp)
    rw [D.W_pos hg] at hqc
    clear hq hne b1
    induction hqc using Submodule.span_induction with
    | mem x hx => rw [← lie_skew]; exact P.neg_mem (up hx b (by omega) p hp hpb)
    | zero => simp
    | add x y _ _ h1 h2 => rw [lie_add]; exact P.add_mem h1 h2
    | smul r x _ h1 => rw [lie_smul]; exact P.smul_mem r h1
  exact a2 ⟨_, ⟨b2, b1⟩, by rw [(D.R_mem _ _).mpr (D.lie_W hpb hqc)]; exact hne⟩

/-- Each raising generator kills the high part of `P` or that of `Q`. -/
lemma dich [Module.Finite ℂ (P ⊓ Q : Submodule ℂ L)] (j : Fin n) : D.e j ∈ D.Zs hP ∨ D.e j ∈ D.Zs hQ := by
  by_contra hh
  rw [not_or] at hh
  apply hh.1
  rw [mem_Zs]
  refine ((D.kp hP hQ).union (Set.finite_singleton 0)).subset ?_
  rintro b ⟨h0, p, hp, hpb, hne⟩
  by_contra h
  simp only [Set.mem_union, not_or, Set.mem_singleton_iff] at h
  have h1 : p ∈ D.Zs hQ := by by_contra h'; exact h.1 ⟨h0, p, hp, hpb, h'⟩
  have hp0 : p ≠ 0 := by rintro rfl; exact hne (lie_zero _)
  exact hne (D.e_kill (D.TI_cl _) h0 h.2 (D.supp_TI _ h0 h.2 hpb h1 hp0) hh.2 hpb)

/-- If all lowering operators kill almost everything then `Y` has only finitely many positive parts. -/
lemma small {Y : Submodule ℂ L} (hY : D.Al Y) {I : Submodule ℂ L} (hI : ∀ b, (∀ i, 0 ≤ b i) → b ≠ 0 → ∀ x ∈ I, x ∈ Y → x ∈ D.W b → x ≠ 0 →
    ∀ i, b i ≠ 0 → D.f i ∈ D.Zs hY) : {b | (∀ i, 0 ≤ b i) ∧ ∃ y ∈ Y, y ∈ I ∧ y ∈ D.W b ∧ y ≠ 0}.Finite := by
  classical
  have hf : (⋃ i : {i // D.f i ∈ D.Zs hY}, {b | (∀ i, 0 ≤ b i) ∧ ∃ y ∈ Y, y ∈ D.W b ∧ ⁅D.f i, y⁆ ≠ 0}).Finite :=
    Set.finite_iUnion fun i => i.2
  refine (hf.union (Set.finite_singleton 0)).subset ?_
  rintro b ⟨h0, y, hy, hyI, hyb, hy0⟩
  by_contra h
  simp only [Set.mem_union, not_or, Set.mem_singleton_iff] at h
  apply hy0
  have h1 := hI b h0 h.2 y hyI hy hyb hy0
  obtain ⟨g, rfl⟩ := nat_of h0
  refine D.low (g := g) (by rintro rfl; exact h.2 (by ext; simp)) hyb fun i => ?_
  by_cases hi : g i = 0
  · exact D.f_kill h0 h.2 (by simp [hi]) hyb
  · by_contra h'
    exact h.1 (Set.mem_iUnion.mpr ⟨⟨i, h1 i (by simpa using hi)⟩, h0, y, hy, hyb, h'⟩)

/-- An ideal that meets the Borel subalgebra in finite dimension is finite-dimensional. -/
lemma idfin (I : LieIdeal ℂ L) [Module.Finite ℂ ((I : Submodule ℂ L) ⊓ D.G.Up 0 : Submodule ℂ L)] : Module.Finite ℂ (I : Submodule ℂ L) := by
  obtain ⟨g, hg, -⟩ := uniq D D.neg
  have hle : (I : Submodule ℂ L) ≤ ((I : Submodule ℂ L) ⊓ D.G.Up 0) ⊔ ((I : Submodule ℂ L) ⊓ D.G.Up 0).map (g : L →ₗ[ℂ] L) := by
    refine Gd.le D (D.gd_ideal I) fun b x hx hb => ?_
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    have hW := (Submodule.ne_bot_iff _).mpr ⟨x, hb, hx0⟩
    by_cases h : 0 ≤ ht b
    · exact Submodule.mem_sup_left ⟨hx, D.G.hom_Up h (D.W_G hb)⟩
    · have h1 : ∀ i, 0 ≤ (-b) i := by
        rcases D.W_cases hW with h1 | h1
        · exact absurd (ht_nonneg h1) h
        · intro i; have := h1 i; simpa using this
      have hb0 : -b ≠ 0 := by intro h'; rw [neg_eq_zero] at h'; subst h'; simp [ht] at h
      have hb' : x ∈ D.neg.W (-b) := by rw [neg_W, neg_neg]; exact hb
      have h2 := D.neg.supp_TI I h1 hb0 hb' hx hx0
      obtain ⟨q, hq⟩ := nat_of h1
      rw [hq] at hb' h2
      have hq0 : q ≠ 0 := by rintro rfl; exact hb0 (by rw [hq]; ext; simp)
      rw [D.neg.W_pos hq0] at hb'
      refine Submodule.mem_sup_right ((Submodule.span_le.mpr ?_) hb')
      intro y hy
      have key : ∀ {q : Fin n → ℕ} {y : L}, Word D.neg.e q y → (∀ i, ((q i : ℕ) : ℤ) ≠ 0 → i ∈ D.neg.TI I) →
          ∃ z ∈ I, z ∈ D.G.Up 0 ∧ g z = y := by
        intro q y hw
        induction hw with
        | one i =>
          intro h; exact ⟨D.e i, D.e_mem I (h i (by simp)), D.G.hom_Up (by omega) (D.e_G i), hg i⟩
        | @cons i q y hw ih =>
          intro h
          obtain ⟨z, h3, h4, h5⟩ := ih fun j hj => h j (by have : q j ≠ 0 := by exact_mod_cast hj
                                                           simp only [Pi.add_apply]; push_cast; positivity)
          refine ⟨⁅D.e i, z⁆, I.lie_mem h3, ?_, by rw [g.map_lie, hg, h5]⟩
          exact D.lie_Up0 (D.G.hom_Up (by omega) (D.e_G i)) h4
      obtain ⟨z, h3, h4, h5⟩ := key hy h2
      exact ⟨z, ⟨h3, h4⟩, h5⟩
  haveI : Module.Finite ℂ (((I : Submodule ℂ L) ⊓ D.G.Up 0).map (g : L →ₗ[ℂ] L)) := Module.Finite.map _ _
  haveI := Submodule.finite_sup ((I : Submodule ℂ L) ⊓ D.G.Up 0) (((I : Submodule ℂ L) ⊓ D.G.Up 0).map (g : L →ₗ[ℂ] L))
  exact Submodule.finiteDimensional_of_le hle

end KM
end KMC
end

/-! ### Part: Fla -/
section
namespace KMC
open Module
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
namespace KM
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (D : KM A L)
open Classical in
/-- Sign change on a set of indices. -/
noncomputable def sg (F : Set (Fin n)) (b : Fin n → ℤ) : Fin n → ℤ := fun i => if i ∈ F then -b i else b i

lemma sg_sg (F : Set (Fin n)) (b : Fin n → ℤ) : sg F (sg F b) = b := by
  ext i; by_cases h : i ∈ F <;> simp [sg, h]

open Classical in
/-- Exchange `e` and `f` on a union of components. -/
noncomputable def fl (F : Set (Fin n)) (hF : Cl A F) : KM A L where
  gcm := D.gcm
  H := D.H
  a := fun i => if i ∈ F then -D.a i else D.a i
  c := fun i => if i ∈ F then -D.c i else D.c i
  e := fun i => if i ∈ F then D.f i else D.e i
  f := fun i => if i ∈ F then D.e i else D.f i
  fin := D.fin
  rk := D.rk
  ha := by
    have := D.ha.units_smul (fun i => if i ∈ F then (-1 : ℂˣ) else 1)
    convert this using 1
    ext i x; by_cases h : i ∈ F <;> simp [h, Units.smul_def]
  hc := by
    have := D.hc.units_smul (fun i => if i ∈ F then (-1 : ℂˣ) else 1)
    convert this using 1
    ext i; by_cases h : i ∈ F <;> simp [h, Units.smul_def]
  pair := by
    intro i j
    by_cases hA : A i j = 0
    · by_cases h1 : i ∈ F <;> by_cases h2 : j ∈ F <;> simp [h1, h2, D.pair, hA]
    · have := hF i j hA
      by_cases h1 : i ∈ F
      · simp [h1, this.mp h1, D.pair]
      · have h2 : j ∉ F := fun h => h1 (this.mpr h)
        simp only [h1, h2, if_false]; exact D.pair i j
  comm := D.comm
  ef := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases h : i ∈ F
      · simp only [h, if_true]; rw [← lie_skew, D.ef]; simp
      · simp [h, D.ef]
    · simp only [hij, if_false]
      have hA (h : ¬ (i ∈ F ↔ j ∈ F)) : A i j = 0 := by by_contra h'; exact h (hF i j h')
      by_cases h1 : i ∈ F <;> by_cases h2 : j ∈ F <;> simp only [h1, h2, if_true, if_false]
      · rw [← lie_skew, D.ef, if_neg (Ne.symm hij), neg_zero]
      · exact D.neg.ee hij (hA (by simp [h1, h2]))
      · exact D.ee hij (hA (by simp [h1, h2]))
      · rw [D.ef, if_neg hij]
  he := by
    intro h i; by_cases h1 : i ∈ F <;> simp [h1, D.he, D.hf]
  hf := by
    intro h i; by_cases h1 : i ∈ F <;> simp [h1, D.he, D.hf]
  gen := by
    have h0 : LieSubalgebra.lieSpan ℂ L ((D.H : Set L) ∪ Set.range D.e ∪ Set.range D.f) ≤
        LieSubalgebra.lieSpan ℂ L ((D.H : Set L) ∪ Set.range (fun i => if i ∈ F then D.f i else D.e i) ∪
          Set.range fun i => if i ∈ F then D.e i else D.f i) := by
      refine LieSubalgebra.lieSpan_le.mpr ?_
      rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;> apply LieSubalgebra.subset_lieSpan
      · exact Or.inl (Or.inl hx)
      · by_cases h : i ∈ F
        · exact Or.inr ⟨i, by simp [h]⟩
        · exact Or.inl (Or.inr ⟨i, by simp [h]⟩)
      · by_cases h : i ∈ F
        · exact Or.inl (Or.inr ⟨i, by simp [h]⟩)
        · exact Or.inr ⟨i, by simp [h]⟩
    rw [D.gen] at h0; exact top_unique h0
  ideal := D.ideal

variable {F : Set (Fin n)} (hF : Cl A F)
lemma fl_e (i : Fin n) : (i ∈ F → (D.fl F hF).e i = D.f i) ∧ (i ∉ F → (D.fl F hF).e i = D.e i) :=
  ⟨fun h => by simp [fl, h], fun h => by simp [fl, h]⟩

open Classical in
lemma fl_W (b : Fin n → ℤ) : (D.fl F hF).W b = D.W (sg F b) := by
  have e (h : D.H) : (D.fl F hF).wt b h = D.wt (sg F b) h := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (b i : ℂ) * (if i ∈ F then -D.a i else D.a i) h = ((if i ∈ F then -b i else b i : ℤ) : ℂ) * D.a i h
    by_cases h1 : i ∈ F
    · simp only [h1, if_true, LinearMap.neg_apply]; push_cast; ring
    · simp only [h1, if_false]
  ext x
  constructor
  · intro hx h; have := hx h; rw [e h] at this; exact this
  · intro hx h; have := hx h; rw [← e h] at this; exact this

/-- Projections for two data whose weight spaces agree after relabelling. -/
lemma R_re (E : KM A L) (σ : (Fin n → ℤ) → (Fin n → ℤ)) (hσ : ∀ b, σ (σ b) = b) (h : ∀ b, E.W b = D.W (σ b)) (b : Fin n → ℤ) (x : L) :
    E.R.pr b x = D.R.pr (σ b) x := by
  refine D.R.ind (p := fun x => E.R.pr b x = D.R.pr (σ b) x) (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy]) x fun c => ?_
  have h1 : D.R.pr c x ∈ E.W (σ c) := by rw [h, hσ]; exact D.R_pr c x
  by_cases hb : b = σ c
  · subst hb; rw [(E.R_mem _ _).mpr h1, hσ, D.R.pp]
  · rw [E.R.ne hb ((E.R_mem _ _).mpr h1), D.R.idem, if_neg]
    intro h2; apply hb; rw [← h2, hσ]

lemma Al_re (E : KM A L) (σ : (Fin n → ℤ) → (Fin n → ℤ)) (hσ : ∀ b, σ (σ b) = b) (h : ∀ b, E.W b = D.W (σ b)) {Y : Submodule ℂ L}
    (hY : D.Al Y) : E.Al Y := by
  refine ⟨fun x hx b => by rw [D.R_re E σ hσ h]; exact hY.gd x hx _, fun c x hx => ?_⟩
  rw [h] at hx
  have inj : Function.Injective σ := fun a b hab => by rw [← hσ a, hab, hσ]
  refine ((hY.alm _ x hx).preimage inj.injOn).subset ?_
  rintro b ⟨y, h1, h2, h3⟩
  exact ⟨y, h1, by rwa [h] at h2, h3⟩

lemma Al_neg {Y : Submodule ℂ L} (hY : D.Al Y) : D.neg.Al Y := D.Al_re D.neg (fun b => -b) neg_neg D.neg_W hY
lemma Al_fl {Y : Submodule ℂ L} (hY : D.Al Y) : (D.fl F hF).Al Y := D.Al_re _ (sg F) (sg_sg F) (D.fl_W hF) hY

lemma cl_compl (h : Cl A F) : Cl A Fᶜ := fun i j hij => not_congr (h i j hij)

/-- After the flip the raising generators kill almost all positive parts. -/
lemma fl_Zs {Y : Submodule ℂ L} (hY : D.Al Y) (h1 : ∀ j ∉ F, D.e j ∈ D.Zs hY) (h2 : ∀ j ∈ F, D.f j ∈ D.neg.Zs (D.Al_neg hY)) (j : Fin n) :
    (D.fl F hF).e j ∈ (D.fl F hF).Zs (D.Al_fl hF hY) := by
  set E := D.fl F hF with hE
  have inj : Function.Injective (sg F) := fun a b hab => by rw [← sg_sg F a, hab, sg_sg]
  rw [mem_Zs]
  by_cases hj : j ∈ F
  · rw [(D.fl_e hF j).1 hj]
    have h3 := (D.neg.mem_Zs (D.Al_neg hY)).mp (h2 j hj)
    refine ((h3.preimage (neg_injective.comp inj).injOn).union (Set.finite_singleton 0)).subset ?_
    rintro b ⟨h0, y, hy, hyb, hne⟩
    by_cases hb0 : b = 0
    · exact Or.inr hb0
    left
    have hW : E.W b ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨y, hyb, fun h => hne (by rw [h, lie_zero])⟩
    rcases E.supp_cl hF h0 hW with h | h
    · have e : (-sg F b) = b := by
        ext i; by_cases hi : i ∈ F
        · simp [sg, hi]
        · have : b i = 0 := by by_contra h'; exact hi (h i h')
          simp [sg, hi, this]
      refine ⟨fun i => by change 0 ≤ (-sg F b) i; rw [e]; exact h0 i, y, hy, ?_, hne⟩
      change y ∈ D.neg.W (-sg F b)
      rw [neg_W, neg_neg, ← D.fl_W hF]; exact hyb
    · exfalso; apply hne
      have := E.e_kill (cl_compl hF) h0 hb0 h (l := j) (by simpa using hj) hyb
      rwa [(D.fl_e hF j).1 hj] at this
  · rw [(D.fl_e hF j).2 hj]
    have h3 := (D.mem_Zs hY).mp (h1 j hj)
    refine ((h3.preimage inj.injOn).union (Set.finite_singleton 0)).subset ?_
    rintro b ⟨h0, y, hy, hyb, hne⟩
    by_cases hb0 : b = 0
    · exact Or.inr hb0
    left
    have hW : E.W b ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨y, hyb, fun h => hne (by rw [h, lie_zero])⟩
    rcases E.supp_cl hF h0 hW with h | h
    · exfalso; apply hne
      have := E.e_kill hF h0 hb0 h (l := j) hj hyb
      rwa [(D.fl_e hF j).2 hj] at this
    · have e : sg F b = b := by
        ext i; by_cases hi : i ∈ F
        · have : b i = 0 := by by_contra h'; exact h i h' hi
          simp [sg, hi, this]
        · simp [sg, hi]
      refine ⟨fun i => by rw [e]; exact h0 i, y, hy, ?_, hne⟩
      rw [← D.fl_W hF]; exact hyb

/-- The same after passing to the opposite datum. -/
lemma fl_Zs' {Y : Submodule ℂ L} (hY : D.Al Y) (h1 : ∀ j ∉ F, D.f j ∈ D.neg.Zs (D.Al_neg hY)) (h2 : ∀ j ∈ F, D.e j ∈ D.Zs hY) (j : Fin n) :
    (D.fl F hF).f j ∈ (D.fl F hF).neg.Zs ((D.fl F hF).Al_neg (D.Al_fl hF hY)) := by
  have h3 : ∀ j ∈ F, D.neg.f j ∈ D.neg.neg.Zs (D.neg.Al_neg (D.Al_neg hY)) := by
    intro j hj
    have := h2 j hj
    rw [mem_Zs] at this ⊢
    simp only [neg_W, neg_neg]; exact this
  have h4 := D.neg.fl_Zs hF (D.Al_neg hY) h1 h3 j
  rw [mem_Zs] at h4 ⊢
  have e1 : (D.neg.fl F hF).e j = (D.fl F hF).f j := rfl
  have e2 (b) : (D.neg.fl F hF).W b = (D.fl F hF).neg.W b := by
    rw [fl_W, neg_W, neg_W, fl_W]; congr 1
    ext i; by_cases hi : i ∈ F <;> simp [sg, hi]
  rw [e1] at h4
  simpa only [e2] using h4

end KM
end KMC
end

/-! ### Part: Coc -/
section
namespace KMC
open Module
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

lemma fin_of {X Y F : Submodule ℂ L} [Module.Finite ℂ F] (h : X ≤ Y ⊔ F) (hXY : Module.Finite ℂ (X ⊓ Y : Submodule ℂ L)) : Module.Finite ℂ X := by
  obtain ⟨F', h1, -, h3⟩ := reps h
  haveI := Submodule.finite_sup (X ⊓ Y) F'
  exact Submodule.finiteDimensional_of_le h3

namespace KM
section
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (D : KM A L)
lemma neg_pr (b : Fin n → ℤ) (x : L) : D.neg.R.pr b x = D.R.pr (-b) x := D.R_re D.neg (fun b => -b) neg_neg D.neg_W b x

lemma bb_H : D.G.Up 0 ⊓ D.neg.G.Up 0 ≤ D.H := by
  rintro x ⟨h1, h2⟩
  rw [← D.R.sum x]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hb : D.R.pr b x ≠ 0 := by simpa using hb
  have h3 := D.mem_Up.mp h1 b hb
  have h4 := D.neg.mem_Up.mp h2 (-b) (by rw [neg_pr, neg_neg]; exact hb)
  rw [ht_neg] at h4
  have h5 : ht b = 0 := by omega
  rw [← D.Z_zero, ← h5]; exact D.W_Z b (D.R_pr b x)

lemma bb_top : D.G.Up 0 ⊔ D.neg.G.Up 0 = ⊤ := by
  refine top_unique (D.W_top ▸ iSup_le fun b x hx => ?_)
  rcases le_total 0 (ht b) with h | h
  · exact Submodule.mem_sup_left (D.G.hom_Up h (D.W_G hx))
  · refine Submodule.mem_sup_right (D.neg.G.hom_Up (k := ht (-b)) (by rw [ht_neg]; omega) (D.neg.W_G ?_))
    rw [neg_W, neg_neg]; exact hx
end

variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ} (D : KM A L) (D' : KM B L)

/-- If `P` is small on both sides of the component of `j`, then that component is finite-dimensional. -/
lemma bad {P Q : Submodule ℂ L} (hP : D'.Al P) (hQ : D'.Al Q) (hD : D.G.Up 0 ≤ P) {j : Fin m}
    (h1 : D'.e j ∈ D'.Zs hP) (h2 : D'.f j ∈ D'.neg.Zs (D'.Al_neg hP)) :
    D'.e j ∈ D'.Zs hQ ∧ D'.f j ∈ D'.neg.Zs (D'.Al_neg hQ) := by
  let I : LieIdeal ℂ L := D'.Zs hP ⊓ D'.neg.Zs (D'.Al_neg hP)
  have hej : D'.e j ∈ I := ⟨h1, D'.e_mem _ h2⟩
  have hfj : D'.f j ∈ I := D'.f_mem I hej
  have s1 := D'.small hP (I := (I : Submodule ℂ L)) fun b h0 hb0 x hxI hxP hxb hx0 i hi =>
    (D'.f_mem I (D'.supp_TI I h0 hb0 hxb hxI hx0 i hi)).1
  have s2 := D'.neg.small (D'.Al_neg hP) (I := (I : Submodule ℂ L)) fun b h0 hb0 x hxI hxP hxb hx0 i hi =>
    (D'.neg.f_mem I (D'.neg.supp_TI I h0 hb0 hxb hxI hx0 i hi)).2
  have hfin : Module.Finite ℂ ((I : Submodule ℂ L) ⊓ P : Submodule ℂ L) := by
    have hS := s1.union (s2.preimage (neg_injective (G := Fin m → ℤ)).injOn)
    haveI := D'.fin_sup hS
    have := Gd.ofbot D' (Gd.inf D' (D'.gd_ideal I) hP.gd) (Z := ⊥) _ (fun b hb x hx hxb => by
      rw [Submodule.mem_bot]
      by_contra hx0
      rcases D'.W_cases ((Submodule.ne_bot_iff _).mpr ⟨x, hxb, hx0⟩) with h | h
      · exact hb (Or.inl ⟨h, x, hx.2, hx.1, hxb, hx0⟩)
      · refine hb (Or.inr ⟨fun i => by have := h i; simpa using this, x, hx.2, hx.1, ?_, hx0⟩)
        rw [neg_W, neg_neg]; exact hxb) hS
    rw [bot_sup_eq] at this
    exact Submodule.finiteDimensional_of_le this
  haveI : Module.Finite ℂ ((I : Submodule ℂ L) ⊓ D.G.Up 0 : Submodule ℂ L) :=
    Submodule.finiteDimensional_of_le (inf_le_inf_left _ hD)
  haveI := D.idfin I
  have gen (E : KM B L) (hE : E.Al Q) (hj : E.e j ∈ I) : E.e j ∈ E.Zs hE := by
    rw [mem_Zs]
    refine ((E.fsupp (I : Submodule ℂ L)).preimage ((add_right_injective (Pi.single j 1)).injOn)).subset ?_
    rintro b ⟨-, y, -, hyb, hne⟩
    exact ⟨_, lie_mem_left ℂ L I _ y hj, by rw [(E.R_mem _ _).mpr (E.lie_W (E.e_W j) hyb)]; exact hne⟩
  exact ⟨gen D' hQ hej, gen D'.neg (D'.Al_neg hQ) hfj⟩

include D' in
/-- Step 1: after exchanging `e` and `f` on some components the Borel subalgebras are commensurable. -/
theorem comm_ : ∃ E : KM B L, Cm (D.G.Up 0) (E.G.Up 0) := by
  obtain ⟨P, hP, hP1, F₁, hF₁, hP2⟩ := D.hull D'
  obtain ⟨Q, hQ, hQ1, F₂, hF₂, hQ2⟩ := D.neg.hull D'
  haveI fPQ : Module.Finite ℂ (P ⊓ Q : Submodule ℂ L) := by
    refine fin_of (F := F₁) (inf_le_left.trans hP2) (fin_of (Y := D.neg.G.Up 0) (F := F₂) ((inf_le_left.trans inf_le_right).trans hQ2) ?_)
    haveI := D.fin
    exact Submodule.finiteDimensional_of_le (S₂ := D.H) fun x hx => D.bb_H ⟨hx.1.2, hx.2⟩
  haveI fQP : Module.Finite ℂ (Q ⊓ P : Submodule ℂ L) := by rw [inf_comm]; exact fPQ
  have top : P ⊔ Q = ⊤ := top_unique (D.bb_top ▸ sup_le_sup hP1 hQ1)
  have d1 (j) := D'.dich hP hQ j
  have d2 (j) : D'.f j ∈ D'.neg.Zs (D'.Al_neg hP) ∨ D'.f j ∈ D'.neg.Zs (D'.Al_neg hQ) := D'.neg.dich (D'.Al_neg hP) (D'.Al_neg hQ) j
  have b1 (j) := D.bad D' hP hQ hP1 (j := j)
  have b2 (j) := D.neg.bad D' hQ hP hQ1 (j := j)
  let F : Set (Fin m) := {j | D'.e j ∉ D'.Zs hQ ∨ D'.f j ∉ D'.neg.Zs (D'.Al_neg hP)}
  have hF : Cl B F := by
    intro i j h
    have h1 := D'.TI_cl (D'.Zs hQ) i j h
    have h2 := D'.TI_cl (D'.neg.Zs (D'.Al_neg hP)) i j h
    have h3 (i) : D'.f i ∈ D'.neg.Zs (D'.Al_neg hP) ↔ i ∈ D'.TI (D'.neg.Zs (D'.Al_neg hP)) := ⟨fun h => D'.e_mem _ h, fun h => D'.f_mem _ h⟩
    change (_ ∨ _) ↔ (_ ∨ _)
    rw [h3, h3]; exact or_congr (not_congr h1) (not_congr h2)
  have inF (j) (hj : j ∈ F) : D'.e j ∈ D'.Zs hP ∧ D'.f j ∈ D'.neg.Zs (D'.Al_neg hQ) := by
    rcases hj with hj | hj
    · have h1 := (d1 j).resolve_right hj
      exact ⟨h1, (d2 j).resolve_left fun h2 => hj (b1 j h1 h2).1⟩
    · have h1 := (d2 j).resolve_left hj
      exact ⟨(d1 j).resolve_right fun h2 => hj (b2 j h2 h1).2, h1⟩
  have outF (j) (hj : j ∉ F) : D'.e j ∈ D'.Zs hQ ∧ D'.f j ∈ D'.neg.Zs (D'.Al_neg hP) := by
    by_contra h; apply hj; rw [not_and_or] at h; exact h
  let E := D'.fl F hF
  have hEQ : E.Al Q := D'.Al_fl hF hQ
  have hEP : E.Al P := D'.Al_fl hF hP
  have e1 (j) : E.e j ∈ E.Zs hEQ := D'.fl_Zs hF hQ (fun j hj => (outF j hj).1) (fun j hj => (inF j hj).2) j
  have e2 (j) : E.f j ∈ E.neg.Zs (E.Al_neg hEP) := D'.fl_Zs' hF hP (fun j hj => (outF j hj).2) (fun j hj => (inF j hj).1) j
  have s1 := E.small hEQ (I := ⊤) fun b _ _ x _ _ _ _ i _ => E.f_mem _ (e1 i)
  have s2 := E.neg.small (E.Al_neg hEP) (I := ⊤) fun b _ _ x _ _ _ _ i _ => E.neg.f_mem _ (e2 i)
  have s3 := s2.preimage (neg_injective (G := Fin m → ℤ)).injOn
  haveI := E.fin_sup s1
  haveI := E.fin_sup s3
  have p1 := Gd.ofbot E hEP.gd (Z := E.G.Up 0) _ (fun b hb x hx hxb => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    rcases E.W_cases ((Submodule.ne_bot_iff _).mpr ⟨x, hxb, hx0⟩) with h | h
    · exact E.G.hom_Up (ht_nonneg h) (E.W_G hxb)
    · exfalso
      refine hb ⟨fun i => by have := h i; simpa using this, x, hx, trivial, ?_, hx0⟩
      rw [neg_W, neg_neg]; exact hxb) s3
  have hUgd : E.Gd (E.G.Up 0) := E.gd_of fun x hx => E.lie_Up0 (E.G.hom_Up le_rfl (E.H_G E.s.2)) hx
  have p2 := Gd.ofbot E hUgd (Z := P) _ (fun b hb x hx hxb => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact P.zero_mem
    have hxR := (E.R_mem b x).mpr hxb
    have h0 := E.nonneg_of ((Submodule.ne_bot_iff _).mpr ⟨x, hxb, hx0⟩) (E.mem_Up.mp hx b (by rw [hxR]; exact hx0))
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (top.ge (show x ∈ ⊤ from trivial))
    have hq0 : E.R.pr b q = 0 := by
      by_contra h; exact hb ⟨h0, _, hEQ.gd q hq b, trivial, E.R_pr b q, h⟩
    rw [← hxR, ← hpq, map_add, hq0, add_zero]; exact hEP.gd p hp b) s1
  refine ⟨E, _, Submodule.finite_sup (F₁ ⊔ _) _, (hP1.trans p1).trans (sup_le_sup_left le_sup_right _), p2.trans (sup_le (hP2.trans (sup_le_sup_left (le_sup_left.trans le_sup_left) _)) (le_sup_of_le_right (le_sup_of_le_left le_sup_right)))⟩

/-- Relabel the simple roots. -/
noncomputable def re (σ : Fin m ≃ Fin n) (h : ∀ i j, B i j = A (σ i) (σ j)) (hB : OMA.S_mo_16382.IsGCM B) : KM B L where
  gcm := hB
  H := D.H
  a := D.a ∘ σ
  c := D.c ∘ σ
  e := D.e ∘ σ
  f := D.f ∘ σ
  fin := D.fin
  rk := by
    have hm : B.map (Int.cast : ℤ → ℂ) = Matrix.reindex σ.symm σ.symm (A.map (Int.cast : ℤ → ℂ)) := by
      ext i j
      change (B i j : ℂ) = (A (σ i) (σ j) : ℂ)
      rw [h]
    have mn : m = n := by simpa using Fintype.card_congr σ
    rw [hm, Matrix.rank_reindex, D.rk, mn]
  ha := D.ha.comp _ σ.injective
  hc := D.hc.comp _ σ.injective
  pair := by intro i j; rw [h]; exact D.pair (σ i) (σ j)
  comm := D.comm
  ef := by intro i j; simpa only [Function.comp_apply, σ.injective.eq_iff] using D.ef (σ i) (σ j)
  he := fun z i => D.he z (σ i)
  hf := fun z i => D.hf z (σ i)
  gen := by rw [σ.surjective.range_comp D.e, σ.surjective.range_comp D.f]; exact D.gen
  ideal := D.ideal

/-- Two data on isomorphic algebras: an isomorphism that matches the generators. -/
theorem align {M : Type} [LieRing M] [LieAlgebra ℂ M] (D₁ : KM A L) (D₂ : KM B M) (iso : L ≃ₗ⁅ℂ⁆ M) :
    ∃ (φ : M ≃ₗ⁅ℂ⁆ L) (r : Fin m → Fin n), ∀ i, φ (D₂.e i) = D₁.e (r i) := by
  obtain ⟨E, hE⟩ := D₁.comm_ (D₂.map iso.symm)
  obtain ⟨r, hr, h⟩ := D₁.same E hE
  obtain ⟨g, hg, -⟩ := uniq D₂ (D₁.re (Equiv.ofBijective r hr) h D₂.gcm)
  exact ⟨g, r, hg⟩

end KM
end KMC
end

/-- Simple generator lines of isomorphic Kac-Moody algebras can be aligned. -/
theorem OMA.solution : OMA.R_mo_16382_R1_H2_R1.H2 := by
  intro n m A B hA hB L M _ _ _ _ e d hL hM iso
  obtain ⟨H, a, c, f, ⟨fin, rk⟩, ha, hc, pair, comm, ef, he, hf, gen, ideal⟩ := hL
  obtain ⟨K, b, k, g, ⟨fin', rk'⟩, hb, hk, pair', comm', ef', he', hf', gen', ideal'⟩ := hM
  let D₁ : KMC.KM A L := ⟨hA, H, a, c, e, f, fin, rk, ha, hc, pair, comm, ef, he, hf, gen, ideal⟩
  let D₂ : KMC.KM B M := ⟨hB, K, b, k, d, g, fin', rk', hb, hk, pair', comm', ef', he', hf', gen', ideal'⟩
  obtain ⟨φ, r, h⟩ := KMC.KM.align D₁ D₂ iso
  exact ⟨φ, r, fun _ => 1, fun _ => one_ne_zero, fun i => by rw [one_smul]; exact h i⟩
