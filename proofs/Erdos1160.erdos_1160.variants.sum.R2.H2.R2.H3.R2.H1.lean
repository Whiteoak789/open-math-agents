import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R2
import Mathlib

-- Step Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H3.R2.H1
-- Credit: @Cube-Oakley


-- Bound on the number of nilpotent groups of mixed order below 2^m, via the decomposition
-- into Sylow subgroups and G. Higman's lower bound for the number of 2-groups (1960).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H2.lean (via LTS Wiki)
-- Credit: @kamaleshanantha (PR 11285), shortened by @ppleskov and @hafidh561, assembled by @tharunekam and compressed by @Ciphore
open Finite renaming injective_iff_bijective → 𝓍,of_equiv → 𝓏,of_injective → 𝓬,of_surjective → 𝔟,equivFin → 𝔡
open Finset renaming sum_add_distrib → 𝒶,mul_prod_erase → 𝒷,mem_of_mem_erase → 𝓁,prod_pow → 𝓄,sum_le_sum → 𝓊,sum_comm → 𝓎,Ico → 𝓒,erase_eq_of_notMem → 𝓔,ne_of_mem_erase → 𝓙,dvd_prod_of_mem → 𝓚,sum_range_succ → 𝓣,prod_le_prod' → 𝓨,sum_range_id → 𝓫,sum_ite_eq' → 𝓮,card_filter → 𝓯,sum_congr → 𝓳,mem_range → 𝓴,mem_Ico → 𝓺,range → 𝔀,univ → 𝔖,sum_filter → 𝔗,sum_boole → 𝔘,prod_pos → 𝔙,prod_finset_coe → 𝔚,prod_coe_sort → 𝔛,mem_image → 𝔜,mem_filter → 𝔝,Iio → 𝔞
open Fintype renaming ofFinite → 𝓋,sum_prod_type → 𝓘,card_subtype → 𝓢,card_fun → 𝓱,card → 𝓼,sum_prod_type_right → 𝔒,card_prod → 𝔓,card_option → 𝔔,card_fin → 𝔕
open Function renaming update_of_ne → 𝒨,update → 𝒬,Surjective → 𝒯,Injective → 𝒺,Bijective → 𝓅,update_self → 𝓖,update_idem → 𝓗,update_eq_self_iff → 𝔑
open Group renaming IsNilpotent → 𝒦,nilpotent_of_mulEquiv → 𝔤,ext → 𝔥
open List renaming ofFn → 𝓸,prod_append → 𝓹,prod_cons → 𝓾,ofFn_succ → 𝓿,ofFn_add → 𝔂,mem_ofFn → 𝔃,prod_eq_one → 𝔦
open Monoid renaming End → 𝓂
open Nat renaming card → 𝒜,pow_le_pow_left → 𝒝,prime_of_mem_primeFactors → 𝒞,card_congr → 𝒠,pow_le_pow_right → 𝒡,card_fin → 𝒢,pow_mul → 𝒣,mul_le_mul_right → 𝒤,mul_le_mul_left → 𝒧,card_prod → 𝒩,card_le_card_of_surjective → 𝒪,card_fun → 𝒭,choose_succ_succ → 𝒰,le_of_mul_le_mul_right → 𝒱,card_eq_one_iff_unique → 𝒲,card_eq_fintype_card → 𝒳,pow_le_pow_iff_left → 𝒵,card_zmod → 𝒹,mul_comm → 𝒻,card_pos → 𝒼,mul_le_mul → 𝒾,sub_add_cancel → 𝒿,pow_pos → 𝓀,card_zpowers → 𝓃,mul_pow → 𝓆,card_sigma → 𝓇,choose_one_right → 𝓈,le_add_right → 𝓐,factorization_le_of_le_pow → 𝓑,card_le_card_of_injective → 𝓓,prime_two → 𝓛,le_of_dvd → 𝓜,pow_lt_pow_iff_right → 𝓠,eq_zero_of_dvd_of_lt → 𝓡,Prime → 𝓥,mul_div_cancel_left → 𝓦,exists_eq_add_of_le → 𝓧,card_sum → 𝓩,equivFinOfCardPos → 𝓭,card_coe_set_eq → 𝓲,mul_right_comm → 𝓶,mul_div_cancel → 𝓷,card_unique → 𝓽,mul_assoc → 𝔄,succ_pos → 𝔅,zero_le → 𝔆,pow_add → 𝔇,card_pi → 𝔈
open Nat.le renaming intro → 𝓉
open Set renaming range → 𝒥,ncard_le_ncard → 𝒴,finite_range → 𝒸,ncard_le_ncard_of_injOn → 𝒽,rangeFactorization_surjective → 𝓌,rangeFactorization → 𝓪,finite_singleton → 𝓰,ncard_image_le → 𝓵,mem_iUnion → 𝔁,univ → 𝔎
open Filter CategoryTheory Erdos1160
namespace Child2


section



namespace Erdos1160.Tables

open CategoryTheory


def orderClasses (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk _ '' {G : FiniteGrp.{0} | 𝒜 G = n}


def GroupTable (n : ℕ) :=
  { t : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = t }

instance {n : ℕ} : Finite (GroupTable n) := by
  unfold GroupTable
  infer_instance


noncomputable abbrev model {n : ℕ} (t : GroupTable n) : FiniteGrp.{0} :=
  @FiniteGrp.of (Fin n) t.property.choose inferInstance


def product (G : FiniteGrp) (a b : G) : G := a * b

theorem model_mul {n : ℕ} (t : GroupTable n) (a b : Fin n) :
    product (model t) a b = t.val a b :=
  congrFun (congrFun t.property.choose_spec a) b


noncomputable def groupClass {n : ℕ} (t : GroupTable n) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.mk _ (model t)


theorem iso_of_mul_equiv {G H : FiniteGrp} (e : G ≃ H)
    (h : ∀ a b, e (product G a b) = product H (e a) (e b)) : Nonempty (G ≅ H) := by
  let f : G ≃* H := { e with map_mul' := h }
  exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩


theorem range_groupClass (n : ℕ) : 𝒥 (@groupClass n) = orderClasses n := by
  ext c
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨model t, 𝒢 n, rfl⟩
  · rintro ⟨G, hG, rfl⟩
    let e : Fin n ≃ G := ((𝓭 (α := G) 𝒼.ne').trans
      (finCongr hG)).symm
    let law : Group (Fin n) := e.group
    let t : GroupTable n := ⟨law.mul, law, rfl⟩
    refine ⟨t, Quotient.sound ?_⟩
    apply iso_of_mul_equiv e
    intro a b
    exact (congrArg (fun z => e z) (model_mul t a b)).trans (e.apply_symm_apply (e a * e b))

theorem orderClasses_finite (n : ℕ) : (orderClasses n).Finite := by
  rw [← range_groupClass]
  exact 𝒸 _

theorem g_pos {n : ℕ} (hn : 0 < n) : 0 < Erdos1160.g n := by
  let : NeZero n := ⟨hn.ne'⟩
  let G := @FiniteGrp.of (Multiplicative (Fin n)) inferInstance (inferInstanceAs (Finite (Fin n)))
  change 0 < (orderClasses n).ncard
  exact ((Set.ncard_pos (orderClasses_finite n)).2
    ⟨Quotient.mk _ G, G, 𝒢 n, rfl⟩)

end Erdos1160.Tables

end


section

namespace Erdos1160.DirectFactors

open Function


theorem idempotent_power {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ n : ℕ, 0 < n ∧ x^(n+n) = x^n := by
  obtain ⟨i,j,hij,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => x^k) (fun _ => Set.mem_univ _)
  let d := j-i
  have hd : 0 < d := by dsimp [d]; omega
  have hp : x^i * x^d = x^i := by
    rw [← pow_add, show i+d=j by dsimp [d]; omega]
    exact he.symm
  have periodic (k : ℕ) : x^i * x^(d*k) = x^i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hp]
  let n := d*(i+1)
  have hi : i ≤ n := by
    dsimp [n]
    have := 𝒤 (i+1) hd
    omega
  refine ⟨n, Nat.mul_pos hd (𝔅 _), ?_⟩
  calc
    x^(n+n) = x^(n-i) * (x^i * x^n) := by
      rw [← mul_assoc, ← pow_add, 𝒿 hi, ← pow_add]
    _ = x^n := by rw [show x^i*x^n=x^i from periodic (i+1), ← pow_add, 𝒿 hi]


def Indecomp (A : Type) [Group A] : Prop :=
  ∀ (B C : Type) [Group B] [Group C] [Finite B] [Finite C],
    (A ≃* B × C) → Subsingleton B ∨ Subsingleton C

private def multiply {A B C : Type*} [Group A] [Group B] [Group C]
    (u : A →* C) (v : B →* C) (h : ∀ a b, Commute (u a) (v b)) : A × B →* C where
  toFun x := u x.1 * v x.2
  map_one' := by simp
  map_mul' x y := by
    change u (x.1*y.1) * v (x.2*y.2) = (u x.1*v x.2)*(u y.1*v y.2)
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (u y.1), (h y.1 x.2).eq]
    simp only [mul_assoc]

private theorem bijective_split {A B : Type*} [Group A] [Group B]
    (p : A →* B) (s : B →* A) (hs : ∀ b, p (s b) = b)
    (hc : ∀ b (k : p.ker), Commute (s b) k.val) :
    Bijective (multiply s p.ker.subtype hc) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    rintro ⟨b,k⟩ hk
    change s b * k.val = 1 at hk
    have hb := congrArg p hk
    rw [map_mul, hs, k.property, mul_one, map_one] at hb
    subst b
    simpa using hk
  · intro a
    refine ⟨⟨p a, ⟨(s (p a))⁻¹*a, ?_⟩⟩, ?_⟩
    · change p ((s (p a))⁻¹*a) = 1
      simp [hs]
    · change s (p a) * ((s (p a))⁻¹ * a) = a
      simp

private def normalMap {A : Type} [Group A] (f : 𝓂 A) : Prop :=
  ∀ a x, f (a*x*a⁻¹) = a*f x*a⁻¹

private theorem normal_pow {A : Type} [Group A] {f : 𝓂 A}
    (hf : normalMap f) (n : ℕ) : normalMap (f^n) := by
  induction n with
  | zero => intro a x; rfl
  | succ n ih =>
    intro a x
    rw [pow_succ]
    change (f^n) (f (a*x*a⁻¹)) = a * (f^n) (f x) * a⁻¹
    rw [hf, ih]


private theorem normal_dichotomy {A : Type} [Group A] [Finite A]
    (hA : Indecomp A) (f : 𝓂 A) (hf : normalMap f) :
    Bijective f ∨ ∃ n : ℕ, 0 < n ∧ ∀ x, (f^n) x = 1 := by
  classical
  letI : Finite (𝓂 A) := 𝓬 _ (DFunLike.coe_injective :
    Injective (fun z : 𝓂 A => (z : A → A)))
  obtain ⟨n,hn,hh⟩ := idempotent_power f
  let e := f^n
  have idem (x : A) : e (e x) = e x := by
    rw [pow_add] at hh
    exact DFunLike.congr_fun hh x
  let p := e.rangeRestrict
  let s := e.range.subtype
  have hs (b : e.range) : p (s b) = b := by
    apply Subtype.ext
    obtain ⟨x,hx⟩ := b.property
    change e b.val = b.val
    rw [← hx]
    exact idem x
  have hc (b : e.range) (k : p.ker) : Commute (s b) k.val := by
    obtain ⟨x,hx⟩ := b.property
    have hk : e k.val = 1 := congrArg Subtype.val k.property
    have h := normal_pow hf n k.val x
    change e (k.val*x*k.val⁻¹) = k.val*e x*k.val⁻¹ at h
    rw [map_mul, map_mul, map_inv, hk, one_mul, inv_one, mul_one] at h
    change b.val * k.val = k.val * b.val
    rw [← hx]
    exact (eq_mul_inv_iff_mul_eq.mp h)
  let iso := MulEquiv.ofBijective _ (bijective_split p s hs hc)
  rcases hA _ _ iso.symm with h | h
  · right
    exact ⟨n,hn,fun x => congrArg Subtype.val (@Subsingleton.elim _ h (p x) 1)⟩
  · left
    have he : Injective p := (injective_iff_map_eq_one _).mpr fun x hx =>
      congrArg Subtype.val (@Subsingleton.elim _ h (⟨x,hx⟩ : p.ker) 1)
    apply (𝓍).mp
    intro x y hxy
    apply he
    apply Subtype.ext
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change (f^n) x = (f^n) y
    rw [hk,pow_succ]
    exact congrArg (f^k) hxy

section Exchange

variable {A B H K : Type} [Group A] [Group B] [Group H] [Group K]

private def leftIn (e : A × B ≃* H × K) : A →* H :=
  (MonoidHom.fst H K).comp (e.toMonoidHom.comp (MonoidHom.inl A B))

private def leftOut (e : A × B ≃* H × K) : H →* A := leftIn e.symm

private def component (e : A × B ≃* H × K) : 𝓂 A := (leftOut e).comp (leftIn e)

private theorem component_normal (e : A × B ≃* H × K) : normalMap (component e) := by
  intro a x
  let u := e (a,1)
  let v := e (x,1)
  have conj : e (a*x*a⁻¹,1) = u*v*u⁻¹ := by
    change e (a*x*a⁻¹,1) = e (a,1)*e (x,1)*(e (a,1))⁻¹
    rw [←map_inv, ←map_mul, ←map_mul]
    simp
  have proj : ((u*v*u⁻¹).1, (1:K)) = u * (v.1,1) * u⁻¹ := by ext <;> simp
  change (e.symm ((e (a*x*a⁻¹,1)).1,1)).1 = a*(e.symm (v.1,1)).1*a⁻¹
  rw [conj, proj, map_mul, map_mul, map_inv]
  simp [u]

private theorem component_choice [Finite A] (ha : Indecomp A)
    (e : A × B ≃* H × K) :
    Bijective (component e) ∨ Bijective (component (e.trans (MulEquiv.prodComm (M:=H) (N:=K)))) := by
  let f := component e
  let g := component (e.trans (MulEquiv.prodComm (M:=H) (N:=K)))
  have split (x : A) : f x * g x = x := by
    change (e.symm ((e (x,1)).1,1)).1 * (e.symm (1,(e (x,1)).2)).1 = x
    rw [← Prod.fst_mul, ← map_mul]
    simp
  rcases normal_dichotomy ha f (component_normal e) with h | ⟨n,hn,h⟩
  · exact Or.inl h
  · right
    apply 𝓍.mp
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have fix : f x = x := by simpa only [show g x = 1 from hx,mul_one] using split x
    have iter (k : ℕ) : (f^k) x = x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ]
        change (f^k) (f x) = x
        rw [fix, ih]
    exact (iter n).symm.trans (h x)


private theorem exchange_left (e : A × B ≃* H × K) (hf : Bijective (component e)) :
    ∃ (T : Subgroup H), Nonempty (H ≃* A × T) ∧ Nonempty (B ≃* T × K) := by
  let p := leftOut e
  let i := leftIn e
  let f := MulEquiv.ofBijective (component e) hf
  let s := i.comp f.symm.toMonoidHom
  have hs (a : A) : p (s a) = a := f.apply_symm_apply a
  have hc (a : A) (k : p.ker) : Commute (s a) k.val := by
    have hk : (e.symm (k.val,1)).1 = 1 := k.property
    have cs : Commute (f.symm a,(1:B)) (e.symm (k.val,1)) := by
      change (_,_) * _ = _ * (_,_)
      ext <;> simp [hk]
    have hc' := (cs.map e.toMonoidHom).map (MonoidHom.fst H K)
    simpa [s, i, leftIn] using hc'
  refine ⟨p.ker, ⟨(MulEquiv.ofBijective _ (bijective_split p s hs hc)).symm⟩, ?_⟩
  let w : p.ker × K →* B := (MonoidHom.snd A B).comp
    (e.symm.toMonoidHom.comp (p.ker.subtype.prodMap (MonoidHom.id K)))
  have inj : Injective w := by
    apply (injective_iff_map_eq_one _).mpr
    rintro ⟨h,k⟩ hk
    change (e.symm (h.val,k)).2 = 1 at hk
    let a := (e.symm (h.val,k)).1
    have ea : e (a,1) = (h.val,k) := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact Prod.ext rfl hk.symm
    have fa : f a = 1 := by
      change p (e (a,1)).1 = 1
      rw [ea]
      exact h.property
    have ha : a = 1 := f.injective (fa.trans f.map_one.symm)
    rw [ha, show ((1,1) : A × B) = 1 from rfl, map_one] at ea
    exact Prod.ext (Subtype.ext (congrArg Prod.fst ea.symm)) (congrArg (Prod.snd (α:=H)) ea.symm)
  have sur : Surjective w := by
    intro b
    let v := e (1,b)
    let a := f.symm (p v.1)
    let z := e (a,1)
    have hz : p z.1 = p v.1 := f.apply_symm_apply _
    refine ⟨⟨⟨(z⁻¹*v).1, ?_⟩,(z⁻¹*v).2⟩, ?_⟩
    · change p (z.1⁻¹*v.1) = 1
      simp [hz]
    · change (e.symm (z⁻¹*v)).2 = b
      simp [z,v]
  exact ⟨(MulEquiv.ofBijective w ⟨inj,sur⟩).symm⟩


theorem exchange [Finite A] (ha : Indecomp A) (e : A × B ≃* H × K) :
    (∃ T : Subgroup H, Nonempty (H ≃* A × T) ∧ Nonempty (B ≃* T × K)) ∨
    (∃ T : Subgroup K, Nonempty (K ≃* A × T) ∧ Nonempty (B ≃* H × T)) := by
  rcases component_choice ha e with l | r
  · exact Or.inl (exchange_left e l)
  · obtain ⟨T,h,⟨b⟩⟩ := exchange_left (e.trans (MulEquiv.prodComm (M:=H) (N:=K))) r
    exact Or.inr ⟨T,h,⟨b.trans MulEquiv.prodComm⟩⟩

end Exchange

open CategoryTheory Tables

abbrev Class := Quotient (isIsomorphicSetoid FiniteGrp.{0})
private abbrev cl (A : FiniteGrp.{0}) : Class := Quotient.mk _ A
private abbrev prodGrp (A B : FiniteGrp.{0}) := FiniteGrp.of (A × B)

private theorem cl_congr {A B : FiniteGrp.{0}} (e : A ≃* B) : cl A = cl B :=
  Quotient.sound ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp) e.toGrpIso⟩

private noncomputable def equivOfEq {A B : FiniteGrp.{0}} (h : cl A = cl B) : A ≃* B :=
  ((inducedFunctor FiniteGrp.toGrp).mapIso (Quotient.exact h).some).groupIsoToMulEquiv

private def attach (A : FiniteGrp.{0}) : Class → Class :=
  Quotient.map (prodGrp A) (by
    rintro B C ⟨e⟩
    apply Quotient.exact
    exact cl_congr ((MulEquiv.refl A).prodCongr
      ((inducedFunctor FiniteGrp.toGrp).mapIso e).groupIsoToMulEquiv))


def pairs (G : FiniteGrp.{0}) : Set (Class × Class) :=
  {p | ∃ H K : FiniteGrp.{0}, p = (cl H,cl K) ∧ Nonempty (G ≃* H × K)}

private theorem cover {G A B : FiniteGrp.{0}} (e : G ≃* A × B) (ha : Indecomp A) :
    pairs G ⊆ (fun p : Class × Class => (attach A p.1,p.2)) '' pairs B ∪
      (fun p : Class × Class => (p.1,attach A p.2)) '' pairs B := by
  rintro _ ⟨H,K,rfl,⟨v⟩⟩
  rcases exchange ha (e.symm.trans v) with ⟨T,⟨h⟩,⟨b⟩⟩ | ⟨T,⟨h⟩,⟨b⟩⟩
  · let F := FiniteGrp.of T
    exact Or.inl ⟨(cl F,cl K),⟨F,K,rfl,⟨b⟩⟩,Prod.ext (cl_congr h.symm) rfl⟩
  · let F := FiniteGrp.of T
    exact Or.inr ⟨(cl H,cl F),⟨H,F,rfl,⟨b⟩⟩,Prod.ext rfl (cl_congr h.symm)⟩

private theorem atom (G : FiniteGrp.{0}) (hg : 1 < 𝒜 G) :
    ∃ A B : FiniteGrp.{0}, Indecomp A ∧ 1 < 𝒜 A ∧ Nonempty (G ≃* A × B) := by
  classical
  by_cases h : Indecomp G
  · let e : G × PUnit ≃* G := MulEquiv.prodUnique
    exact ⟨G,FiniteGrp.of PUnit,h,hg,⟨e.symm⟩⟩
  · unfold Indecomp at h
    push Not at h
    obtain ⟨X,Y,gx,gy,fx,fy,e,nx,ny⟩ := h
    let _ := gx
    let _ := gy
    let _ := fx
    let _ := fy
    have hx : 1 < 𝒜 X := by
      have hn : 𝒜 X ≠ 1 := fun h => not_subsingleton X (𝒲.mp h).1
      have := 𝒼 (α:=X)
      omega
    have hy : 1 < 𝒜 Y := by
      have hn : 𝒜 Y ≠ 1 := fun h => not_subsingleton Y (𝒲.mp h).1
      have := 𝒼 (α:=Y)
      omega
    have hc : 𝒜 G = 𝒜 X * 𝒜 Y :=
      (𝒠 e.toEquiv).trans (𝒩 _ _)
    obtain ⟨A,B,ha,hcard,⟨u⟩⟩ := atom (FiniteGrp.of X) hx
    exact ⟨A,prodGrp B (FiniteGrp.of Y),ha,hcard,
      ⟨(e.trans (u.prodCongr (MulEquiv.refl Y))).trans MulEquiv.prodAssoc⟩⟩
termination_by 𝒜 G
decreasing_by change 𝒜 X < 𝒜 G; rw [hc]; nlinarith

private theorem trivialClass {G : FiniteGrp.{0}} (h : 𝒜 G = 1) :
    cl G = cl (FiniteGrp.of PUnit) := by
  haveI := (𝒲.mp h).1
  letI : Unique G := uniqueOfSubsingleton 1
  let e : G ≃ PUnit := Equiv.ofUnique G PUnit
  exact cl_congr (B:=FiniteGrp.of PUnit) { e with map_mul' := fun _ _ => rfl }


theorem pairs_count (G : FiniteGrp.{0}) :
    (pairs G).Finite ∧ (pairs G).ncard ≤ 𝒜 G := by
  classical
  by_cases hg : 1 < 𝒜 G
  · obtain ⟨A,B,ha,hA,⟨e⟩⟩ := atom G hg
    have hc : 𝒜 G = 𝒜 A * 𝒜 B :=
      (𝒠 e.toEquiv).trans (𝒩 _ _)
    obtain ⟨fin,cnt⟩ := pairs_count B
    have ff := (fin.image (fun p : Class × Class => (attach A p.1,p.2))).union
      (fin.image (fun p : Class × Class => (p.1,attach A p.2)))
    refine ⟨ff.subset (cover e ha), ?_⟩
    apply (𝒴 (cover e ha) ff).trans
    apply (Set.ncard_union_le _ _).trans
    have hh := Nat.add_le_add (𝓵 (s:=pairs B)
      (f:=fun p => (attach A p.1,p.2)) fin) (𝓵 (s:=pairs B)
      (f:=fun p => (p.1,attach A p.2)) fin)
    exact hh.trans (by rw [hc]; nlinarith)
  · have pos : 0 < 𝒜 G := 𝒼
    let t := cl (FiniteGrp.of PUnit)
    have sub : pairs G ⊆ ({(t,t)} : Set (Class × Class)) := by
      rintro _ ⟨H,K,rfl,⟨v⟩⟩
      have h : 𝒜 G = 𝒜 H * 𝒜 K :=
        (𝒠 v.toEquiv).trans (𝒩 _ _)
      have eq : 𝒜 H * 𝒜 K = 1 := by omega
      have hH := Nat.eq_one_of_mul_eq_one_right eq
      have hK : 𝒜 K = 1 := by simpa [hH] using eq
      exact Prod.ext (trivialClass hH) (trivialClass hK)
    exact ⟨(𝓰 _).subset sub,
      (𝒴 sub (𝓰 _)).trans (by simp; omega)⟩
termination_by 𝒜 G
decreasing_by rw [hc]; have := 𝒼 (α:=B); nlinarith



theorem product_count (a b : ℕ) : g a * g b ≤ (a*b) * g (a*b) := by
  classical
  let F := (orderClasses_finite (a*b)).toFinset
  let S (c : Class) := pairs c.out
  have mem (c : Class) : c ∈ F ↔ c ∈ orderClasses (a*b) := Set.Finite.mem_toFinset _
  have sub : orderClasses a ×ˢ orderClasses b ⊆ ⋃ c ∈ F, S c := by
    rintro ⟨x,y⟩ ⟨⟨H,hH,rfl⟩,⟨K,hK,rfl⟩⟩
    let G := prodGrp H K
    have card : 𝒜 G = a*b := (𝒩 H K).trans (congrArg₂ (·*·) hH hK)
    refine 𝔁.mpr ⟨cl G,𝔁.mpr ⟨(mem _).mpr ⟨G,card,rfl⟩, ?_⟩⟩
    exact ⟨H,K,rfl,⟨equivOfEq (Quotient.out_eq (cl G))⟩⟩
  have fin : (⋃ c ∈ F, S c).Finite :=
    F.finite_toSet.biUnion (fun c _ => (pairs_count c.out).1)
  have H : ∀ c ∈ F, (S c).ncard ≤ a*b := by
    intro c hc
    obtain ⟨G,hG,e⟩ := (mem c).mp hc
    have h := 𝒠 (equivOfEq (c.out_eq.trans e.symm)).toEquiv
    exact (pairs_count c.out).2.trans (h.trans hG).le
  calc
    g a * g b = (orderClasses a ×ˢ orderClasses b).ncard := Set.ncard_prod.symm
    _ ≤ _ := 𝒴 sub fin
    _ ≤ ∑ c ∈ F, (S c).ncard := F.set_ncard_biUnion_le S
    _ ≤ ∑ _c ∈ F, a*b := 𝓊 H
    _ = (a*b)*g (a*b) := by
      have hf : F.card = g (a*b) := (Set.ncard_eq_toFinset_card _ (orderClasses_finite (a*b))).symm
      simp [hf,𝒻]


end Erdos1160.DirectFactors

end


section



open CategoryTheory
open scoped BigOperators

namespace Erdos1160.NilpotentCounts
open Erdos1160.Tables


abbrev Profile (n : ℕ) := ∀ p : n.primeFactors, orderClasses (p.val ^ n.factorization p.val)

def nilpotentClasses (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk _ '' {G : FiniteGrp.{0} | 𝒜 G = n ∧ 𝒦 G}

noncomputable def rep {k : ℕ} (c : orderClasses k) : FiniteGrp.{0} :=
  Classical.choose c.property

theorem rep_class {k : ℕ} (c : orderClasses k) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep c) = c.val :=
  (Classical.choose_spec c.property).2

noncomputable def realize {n : ℕ} (x : Profile n) : FiniteGrp.{0} :=
  FiniteGrp.of (∀ p, rep (x p))

noncomputable def realizeClass {n : ℕ} (x : Profile n) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) := Quotient.mk _ (realize x)

noncomputable def sylowProfile (G : FiniteGrp.{0}) : Profile (𝒜 G) := by
  intro p
  letI : Fact (𝓥 p.val) := ⟨𝒞 p.property⟩
  let P : Sylow p.val G := default
  exact ⟨Quotient.mk _ (FiniteGrp.of P), FiniteGrp.of P, P.card_eq_multiplicity, rfl⟩

theorem realize_sylowProfile (G : FiniteGrp.{0}) [𝒦 G] :
    realizeClass (sylowProfile G) = Quotient.mk _ G := by
  apply Quotient.sound
  let E : (∀ p : (𝒜 G).primeFactors,
      ∀ P : Sylow p.val G, P) ≃* G := Sylow.directProductOfNormal fun _ => inferInstance
  let L (p : (𝒜 G).primeFactors) :
      (∀ P : Sylow p.val G, P) ≃* rep (sylowProfile G p) := by
    letI : Fact (𝓥 p.val) := ⟨𝒞 p.property⟩
    let P : Sylow p.val G := default
    have h : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep (sylowProfile G p)) =
        Quotient.mk _ (FiniteGrp.of P) := rep_class _
    let i := Classical.choice (Quotient.exact h)
    let e := ((inducedFunctor FiniteGrp.toGrp).mapIso i).groupIsoToMulEquiv
    letI : Unique (Sylow p.val G) := Sylow.unique_of_normal P inferInstance
    exact (MulEquiv.piUnique (fun Q : Sylow p.val G => Q)).trans e.symm
  let e : realize (sylowProfile G) ≃* G := (MulEquiv.piCongrRight L).symm.trans E
  exact iso_of_mul_equiv e.toEquiv e.map_mul

theorem classes_subset_range (n : ℕ) :
    nilpotentClasses n ⊆ 𝒥 (@realizeClass n) := by
  rintro _ ⟨G, ⟨rfl,h⟩,rfl⟩
  letI := h
  exact ⟨sylowProfile G, realize_sylowProfile G⟩

instance profilesFinite (n : ℕ) : Finite (Profile n) := by
  letI (p : n.primeFactors) : Finite (orderClasses (p.val ^ n.factorization p.val)) :=
    (orderClasses_finite _).to_subtype
  unfold Profile
  infer_instance


theorem nilpotent_ncard_le (n : ℕ) :
    (nilpotentClasses n).ncard ≤ ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  calc
    _ ≤ (𝒥 (@realizeClass n)).ncard := 𝒴 (classes_subset_range n) (𝒸 _)
    _ ≤ 𝒜 (Profile n) := 𝒪 (𝓪 _) 𝓌
    _ = ∏ p : n.primeFactors, g (p.val ^ n.factorization p.val) := by
      rw [𝔈]
      rfl
    _ = _ := 𝔚 (fun p => g (p ^ n.factorization p)) n.primeFactors

end Erdos1160.NilpotentCounts

end


section

namespace Erdos1160.CentralLifts

open scoped commutatorElement

variable {I J : Type} {p : ℕ}

abbrev Grp (R : J → FreeGroup I) := PresentedGroup (𝒥 R)

def newRel (R : J → FreeGroup I) (c : J → Fin p) : Unit ⊕ (I ⊕ J) → FreeGroup (Option I)
  | .inl _ => FreeGroup.of none ^ p
  | .inr (.inl i) => ⁅FreeGroup.of (none : Option I), FreeGroup.of (some i)⁆
  | .inr (.inr j) => FreeGroup.map some (R j) * (FreeGroup.of none ^ (c j).val)⁻¹

abbrev Lift (R : J → FreeGroup I) (c : J → Fin p) := Grp (newRel R c)

def z (R : J → FreeGroup I) (c : J → Fin p) : Lift R c := PresentedGroup.of none

def old (R : J → FreeGroup I) (c : J → Fin p) (i : I) : Lift R c := PresentedGroup.of (some i)

theorem relation {A B : Type} (S : B → FreeGroup A) (j : B) :
    PresentedGroup.mk (𝒥 S) (S j) = 1 :=
  PresentedGroup.one_of_mem ⟨j,rfl⟩

theorem z_pow (R : J → FreeGroup I) (c : J → Fin p) : z R c ^ p = 1 := by
  simpa only [newRel, map_pow, z, PresentedGroup.of] using relation (newRel R c) (.inl ())

theorem z_commutes_old (R : J → FreeGroup I) (c : J → Fin p) (i : I) :
    Commute (z R c) (old R c i) := by
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [newRel, map_commutatorElement, z, old, PresentedGroup.of] using
    relation (newRel R c) (.inr (.inl i))

theorem z_central (R : J → FreeGroup I) (c : J → Fin p) :
    z R c ∈ Subgroup.center (Lift R c) := by
  rw [Subgroup.center_eq_iInf (PresentedGroup.closure_range_of (𝒥 (newRel R c)))]
  simp only [Subgroup.mem_iInf, Subgroup.mem_centralizer_singleton_iff]
  rintro _ ⟨_ | i,rfl⟩
  · rfl
  · exact (z_commutes_old R c i).eq

instance z_normal (R : J → FreeGroup I) (c : J → Fin p) :
    (Subgroup.zpowers (z R c)).Normal where
  conj_mem n hn g := by
    have hcenter : n ∈ Subgroup.center (Lift R c) := (Subgroup.zpowers_le.mpr (z_central R c)) hn
    have hc := Subgroup.mem_center_iff.mp hcenter g
    rwa [hc, mul_inv_cancel_right]

def inc (R : J → FreeGroup I) (c : J → Fin p) : FreeGroup I →* Lift R c :=
  (PresentedGroup.mk (𝒥 (newRel R c))).comp (FreeGroup.map some)

theorem inc_rel (R : J → FreeGroup I) (c : J → Fin p) (j : J) :
    inc R c (R j) = z R c ^ (c j).val := by
  apply eq_of_mul_inv_eq_one
  simpa only [newRel, map_mul, map_inv, map_pow, inc, MonoidHom.comp_apply, z, PresentedGroup.of]
    using relation (newRel R c) (.inr (.inr j))

def quotientMap (R : J → FreeGroup I) (c : J → Fin p) :
    Grp R →* (Lift R c ⧸ Subgroup.zpowers (z R c)) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (inc R c)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    change (QuotientGroup.mk' _) (inc R c (R j)) = 1
    rw [inc_rel, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)

theorem quotientMap_old (R : J → FreeGroup I) (c : J → Fin p) (i : I) :
    quotientMap R c (PresentedGroup.of i) = (QuotientGroup.mk' _) (old R c i) := by rfl

theorem quotientMap_surjective (R : J → FreeGroup I) (c : J → Fin p) :
    𝒯 (quotientMap R c) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers (z R c)) y
  change (QuotientGroup.mk' _) x ∈ (quotientMap R c).range
  have h : (quotientMap R c).range.comap (QuotientGroup.mk' (Subgroup.zpowers (z R c))) = ⊤ := by
    apply top_unique
    rw [← PresentedGroup.closure_range_of (𝒥 (newRel R c))]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_ | i,rfl⟩
    · change (QuotientGroup.mk' (Subgroup.zpowers (z R c))) (z R c) ∈ (quotientMap R c).range
      have hz : (QuotientGroup.mk' (Subgroup.zpowers (z R c))) (z R c) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
      rw [hz]
      exact Subgroup.one_mem _
    · exact ⟨PresentedGroup.of i,quotientMap_old R c i⟩
  exact (show x ∈ (quotientMap R c).range.comap (QuotientGroup.mk' _) by rw [h]; trivial)

theorem card_lift (R : J → FreeGroup I) (c : J → Fin p) [Finite (Grp R)] (hp : 0 < p) :
    𝒜 (Lift R c) ≤ 𝒜 (Grp R) * p := by
  let N := Subgroup.zpowers (z R c)
  have hc : 𝒜 N ≤ p := by
    rw [show 𝒜 N = orderOf (z R c) from 𝓃 _]
    exact 𝓜 hp (orderOf_dvd_iff_pow_eq_one.mpr (z_pow R c))
  rw [𝒠 (Subgroup.groupEquivQuotientProdSubgroup (s := N)), 𝒩]
  exact 𝒾 (𝒪 (quotientMap R c) (quotientMap_surjective R c)) hc

theorem finite_lift (R : J → FreeGroup I) (c : J → Fin p) [Finite (Grp R)] (hp : 0 < p) :
    Finite (Lift R c) := by
  let N := Subgroup.zpowers (z R c)
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (z_pow R c)
  let : Finite N := Nat.finite_of_card_ne_zero (by rw [show 𝒜 N = orderOf (z R c) from 𝓃 _]; exact fun e => by simp [e] at hd; omega)
  let : Finite (Lift R c ⧸ N) := 𝔟 (quotientMap R c) (quotientMap_surjective R c)
  exact 𝓏 _ (Subgroup.groupEquivQuotientProdSubgroup (s := N)).symm

end Erdos1160.CentralLifts

end


section

namespace Erdos1160.CentralLifts

open scoped commutatorElement

variable {I J : Type} {p : ℕ}

theorem lift_surjection {U Q : Type} [Group U] [Group Q] [Finite U]
    (R : J → FreeGroup I) (q : U →* Q) (hq : 𝒯 q)
    (u : U) (hu : orderOf u = p) (hcenter : u ∈ Subgroup.center U)
    (hker : q.ker = Subgroup.zpowers u) (e : Grp R →* Q) (he : 𝒯 e) :
    ∃ c : J → Fin p, ∃ f : Lift R c →* U, 𝒯 f := by
  classical
  choose x hx using (fun i : I => hq (e (PresentedGroup.of i)))
  let X := FreeGroup.lift x
  have hqX : q.comp X = e.comp (PresentedGroup.mk (𝒥 R)) :=
    FreeGroup.ext_hom _ _ (fun i => by simpa [X, PresentedGroup.of] using hx i)
  have hrel (j : J) : X (R j) ∈ Subgroup.zpowers u := by
    rw [← hker, MonoidHom.mem_ker]
    change (q.comp X) (R j) = 1
    rw [hqX, MonoidHom.comp_apply, relation, map_one]
  have existsTwist (j : J) : ∃ t : Fin p, X (R j) = u ^ t.val := by
    have h := (isOfFinOrder_of_finite u).mem_zpowers_iff_mem_range_orderOf.mp (hrel j)
    obtain ⟨k,hk,heq⟩ := 𝔜.mp h
    exact ⟨⟨k,hu ▸ 𝓴.mp hk⟩,heq.symm⟩
  choose c hc using existsTwist
  let y : Option I → U := fun o => o.elim u x
  let Y := FreeGroup.lift y
  have hu1 : Y (FreeGroup.of none) = u := by simp [Y,y]
  have hxi (i : I) : Y (FreeGroup.of (some i)) = x i := by simp [Y,y]
  have hXY : Y.comp (FreeGroup.map some) = X := FreeGroup.ext_hom _ _ (fun i => by simp [Y,X,y])
  have rels : ∀ w ∈ 𝒥 (newRel R c), Y w = 1 := by
    rintro w ⟨(_ | (i | j)),rfl⟩
    · simpa only [newRel, map_pow, hu1, ← hu] using pow_orderOf_eq_one u
    · rw [newRel, map_commutatorElement, hu1, hxi, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp hcenter _).symm
    · simp only [newRel,map_mul,map_inv,map_pow,hu1]
      change (Y.comp (FreeGroup.map some)) (R j) * (u ^ (c j).val)⁻¹ = 1
      rw [hXY,hc,mul_inv_cancel]
  let f : Lift R c →* U := PresentedGroup.toGroup rels
  have fgen (i : Option I) : f (PresentedGroup.of i) = y i := PresentedGroup.toGroup.of rels
  have hcomp : (q.comp f).comp (inc R c) = e.comp (PresentedGroup.mk (𝒥 R)) := by
    apply FreeGroup.ext_hom
    intro i
    change q (f (PresentedGroup.of (some i))) = e (PresentedGroup.of i)
    rw [fgen]
    exact hx i
  refine ⟨c,f,?_⟩
  have uin : u ∈ f.range := ⟨PresentedGroup.of none, fgen none⟩
  have kernel : q.ker ≤ f.range := hker ▸ (Subgroup.zpowers_le.mpr uin)
  intro a
  obtain ⟨b,hb⟩ := he (q a)
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective (𝒥 R) b
  let v := inc R c w
  have qv : q (f v) = q a := (DFunLike.congr_fun hcomp w).trans hb
  have ha : a * (f v)⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,qv,mul_inv_cancel]
  obtain ⟨r,hr⟩ := kernel ha
  exact ⟨r*v,by rw [map_mul,hr,inv_mul_cancel_right]⟩

theorem exists_central_prime {p k : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (h : 𝒜 G = p^(k+1)) :
    ∃ u : G, u ∈ Subgroup.center G ∧ orderOf u = p := by
  obtain ⟨j,hj,hz⟩ := IsPGroup.card_center_eq_prime_pow h (by omega)
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p
    (hz ▸ (dvd_pow_self _ (Nat.ne_of_gt hj)))
  exact ⟨t.val,t.property,(Subgroup.orderOf_coe t).trans ht⟩

theorem normal_zpowers_of_central {G : Type} [Group G] (u : G) (hz : u ∈ Subgroup.center G) :
    (Subgroup.zpowers u).Normal where
  conj_mem n hn g := by
    have hc := Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hz) hn) g
    rwa [hc,mul_inv_cancel_right]

theorem card_quotient_prime {G : Type} [Group G] {u : G}
    [_n : (Subgroup.zpowers u).Normal] {p k : ℕ} (hp : 0 < p)
    (ho : orderOf u = p) (h : 𝒜 G = p^(k+1)) :
    𝒜 (G ⧸ Subgroup.zpowers u) = p^k := by
  apply Nat.mul_left_cancel hp
  calc
    p * 𝒜 (G ⧸ Subgroup.zpowers u) = 𝒜 (Subgroup.zpowers u) * (Subgroup.zpowers u).index := by
      rw [𝓃, ho, Subgroup.index_eq_card]
    _ = 𝒜 G := Subgroup.card_mul_index _
    _ = p*p^k := by rw [h, pow_succ, mul_comm]

end Erdos1160.CentralLifts

end


section

namespace Erdos1160.CentralLifts

def Gen : ℕ → Type
  | 0 => Empty
  | k + 1 => Option (Gen k)

def Rel : ℕ → Type
  | 0 => Empty
  | k + 1 => Unit ⊕ (Gen k ⊕ Rel k)

def Codes (p : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => Codes p k × (Rel k → Fin p)

def relations {p : ℕ} : {k : ℕ} → Codes p k → Rel k → FreeGroup (Gen k)
  | 0, _, r => nomatch r
  | k + 1, c, r => newRel (relations (k := k) c.1) c.2 r

instance genFinite (k : ℕ) : Finite (Gen k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ k ih => exact inferInstanceAs (Finite (Option (Gen k)))

instance relFinite (k : ℕ) : Finite (Rel k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ k ih => exact inferInstanceAs (Finite (Unit ⊕ (Gen k ⊕ Rel k)))

instance codeFinite (p k : ℕ) : Finite (Codes p k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ k ih => exact inferInstanceAs (Finite (Codes p k × (Rel k → Fin p)))

theorem card_gen (k : ℕ) : 𝒜 (Gen k) = k := by
  induction k with
  | zero => simp [Gen]
  | succ k ih =>
    change 𝒜 (Option (Gen k)) = k+1
    letI := 𝓋 (Gen k)
    simpa only [𝒳, 𝔔] using congrArg (· + 1) ih

theorem twice_card_rel (k : ℕ) : 2 * 𝒜 (Rel k) = k*(k+1) := by
  induction k with
  | zero => simp [Rel]
  | succ k ih =>
    change 2 * 𝒜 (Unit ⊕ (Gen k ⊕ Rel k)) = (k+1)*(k+1+1)
    simp only [𝓩, 𝓽, card_gen]
    nlinarith only [ih]

theorem card_codes_succ (p k : ℕ) :
    𝒜 (Codes p (k+1)) = 𝒜 (Codes p k) * p ^ 𝒜 (Rel k) := by
  change 𝒜 (Codes p k × (Rel k → Fin p)) = _
  rw [𝒩, 𝒭, 𝒢]

theorem card_codes_pow_six_le (p k : ℕ) (hp : 0 < p) :
    (𝒜 (Codes p k))^6 ≤ p^(k^3) := by
  induction k with
  | zero => simp [Codes]
  | succ k ih =>
    rw [card_codes_succ, mul_pow, ← pow_mul]
    calc
      _ ≤ p^(k^3) * p^(𝒜 (Rel k)*6) := 𝒤 _ ih
      _ = p^(k^3 + 𝒜 (Rel k)*6) := (pow_add _ _ _).symm
      _ ≤ p^((k+1)^3) := 𝒡 hp (by
        have h := twice_card_rel k
        nlinarith only [h])

end Erdos1160.CentralLifts

end


section

namespace Erdos1160.CentralLifts

open CategoryTheory

abbrev Model {p k : ℕ} (c : Codes p k) := Grp (relations c)

theorem trivial_zero {p : ℕ} (c : Codes p 0) : Subsingleton (Model c) := by
  let : IsEmpty (Gen 0) := inferInstanceAs (IsEmpty Empty)
  have h := PresentedGroup.closure_range_of (𝒥 (relations c))
  rw [Set.range_eq_empty (PresentedGroup.of : Gen 0 → Model c), Subgroup.closure_empty] at h
  exact (subsingleton_iff_forall_eq (1 : Model c)).2 (fun g =>
    ((Subgroup.eq_bot_iff_forall _).mp h.symm) g trivial)

theorem finite_model {p : ℕ} (hp : 0 < p) (k : ℕ) (c : Codes p k) : Finite (Model c) := by
  induction k with
  | zero => let := trivial_zero c; infer_instance
  | succ k ih =>
    let : Finite (Model c.1) := ih c.1
    exact finite_lift (relations c.1) c.2 hp

theorem card_model {p : ℕ} (hp : 0 < p) (k : ℕ) (c : Codes p k) : 𝒜 (Model c) ≤ p^k := by
  induction k with
  | zero =>
    let := trivial_zero c
    rw [𝓽, pow_zero]
  | succ k ih =>
    let : Finite (Model c.1) := finite_model hp _ _
    exact (card_lift (relations c.1) c.2 hp).trans (by
      rw [pow_succ]; exact 𝒤 _ (ih c.1))

theorem covered {p : ℕ} (hp : p.Prime) (k : ℕ) (G : Type) [Group G] [Finite G]
    (hG : 𝒜 G = p^k) :
    ∃ c : Codes p k, ∃ f : Model c →* G, 𝒯 f := by
  let : Fact p.Prime := ⟨hp⟩
  induction k generalizing G with
  | zero =>
    have hone : 𝒜 G = 1 := hG.trans (pow_zero _)
    let : Subsingleton G := (𝒲.mp hone).1
    exact ⟨(),1,fun g => ⟨1,Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    obtain ⟨u,hz,ho⟩ := exists_central_prime hG
    let N := Subgroup.zpowers u
    let : N.Normal := normal_zpowers_of_central u hz
    have hQ := card_quotient_prime hp.pos ho hG
    obtain ⟨c,f,hf⟩ := ih (G ⧸ N) hQ
    obtain ⟨j,v,hv⟩ := lift_surjection (relations c) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      u ho hz (QuotientGroup.ker_mk' N) f hf
    exact ⟨(c,j),v,hv⟩

noncomputable def classOfModel {p k : ℕ} (hp : 0 < p) (c : Codes p k) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) := by
  let : Finite (Model c) := finite_model hp _ _
  exact Quotient.mk _ (FiniteGrp.of (Model c))

theorem g_le_card_codes {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g (p^k) ≤ 𝒜 (Codes p k) := by
  let f := @classOfModel p k hp.pos
  have h : Tables.orderClasses (p^k) ⊆ 𝒥 f := by
    rintro _ ⟨G,hG,rfl⟩
    obtain ⟨c,v,hv⟩ := covered hp k G hG
    let : Finite (Model c) := finite_model hp.pos _ _
    have hcard : 𝒜 (Model c) = 𝒜 G :=
      le_antisymm ((card_model hp.pos _ _).trans (le_of_eq (show 𝒜 G = p^k from hG).symm))
        (𝒪 v hv)
    let e := MulEquiv.ofBijective v ((Nat.bijective_iff_surjective_and_card v).2 ⟨hv,hcard⟩)
    exact ⟨c,Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩⟩
  calc
    g (p^k) ≤ (𝒥 f).ncard := 𝒴 h (𝒸 f)
    _ ≤ 𝒜 (Codes p k) := 𝒪 (𝓪 f) 𝓌


theorem prime_power_upper {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g (p^k)^6 ≤ p^(k^3) :=
  (𝒝 (g_le_card_codes hp k) 6).trans (card_codes_pow_six_le p k hp.pos)

end Erdos1160.CentralLifts

end


section

namespace Erdos1160Enumeration


theorem odd_power_exponent {p k m : ℕ} (hp : 3 ≤ p) (hn : p^k ≤ 2^m) :
    11*k ≤ 7*m := by
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  calc
    (2 : ℕ)^(11*k) = (2^11)^k := 𝒣 _ _ _
    _ ≤ (3^7)^k := 𝒝 (by decide) _
    _ = (3^k)^7 := by rw [← 𝒣, ← 𝒣, 𝒻 7 k]
    _ ≤ (2^m)^7 := 𝒝 ((𝒝 hp k).trans hn) 7
    _ = 2^(7*m) := by rw [← 𝒣, 𝒻]

end Erdos1160Enumeration

end


section



namespace Erdos1160.NilpotentCounts
open Erdos1160.Tables
open scoped BigOperators

theorem mixed_nilpotent_upper {m n : ℕ} (hn : 0 < n) (hnm : n ≤ 2^m) :
    (nilpotentClasses n).ncard^6 ≤ g (2^(n.factorization 2))^6 *
      2^((m - n.factorization 2) * (7*(m - n.factorization 2)/11)^2) := by
  let a := n.factorization 2
  let K := 7*(m-a)/11
  let s := n.primeFactors.erase 2
  let q := ∏ p ∈ s, p ^ n.factorization p
  have ha : a ≤ m := 𝓑 hnm
  have he : 2^a * q = n := by
    rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    change 2^a * q = ∏ p ∈ n.primeFactors, p^n.factorization p
    by_cases h2 : 2 ∈ n.primeFactors
    · exact 𝒷 _ (fun p => p ^ n.factorization p) h2
    · have hzero : a = 0 := Finsupp.notMem_support_iff.mp h2
      simp [q,s,hzero,𝓔 h2]
  have hq : 0 < q := 𝔙 (fun p hp => 𝓀
    (𝒞 (𝓁 hp)).pos)
  have hqm : q ≤ 2^(m-a) := by
    apply Nat.le_of_mul_le_mul_left (c := 2^a) _ (𝓀 (by decide : 0 < 2))
    rw [he, ← pow_add, Nat.add_sub_of_le ha]
    exact hnm
  have split : ∏ p ∈ n.primeFactors, g (p^n.factorization p) ≤
      g (2^a) * ∏ p ∈ s, g (p^n.factorization p) := by
    by_cases h2 : 2 ∈ n.primeFactors
    · exact (𝒷 _ (fun p => g (p ^ n.factorization p)) h2).ge
    · have hpos := g_pos (𝓀 (by decide : 0 < 2) (n := a))
      simpa [s,𝓔 h2] using
        (𝒤 (∏ p ∈ n.primeFactors, g (p ^ n.factorization p))
          (show 1 ≤ g (2^a) from hpos))
  have hbound (p : ℕ) (hp : p ∈ s) :
      g (p^n.factorization p)^6 ≤ (p^n.factorization p)^(K^2) := by
    let k := n.factorization p
    have hpr := 𝒞 (𝓁 hp)
    have hge : 3 ≤ p := by
      have := 𝓙 hp
      have := hpr.two_le
      omega
    have hd : p^k ∣ q := 𝓚 (fun z => z ^ n.factorization z) hp
    have hslope := Erdos1160Enumeration.odd_power_exponent hge ((𝓜 hq hd).trans hqm)
    have hk : k ≤ K := by dsimp [K]; omega
    calc
      _ ≤ p^(k^3) := Erdos1160.CentralLifts.prime_power_upper hpr k
      _ = (p^k)^(k^2) := by rw [← 𝒣]; congr 1; ring
      _ ≤ _ := 𝒡 (𝓀 hpr.pos) (𝒝 hk 2)
  calc
    _ ≤ (g (2^a) * ∏ p ∈ s, g (p^n.factorization p))^6 := 𝒝 ((nilpotent_ncard_le n).trans split) 6
    _ = g (2^a)^6 * ∏ p ∈ s, g (p^n.factorization p)^6 := by rw [mul_pow, 𝓄]
    _ ≤ g (2^a)^6 * ∏ p ∈ s, (p^n.factorization p)^(K^2) := 𝒧 _ (𝓨 hbound)
    _ = g (2^a)^6 * q^(K^2) := by rw [𝓄]
    _ ≤ g (2^a)^6 * (2^(m-a))^(K^2) := 𝒧 _ (𝒝 hqm _)
    _ = _ := by rw [← 𝒣]

end Erdos1160.NilpotentCounts

end


section



namespace Erdos1160.PresentationCount

open CategoryTheory


theorem card_le_of_fiber_bound {A B : Type*} [Finite A] [Finite B] (f : A → B)
    (M : ℕ) (h : ∀ b : B, 𝒜 {a : A // f a = b} ≤ M) :
    𝒜 A ≤ 𝒜 B * M := by
  classical
  let : Fintype B := 𝓋 B
  calc
    𝒜 A = ∑ b : B, 𝒜 {a : A // f a = b} := by
      rw [← 𝓇]
      exact (𝒠 (Equiv.sigmaFiberEquiv f)).symm
    _ ≤ ∑ _b : B, M := 𝓊 (fun b _ => h b)
    _ = 𝒜 B * M := by simp [𝒳]

end Erdos1160.PresentationCount

end


section

namespace Erdos1160.PresentationCount

open CategoryTheory


theorem card_le_of_relative_codes {A C : Type*} [Finite A] [Finite C] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, 𝒜 (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ (a b r : A) (e : X a ≃* X r) (f : X b ≃* X r),
      code a r e = code b r f → a = b) :
    𝒜 A ≤ Erdos1160.g n * 𝒜 C := by
  classical
  let classOf (a : A) : Tables.orderClasses n := ⟨Quotient.mk _ (X a), X a, hN a, rfl⟩
  let : Finite (Tables.orderClasses n) := (Tables.orderClasses_finite n).to_subtype
  apply card_le_of_fiber_bound classOf (𝒜 C)
  intro c
  let F := {a : A // classOf a = c}
  by_cases hn : Nonempty F
  · let r := Classical.choice hn
    have sameClass (a : F) : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (X a.val)
        = Quotient.mk _ (X r.val) :=
      congrArg Subtype.val (a.property.trans r.property.symm)
    let transport (a : F) : X a.val ≃* X r.val :=
      ((inducedFunctor FiniteGrp.toGrp).mapIso
        (Classical.choice (Quotient.exact (sameClass a)))).groupIsoToMulEquiv
    let encode (a : F) : C := code a.val r.val (transport a)
    exact 𝓓 encode (fun {a b} h =>
      Subtype.ext (sep a.val b.val r.val (transport a) (transport b) h))
  · have empty : IsEmpty F := not_nonempty_iff.mp hn
    change 𝒜 F ≤ 𝒜 C
    simp

end Erdos1160.PresentationCount

end


section

namespace Erdos1160Growth

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]


structure BilinearExtension (B : V →+ V →+ W) where
  base : V
  fiber : W

namespace BilinearExtension

variable {B : V →+ V →+ W}

theorem ext {x y : BilinearExtension B} (hb : x.base = y.base)
    (hf : x.fiber = y.fiber) : x = y := by
  cases x
  cases y
  congr

instance : Mul (BilinearExtension B) :=
  ⟨fun x y => ⟨x.base + y.base, x.fiber + y.fiber + B x.base y.base⟩⟩

instance : One (BilinearExtension B) := ⟨⟨0,0⟩⟩

instance : Inv (BilinearExtension B) :=
  ⟨fun x => ⟨-x.base, -x.fiber + B x.base x.base⟩⟩

@[simp] theorem mul_base (x y : BilinearExtension B) :
    (x*y).base = x.base + y.base := rfl
@[simp] theorem mul_fiber (x y : BilinearExtension B) :
    (x*y).fiber = x.fiber + y.fiber + B x.base y.base := rfl
@[simp] theorem inv_base (x : BilinearExtension B) : (x⁻¹).base = -x.base := rfl
@[simp] theorem inv_fiber (x : BilinearExtension B) :
    (x⁻¹).fiber = -x.fiber + B x.base x.base := rfl
@[simp] theorem one_base : (1 : BilinearExtension B).base = 0 := rfl
@[simp] theorem one_fiber : (1 : BilinearExtension B).fiber = 0 := rfl

instance : Group (BilinearExtension B) where
  mul_assoc x y z := by
    apply BilinearExtension.ext <;> simp [map_add] <;> abel
  one_mul x := by
    apply BilinearExtension.ext <;> simp
  mul_one x := by
    apply BilinearExtension.ext <;> simp
  inv_mul_cancel x := by
    apply BilinearExtension.ext <;> simp

def projection (B : V →+ V →+ W) : BilinearExtension B →* Multiplicative V where
  toFun x := Multiplicative.ofAdd x.base
  map_mul' _ _ := rfl
  map_one' := rfl

def coordinateEquiv (B : V →+ V →+ W) : BilinearExtension B ≃ V × W where
  toFun x := (x.base, x.fiber)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card (B : V →+ V →+ W) :
    𝒜 (BilinearExtension B) = 𝒜 V * 𝒜 W := by
  rw [𝒠 (coordinateEquiv B), 𝒩]

open scoped commutatorElement

theorem commutator_formula (x y : BilinearExtension B) :
    ⁅x, y⁆ = ⟨0, B x.base y.base - B y.base x.base⟩ := by
  rw [commutatorElement_def]
  apply BilinearExtension.ext <;> simp [map_add, map_neg]
  abel

variable {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] {C : V' →+ V' →+ W'}

end BilinearExtension

end Erdos1160Growth

end


section

open scoped BigOperators commutatorElement

namespace Erdos1160Growth.SharpFamily

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev Slot (d s : ℕ) := (Σ i : Fin d, Fin i.val) ⊕ Fin (d-s)
abbrev Param (d s : ℕ) := Slot d s → V s

variable {d s : ℕ}

def basis {k : ℕ} (i : Fin k) : V k := Pi.single i 1

def entry (t : Param d s) (i j : Fin d) : V s :=
  if h : j < i then t (.inl ⟨i, ⟨j.val,h⟩⟩)
  else if i = j then
    if hl : i.val < s then basis ⟨i.val, hl⟩
    else t (.inr ⟨i.val - s, by have := i.isLt; omega⟩)
  else 0

theorem entry_fixed {t : Param d s} (i : Fin s) (hs : s ≤ d) :
    entry t (Fin.castLE hs i) (Fin.castLE hs i) = basis i := by
  simp [entry, i.isLt]

theorem entry_upper {t : Param d s} {i j : Fin d} (h : i < j) : entry t i j = 0 := by
  simp [entry, not_lt_of_ge (le_of_lt h), ne_of_lt h]

theorem entry_injective {t u : Param d s} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
  funext k
  rcases k with ⟨i,j⟩ | k
  · let j' : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
    have hj : j' < i := j.isLt
    simpa [entry,hj,j'] using h i j'
  · have hk : s + k.val < d := by have := k.isLt; omega
    let i : Fin d := ⟨s + k.val, hk⟩
    have hi : ¬ i.val < s := by simp [i]
    simpa [entry,hi,i] using h i i

def form (t : Param d s) : V d →+ V d →+ V s where
  toFun a :=
    { toFun := fun b k => ∑ i, ∑ j, a i * b j * entry t i j k
      map_zero' := by funext k; simp
      map_add' := by
        intro b c
        funext k
        simp [mul_add, add_mul, 𝒶] }
  map_zero' := by ext b k; simp
  map_add' := by
    intro a b
    ext c k
    simp [add_mul, 𝒶]

abbrev G (t : Param d s) := BilinearExtension (form t)

def gen (t : Param d s) (i : Fin d) : G t := ⟨basis i, 0⟩
def Z (t : Param d s) (z : V s) : G t := ⟨0, z⟩

lemma eval_basis (t : Param d s) (i j : Fin d) :
    form t (basis i) (basis j) = entry t i j := by
  funext k
  change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
  simp [basis, Pi.single_apply, ite_mul, mul_ite, 𝓮]

theorem double_zero {k : ℕ} (v : V k) : v + v = 0 := by
  funext j
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)

theorem gen_sq (t : Param d s) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
  apply BilinearExtension.ext
  · exact double_zero (basis i)
  · change 0 + 0 + form t (basis i) (basis i) = entry t i i
    rw [zero_add, zero_add, eval_basis]

theorem gen_comm (t : Param d s) (i j : Fin d) (h : j < i) :
    ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
  rw [BilinearExtension.commutator_formula]
  apply BilinearExtension.ext
  · rfl
  · change form t (basis i) (basis j) - form t (basis j) (basis i) = _
    rw [eval_basis, eval_basis, entry_upper h, sub_zero]
    rfl

theorem Z_injective (t : Param d s) : 𝒺 (Z t) :=
  fun _ _ h => congrArg BilinearExtension.fiber h

theorem Z_add (t : Param d s) (u v : V s) : Z t (u + v) = Z t u * Z t v := by
  apply BilinearExtension.ext <;> simp [Z]

end Erdos1160Growth.SharpFamily

end


section

namespace Erdos1160Growth.BilinearExtension

open scoped commutatorElement

private theorem sharpAux_double_zero {s : ℕ} (w : Fin s → ZMod 2) : w+w = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z+z = 0 := by decide
  exact h (w i)

theorem lift_square_eq_of_base_eq {V : Type*} [AddCommGroup V] {s : ℕ}
    {B : V →+ V →+ (Fin s → ZMod 2)} {a b : BilinearExtension B} (h : a.base = b.base) :
    a * a = b * b := by
  apply BilinearExtension.ext
  · simp only [mul_base, h]
  · simp only [mul_fiber, sharpAux_double_zero, zero_add, h]

theorem lift_commutator_eq_of_base_eq {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {B : V →+ V →+ W} {a b c d : BilinearExtension B}
    (hac : a.base = c.base) (hbd : b.base = d.base) :
    ⁅a,b⁆ = ⁅c,d⁆ := by
  rw [commutator_formula, commutator_formula, hac, hbd]

end Erdos1160Growth.BilinearExtension

end


section

namespace Erdos1160Growth.SharpFamily

open scoped commutatorElement

variable {d s : ℕ}


theorem map_Z_agree {R : Type*} [Group R] {t u : Param d s}
    (e : G t →* R) (f : G u →* R)
    (h : ∀ i : Fin s, e (Z t (basis i)) = f (Z u (basis i))) (w : V s) :
    e (Z t w) = f (Z u w) := by
  have hz : e (Z t 0) = f (Z u 0) := e.map_one.trans f.map_one.symm
  induction w using Pi.single_induction with
  | zero => exact hz
  | add a b ha hb => rw [Z_add, Z_add, map_mul, map_mul, ha, hb]
  | single i x =>
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit x with rfl | rfl
    · simpa only [Pi.single_zero] using hz
    · exact h i


theorem recover_of_equal_base (hs : s ≤ d) (t u r : Param d s)
    (e : G t ≃* G r) (f : G u ≃* G r)
    (h : ∀ i : Fin d, (e (gen t i)).base = (f (gen u i)).base) : t = u := by
  have hsquare (i : Fin d) : e (Z t (entry t i i)) = f (Z u (entry u i i)) := by
    rw [← gen_sq, ← gen_sq, map_mul, map_mul]
    exact BilinearExtension.lift_square_eq_of_base_eq (h i)
  have hfix (i : Fin s) : e (Z t (basis i)) = f (Z u (basis i)) := by
    simpa only [entry_fixed i hs] using hsquare (Fin.castLE hs i)
  have recover {v w : V s} (hv : e (Z t v) = f (Z u w)) : v = w := by
    have hsame := map_Z_agree e.toMonoidHom f.toMonoidHom hfix v
    exact Z_injective u (f.injective (hsame.symm.trans hv))
  apply entry_injective
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [entry_upper hij, entry_upper hij]
  · exact recover (hsquare i)
  · apply recover
    rw [← gen_comm t i j hji, ← gen_comm u i j hji, map_commutatorElement, map_commutatorElement]
    exact BilinearExtension.lift_commutator_eq_of_base_eq (h i) (h j)

end Erdos1160Growth.SharpFamily

end


section

namespace Erdos1160Growth.SharpFamily

theorem triangular_card (d : ℕ) :
    𝒜 ((i : Fin d) × Fin i.val) = d * (d - 1) / 2 := by
  rw [𝓇]
  simp only [𝒢]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (𝓫 d)

end Erdos1160Growth.SharpFamily

end


section

namespace Erdos1160Growth.SharpFamily

private instance {d s : ℕ} (t : Param d s) : Finite (G t) := 𝓏 _ (BilinearExtension.coordinateEquiv (form t)).symm

private def bundled {d s : ℕ} (t : Param d s) : FiniteGrp.{0} := FiniteGrp.of (G t)

private theorem bundled_order {d s : ℕ} (t : Param d s) : 𝒜 (bundled t) = 2 ^ (d+s) := by
  change 𝒜 (BilinearExtension (form t)) = _
  rw [BilinearExtension.card]
  simp only [V, 𝒭, 𝒹, 𝒢, pow_add]

theorem parameter_card {d s : ℕ} (hs : s ≤ d) :
    𝒜 (Param d s) = 2 ^ (s * (d * (d - 1) / 2 + d - s)) := by
  change 𝒜 (Slot d s → Fin s → ZMod 2) = _
  rw [𝒭, 𝒭, 𝒹, 𝒢, ← pow_mul]
  unfold Slot
  rw [𝓩, triangular_card, 𝒢]
  have h : d * (d - 1) / 2 + (d - s) = d * (d - 1) / 2 + d - s := by omega
  rw [h]


theorem sharp_parameter_lower {d s : ℕ} (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + d - s)) ≤
      Erdos1160.g (2 ^ (d+s)) * 2 ^ (d*d) := by
  let code (a r : Param d s) (e : bundled a ≃* bundled r) (i : Fin d) : V d :=
    (e (gen a i) : G r).base
  have sep (a b r : Param d s) (e : bundled a ≃* bundled r) (f : bundled b ≃* bundled r)
      (h : code a r e = code b r f) : a = b :=
    recover_of_equal_base hs a b r e f (congrFun h)
  have h := Erdos1160.PresentationCount.card_le_of_relative_codes bundled bundled_order code sep
  rw [parameter_card hs] at h
  change _ ≤ _ * 𝒜 (Fin d → Fin d → ZMod 2) at h
  simpa only [𝒭, 𝒢, 𝒹, ← pow_mul] using h

end Erdos1160Growth.SharpFamily

end


section

namespace Erdos1160Growth.SharpFamily

private theorem converted_bound (m d s : ℕ) (hs : s ≤ d) (horder : d+s=m)
    (hexp : 2*m^3 + (d*d)*27 ≤ (s*(d*(d-1)/2+d-s))*27 + 12*m^2) :
    2^(2*m^3) ≤ Erdos1160.g (2^m)^27 * 2^(12*m^2) := by
  have count := 𝒝 (sharp_parameter_lower hs) 27
  rw [𝓆, ← 𝒣, ← 𝒣, horder] at count
  apply 𝒱 (c := 2^((d*d)*27)) _ (𝓀 (by decide))
  calc
    2^(2*m^3) * 2^((d*d)*27) = 2^(2*m^3+(d*d)*27) := (pow_add _ _ _).symm
    _ ≤ 2^((s*(d*(d-1)/2+d-s))*27+12*m^2) := 𝒡 (by decide) hexp
    _ = _ := pow_add _ _ _
    _ ≤ (Erdos1160.g (2^m)^27 * 2^((d*d)*27)) * 2^(12*m^2) := 𝒤 _ count
    _ = _ := 𝓶 _ _ _

private theorem triangle_even (u : ℕ) :
    (2*u)*(2*u-1)/2 = u*(2*u-1) := by
  rw [𝔄, 𝓦 _ (by decide)]

private theorem triangle_odd (u : ℕ) :
    (2*u+1)*(2*u+1-1)/2 = (2*u+1)*u := by
  have h : 2*u+1-1 = 2*u := by omega
  rw [h, show (2*u+1)*(2*u) = (2*u+1)*u*2 by ring, 𝓷 _ (by decide)]


theorem higman_lower_all (m : ℕ) (hm : 3 ≤ m) :
    2^(2*m^3) ≤ Erdos1160.g (2^m)^27 * 2^(12*m^2) := by
  let k := m/3-1
  have cases_m : m=3*(k+1) ∨ m=3*(k+1)+1 ∨ m=3*(k+1)+2 := by
    dsimp [k]
    omega
  have even_pred : 2*(k+1)-1 = 2*k+1 := by omega
  rcases cases_m with h | h | h
  · apply converted_bound m (2*(k+1)) (k+1) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k+1)*(2*k+1)+2*(k+1)-(k+1) = (k+1)*(2*k+1)+(k+1) := by omega
    rw [sub_id]
    exact le_of_eq (by ring)
  · apply converted_bound m (2*(k+1)) (k+2) (by omega) (by omega)
    rw [h, triangle_even, even_pred]
    have sub_id : (k+1)*(2*k+1)+2*(k+1)-(k+2) = (k+1)*(2*k+1)+k := by omega
    rw [sub_id]
    apply 𝓉 (k := 27*k+10)
    ring
  · apply converted_bound m (2*(k+1)+1) (k+2) (by omega) (by omega)
    rw [h, triangle_odd]
    have sub_id : (2*(k+1)+1)*(k+1)+(2*(k+1)+1)-(k+2) =
        (2*(k+1)+1)*(k+1)+(k+1) := by omega
    rw [sub_id]
    apply 𝓉 (k := 18*k+23)
    ring

end Erdos1160Growth.SharpFamily

end


section

namespace Erdos1160.Cancellation

abbrev C₂ := Multiplicative (Fin 2)

lemma c2_square (x : C₂) : x*x=1 := by
  have h : ∀ t : C₂, t * t = 1 := by decide
  exact h x

lemma endo_dichotomy (f : C₂ →* C₂) : (∀ x, f x = x) ∨ (∀ x, f x = 1) := by
  let t : C₂ := Multiplicative.ofAdd 1
  have exhaust : ∀ x : C₂, x = 1 ∨ x = t := by decide
  rcases exhaust (f t) with ht | ht
  · right
    intro x
    rcases exhaust x with rfl | rfl
    · exact map_one _
    · exact ht
  · left
    intro x
    rcases exhaust x with rfl | rfl
    · exact map_one _
    · exact ht

lemma mul_middle {K : Type*} [Group K] {x y u v : K} (h : Commute y u) :
    (x*y)*(u*v) = (x*u)*(y*v) := by
  calc
    _ = x * ((y*u)*v) := by simp [mul_assoc]
    _ = x * ((u*y)*v) := by rw [h.eq]
    _ = _ := by simp [mul_assoc]

def pairMul {A K : Type*} [Group A] [Group K] (f g : A →* K)
    (hc : ∀ x y, Commute (g x) (f y)) : A →* K where
  toFun x := f x * g x
  map_one' := by simp
  map_mul' x y := by simpa only [map_mul] using (mul_middle (x := f x) (v := g y) (hc x y)).symm

lemma common_section {K : Type*} [Group K] (p q : K →* C₂) (s t : C₂ →* K)
    (hs : ∀ x, p (s x) = x) (ht : ∀ x, q (t x) = x)
    (sc : ∀ x k, Commute (s x) k) (tc : ∀ x k, Commute (t x) k) :
    ∃ u : C₂ →* K, (∀ x, p (u x) = x) ∧ (∀ x, q (u x) = x) ∧ (∀ x k, Commute (u x) k) := by
  rcases endo_dichotomy (q.comp s) with h | h
  · exact ⟨s,hs,h,sc⟩
  rcases endo_dichotomy (p.comp t) with j | j
  · exact ⟨t,j,ht,tc⟩
  refine ⟨pairMul s t (fun x y => tc x (s y)), ?_, ?_, ?_⟩
  · intro x
    change p (s x * t x) = x
    have htx : p (t x) = 1 := j x
    simp [hs, htx]
  · intro x
    change q (s x * t x) = x
    have hsx : q (s x) = 1 := h x
    simp [ht, hsx]
  · intro x k
    exact (sc x k).mul_left (tc x k)

def project {K : Type*} [Group K] (p : K →* C₂) (s : C₂ →* K)
    (sc : ∀ x k, Commute (s x) k) : K →* K :=
  pairMul (MonoidHom.id K) (s.comp p) (fun x y => sc (p x) y)

lemma project_mem {K : Type*} [Group K] (p : K →* C₂) (s : C₂ →* K)
    (hs : ∀ x, p (s x) = x) (sc : ∀ x k, Commute (s x) k) (x : K) :
    project p s sc x ∈ p.ker := by
  change p (x * s (p x)) = 1
  rw [map_mul, hs, c2_square]

lemma project_roundtrip {K : Type*} [Group K] (p q : K →* C₂) (s : C₂ →* K)
    (hp : ∀ x, p (s x) = x) (sc : ∀ x k, Commute (s x) k) (x : K) (hx : p x = 1) :
    project p s sc (project q s sc x) = x := by
  change (x * s (q x)) * s (p (x * s (q x))) = x
  rw [map_mul, hx, one_mul, hp, mul_assoc, ← map_mul, c2_square, map_one, mul_one]

def kernelEquiv {K : Type*} [Group K] (p q : K →* C₂) (s : C₂ →* K)
    (hp : ∀ x, p (s x) = x) (hq : ∀ x, q (s x) = x) (sc : ∀ x k, Commute (s x) k) :
    p.ker ≃* q.ker where
  toFun x := ⟨project q s sc x, project_mem q s hq sc x⟩
  invFun y := ⟨project p s sc y, project_mem p s hp sc y⟩
  left_inv x := Subtype.ext (project_roundtrip p q s hp sc x x.property)
  right_inv y := Subtype.ext (project_roundtrip q p s hq sc y y.property)
  map_mul' x y := Subtype.ext (map_mul (project q s sc) x.val y.val)

def factorKernel {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) :
    H ≃* ((MonoidHom.snd H C₂).comp e.toMonoidHom).ker where
  toFun h := ⟨e.symm (h,1), by change (e (e.symm (h,1))).2 = 1; simp⟩
  invFun x := (e x.val).1
  left_inv h := by simp
  right_inv x := by
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext rfl x.property.symm
  map_mul' h k := by
    apply Subtype.ext
    exact map_mul e.symm (h,1) (k,1)

def sectionOfEquiv {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) : C₂ →* K :=
  e.symm.toMonoidHom.comp (MonoidHom.inr H C₂)

lemma sectionOfEquiv_right {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) (z : C₂) :
    ((MonoidHom.snd H C₂).comp e.toMonoidHom) (sectionOfEquiv e z) = z := by
  change (e (e.symm (1,z))).2 = z
  simp

lemma sectionOfEquiv_central {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) (z : C₂) (k : K) :
    Commute (sectionOfEquiv e z) k := by
  apply e.injective
  change e (e.symm (1,z) * k) = e (k * e.symm (1,z))
  simp only [map_mul, e.apply_symm_apply]
  apply Prod.ext
  · simp
  · simp [mul_comm]

theorem c2_cancel {G H : Type*} [Group G] [Group H] (e : G × C₂ ≃* H × C₂) :
    Nonempty (G ≃* H) := by
  let i := MulEquiv.refl (G × C₂)
  let p := (MonoidHom.snd G C₂).comp i.toMonoidHom
  let q := (MonoidHom.snd H C₂).comp e.toMonoidHom
  obtain ⟨s,hp,hq,hc⟩ := common_section p q (sectionOfEquiv i) (sectionOfEquiv e)
    (sectionOfEquiv_right i) (sectionOfEquiv_right e)
    (sectionOfEquiv_central i) (sectionOfEquiv_central e)
  exact ⟨((factorKernel i).trans (kernelEquiv p q s hp hq hc)).trans (factorKernel e).symm⟩

end Erdos1160.Cancellation

end


section

namespace Erdos1160.Cancellation

open CategoryTheory
open Erdos1160.Tables

abbrev GroupClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def withC2 (G : FiniteGrp.{0}) : FiniteGrp.{0} := FiniteGrp.of (G × C₂)

def doubleClass : GroupClass → GroupClass :=
  Quotient.map withC2 (by
    rintro G H ⟨i⟩
    let e : G ≃* H := ((inducedFunctor FiniteGrp.toGrp).mapIso i).groupIsoToMulEquiv
    let f : withC2 G ≃* withC2 H := e.prodCongr (MulEquiv.refl C₂)
    exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩)

lemma doubleClass_injective : 𝒺 doubleClass := by
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ G H =>
    intro h
    obtain ⟨i⟩ := Quotient.exact (show Quotient.mk _ (withC2 G) = Quotient.mk _ (withC2 H) from h)
    let f : G × C₂ ≃* H × C₂ := ((inducedFunctor FiniteGrp.toGrp).mapIso i).groupIsoToMulEquiv
    obtain ⟨e⟩ := c2_cancel f
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩

lemma doubleClass_maps (n : ℕ) : Set.MapsTo doubleClass (orderClasses n) (orderClasses (n * 2)) := by
  rintro _ ⟨G,hG,rfl⟩
  refine ⟨withC2 G, ?_, rfl⟩
  change 𝒜 (G × C₂) = n * 2
  rw [𝒩, show 𝒜 G = n from hG]
  exact congrArg (n * ·) (𝒢 2)

theorem g_le_g_double (n : ℕ) : g n ≤ g (n * 2) := 𝒽 doubleClass (doubleClass_maps n)
    (Set.injOn_of_injective doubleClass_injective) (orderClasses_finite _)

theorem g_two_pow_mono (m : ℕ) : g (2 ^ m) ≤ g (2 ^ (m + 1)) := by
  simpa only [pow_succ] using g_le_g_double (2 ^ m)

end Erdos1160.Cancellation

end


section

namespace Erdos1160.DirectFactors

open Filter NilpotentCounts

private theorem odd_cost {t : ℕ} (ht : 1000 ≤ t) :
    2^(t*(7*t/11)^2) ≤ g (2^(t-2))^6 := by
  let k := 7*t/11
  have hk : 11*k ≤ 7*t := by dsimp [k]; omega
  have cub : 27*(t*k^2) ≤ 11*t^3 := by
    have h := 𝒧 t (𝒾 hk hk)
    nlinarith only [h]
  have margin : 11*t^3 + 72*(t-2)^2 ≤ 12*(t-2)^3 := by
    obtain ⟨u,rfl⟩ := 𝓧 ht
    rw [show 1000+u-2=998+u by omega]
    ring_nf
    omega
  let r := t-2
  let y := g (2^r)
  have lower := Erdos1160Growth.SharpFamily.higman_lower_all r (by dsimp [r]; omega)
  have raised : (2:ℕ)^(12*r^3) ≤ y^(6*27)*2^(72*r^2) := by
    have p := 𝒝 lower 6
    rw [𝓆, ← 𝒣, ← 𝒣, ← 𝒣] at p
    convert p using 2 <;> ring
  have cap : (2:ℕ)^(27*(t*k^2))*2^(72*r^2) ≤ y^(6*27)*2^(72*r^2) := by
    rw [←𝔇]
    apply le_trans _ raised
    apply 𝒡 (by decide)
    dsimp [r]
    omega
  apply (𝒵 (by decide : 27 ≠ 0)).mp
  change ((2:ℕ)^(t*k^2))^27 ≤ (y^6)^27
  rw [←𝒣, ←𝒣, 𝒻 (t*k^2)]
  exact 𝒱 cap (by positivity)


theorem all_mixed_nilpotent :
    ∀ᶠ m : ℕ in atTop, ∀ n ∈ 𝓒 1 (2^m), (¬ ∃ k : ℕ, n=2^k) →
      (nilpotentClasses n).ncard ≤ 2^(m-2)*g (2^(m-2)) := by
  refine eventually_atTop.mpr ⟨1000000002, ?_⟩
  intro m hm n hn hmix
  obtain ⟨hpos,hlt⟩ := 𝓺.mp hn
  let a := n.factorization 2
  let t := m-a
  have ham : a ≤ m := 𝓑 hlt.le
  have hsum : a+t=m := by dsimp [t]; omega
  obtain ⟨q,hq⟩ := Nat.ordProj_dvd n 2
  change n = 2^a*q at hq
  have hq' : 2 ≤ q := by
    by_contra! h
    rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
    · simp [hq] at hpos
    · exact hmix ⟨a,by simpa using hq⟩
  have ha : 2^(a+1) ≤ n := by rw [hq,Nat.pow_succ]; exact 𝒧 _ hq'
  have ha' := (𝓠 (by decide : 1 < (2:ℕ))).mp (ha.trans_lt hlt)
  have h := mixed_nilpotent_upper hpos hlt.le
  change (nilpotentClasses n).ncard^6 ≤ g (2^a)^6 * 2^(t*(7*t/11)^2) at h
  by_cases ht : 1000 ≤ t
  · have hxy : (nilpotentClasses n).ncard ≤ g (2^a)*g (2^(t-2)) := by
      apply (𝒵 (by decide : 6 ≠ 0)).mp
      rw [𝓆]
      exact h.trans (𝒧 _ (odd_cost ht))
    have eq : 2^a*2^(t-2) = 2^(m-2) := by rw [←𝔇, show a+(t-2)=m-2 by omega]
    exact hxy.trans (eq ▸ product_count (2^a) (2^(t-2)))
  · have ht' : t ≤ 1000 := by omega
    have hk : 7*t/11 ≤ 1000 := by omega
    have exp : t*(7*t/11)^2 ≤ 6*(m-2) := by
      have b := 𝒾 ht' (𝒝 hk 2)
      omega
    have mono := monotone_nat_of_le_succ Cancellation.g_two_pow_mono
    apply (𝒵 (by decide : 6 ≠ 0)).mp
    apply h.trans
    rw [𝓆, ←𝒣, 𝒻 (m-2) 6, 𝒻 (2^_)]
    exact 𝒾 (𝒝 (mono (show a ≤ m-2 by omega)) 6)
      (𝒡 (by decide) exp)


theorem nil_even :
    ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m), (¬ ∃ k : ℕ, n = 2 ^ k) →
      ¬ IsPrimePow n → n % 2 = 0 →
        (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsNilpotent G}).ncard ≤
          2 ^ (m - 2) * g (2 ^ (m - 2)) := by
  filter_upwards [all_mixed_nilpotent] with m h
  exact fun n hn hmix _ _ => h n hn hmix

end Erdos1160.DirectFactors

end

end Child2

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H3_R2.H1 :=
  Child2.Erdos1160.DirectFactors.nil_even
