import FormalConjectures.ErdosProblems.«1082»
import Mathlib

/-!
# Integral relations and cuts for Erdős 1082(i)

Prepared by Zenzumai with AI assistance. Arithmetic and cut arguments adapted from
https://github.com/Zenzumai/erdos-1082i/blob/9c8d34c27916832c6274833855ea4fe056bc02d3/VingtMonomes.lean
The two-witness counting argument is related to Wu and Peng, doi:10.5281/zenodo.24764922.
The two-vertex descent also appears in reductions/Erdos1082.erdos_1082.parts.i.R1.lean.

A smallest counterexample has exactly 2d+2 sites for d distances. Its squared
lengths generate a lattice of rank r < d. This lattice is generated at every
origin by the entries of twice the Gram matrix. On any subset of local rank u
with at least 2u+3 sites, zero is an integral affine combination of the
positive squared lengths. The two open steps ask for different certificates
of descent in the cyclic and higher-rank cases.
-/

open Finset Submodule Module EuclideanGeometry
open scoped RealInnerProductSpace Classical

namespace OMA.R_Erdos1082_erdos_1082_parts_i_R3

/-- For a one-dimensional lattice of squared lengths, find a partition and
a set T containing all lengths of the larger part with fewer than half as many errors
as sites. Errors count distinct lengths per pin toward the smaller side. -/
def H1 : Prop := ∀ A : Finset ℝ², NonTrilinear (A : Set ℝ²) →
    A.card = 2 * distinctDistances A + 2 →
    ∀ s : ℝ, s ≠ 0 →
    (∀ d ∈ distanceSet A, ∃ k : ℤ, k • s = d^2) →
    (∀ o ∈ A, s ∈ Submodule.span ℤ (Set.range fun t : A × A =>
      dist t.1.val o ^ 2 + dist t.2.val o ^ 2 - dist t.1.val t.2.val ^ 2)) →
    (∀ D ⊆ A, 5 ≤ D.card →
      ∃ c : (distanceSet D).image (fun t => (t^2 : ℝ)) → ℤ,
        ∑ s, c s • s.val = 0 ∧ ∑ s, c s = 1) →
    ∃ B C : Finset ℝ², Disjoint B C ∧ B ∪ C = A ∧ C.card ≤ B.card ∧ C.Nonempty ∧
      ∃ T ⊆ distanceSet A, distanceSet B ⊆ T ∧
        2 * ((∑ p ∈ B, ((C.erase p).image (dist p) ∩ T).card) +
          ∑ p ∈ C, ((C.erase p).image (dist p) \ T).card) < A.card

/-- In higher rank, use local integral relations and the lower bound on
cut errors to find a length whose edges admit a two-vertex cover. -/
def H2 : Prop := ∀ A : Finset ℝ², NonTrilinear (A : Set ℝ²) →
    A.card = 2 * distinctDistances A + 2 →
    let r := finrank ℤ (Submodule.span ℤ (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ))
    2 ≤ r → r < distinctDistances A →
    (∀ o ∈ A, ∀ d ∈ distanceSet A,
      d^2 ∈ Submodule.span ℤ (Set.range fun t : A × A =>
        dist t.1.val o ^ 2 + dist t.2.val o ^ 2 - dist t.1.val t.2.val ^ 2)) →
    (∀ D ⊆ A, 2 * finrank ℤ (Submodule.span ℤ
      (((distanceSet D).image (fun t => (t^2 : ℝ))) : Set ℝ)) + 3 ≤ D.card →
      ∃ c : (distanceSet D).image (fun t => (t^2 : ℝ)) → ℤ,
        ∑ s, c s • s.val = 0 ∧ ∑ s, c s = 1) →
    (∀ B C : Finset ℝ², Disjoint B C → B ∪ C = A → C.card ≤ B.card →
      ∀ T ⊆ distanceSet A, B.card / 2 ≤ T.card →
        A.card ≤ 2 *
      ((∑ p ∈ B, ((C.erase p).image (dist p) ∩ T).card) +
          ∑ p ∈ C, ((C.erase p).image (dist p) \ T).card)) →
    ∃ x ∈ A, ∃ y ∈ A.erase x, ∃ d ∈ distanceSet A, d ∉ distanceSet ((A.erase x).erase y)

variable {A B C : Finset ℝ²} {T : Finset ℝ}

/- ## Integral weights and the lattice of lengths -/

lemma sqMem {a p : ℝ²} (ha : a ∈ A) (hp : p ∈ A) (h : a ≠ p) :
    dist a p ^ 2 ∈ ((distanceSet A).image (fun t => (t^2 : ℝ))) := by
  refine mem_image.mpr ⟨dist a p,?_,rfl⟩
  exact mem_image.mpr ⟨(a,p), mem_offDiag.mpr ⟨ha,hp,h⟩, rfl⟩

lemma flat_of_vanish {w : B → ℤ} (mass : ∑ i, w i = 0)
    (mom : ∑ i : B, w i • (i : ℝ²) = 0) : (∀ p q : ℝ²,
        (∑ i : B, w i • dist (i : ℝ²) p ^ 2) = ∑ i : B, w i • dist (i : ℝ²) q ^ 2) := by
  have aux (p : ℝ²) : (∑ i : B, w i • dist (i : ℝ²) p ^ 2) = ∑ i : B, w i • ‖(i : ℝ²)‖^2 := by
    have h : (∑ i : B, w i • ⟪(i : ℝ²),p⟫) = 0 := by
      have hh := congrArg (fun x : ℝ² => ⟪x,p⟫) mom
      simp only [sum_inner, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, inner_zero_left] at hh
      simpa only [zsmul_eq_mul] using hh
    simp only [dist_eq_norm, norm_sub_sq_real, smul_add, smul_sub,
      sum_add_distrib, sum_sub_distrib]
    rw [← sum_smul, mass, zero_smul, add_zero]
    have hz : (∑ i : B, w i • ((2 : ℝ) * ⟪(i : ℝ²),p⟫)) = 0 := by
      simpa only [mul_sum, zsmul_eq_mul, mul_left_comm, mul_assoc, mul_zero] using
        congrArg (fun t : ℝ => 2 * t) h
    rw [hz,sub_zero]
  exact fun p q => (aux p).trans (aux q).symm

set_option maxHeartbeats 600000 in
/-- If the scaled squared distances belong to a rank-r lattice, embed
    the affine data into one integer and at most two lattice coordinates. -/
theorem dependence (B : Finset ℝ²) (W : Submodule ℤ ℝ) [Module.Finite ℤ W]
    (m : ℤ) (hm : m ≠ 0)
    (hc : ∀ a ∈ B, ∀ b ∈ B, m • dist a b ^ 2 ∈ W)
   
    (size : 2 * finrank ℤ W + 1 < B.card) :
    ∃ w : B → ℤ, (∀ p q : ℝ²,
        (∑ i : B, w i • dist (i : ℝ²) p ^ 2) = ∑ i : B, w i • dist (i : ℝ²) q ^ 2) ∧
      ∑ i, w i = 0 ∧ ∃ i, w i ≠ 0 := by
  classical
  obtain ⟨o,ho⟩ := card_pos.mp (by omega : 0 < B.card)
  let v : B → ℝ² := fun x => x.val - o
  obtain ⟨ι, a, hai, ha, hli⟩ := exists_linearIndependent' ℝ v
  let _ : Fintype ι := Fintype.ofInjective a hai
  have dim : Fintype.card ι ≤ 2 := hli.fintype_card_le_finrank.trans_eq finrank_euclideanSpace_fin
  have ing (i j : B) : m • (2 * ⟪v i,v j⟫) ∈ W := by
    have e : 2 * ⟪v i,v j⟫ = dist i.val o ^2 + dist j.val o ^2 - dist i.val j.val ^2 := by
      rw [← dist_sub_right i.val j.val o]
      simp only [dist_eq_norm, norm_sub_sq_real, v, inner_sub_left, inner_sub_right]
      rw [real_inner_self_eq_norm_sq, real_inner_comm o j.val]
      ring
    rw [e, smul_sub, smul_add]
    exact W.sub_mem (W.add_mem (hc _ i.property o ho) (hc _ j.property o ho)) (hc _ i.property _ j.property)
  let f : B → ℤ × (ι → W) := fun i => (1, fun j => ⟨_,ing i (a j)⟩)
  have fail : ¬ LinearIndependent ℤ f := by
    intro h
    have bd := h.fintype_card_le_finrank
    rw [Fintype.card_coe, finrank_prod, finrank_self, finrank_pi_fintype, sum_const,
        card_univ, smul_eq_mul] at bd
    have := Nat.mul_le_mul_right (finrank ℤ W) dim
    omega
  obtain ⟨w,hw,hne⟩ := Fintype.not_linearIndependent_iff.mp fail
  have mass : ∑ i, w i = 0 := by
    simpa [f, Prod.fst_sum] using congrArg Prod.fst hw
  let u := ∑ i : B, w i • v i
  have orth (j : ι) : ⟪u,v (a j)⟫ = 0 := by
    have e := congrArg (fun t : ℤ × (ι → W) => (t.2 j : ℝ)) hw
    simp only [f, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, Submodule.coe_sum,
      Submodule.coe_smul, zsmul_eq_mul, Prod.snd_zero, Pi.zero_apply, Submodule.coe_zero] at e
    apply mul_left_cancel₀ (show (m : ℝ)*2 ≠ 0 by exact mul_ne_zero (by exact_mod_cast hm) (by norm_num))
    rw [mul_zero]
    unfold u
    simp only [sum_inner, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, mul_sum]
    convert e using 1
    apply sum_congr rfl
    intro i _; ring
  have mem : u ∈ Submodule.span ℝ (Set.range (v ∘ a)) := by
    rw [ha]
    apply Submodule.sum_mem
    intro i _
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))
  have self : ⟪u,u⟫ = 0 := by
    suffices ∀ t ∈ Submodule.span ℝ (Set.range (v ∘ a)), ⟪u,t⟫ = 0 from this u mem
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x h => obtain ⟨j,rfl⟩ := h; exact orth j
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
    | smul k x _ hx => rw [real_inner_smul_right,hx,mul_zero]
  refine ⟨w, flat_of_vanish mass ?_, mass, hne⟩
  have zero := inner_self_eq_zero.mp self
  simpa only [u,v,smul_sub,sum_sub_distrib,← sum_smul,mass,zero_smul,sub_zero] using zero

/-- Coefficients of the potential at p grouped by squared distance. -/
lemma groupByDistance (hB : B ⊆ A) (w : B → ℤ) (p : ℝ²) (hp : p ∈ A) :
    ∃ c : ((distanceSet A).image (fun t => (t^2 : ℝ))) → ℤ,
      ∑ i, c i • i.val = ∑ i : B, w i • dist (i : ℝ²) p ^ 2 ∧
      ∑ i, c i = ∑ i : B, (if (i : ℝ²) = p then 0 else w i) := by
  classical
  let d (i : B) : ℝ := dist i.val p ^ 2
  let g (i : B) (s : ((distanceSet A).image (fun t => (t^2 : ℝ)))) := if s.val = d i then w i else 0
  have h0 (s : ((distanceSet A).image (fun t => (t^2 : ℝ)))) : s.val ≠ 0 := by
    obtain ⟨x,hx,he⟩ := mem_image.mp s.property
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    have hn : a ≠ b := (mem_offDiag.mp hab).2.2
    change dist a b ^ 2 = s.val at he
    rw [← he]; exact pow_ne_zero _ (dist_ne_zero.mpr hn)
  refine ⟨fun s => ∑ i, g i s, ?_, ?_⟩
  all_goals
    try simp only [sum_smul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val = p
    · simp [g,d,h,h0]
    let t : ((distanceSet A).image (fun t => (t^2 : ℝ))) := ⟨d i,sqMem (hB i.property) hp h⟩
    have he (s : ((distanceSet A).image (fun t => (t^2 : ℝ)))) : s.val = d i ↔ s = t := by
      change s.val = t.val ↔ s = t
      exact Subtype.val_inj
    simp only [g,he,ite_smul,zero_smul,Fintype.sum_ite_eq',if_neg h]
    try rfl

lemma difference {w : B → ℤ} (hw : (∀ p q : ℝ²,
        (∑ i : B, w i • dist (i : ℝ²) p ^ 2) = ∑ i : B, w i • dist (i : ℝ²) q ^ 2)) (hB : B ⊆ A) (i : B)
    {q : ℝ²} (hq : q ∈ A) :
    ∃ c : ((distanceSet A).image (fun t => (t^2 : ℝ))) → ℤ, ∑ s, c s • s.val = 0 ∧
      ∑ s, c s = w i - (∑ j : B, if (j : ℝ²) = q then w j else 0) := by
  classical
  obtain ⟨a,ha,ma⟩ := groupByDistance hB w i.val (hB i.property)
  obtain ⟨b,hb,mb⟩ := groupByDistance hB w q hq
  refine ⟨fun s => b s - a s, ?_, ?_⟩
  · simp only [sub_smul,sum_sub_distrib,hb,ha,hw q i.val,sub_self]
  · have aux (p : ℝ²) : (∑ j : B, if j.val = p then 0 else w j) =
        (∑ j, w j) - ∑ j : B, if j.val = p then w j else 0 := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      split <;> simp
    rw [sum_sub_distrib,mb,ma,aux,aux]
    simp only [Subtype.val_inj, Fintype.sum_ite_eq']
    abel

theorem rankBound (A : Finset ℝ²) :
    finrank ℤ (Submodule.span ℤ (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ)) ≤ distinctDistances A :=
  (finrank_span_finset_le_card (R := ℤ) (((distanceSet A).image (fun t => (t^2 : ℝ))))).trans card_image_le

set_option maxHeartbeats 800000 in
theorem flatWeights (hB : B ⊆ A)
    (size : 2 * finrank ℤ (Submodule.span ℤ (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ)) + 1 < B.card) :
    ∃ w : B → ℤ, (∀ p q : ℝ²,
        (∑ i : B, w i • dist (i : ℝ²) p ^ 2) = ∑ i : B, w i • dist (i : ℝ²) q ^ 2) ∧
      ∑ i, w i = 0 ∧ ∃ i, w i ≠ 0 := by
  let : Module.Finite ℤ (Submodule.span ℤ (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ)) :=
    Module.Finite.span_of_finite ℤ (((distanceSet A).image (fun t => (t^2 : ℝ)))).finite_toSet
  refine dependence B (Submodule.span ℤ (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ)) 1 one_ne_zero ?_ size
  intro a ha b hb
  rw [one_smul]
  by_cases h : a = b
  · simp [h]
  exact subset_span (sqMem (hB ha) (hB hb) h)

/-- A deficient configuration first forces strict rank loss. -/
theorem rankDrop (h : distinctDistances A < A.card / 2) :
    finrank ℤ (Submodule.span ℤ (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ)) < distinctDistances A := by
  have := rankBound A
  obtain ⟨w,hw,mass,i,hi⟩ := flatWeights (Subset.rfl : A ⊆ A) (by omega)
  have fail : ¬ LinearIndependent ℤ (fun s : ((distanceSet A).image (fun t => (t^2 : ℝ))) => s.val) := by
    intro hli
    have ew (j : A) : w j = w i := by
      obtain ⟨c,hc,mc⟩ := difference hw (Subset.rfl : A ⊆ A) i j.property
      have z := Fintype.linearIndependent_iff.mp hli c hc
      simp only [z,sum_const_zero,Subtype.val_inj,Fintype.sum_ite_eq'] at mc
      exact (sub_eq_zero.mp mc.symm).symm
    have pos : 0 < (A.card : ℤ) := by exact_mod_cast (show 0 < A.card by omega)
    simp only [ew,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at mass
    exact (mul_ne_zero pos.ne' hi) mass
  rw [linearIndependent_iff_card_le_finrank_span, not_le, Fintype.card_coe] at fail
  have hra : Set.range (fun s : ((distanceSet A).image (fun t => (t^2 : ℝ))) => s.val) = (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ) := by ext; simp
  rw [hra] at fail
  exact lt_of_lt_of_le fail card_image_le

/-- The value of one coordinate of a nonzero flat weight can be chosen
    minimal in absolute value. A common divisor must then be a unit. -/
lemma primitive {B : Finset ℝ²} (ex : ∃ w : B → ℤ, (∀ p q : ℝ²,
        (∑ i : B, w i • dist (i : ℝ²) p ^ 2) = ∑ i : B, w i • dist (i : ℝ²) q ^ 2) ∧ ∃ i, w i ≠ 0) :
    ∃ w : B → ℤ, (∀ p q : ℝ²,
        (∑ i : B, w i • dist (i : ℝ²) p ^ 2) = ∑ i : B, w i • dist (i : ℝ²) q ^ 2) ∧ ∀ z : ℤ, (∀ i, z ∣ w i) → z ∣ (1 : ℤ) := by
  classical
  let P (n : ℕ) := ∃ w : B → ℤ, (∀ p q : ℝ²,
        (∑ i : B, w i • dist (i : ℝ²) p ^ 2) = ∑ i : B, w i • dist (i : ℝ²) q ^ 2) ∧ ∃ i, w i ≠ 0 ∧ (w i).natAbs = n
  have existsP : ∃ n, P n := by
    obtain ⟨w,hw,i,hi⟩ := ex
    exact ⟨_,w,hw,i,hi,rfl⟩
  obtain ⟨w,hw,i,hi,he⟩ := Nat.find_spec existsP
  refine ⟨w,hw,?_⟩
  intro z hz
  choose v hv using hz
  have nz : z ≠ 0 := by intro e; exact hi (by rw [hv,e,zero_mul])
  have vi : v i ≠ 0 := by intro e; exact hi (by rw [hv,e,mul_zero])
  have flat : (∀ p q : ℝ²,
        (∑ i : B, v i • dist (i : ℝ²) p ^ 2) = ∑ i : B, v i • dist (i : ℝ²) q ^ 2) := by
    intro p q
    have h := hw p q
    simp only [hv,mul_smul,zsmul_eq_mul,← mul_sum] at h
    simp only [zsmul_eq_mul]
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr nz) h
  have le := Nat.find_min' existsP (show P (v i).natAbs from ⟨v,flat,i,vi,rfl⟩)
  rw [← he,hv,Int.natAbs_mul] at le
  have pos := Int.natAbs_pos.mpr vi
  have abz : z.natAbs ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using le) pos
  have : z = 1 ∨ z = -1 := by omega
  rcases this with e|e <;> simp [e]

/-- With one spare point outside the support of a flat potential, every
    weight is the mass of a relation among the positive squared distances. -/
theorem one_of_spare (h : 2 * finrank ℤ (Submodule.span ℤ (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ)) + 2 < A.card) :
    ∃ c : ((distanceSet A).image (fun t => (t^2 : ℝ))) → ℤ, ∑ s, c s • s.val = 0 ∧ ∑ s, c s = 1 := by
  classical
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < A.card)
  let B := A.erase p
  have sub : B ⊆ A := erase_subset _ _
  have size : B.card = A.card - 1 := card_erase_of_mem hp
  obtain ⟨v,hv,_,hne⟩ := flatWeights sub (by omega)
  obtain ⟨w,hw,unit⟩ := primitive (B := B) ⟨v,hv,hne⟩
  let M : AddSubgroup ℤ := {
    carrier := {z | ∃ c : ((distanceSet A).image (fun t => (t^2 : ℝ))) → ℤ, ∑ i, c i • i.val = 0 ∧ ∑ i, c i = z}
    zero_mem' := ⟨fun _ => 0, by simp⟩
    add_mem' := by
      rintro a b ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
      exact ⟨fun i => c i + d i, by simp only [add_smul,sum_add_distrib,hc,hd,add_zero,and_self]⟩
    neg_mem' := by
      rintro a ⟨c,hc,rfl⟩
      exact ⟨fun i => -(c i), by simp only [neg_smul,sum_neg_distrib,hc,neg_zero,and_self]⟩ }
  change 1 ∈ M
  obtain ⟨z,hz⟩ := Int.subgroup_cyclic M
  rw [← AddSubgroup.zmultiples_eq_closure] at hz
  rw [hz, Int.mem_zmultiples_iff]
  apply unit
  intro i
  have h0 (j : B) : j.val ≠ p := (mem_erase.mp j.property).1
  have e := difference hw sub i hp
  change w i - (∑ j : B, if j.val = p then w j else 0) ∈ M at e
  simpa only [h0,if_false,sum_const_zero,sub_zero,hz,Int.mem_zmultiples_iff] using e

/-- Necessary condition with no general position or algebraicity assumptions. -/
theorem integralObstruction (h : distinctDistances A < A.card / 2) :
    ∃ c : ((distanceSet A).image (fun t => (t^2 : ℝ))) → ℤ, ∑ s, c s • s.val = 0 ∧ ∑ s, c s = 1 := by
  have := rankDrop h
  exact one_of_spare (A := A) (by omega)

/- ## Counting pins and lengths across a partition -/

lemma orth₂ (p q z : ℝ²) (hp : ⟪z,p⟫ = 0) (hq : ⟪z,q⟫ = 0) (h : (p 0 * q 1 - p 1 * q 0) ≠ 0) : z = 0 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,conj_trivial] at hp hq
  ext i
  apply mul_left_cancel₀ h
  fin_cases i <;> simp only [Fin.zero_eta,Fin.isValue,Fin.mk_one,PiLp.zero_apply,mul_zero]
  · linear_combination q 1 * hp - p 1 * hq
  · linear_combination p 0 * hq - q 0 * hp

lemma nonzero_area {o p q : ℝ²} (h : ¬ Collinear ℝ {o,p,q}) (hpo : p ≠ o) :
    ((p-o) 0 * (q-o) 1 - (p-o) 1 * (q-o) 0) ≠ 0 := by
  intro e
  let u := p-o
  let v := q-o
  have hu : u ≠ 0 := sub_ne_zero.mpr hpo
  have he : u 0 * v 1 - u 1 * v 0 = 0 := e
  have ex : ∃ t : ℝ, v = t • u := by
    by_cases h : u 0 = 0
    · have h' : u 1 ≠ 0 := by
        intro hh; apply hu; ext i; fin_cases i <;> simp [h,hh]
      refine ⟨v 1 / u 1,?_⟩
      ext i; fin_cases i <;> simp [h,h']
      exact (mul_eq_zero.mp (by rw [h,zero_mul,zero_sub,neg_eq_zero] at he; exact he :
        u 1 * v 0 = 0)).resolve_left h'
    · refine ⟨v 0 / u 0,?_⟩
      ext i; fin_cases i <;> simp [h]
      field_simp
      linarith
  obtain ⟨t,ht⟩ := ex
  apply h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨o,u,?_⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro a (rfl|rfl|rfl)
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp [u]⟩
  · exact ⟨t,by rw [← ht]; simp [v]⟩

lemma two (hA : NonTrilinear (A : Set ℝ²)) {u v : ℝ²} (hne : u ≠ v) :
    (A.filter fun p => dist p u = dist p v).card ≤ 2 := by
  by_contra! h
  obtain ⟨s,hs,sz⟩ := le_card_iff_exists_subset_card.mp (show 3 ≤ _ from h)
  obtain ⟨o,p,q,hop,hoq,hpq,rfl⟩ := card_eq_three.mp sz
  obtain ⟨ao,eo⟩ := mem_filter.mp (hs (show o ∈ ({o,p,q} : Finset ℝ²) by simp))
  obtain ⟨ap,ep⟩ := mem_filter.mp (hs (show p ∈ ({o,p,q} : Finset ℝ²) by simp))
  obtain ⟨aq,eq⟩ := mem_filter.mp (hs (show q ∈ ({o,p,q} : Finset ℝ²) by simp))
  have orth (x : ℝ²) (hx : dist x u = dist x v) : ⟪u-v,x-o⟫ = 0 := by
    have H := congrArg (fun t : ℝ => t^2) hx
    have E := congrArg (fun t : ℝ => t^2) eo
    simp only [dist_eq_norm,norm_sub_sq_real] at H E
    rw [real_inner_comm,inner_sub_left,inner_sub_right,inner_sub_right]
    linear_combination (E - H)/2
  exact sub_ne_zero.mpr hne (orth₂ _ _ _
    (orth p ep) (orth q eq) (nonzero_area (hA ao ap aq hop hpq hoq) hop.symm))

lemma onePin (p : ℝ²) (C : Finset ℝ²) :
    2 * (C.erase p).card ≤ 2 * ((C.erase p).image (dist p)).card + ((C.offDiag.filter (fun t => dist p t.1 = dist p t.2))).card := by
  let f (r : ℝ) := (C.erase p).filter (fun x => dist p x = r)
  let g (r : ℝ) := ((C.offDiag.filter (fun t => dist p t.1 = dist p t.2))).filter (fun t => dist p t.1 = r)
  have localb (r : ℝ) : 2 * (f r).card ≤ 2 + (g r).card := by
    have s : (f r).offDiag ⊆ g r := by
      intro t ht
      obtain ⟨x,y,n⟩ := mem_offDiag.mp ht
      obtain ⟨x,a⟩ := mem_filter.mp x
      obtain ⟨y,b⟩ := mem_filter.mp y
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨(mem_erase.mp x).2,(mem_erase.mp y).2,n⟩,a.trans b.symm⟩,a⟩
    have bd := card_le_card s
    rw [offDiag_card] at bd
    by_cases h : (f r).card ≤ 1
    · omega
    nlinarith [Nat.sub_add_cancel (show (f r).card ≤ (f r).card * (f r).card by nlinarith)]
  have h := sum_le_sum (s := ((C.erase p).image (dist p))) (fun r _ => localb r)
  have e : ∑ r ∈ ((C.erase p).image (dist p)), (f r).card = (C.erase p).card := by
    unfold f; rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
    exact fun i hi => mem_image_of_mem _ hi
  have d : ∑ r ∈ ((C.erase p).image (dist p)), (g r).card ≤ ((C.offDiag.filter (fun t => dist p t.1 = dist p t.2))).card := by
    unfold g; rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
  rw [← mul_sum,e,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at h; omega

lemma many (hA : NonTrilinear (A : Set ℝ²)) (sub : C ⊆ A) :
    (A.card - C.card) * C.card ≤ ∑ p ∈ A, ((C.erase p).image (dist p)).card := by
  have up : ∑ p ∈ A, ((C.offDiag.filter (fun t => dist p t.1 = dist p t.2))).card ≤ C.offDiag.card * 2 := by
    simp only [card_filter]; rw [sum_comm]
    conv_rhs => rw [← sum_const_nat (f := fun _ => 2) (fun _ _ => rfl)]
    apply sum_le_sum; intro t ht
    rw [← card_filter]; exact two hA (mem_offDiag.mp ht).2.2
  have cnt : ∑ p ∈ A, (C.erase p).card + C.card = A.card * C.card := by
    have e (p : ℝ²) : (C.erase p).card + (if p ∈ C then 1 else 0) = C.card := by
      split
      · exact card_erase_add_one ‹_›
      · rw [erase_eq_of_notMem ‹_›,add_zero]
    have h := sum_const_nat (s := A) (fun p _ => e p)
    have ef : (A.filter fun p => p ∈ C) = C := by ext; simp only [mem_filter]; exact and_iff_right_of_imp (@sub _)
    simpa only [sum_add_distrib,← card_filter,ef] using h
  have h := sum_le_sum (s := A) (fun p _ => onePin p C)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  rw [offDiag_card] at up
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right C.card (card_le_card sub)
  have : C.card ≤ C.card * C.card := Nat.le_mul_self _
  omega

lemma hits {p : ℝ²} (hp : p ∈ A) (sub : C ⊆ A) : ((C.erase p).image (dist p)) ⊆ distanceSet A := by
  intro r hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  exact mem_image.mpr ⟨(p,x),mem_offDiag.mpr ⟨hp,sub (mem_erase.mp hx).2,(mem_erase.mp hx).1.symm⟩,rfl⟩

theorem crossBudget (hA : NonTrilinear (A : Set ℝ²)) (disj : Disjoint B C)
    (cov : B ∪ C = A) (sub : T ⊆ distanceSet A) :
    B.card * C.card ≤ B.card * (distinctDistances A - T.card) + C.card * T.card +
      ((∑ p ∈ B, ((C.erase p).image (dist p) ∩ T).card) + ∑ p ∈ C, ((C.erase p).image (dist p) \ T).card) := by
  have sb : B ⊆ A := cov ▸ subset_union_left
  have sc : C ⊆ A := cov ▸ subset_union_right
  have h := many hA sc
  rw [← cov,card_union_of_disjoint disj,Nat.add_sub_cancel,sum_union disj] at h
  have hB (p) (hp : p ∈ B) : ((C.erase p).image (dist p)).card ≤ distinctDistances A - T.card + ((C.erase p).image (dist p) ∩ T).card := by
    have l := card_le_card (show ((C.erase p).image (dist p)) \ T ⊆ distanceSet A \ T from
      fun _ e => mem_sdiff.mpr ⟨hits (sb hp) sc (mem_sdiff.mp e).1,(mem_sdiff.mp e).2⟩)
    rw [card_sdiff_of_subset sub] at l
    unfold distinctDistances; have := card_sdiff_add_card_inter ((C.erase p).image (dist p)) T; omega
  have hC (p) (_ : p ∈ C) : ((C.erase p).image (dist p)).card ≤ T.card + ((C.erase p).image (dist p) \ T).card := by
    rw [add_comm]; exact card_le_card_sdiff_add_card
  have u := sum_le_sum hB
  have v := sum_le_sum hC
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at u v
  omega

theorem robust (general : NonTrilinear (A : Set ℝ²)) (low : distinctDistances A < A.card / 2) (disj : Disjoint B C) (cov : B ∪ C = A)
    (sz : C.card ≤ B.card) (sub : T ⊆ distanceSet A) (large : B.card / 2 ≤ T.card) :
    A.card ≤ 2 *
      ((∑ p ∈ B, ((C.erase p).image (dist p) ∩ T).card) + ∑ p ∈ C, ((C.erase p).image (dist p) \ T).card) := by
  have h := crossBudget general disj cov sub
  have e : A.card = B.card + C.card := cov ▸ card_union_of_disjoint disj
  have H := low
  have k : T.card ≤ distinctDistances A := card_le_card sub
  have l := Nat.mul_le_mul_left B.card (show 2 * (distinctDistances A - T.card) + 2*T.card + 2 ≤ B.card + C.card by omega)
  have g : C.card * (2*T.card + 1) + B.card * B.card ≤ C.card * B.card + B.card * (2*T.card + 1) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show B.card ≤ 2*T.card+1 by omega)
    rw [ht]; nlinarith [Nat.mul_le_mul_right t sz]
  nlinarith only [h,e,l,g]

/- ## A parity cut would violate the counting bound -/

lemma noOrdered (gen : NonTrilinear (A : Set ℝ²))
    (low : distinctDistances A < A.card / 2) (smaller : ∀ B ⊂ A, B.card / 2 ≤ distinctDistances B) (f : ℝ² → Prop) (R : ℝ → Prop)
    (same : ∀ p ∈ A, ∀ q ∈ A, (f p ↔ f q) ↔ R (dist p q))
    (sz : (A.filter fun p => ¬f p).card ≤ (A.filter f).card) (ne : ∃ q ∈ A, ¬f q) : False := by
  let B := A.filter f
  let C := A.filter fun p => ¬f p
  let T := (distanceSet A).filter R
  have cov : B ∪ C = A := by ext; simp [B,C]; tauto
  have disj : Disjoint B C := disjoint_left.mpr fun p hp hq => (mem_filter.mp hq).2 (mem_filter.mp hp).2
  have sub : B ⊂ A := by
    rw [ssubset_iff_of_subset (filter_subset _ _)]
    obtain ⟨q,hq,nq⟩ := ne
    exact ⟨q,hq,fun e => nq (mem_filter.mp e).2⟩
  have allB : distanceSet B ⊆ T := by
    intro r hr
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hr
    obtain ⟨hp,hq,n⟩ := mem_offDiag.mp hpq
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,d⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨a,c,n⟩,rfl⟩,
      (same p a q c).mp (iff_of_true b d)⟩
  have zero : ((∑ p ∈ B, ((C.erase p).image (dist p) ∩ T).card) + ∑ p ∈ C, ((C.erase p).image (dist p) \ T).card) = 0 := by
    have hB (p) (hp : p ∈ B) : ((C.erase p).image (dist p)) ∩ T = ∅ := by
      apply eq_empty_of_forall_notMem; intro r hr
      obtain ⟨hr,ht⟩ := mem_inter.mp hr
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
      obtain ⟨a,b⟩ := mem_filter.mp hp
      obtain ⟨c,d⟩ := mem_filter.mp (mem_erase.mp hq).2
      exact d (((same p a q c).mpr (mem_filter.mp ht).2).mp b)
    have hC (p) (hp : p ∈ C) : ((C.erase p).image (dist p)) \ T = ∅ := by
      apply sdiff_eq_empty_iff_subset.mpr
      intro r hr
      obtain ⟨a,b⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨hits a (filter_subset _ _) hr,?_⟩
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
      obtain ⟨c,d⟩ := mem_filter.mp (mem_erase.mp hq).2
      exact (same p a q c).mp (iff_of_false b d)
    rw [sum_eq_zero (fun p hp => by rw [hB p hp,card_empty]),
      sum_eq_zero (fun p hp => by rw [hC p hp,card_empty]),add_zero]
  have h := robust gen low disj cov sz (filter_subset R (distanceSet A)) ((smaller B sub).trans (card_le_card allB))
  have l := low
  change A.card ≤ 2 *
      ((∑ p ∈ B, ((C.erase p).image (dist p) ∩ T).card) + ∑ p ∈ C, ((C.erase p).image (dist p) \ T).card) at h
  omega

theorem noSplit (gen : NonTrilinear (A : Set ℝ²))
    (low : distinctDistances A < A.card / 2) (smaller : ∀ B ⊂ A, B.card / 2 ≤ distinctDistances B) (f : ℝ² → Prop) (R : ℝ → Prop)
    (same : ∀ p ∈ A, ∀ q ∈ A, (f p ↔ f q) ↔ R (dist p q))
    (pos : ∃ p ∈ A, f p) (neg : ∃ p ∈ A, ¬f p) : False := by
  rcases le_total (A.filter fun p => ¬f p).card (A.filter f).card with h|h
  · exact noOrdered gen low smaller f R same h neg
  apply noOrdered gen low smaller (fun p => ¬f p) R _ _ _
  · intro p hp q hq; have := same p hp q hq; tauto
  · convert h using 2 <;> first | rfl | (ext x; simp only [mem_filter,not_not])
  · simpa using pos

/-- On any prescribed finite family killed by doubling in a quotient,
    enlarge the subgroup so that exactly two residue classes remain,
    keeping a prescribed nonzero class. -/
lemma binary (S : Finset ℝ) (W : Submodule ℤ ℝ) (d : ℝ) (nd : d ∉ W)
    (twoS : ∀ x ∈ S, x + x ∈ W) :
    ∃ U : Submodule ℤ ℝ, W ≤ U ∧ d ∉ U ∧ ∀ x ∈ S, x ∈ U ∨ d-x ∈ U := by
  induction S using Finset.induction_on generalizing W with
  | empty => exact ⟨W,le_rfl,nd,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨V,hV,dV,h⟩ := ih W nd (fun y hy => twoS y (mem_insert_of_mem hy))
    by_cases b : d-x ∈ V
    · refine ⟨V,hV,dV,fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl|e
      · exact Or.inr b
      · exact h y e
    let U := V ⊔ Submodule.span ℤ ({x} : Set ℝ)
    have vU : V ≤ U := le_sup_left
    have xU : x ∈ U := (show Submodule.span ℤ ({x} : Set ℝ) ≤ U from le_sup_right)
      (Submodule.mem_span_singleton_self x)
    refine ⟨U,hV.trans vU,?_,fun y hy => ?_⟩
    · intro hd
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp hd
      obtain ⟨n,rfl⟩ := Submodule.mem_span_singleton.mp hv
      obtain ⟨k,hn|hn⟩ := Int.even_or_odd' n
      · apply dV; rw [← eq,hn,mul_comm (2:ℤ),mul_smul,two_smul]
        exact V.add_mem hu (V.smul_mem k (hV (twoS x (mem_insert_self _ _))))
      · apply b; rw [← eq,hn,add_smul,one_smul,← add_assoc,add_sub_cancel_right,
          mul_comm (2:ℤ),mul_smul,two_smul]
        exact V.add_mem hu (V.smul_mem k (hV (twoS x (mem_insert_self _ _))))
    · rcases mem_insert.mp hy with rfl|e
      · exact Or.inl xU
      · exact (h y e).imp (fun t => vU t) (fun t => vU t)

/-- Every critical configuration has the same integral span for the squared lengths
    and for the entries of *twice* the Gram matrix at any one of its sites. -/
theorem polarMem (gen : NonTrilinear (A : Set ℝ²))
    (low : distinctDistances A < A.card / 2) (smaller : ∀ B ⊂ A, B.card / 2 ≤ distinctDistances B) {o : ℝ²} (ho : o ∈ A)
    (W : Submodule ℤ ℝ)
    (gram : ∀ p ∈ A, ∀ q ∈ A, dist p o ^ 2 + dist q o ^ 2 - dist p q ^ 2 ∈ W) :
    (Submodule.span ℤ (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ)) ≤ W := by
  let r (p : ℝ²) := dist p o ^ 2
  have twice (p) (hp : p ∈ A) : r p + r p ∈ W := by simpa [r] using gram p hp p hp
  have all (p) (hp : p ∈ A) : r p ∈ W := by
    by_contra hn
    obtain ⟨U,s,hu,b⟩ := binary (A.image r) W (r p) hn (by
      intro x hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; exact twice y hy)
    apply noSplit gen low smaller (fun x => r x ∈ U) (fun d => d^2 ∈ U) _
      ⟨o,ho,by simp [r]⟩ ⟨p,hp,hu⟩
    intro x hx y hy
    have g : r x + r y - dist x y ^ 2 ∈ U := s (gram x hx y hy)
    have ex : dist x y ^ 2 ∈ U ↔ r x + r y ∈ U := by
      constructor
      · intro h; simpa only [sub_add_cancel] using U.add_mem g h
      · intro h; simpa only [sub_sub_cancel] using U.sub_mem h g
    rw [ex]
    constructor
    · intro e
      by_cases a : r x ∈ U
      · exact U.add_mem a (e.mp a)
      have ax := (b _ (mem_image_of_mem r hx)).resolve_left a
      have ay := (b _ (mem_image_of_mem r hy)).resolve_left (mt e.mpr a)
      have z := U.sub_mem (s (twice p hp)) (U.add_mem ax ay)
      rw [show r p + r p - (r p - r x + (r p - r y)) = r x + r y by ring] at z
      exact z
    · intro z
      exact ⟨fun h => by simpa only [add_sub_cancel_left] using U.sub_mem z h,
             fun h => by simpa only [add_sub_cancel_right] using U.sub_mem z h⟩
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hd
  obtain ⟨hp,hq,_⟩ := mem_offDiag.mp hpq
  have h := W.sub_mem (W.add_mem (all p hp) (all q hq)) (gram p hp q hq)
  change dist p q ^ 2 ∈ W
  simpa only [r,sub_sub_cancel] using h

/-- A rank at most one, nonzero finite lattice has a single generator. -/
lemma generator (W : Submodule ℤ ℝ) [Module.Finite ℤ W] (rk : finrank ℤ W ≤ 1)
    {x : ℝ} (hx : x ∈ W) (ne : x ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ W = Submodule.span ℤ ({s} : Set ℝ) := by
  let b := Module.Free.chooseBasis ℤ W
  have pos : finrank ℤ W ≠ 0 := by
    intro e
    have := (Module.finrank_eq_zero_iff_of_free ℤ W).mp e
    exact ne (congrArg Subtype.val (this.elim (⟨x,hx⟩ : W) 0))
  have card : Fintype.card (Module.Free.ChooseBasisIndex ℤ W) = 1 :=
    (Module.finrank_eq_card_basis b).symm.trans (by omega)
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp card
  refine ⟨(b i).val,fun h => b.ne_zero i (Subtype.ext h),le_antisymm ?_ ?_⟩
  · intro y hy
    let a : W := ⟨y,hy⟩
    have eq := b.sum_repr a
    rw [Finset.sum_eq_single i (fun j _ hn => (hn (hi j)).elim) (by simp)] at eq
    exact Submodule.mem_span_singleton.mpr ⟨_,congrArg Subtype.val eq⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (b i).property)

/- ## Descent to the two steps -/

lemma lengths_mono (h : B ⊆ A) : distanceSet B ⊆ distanceSet A := by
  intro d hd
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hd
  obtain ⟨hp,hq,hn⟩ := mem_offDiag.mp hpq
  exact mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨h hp,h hq,hn⟩,rfl⟩

/-- The arithmetic obstruction holds on every sufficiently large subset,
even when that subset is not itself deficient. -/
theorem local_relations (h : B ⊆ A)
   
    (size : 2 * finrank ℤ (Submodule.span ℤ (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ)) + 3 ≤ B.card) :
    ∃ c : (distanceSet B).image (fun t => (t^2 : ℝ)) → ℤ,
      ∑ s, c s • s.val = 0 ∧ ∑ s, c s = 1 := by
  let S := (distanceSet A).image (fun t => (t^2 : ℝ))
  let _ : Module.Finite ℤ (Submodule.span ℤ (S : Set ℝ)) := Module.Finite.span_of_finite ℤ S.finite_toSet
  have sub : (distanceSet B).image (fun t => (t^2 : ℝ)) ⊆ S := image_mono _ (lengths_mono h)
  have bd := Submodule.finrank_mono (Submodule.span_mono (R := ℤ) (coe_subset.mpr sub))
  apply one_of_spare (A := B)
  unfold S at bd
  omega

theorem main : H1 → H2 → type_of% @Erdos1082.erdos_1082.parts.i := by
  intro small large X gen
  by_contra! bad
  let pool := X.powerset.filter fun D => distinctDistances D < D.card / 2
  obtain ⟨A,hA,least⟩ := exists_min_image pool Finset.card
    ⟨X,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),bad⟩⟩
  obtain ⟨sub,low⟩ := mem_filter.mp hA
  rw [mem_powerset] at sub
  have general : NonTrilinear (A : Set ℝ²) := Set.Triplewise.mono (coe_subset.mpr sub) gen
  have smaller (D : Finset ℝ²) (hd : D ⊆ A) (lt : D.card < A.card) :
      D.card / 2 ≤ distinctDistances D := by
    by_contra! h
    exact lt.not_ge (least D (mem_filter.mpr ⟨mem_powerset.mpr (hd.trans sub),h⟩))
  have even : A.card = 2 * distinctDistances A + 2 := by
    by_contra ne
    obtain ⟨D,hd,sz⟩ := exists_subset_card_eq (show 2 * distinctDistances A + 2 ≤ A.card by omega)
    have := smaller D hd (by omega)
    have : distinctDistances D ≤ distinctDistances A := card_le_card (lengths_mono hd)
    omega
  have polar (o : ℝ²) (ho : o ∈ A) :
      Submodule.span ℤ (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ) ≤
        Submodule.span ℤ (Set.range fun t : A × A =>
          dist t.1.val o ^ 2 + dist t.2.val o ^ 2 - dist t.1.val t.2.val ^ 2) := by
    apply polarMem general low (fun D h => smaller D h.1 (card_lt_card h)) ho
    intro p hp q hq
    exact Submodule.subset_span ⟨(⟨p,hp⟩,⟨q,hq⟩),rfl⟩
  have drop := rankDrop low
  by_cases rk : finrank ℤ (Submodule.span ℤ (((distanceSet A).image (fun t => (t^2 : ℝ))) : Set ℝ)) ≤ 1
  · let S := (distanceSet A).image (fun t => (t^2 : ℝ))
    let W := Submodule.span ℤ (S : Set ℝ)
    let _ : Module.Finite ℤ W := Module.Finite.span_of_finite ℤ S.finite_toSet
    obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have mem : dist p q ^ 2 ∈ W := subset_span (sqMem hp hq ne)
    obtain ⟨s,ns,eq⟩ := generator W rk mem (pow_ne_zero _ (dist_ne_zero.mpr ne))
    have unit : s ∈ W := eq.symm ▸ Submodule.mem_span_singleton_self s
    have coeff (d : ℝ) (hd : d ∈ distanceSet A) : ∃ k : ℤ, k • s = d^2 := by
      apply Submodule.mem_span_singleton.mp
      rw [← eq]
      exact subset_span (mem_image_of_mem _ hd)
    obtain ⟨B,C,dis,cov,sz,nonempty,T,ht,inside,thin⟩ := small A general even s ns coeff
      (fun o ho => polar o ho unit)
      (fun D hd hD => local_relations hd (by omega))
    have incl : B ⊆ A := cov ▸ subset_union_left
    have card : A.card = B.card + C.card := cov ▸ card_union_of_disjoint dis
    have lt : B.card < A.card := by have := card_pos.mpr nonempty; omega
    have big := (smaller B incl lt).trans (card_le_card inside)
    exact thin.not_ge (robust general low dis cov sz ht big)
  obtain ⟨x,hx,y,hy,d,hd,missing⟩ := large A general even (by omega) drop
    (fun o ho d hd => polar o ho (subset_span (mem_image_of_mem _ hd)))
    (fun D _ hD => one_of_spare (A := D) (by omega))
    (fun _ _ dis cov sz _ ht big => robust general low dis cov sz ht big)
  let D := (A.erase x).erase y
  have ds : D ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have ax := card_erase_add_one hx
  have ay : D.card + 1 = (A.erase x).card := card_erase_add_one hy
  have := smaller D ds (by omega)
  have lt : distinctDistances D < distinctDistances A :=
    card_lt_card (ssubset_iff_of_subset (lengths_mono ds) |>.mpr ⟨d,hd,missing⟩)
  omega

end OMA.R_Erdos1082_erdos_1082_parts_i_R3
