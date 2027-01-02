import OMAStatements.S_mo_285854_c3

/-!
Proof of `OMA.S_mo_285854_c3.main`.

For any finite field `F` of order `q`, cubic extension `K / F`, and geometrically irreducible
cubic surface `f = 0` in `ℙ³` over `F` with a non-`F`-rational singular point over `K` and
finitely many singular points over `AlgebraicClosure F` (or no `F`-rational singular points),
the three Galois-conjugate singular points are non-collinear and an `F`-rational linear change
of coordinates puts `f` into the canonical form
  `Y₀ Y₁ Y₂ + W² (γ Y₀ + γ^q Y₁ + γ^(q²) Y₂) + δ W³ = 0`.
Counting `F`-rational points reduces to counting `y ∈ K` with `N(y) + Tr(γ y) + δ = 0`.
When `γ = 0`, `δ ≠ 0`, the count is `q² + q + 1`. When `γ ≠ 0`, an elementary cubic-polynomial
double-counting identity shows the count is `q² + (m - 1) q + 1`, where `m ∈ {0, 1, 2}` is the
number of roots in `F` of `A x² + A δ x - A² = 0` (`A = N(γ)`). Moreover `m = 1` holds if and
only if the surface has a fourth (`F`-rational) singular point. Both `q² - q + 1` and
`q² + q + 1` are realized over every finite field `F` in all characteristics.
-/

namespace OMA.P_mo_285854_c3

open scoped LinearAlgebra.Projectivization
open OMA.S_mo_285854_c3

section FiniteCubic

open Polynomial

variable {F K : Type} [Field F] [Finite F] [Field K] [Algebra F K]

lemma card_F_ge_two : 2 ≤ Nat.card F := by
  haveI := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

lemma finite_of_finrank_three (h3 : Module.finrank F K = 3) : Finite K := by
  haveI : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  exact Module.finite_of_finite F

lemma card_K_eq (h3 : Module.finrank F K = 3) : Nat.card K = Nat.card F ^ 3 := by
  haveI := Fintype.ofFinite F
  haveI := finite_of_finrank_three (F := F) (K := K) h3
  haveI := Fintype.ofFinite K
  have h := Module.card_eq_pow_finrank (K := F) (V := K)
  rw [h3] at h
  simpa [Nat.card_eq_fintype_card] using h

lemma card_F_eq_prime_pow : ∃ (p n : ℕ), Nat.Prime p ∧ 0 < n ∧ CharP F p ∧ Nat.card F = p ^ n := by
  haveI := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card F p
  refine ⟨p, n, hprime, n.pos, hp, ?_⟩
  rw [Nat.card_eq_fintype_card, hcard]

noncomputable def frobHom : K →ₐ[F] K := by
  haveI := Fintype.ofFinite F
  have hq := card_F_eq_prime_pow (F := F)
  let p := hq.choose
  let n := hq.choose_spec.choose
  have hp : Nat.Prime p := hq.choose_spec.choose_spec.1
  have hcharF : CharP F p := hq.choose_spec.choose_spec.2.2.1
  have hcard : Nat.card F = p ^ n := hq.choose_spec.choose_spec.2.2.2
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : CharP F p := hcharF
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  refine
    { toFun := fun x => x ^ Nat.card F
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_zero' := zero_pow (by have := card_F_ge_two (F := F); omega)
      map_add' := fun x y => by
        rw [hcard]
        exact add_pow_char_pow x y p n
      commutes' := fun r => by
        rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card] }

lemma frobHom_apply (x : K) : frobHom (F := F) x = x ^ Nat.card F := rfl

lemma frobHom_three (h3 : Module.finrank F K = 3) (x : K) :
    frobHom (F := F) (frobHom (F := F) (frobHom (F := F) x)) = x := by
  haveI := finite_of_finrank_three (F := F) (K := K) h3
  haveI := Fintype.ofFinite K
  simp only [frobHom_apply]
  have hpow : ((x ^ Nat.card F) ^ Nat.card F) ^ Nat.card F = x ^ (Nat.card F ^ 3) := by
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  rw [hpow, ← card_K_eq h3, Nat.card_eq_fintype_card, FiniteField.pow_card]

lemma frobHom_fixed_iff (x : K) :
    frobHom (F := F) x = x ↔ ∃ a : F, algebraMap F K a = x := by
  constructor
  · intro hx
    haveI := Fintype.ofFinite F
    classical
    let q := Nat.card F
    let poly : Polynomial K := X ^ q - X
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have hdeg : poly.natDegree = q := by
        dsimp only [poly]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
        have := card_F_ge_two (F := F); omega
      rw [h0, Polynomial.natDegree_zero] at hdeg
      have := card_F_ge_two (F := F); omega
    let S : Finset K := Finset.univ.image (algebraMap F K)
    have hS_card : S.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ,
          ← Nat.card_eq_fintype_card]
    have hS_sub : ∀ y ∈ S, y ∈ poly.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
      rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
      simp [poly, ← map_pow, q, Nat.card_eq_fintype_card, FiniteField.pow_card]
    have hcard_le : poly.roots.toFinset.card ≤ q := by
      calc poly.roots.toFinset.card
          ≤ poly.roots.card := Multiset.toFinset_card_le _
        _ ≤ poly.natDegree := Polynomial.card_roots' _
        _ ≤ q := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
            rw [Polynomial.natDegree_X_pow (R := K) q, Polynomial.natDegree_X]
            have := card_F_ge_two (F := F); omega
    have hEq : S = poly.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hx_mem : x ∈ poly.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
      simp only [poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      exact hx
    rw [← hEq] at hx_mem
    rcases Finset.mem_image.mp hx_mem with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact (frobHom (F := F) (K := K)).commutes a

lemma frobHom_injective : Function.Injective (frobHom (F := F) (K := K)) :=
  (frobHom (F := F) (K := K)).toRingHom.injective

lemma exists_not_in_range (h3 : Module.finrank F K = 3) :
    ∃ x : K, x ∉ Set.range (algebraMap F K) := by
  by_contra h
  push_neg at h
  have hsurj : Function.Surjective (algebraMap F K) := h
  haveI := Fintype.ofFinite F
  haveI := finite_of_finrank_three (F := F) (K := K) h3
  haveI := Fintype.ofFinite K
  have hcard : Nat.card K ≤ Nat.card F := Nat.card_le_card_of_surjective _ hsurj
  rw [card_K_eq h3] at hcard
  have hq2 := card_F_ge_two (F := F)
  have hq3 : Nat.card F ^ 3 = Nat.card F * (Nat.card F * Nat.card F) := by ring
  nlinarith

noncomputable def trK (h3 : Module.finrank F K = 3) (x : K) : F :=
  ((frobHom_fixed_iff (F := F) (x + frobHom (F := F) x + frobHom (F := F) (frobHom (F := F) x))).mp <| by
    simp only [map_add, frobHom_three h3]
    ring).choose

lemma algebraMap_trK (h3 : Module.finrank F K = 3) (x : K) :
    algebraMap F K (trK h3 x) = x + frobHom (F := F) x + frobHom (F := F) (frobHom (F := F) x) :=
  ((frobHom_fixed_iff (F := F) (x + frobHom (F := F) x + frobHom (F := F) (frobHom (F := F) x))).mp <| by
    simp only [map_add, frobHom_three h3]
    ring).choose_spec

noncomputable def nmK (h3 : Module.finrank F K = 3) (x : K) : F :=
  ((frobHom_fixed_iff (F := F) (x * frobHom (F := F) x * frobHom (F := F) (frobHom (F := F) x))).mp <| by
    simp only [map_mul, frobHom_three h3]
    ring).choose

lemma algebraMap_nmK (h3 : Module.finrank F K = 3) (x : K) :
    algebraMap F K (nmK h3 x) = x * frobHom (F := F) x * frobHom (F := F) (frobHom (F := F) x) :=
  ((frobHom_fixed_iff (F := F) (x * frobHom (F := F) x * frobHom (F := F) (frobHom (F := F) x))).mp <| by
    simp only [map_mul, frobHom_three h3]
    ring).choose_spec

noncomputable def s2K (h3 : Module.finrank F K = 3) (x : K) : F :=
  ((frobHom_fixed_iff (F := F) (x * frobHom (F := F) x + frobHom (F := F) x * frobHom (F := F) (frobHom (F := F) x) +
      frobHom (F := F) (frobHom (F := F) x) * x)).mp <| by
    simp only [map_add, map_mul, frobHom_three h3]
    ring).choose

lemma algebraMap_s2K (h3 : Module.finrank F K = 3) (x : K) :
    algebraMap F K (s2K h3 x) =
      x * frobHom (F := F) x + frobHom (F := F) x * frobHom (F := F) (frobHom (F := F) x) +
      frobHom (F := F) (frobHom (F := F) x) * x :=
  ((frobHom_fixed_iff (F := F) _).mp <| by
    simp only [map_add, map_mul, frobHom_three h3]
    ring).choose_spec

lemma nmK_mul (h3 : Module.finrank F K = 3) (x y : K) :
    nmK h3 (x * y) = nmK h3 x * nmK h3 y := by
  apply (algebraMap F K).injective
  simp only [map_mul, algebraMap_nmK]
  ring

lemma nmK_eq_zero_iff (h3 : Module.finrank F K = 3) (x : K) :
    nmK h3 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' : x * frobHom (F := F) x * frobHom (F := F) (frobHom (F := F) x) = 0 := by
      rw [← algebraMap_nmK h3, h, map_zero]
    rcases mul_eq_zero.mp h' with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | h1'
      · exact h0
      · exact frobHom_injective (F := F) (by simpa using h1')
    · exact frobHom_injective (F := F) (frobHom_injective (F := F) (by simpa using h2))
  · rintro rfl
    apply (algebraMap F K).injective
    simp [algebraMap_nmK]

lemma trK_add (h3 : Module.finrank F K = 3) (x y : K) :
    trK h3 (x + y) = trK h3 x + trK h3 y := by
  apply (algebraMap F K).injective
  simp only [map_add, algebraMap_trK]
  ring

lemma trK_algebraMap_mul (h3 : Module.finrank F K = 3) (a : F) (x : K) :
    trK h3 (algebraMap F K a * x) = a * trK h3 x := by
  apply (algebraMap F K).injective
  simp only [map_mul, algebraMap_trK, map_add, AlgHom.commutes]
  ring

lemma nmK_algebraMap (h3 : Module.finrank F K = 3) (a : F) :
    nmK h3 (algebraMap F K a) = a ^ 3 := by
  apply (algebraMap F K).injective
  simp only [map_pow, algebraMap_nmK, AlgHom.commutes]
  ring

lemma trK_algebraMap (h3 : Module.finrank F K = 3) (a : F) :
    trK h3 (algebraMap F K a) = 3 * a := by
  apply (algebraMap F K).injective
  simp only [map_mul, map_ofNat, algebraMap_trK, AlgHom.commutes]
  ring

lemma nmK_fiber_card (h3 : Module.finrank F K = 3) (a : F) (ha : a ≠ 0) :
    Nat.card {x : K | nmK h3 x = a} = Nat.card F ^ 2 + Nat.card F + 1 := by
  haveI := Fintype.ofFinite F
  haveI := finite_of_finrank_three (F := F) (K := K) h3
  haveI := Fintype.ofFinite K
  classical
  let q := Nat.card F
  let φ : Kˣ →* Fˣ :=
    { toFun := fun u => Units.mk0 (nmK h3 u.1) (by rw [ne_eq, nmK_eq_zero_iff]; exact u.ne_zero)
      map_one' := by ext; apply (algebraMap F K).injective; simp [algebraMap_nmK]
      map_mul' := fun u v => by ext; exact nmK_mul h3 u.1 v.1 }
  have hker_le : Nat.card φ.ker ≤ q ^ 2 + q + 1 := by
    let poly : Polynomial K := X ^ (q ^ 2 + q + 1) - 1
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have hdeg : poly.natDegree = q ^ 2 + q + 1 := by
        dsimp only [poly]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
        rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]
        omega
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    let f : φ.ker → poly.roots.toFinset := fun u =>
      ⟨u.1.1, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
        have hu : nmK h3 u.1.1 = 1 := congrArg Units.val u.2
        have h1 : algebraMap F K (nmK h3 u.1.1) = 1 := by rw [hu, map_one]
        rw [algebraMap_nmK] at h1
        have hpow : u.1.1 ^ (q ^ 2 + q + 1) =
            u.1.1 * frobHom (F := F) u.1.1 * frobHom (F := F) (frobHom (F := F) u.1.1) := by
          simp only [frobHom_apply, q]
          rw [← pow_mul, ← pow_succ', ← pow_add]
          congr 1; ring
        simp [poly, hpow, h1]⟩
    have hf_inj : Function.Injective f := by
      intro u v huv
      ext
      exact congrArg Subtype.val huv
    calc Nat.card φ.ker
        ≤ Nat.card poly.roots.toFinset := Nat.card_le_card_of_injective f hf_inj
      _ = poly.roots.toFinset.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
      _ ≤ poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ poly.natDegree := Polynomial.card_roots' _
      _ ≤ q ^ 2 + q + 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          rw [Polynomial.natDegree_X_pow (R := K) (q ^ 2 + q + 1), Polynomial.natDegree_one]
          omega
  have hcard_K_units : Nat.card Kˣ = q ^ 3 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, card_K_eq h3]
  have hcard_F_units : Nat.card Fˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
  have hprod : Nat.card Kˣ = Nat.card φ.ker * Nat.card φ.range := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hquot : Nat.card (Kˣ ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hquot] at this
    linarith
  have hrange_le : Nat.card φ.range ≤ Nat.card Fˣ :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hq2 : 2 ≤ q := card_F_ge_two (F := F)
  have hfac : q ^ 3 - 1 = (q ^ 2 + q + 1) * (q - 1) := by
    have hq1 : 1 ≤ q := by omega
    have hq3 : 1 ≤ q ^ 3 := by nlinarith [show q ^ 2 ≥ 4 by nlinarith]
    zify [hq1, hq3]
    ring
  have hprod' : (q ^ 2 + q + 1) * (q - 1) = Nat.card φ.ker * Nat.card φ.range := by
    rw [← hfac, ← hcard_K_units, hprod]
  have hrange_le' : Nat.card φ.range ≤ q - 1 := by rw [← hcard_F_units]; exact hrange_le
  have hq1_pos : 0 < q - 1 := by omega
  have hker_eq : Nat.card φ.ker = q ^ 2 + q + 1 := by
    nlinarith
  have hrange_eq : Nat.card φ.range = Nat.card Fˣ := by
    rw [hcard_F_units]; nlinarith
  have hsurj : Function.Surjective φ := by
    intro y
    have htop : φ.range = ⊤ := by
      haveI := Fintype.ofFinite Fˣ
      haveI := Fintype.ofFinite φ.range
      apply Subgroup.eq_top_of_card_eq
      exact hrange_eq
    have : y ∈ φ.range := by rw [htop]; trivial
    exact this
  obtain ⟨u₀, hu₀⟩ := hsurj (Units.mk0 a ha)
  have hequiv : {x : K | nmK h3 x = a} ≃ φ.ker :=
    { toFun := fun ⟨x, hx⟩ =>
        ⟨Units.mk0 x (by
            intro hx0
            have hx' : nmK h3 x = a := hx
            rw [hx0, (nmK_eq_zero_iff h3 0).mpr rfl] at hx'
            exact ha hx'.symm) * u₀⁻¹, by
          simp only [MonoidHom.mem_ker, map_mul, map_inv, hu₀]
          have hφx : φ (Units.mk0 x (by
            intro hx0
            have hx' : nmK h3 x = a := hx
            rw [hx0, (nmK_eq_zero_iff h3 0).mpr rfl] at hx'
            exact ha hx'.symm)) = Units.mk0 a ha := by
            ext; exact hx
          rw [hφx, mul_inv_cancel]⟩
      invFun := fun ⟨u, hu⟩ =>
        ⟨(u * u₀).1, by
          have h1 := congrArg Units.val (show φ (u * u₀) = Units.mk0 a ha by
            rw [map_mul, MonoidHom.mem_ker.mp hu, one_mul, hu₀])
          exact h1⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨u, _⟩ => by ext; simp }
  rw [Nat.card_congr hequiv, hker_eq]

lemma nmK_surjective (h3 : Module.finrank F K = 3) (a : F) (ha : a ≠ 0) :
    ∃ x : K, nmK h3 x = a := by
  have h := nmK_fiber_card h3 a ha
  have hpos : 0 < Nat.card {x : K | nmK h3 x = a} := by rw [h]; omega
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨x, hx⟩

lemma cubic_irred_splits_in_K (h3 : Module.finrank F K = 3) (p : Polynomial F)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = 3)
    (hno : ∀ r : F, p.eval r ≠ 0) :
    ∃ z : K, z ∉ Set.range (algebraMap F K) ∧
      Polynomial.map (algebraMap F K) p =
        (X - C z) * (X - C (frobHom (F := F) z)) * (X - C (frobHom (F := F) (frobHom (F := F) z))) := by
  haveI := Fintype.ofFinite F
  haveI := finite_of_finrank_three (F := F) (K := K) h3
  haveI := Fintype.ofFinite K
  have hirr : Irreducible p := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [hp_deg]; decide
    · intro r hr; exact hno r hr
  haveI : Fact (Irreducible p) := ⟨hirr⟩
  let L := AdjoinRoot p
  let pb := AdjoinRoot.powerBasis hp_monic.ne_zero
  have hfinL : Module.finrank F L = 3 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hp_deg]
  haveI : Finite L := finite_of_finrank_three (F := F) (K := L) hfinL
  haveI := Fintype.ofFinite L
  have hcardL : Nat.card L = Nat.card F ^ 3 := card_K_eq (F := F) (K := L) hfinL
  let α : L := AdjoinRoot.root p
  have hα_pow : α ^ (Nat.card F ^ 3) = α := by
    rw [← hcardL, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hdvd : p ∣ (X ^ (Nat.card F ^ 3) - X : Polynomial F) := by
    have haeval : Polynomial.aeval α (X ^ (Nat.card F ^ 3) - X : Polynomial F) = 0 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, hα_pow, sub_self]
    rw [AdjoinRoot.aeval_eq] at haeval
    exact AdjoinRoot.mk_eq_zero.mp haeval
  have hdvdK : Polynomial.map (algebraMap F K) p ∣ (X ^ (Nat.card F ^ 3) - X : Polynomial K) := by
    have h := Polynomial.map_dvd (algebraMap F K) hdvd
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using h
  have hprod : (X ^ (Nat.card F ^ 3) - X : Polynomial K) = ∏ a : K, (X - C a) := by
    have hcardK : Fintype.card K = Nat.card F ^ 3 := by
      rw [← Nat.card_eq_fintype_card, card_K_eq h3]
    let Q : Polynomial K := ∏ a : K, (X - C a)
    have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
    have hQ_deg : Q.natDegree = Nat.card F ^ 3 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a]
      simp [hcardK]
    have hQ_dvd : Q ∣ (X ^ (Nat.card F ^ 3) - X : Polynomial K) := by
      refine Finset.prod_dvd_of_coprime ?_ fun a _ => ?_
      · intro a _ b _ hab
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← hcardK,
          FiniteField.pow_card, sub_self]
    have hX_deg : (X ^ (Nat.card F ^ 3) - X : Polynomial K).natDegree = Nat.card F ^ 3 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
      have := card_F_ge_two (F := F); nlinarith [show Nat.card F ^ 2 ≥ 4 by nlinarith]
    have hX_monic : (X ^ (Nat.card F ^ 3) - X : Polynomial K).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hX_deg]
      have hgt : 1 < Nat.card F ^ 3 := by
        have := card_F_ge_two (F := F); nlinarith [show Nat.card F ^ 2 ≥ 4 by nlinarith]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, if_pos rfl,
        if_neg (show 1 ≠ Nat.card F ^ 3 by omega), sub_zero, ite_true]
    rcases hQ_dvd with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hX_monic.ne_zero hr
    have hr_deg : r.natDegree = 0 := by
      have := Polynomial.natDegree_mul hQ_monic.ne_zero hr_ne
      rw [← hr, hX_deg, hQ_deg] at this; omega
    have hr_lc : r.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hr
      rw [hX_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at this
      exact this.symm
    have hr_eq : r = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
      have : r.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hr_deg] using hr_lc
      simp [this]
    rw [hr, hr_eq, mul_one]
  have hroot : ∃ z : K, (Polynomial.map (algebraMap F K) p).IsRoot z := by
    have hne : Polynomial.map (algebraMap F K) p ≠ 0 :=
      (hp_monic.map (algebraMap F K)).ne_zero
    have hdeg_pos : 0 < (Polynomial.map (algebraMap F K) p).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hp_deg]; omega
    have hnotunit : ¬ IsUnit (Polynomial.map (algebraMap F K) p) := by
      intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotunit hne
    have hq_dvd_prod : q ∣ ∏ a : K, (X - C a) := by
      rw [← hprod]; exact hq_dvd.trans hdvdK
    obtain ⟨z, _, hz⟩ := hq_irr.prime.dvd_finset_prod_iff _ |>.mp hq_dvd_prod
    have hassoc : Associated q (X - C z) :=
      hq_irr.associated_of_dvd (Polynomial.irreducible_X_sub_C z) hz
    have hlin_dvd : (X - C z) ∣ Polynomial.map (algebraMap F K) p :=
      hassoc.symm.dvd.trans hq_dvd
    exact ⟨z, Polynomial.dvd_iff_isRoot.mp hlin_dvd⟩
  obtain ⟨z, hz⟩ := hroot
  have hz_notF : z ∉ Set.range (algebraMap F K) := by
    rintro ⟨r, rfl⟩
    have : p.eval r = 0 := by
      apply (algebraMap F K).injective
      simpa [Polynomial.IsRoot.def, Polynomial.eval_map] using hz
    exact hno r this
  have hfz : (Polynomial.map (algebraMap F K) p).IsRoot (frobHom (F := F) z) := by
    rw [Polynomial.IsRoot.def] at hz ⊢
    have hcomp : (frobHom (F := F) (K := K)).toRingHom.comp (algebraMap F K) = algebraMap F K := by
      ext a; exact (frobHom (F := F) (K := K)).commutes a
    have hhom := Polynomial.hom_eval₂ p (algebraMap F K) (frobHom (F := F) (K := K)).toRingHom z
    rw [hcomp] at hhom
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (algebraMap F K) ((frobHom (F := F) (K := K)).toRingHom z) p = 0
    rw [← hhom, ← Polynomial.eval_map, hz, map_zero]
  have hffz : (Polynomial.map (algebraMap F K) p).IsRoot (frobHom (F := F) (frobHom (F := F) z)) := by
    rw [Polynomial.IsRoot.def] at hfz ⊢
    have hcomp : (frobHom (F := F) (K := K)).toRingHom.comp (algebraMap F K) = algebraMap F K := by
      ext a; exact (frobHom (F := F) (K := K)).commutes a
    have hhom := Polynomial.hom_eval₂ p (algebraMap F K) (frobHom (F := F) (K := K)).toRingHom (frobHom (F := F) z)
    rw [hcomp] at hhom
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (algebraMap F K) ((frobHom (F := F) (K := K)).toRingHom (frobHom (F := F) z)) p = 0
    rw [← hhom, ← Polynomial.eval_map, hfz, map_zero]
  have hne01 : z ≠ frobHom (F := F) z := by
    intro h; exact hz_notF ((frobHom_fixed_iff (F := F) z).mp h.symm)
  have hne12 : frobHom (F := F) z ≠ frobHom (F := F) (frobHom (F := F) z) :=
    fun h => hne01 (frobHom_injective (F := F) h)
  have hne02 : z ≠ frobHom (F := F) (frobHom (F := F) z) := by
    intro h
    have h' := congrArg (frobHom (F := F) (K := K)) h
    rw [frobHom_three h3] at h'
    exact hne01 h'.symm
  let prod3 : Polynomial K :=
    (X - C z) * (X - C (frobHom (F := F) z)) * (X - C (frobHom (F := F) (frobHom (F := F) z)))
  have hdvd3 : prod3 ∣ Polynomial.map (algebraMap F K) p := by
    have h1 : (X - C z) ∣ Polynomial.map (algebraMap F K) p := Polynomial.dvd_iff_isRoot.mpr hz
    have h2 : (X - C (frobHom (F := F) z)) ∣ Polynomial.map (algebraMap F K) p := Polynomial.dvd_iff_isRoot.mpr hfz
    have h3' : (X - C (frobHom (F := F) (frobHom (F := F) z))) ∣ Polynomial.map (algebraMap F K) p :=
      Polynomial.dvd_iff_isRoot.mpr hffz
    have hc12 : IsCoprime (X - C z) (X - C (frobHom (F := F) z)) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne01))
    have h12 : (X - C z) * (X - C (frobHom (F := F) z)) ∣ Polynomial.map (algebraMap F K) p :=
      hc12.mul_dvd h1 h2
    have hc13 : IsCoprime (X - C z) (X - C (frobHom (F := F) (frobHom (F := F) z))) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne02))
    have hc23 : IsCoprime (X - C (frobHom (F := F) z)) (X - C (frobHom (F := F) (frobHom (F := F) z))) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne12))
    exact (hc13.mul_left hc23).mul_dvd h12 h3'
  have hprod3_monic : prod3.Monic :=
    ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul (Polynomial.monic_X_sub_C _)
  have hprod3_deg : prod3.natDegree = 3 := by
    simp only [prod3]
    rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).ne_zero
        (Polynomial.monic_X_sub_C _).ne_zero,
        Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero (Polynomial.monic_X_sub_C _).ne_zero]
    simp
  have hmap_monic : (Polynomial.map (algebraMap F K) p).Monic := hp_monic.map _
  have hmap_deg : (Polynomial.map (algebraMap F K) p).natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hp_deg]
  rcases hdvd3 with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hmap_monic.ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have := Polynomial.natDegree_mul hprod3_monic.ne_zero hq_ne
    rw [← hq, hmap_deg, hprod3_deg] at this
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [hmap_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod3_monic.leadingCoeff, one_mul] at this
    exact this.symm
  have hq_eq : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have : q.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hq_deg] using hq_lc
    simp [this]
  rw [hq_eq, mul_one] at hq
  exact ⟨z, hz_notF, hq⟩

lemma quad_irred_no_root_in_K (h3 : Module.finrank F K = 3) (Q : Polynomial F)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = 2)
    (hno : ∀ r : F, Q.eval r ≠ 0) (z : K) :
    Polynomial.aeval z Q ≠ 0 := by
  intro hz
  have hirr : Irreducible Q := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [hQ_deg]; decide
    · intro r hr; exact hno r hr
  have hmin : minpoly F z = Q := (minpoly.eq_of_irreducible_of_monic hirr hz hQ_monic).symm
  have hint : IsIntegral F z := ⟨Q, hQ_monic, hz⟩
  have hdim : Module.finrank F (IntermediateField.adjoin F ({z} : Set K)) = 2 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, hQ_deg]
  have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F ({z} : Set K)) K
  rw [hdim, h3] at hmul
  omega

lemma expand_prod3 {R : Type*} [CommRing R] (a b c : R) :
    (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + b * c + c * a) * X - C (a * b * c) := by
  simp only [map_add, map_mul]
  ring

lemma poly_of_elem (h3 : Module.finrank F K = 3) (z : K) :
    Polynomial.map (algebraMap F K)
      (X ^ 3 - C (trK h3 z) * X ^ 2 + C (s2K h3 z) * X - C (nmK h3 z)) =
    (X - C z) * (X - C (frobHom (F := F) z)) * (X - C (frobHom (F := F) (frobHom (F := F) z))) := by
  rw [expand_prod3]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, algebraMap_trK, algebraMap_s2K, algebraMap_nmK]

private lemma pair_multiset_eq {α : Type*} {a b u v : α}
    (h : ({a, b} : Multiset α) = {u, v}) : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have ha : a ∈ ({u, v} : Multiset α) := by rw [← h]; simp
  rcases (by simpa using ha : a = u ∨ a = v) with rfl | rfl
  · left
    exact ⟨rfl, by simpa using (Multiset.cons_inj_right a).mp h⟩
  · right
    rw [Multiset.pair_comm u a] at h
    exact ⟨rfl, by simpa using (Multiset.cons_inj_right a).mp h⟩

private lemma multiset_count_triple {α : Type*} [DecidableEq α] (a b c u : α) :
    Multiset.count u ({a, b, c} : Multiset α) =
      (if u = a then 1 else 0) + (if u = b then 1 else 0) + (if u = c then 1 else 0) := by
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  omega

private lemma triple_multiset_card_one {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    (Finset.univ.filter fun r : α × α × α =>
        ({r.1, r.2.1, r.2.2} : Multiset α) = {x, x, x}).card = 1 := by
  have hset : (Finset.univ.filter fun r : α × α × α =>
      ({r.1, r.2.1, r.2.2} : Multiset α) = {x, x, x}) = {(x, x, x)} := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have ha : a ∈ ({x, x, x} : Multiset α) := by rw [← h]; simp
      have hb : b ∈ ({x, x, x} : Multiset α) := by rw [← h]; simp
      have hc : c ∈ ({x, x, x} : Multiset α) := by rw [← h]; simp
      simp at ha hb hc
      exact ⟨ha, hb, hc⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  rw [hset, Finset.card_singleton]

private lemma triple_multiset_card_three {α : Type*} [Fintype α] [DecidableEq α]
    {x z : α} (hne : x ≠ z) :
    (Finset.univ.filter fun r : α × α × α =>
        ({r.1, r.2.1, r.2.2} : Multiset α) = {x, x, z}).card = 3 := by
  have hset : (Finset.univ.filter fun r : α × α × α =>
      ({r.1, r.2.1, r.2.2} : Multiset α) = {x, x, z}) =
      {(x, x, z), (x, z, x), (z, x, x)} := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have ha : a ∈ ({x, x, z} : Multiset α) := by rw [← h]; simp
      rcases (by simpa using ha : a = x ∨ a = z) with rfl | rfl
      · have hbc : ({b, c} : Multiset α) = {a, z} := (Multiset.cons_inj_right a).mp h
        rcases pair_multiset_eq hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · have hperm : ({x, x, a} : Multiset α) = {a, x, x} := by
          ext u; simp only [multiset_count_triple]; ring
        have hbc : ({b, c} : Multiset α) = {x, x} := (Multiset.cons_inj_right a).mp (h.trans hperm)
        rcases pair_multiset_eq hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
      · rw [ha, hb, hc]
      · rw [ha, hb, hc]; ext u; simp only [multiset_count_triple]; ring
      · rw [ha, hb, hc]; ext u; simp only [multiset_count_triple]; ring
  rw [hset]
  simp [hne, hne.symm]

private lemma triple_multiset_card_six {α : Type*} [Fintype α] [DecidableEq α]
    {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (Finset.univ.filter fun r : α × α × α =>
        ({r.1, r.2.1, r.2.2} : Multiset α) = {x, y, z}).card = 6 := by
  have hset : (Finset.univ.filter fun r : α × α × α =>
      ({r.1, r.2.1, r.2.2} : Multiset α) = {x, y, z}) =
      {(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have ha : a ∈ ({x, y, z} : Multiset α) := by rw [← h]; simp
      rcases (by simpa using ha : a = x ∨ a = y ∨ a = z) with rfl | rfl | rfl
      · rcases pair_multiset_eq ((Multiset.cons_inj_right a).mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · have hperm : ({x, a, z} : Multiset α) = {a, x, z} := by
          ext u; simp only [multiset_count_triple]; ring
        rcases pair_multiset_eq ((Multiset.cons_inj_right a).mp (h.trans hperm)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      · have hperm : ({x, y, a} : Multiset α) = {a, x, y} := by
          ext u; simp only [multiset_count_triple]; ring
        rcases pair_multiset_eq ((Multiset.cons_inj_right a).mp (h.trans hperm)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
              ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
      · rw [ha, hb, hc]
      · rw [ha, hb, hc]; ext u; simp only [multiset_count_triple]; ring
      · rw [ha, hb, hc]; ext u; simp only [multiset_count_triple]; ring
      · rw [ha, hb, hc]; ext u; simp only [multiset_count_triple]; ring
      · rw [ha, hb, hc]; ext u; simp only [multiset_count_triple]; ring
      · rw [ha, hb, hc]; ext u; simp only [multiset_count_triple]; ring
  rw [hset]
  simp [hxy, hyz, hxz, hxy.symm, hyz.symm, hxz.symm]

lemma cubic_pointwise_identity [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K]
    (h3 : Module.finrank F K = 3) (p : Polynomial F)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = 3) :
    (Finset.univ.filter fun z : K =>
        Polynomial.aeval z p = 0 ∧ z ∉ Set.range (algebraMap F K)).card +
      (if ∃ r : F, p = (X - C r) ^ 3 then 1 else 0) +
      3 * (Finset.univ.filter fun r : F => p.eval r = 0).card =
    (Finset.univ.filter fun r : F × F × F =>
        (X - C r.1) * (X - C r.2.1) * (X - C r.2.2) = p).card + 3 := by
  classical
  by_cases hroot1 : ∃ r₁ : F, p.eval r₁ = 0
  · obtain ⟨r₁, hr₁⟩ := hroot1
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
    have hQ_monic : Q.Monic := by
      have h1 := congrArg Polynomial.leadingCoeff hQ
      rw [hp_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
          (Polynomial.monic_X_sub_C r₁).leadingCoeff, one_mul] at h1
      exact h1.symm
    have hQ_deg : Q.natDegree = 2 := by
      have := Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r₁).ne_zero hQ_monic.ne_zero
      rw [← hQ, hp_deg, Polynomial.natDegree_X_sub_C] at this
      omega
    by_cases hroot2 : ∃ r₂ : F, Q.eval r₂ = 0
    · obtain ⟨r₂, hr₂⟩ := hroot2
      obtain ⟨L, hL⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂
      have hL_monic : L.Monic := by
        have h1 := congrArg Polynomial.leadingCoeff hL
        rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
            (Polynomial.monic_X_sub_C r₂).leadingCoeff, one_mul] at h1
        exact h1.symm
      have hL_deg : L.natDegree = 1 := by
        have := Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r₂).ne_zero hL_monic.ne_zero
        rw [← hL, hQ_deg, Polynomial.natDegree_X_sub_C] at this
        omega
      let r₃ : F := -L.coeff 0
      have hL_eq : L = X - C r₃ := by
        ext n
        rcases n with _ | _ | n
        · simp [r₃]
        · have : L.coeff 1 = 1 := by simpa [Polynomial.leadingCoeff, hL_deg] using hL_monic.leadingCoeff
          simp [this]
        · have hgt : L.natDegree < n + 2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          simp [Polynomial.coeff_X, Polynomial.coeff_C]
      have hp_eq : p = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
        rw [hQ, hL, hL_eq]; ring
      have hu : (Finset.univ.filter fun z : K =>
          Polynomial.aeval z p = 0 ∧ z ∉ Set.range (algebraMap F K)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z _ ⟨hz, hz_not⟩
        rw [hp_eq] at hz
        simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero] at hz
        rcases hz with (h | h) | h
        · exact hz_not ⟨r₁, h.symm⟩
        · exact hz_not ⟨r₂, h.symm⟩
        · exact hz_not ⟨r₃, h.symm⟩
      have hd_set : (Finset.univ.filter fun r : F => p.eval r = 0) = {r₁, r₂, r₃} := by
        ext r
        simp [hp_eq, sub_eq_zero, or_assoc]
      have hroots_p : p.roots = {r₁, r₂, r₃} := by
        rw [hp_eq, Polynomial.roots_mul (((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).mul (Polynomial.monic_X_sub_C r₃)).ne_zero,
            Polynomial.roots_mul ((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).ne_zero]
        simp [Polynomial.roots_X_sub_C]
      have htriple_iff : ∀ a b c : F,
          (X - C a) * (X - C b) * (X - C c) = p ↔
            ({a, b, c} : Multiset F) = {r₁, r₂, r₃} := by
        intro a b c
        constructor
        · intro heq
          have hr := congrArg Polynomial.roots heq
          rw [hroots_p,
              Polynomial.roots_mul (((Polynomial.monic_X_sub_C a).mul (Polynomial.monic_X_sub_C b)).mul (Polynomial.monic_X_sub_C c)).ne_zero,
              Polynomial.roots_mul ((Polynomial.monic_X_sub_C a).mul (Polynomial.monic_X_sub_C b)).ne_zero] at hr
          have h1 : (X - C a).roots + (X - C b).roots + (X - C c).roots = ({a, b, c} : Multiset F) := by
            simp [Polynomial.roots_X_sub_C]
          rw [← h1]; exact hr
        · intro hms
          have h1 := congrArg (fun m : Multiset F => (m.map (fun x => X - C x)).prod) hms
          simpa [hp_eq, mul_assoc, mul_comm, mul_left_comm] using h1
      have hcube_iff : (∃ r : F, p = (X - C r) ^ 3) ↔ (r₁ = r₂ ∧ r₂ = r₃) := by
        constructor
        · rintro ⟨r, hr⟩
          have h1 : (X - C r) * (X - C r) * (X - C r) = p := by rw [hr]; ring
          have hms := (htriple_iff r r r).mp h1
          have hm1 : r₁ ∈ ({r, r, r} : Multiset F) := by rw [hms]; simp
          have hm2 : r₂ ∈ ({r, r, r} : Multiset F) := by rw [hms]; simp
          have hm3 : r₃ ∈ ({r, r, r} : Multiset F) := by rw [hms]; simp
          simp at hm1 hm2 hm3
          exact ⟨hm1.trans hm2.symm, hm2.trans hm3.symm⟩
        · rintro ⟨h12, h23⟩
          exact ⟨r₁, by rw [hp_eq, h12, h23]; ring⟩
      have ho_eq : (Finset.univ.filter fun r : F × F × F =>
          (X - C r.1) * (X - C r.2.1) * (X - C r.2.2) = p).card =
          (Finset.univ.filter fun r : F × F × F =>
          ({r.1, r.2.1, r.2.2} : Multiset F) = {r₁, r₂, r₃}).card := by
        congr 1; ext ⟨a, b, c⟩; simp [htriple_iff]
      rw [hu, hd_set, ho_eq]
      by_cases h12 : r₁ = r₂
      · by_cases h23 : r₂ = r₃
        · have he : (if ∃ r : F, p = (X - C r) ^ 3 then 1 else 0) = 1 :=
            if_pos (hcube_iff.mpr ⟨h12, h23⟩)
          rw [he, h12, h23, triple_multiset_card_one r₃]; simp
        · have he : (if ∃ r : F, p = (X - C r) ^ 3 then 1 else 0) = 0 :=
            if_neg (by rw [hcube_iff]; tauto)
          rw [he, h12, triple_multiset_card_three h23]; simp [h23]
      · by_cases h23 : r₂ = r₃
        · have he : (if ∃ r : F, p = (X - C r) ^ 3 then 1 else 0) = 0 :=
            if_neg (by rw [hcube_iff]; tauto)
          have hms_eq : ({r₁, r₂, r₃} : Multiset F) = {r₂, r₃, r₁} := by
            ext u; simp only [multiset_count_triple]; ring
          rw [he, hms_eq, h23, triple_multiset_card_three (by intro h; exact h12 (h.symm.trans h23.symm))]
          have h13' : r₁ ≠ r₃ := by rw [← h23]; exact h12
          simp [h13']
        · by_cases h13 : r₁ = r₃
          · have he : (if ∃ r : F, p = (X - C r) ^ 3 then 1 else 0) = 0 :=
              if_neg (by rw [hcube_iff]; tauto)
            have hms_eq : ({r₁, r₂, r₃} : Multiset F) = {r₁, r₃, r₂} := by
              ext u; simp only [multiset_count_triple]; ring
            rw [he, hms_eq, h13, triple_multiset_card_three (by intro h; exact h12 (h13.trans h))]
            have h32 : r₃ ≠ r₂ := by rw [← h13]; exact h12
            simp [h32, h32.symm]
          · have he : (if ∃ r : F, p = (X - C r) ^ 3 then 1 else 0) = 0 :=
              if_neg (by rw [hcube_iff]; tauto)
            rw [he, triple_multiset_card_six h12 h23 h13]
            simp [h12, h23, h13]
    · push_neg at hroot2
      have hu : (Finset.univ.filter fun z : K =>
          Polynomial.aeval z p = 0 ∧ z ∉ Set.range (algebraMap F K)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z _ ⟨hz, hz_not⟩
        rw [hQ, map_mul, mul_eq_zero] at hz
        rcases hz with h1 | h2
        · simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at h1
          exact hz_not ⟨r₁, h1.symm⟩
        · exact quad_irred_no_root_in_K h3 Q hQ_monic hQ_deg hroot2 z h2
      have he : (if ∃ r : F, p = (X - C r) ^ 3 then 1 else 0) = 0 := by
        refine if_neg ?_
        rintro ⟨r, hr⟩
        have hr1 : r = r₁ := by
          have := congrArg (Polynomial.eval r₁) hr
          rw [hr₁] at this
          have h0 : (r₁ - r) ^ 3 = 0 := by simpa using this.symm
          exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)).symm
        subst hr1
        have hmul : (X - C r) * Q = (X - C r) * (X - C r) ^ 2 := by
          rw [← hQ, hr]; ring
        have hQeq : Q = (X - C r) ^ 2 :=
          mul_left_cancel₀ (Polynomial.monic_X_sub_C r).ne_zero hmul
        exact hroot2 r (by simp [hQeq])
      have hd : (Finset.univ.filter fun r : F => p.eval r = 0) = {r₁} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [hQ, Polynomial.eval_mul, mul_eq_zero, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, sub_eq_zero]
        exact ⟨fun h => h.resolve_right (hroot2 r), fun h => Or.inl h⟩
      have ho : (Finset.univ.filter fun r : F × F × F =>
          (X - C r.1) * (X - C r.2.1) * (X - C r.2.2) = p).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨a, b, c⟩ _ heq
        have hr_eval : ∀ x ∈ ({a, b, c} : Finset F), p.eval x = 0 := by
          intro x hx; rw [← heq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp
        have hxa : a = r₁ := by
          have : a ∈ ({r₁} : Finset F) := by rw [← hd]; simp [hr_eval a (by simp)]
          simpa using this
        have hxb : b = r₁ := by
          have : b ∈ ({r₁} : Finset F) := by rw [← hd]; simp [hr_eval b (by simp)]
          simpa using this
        have hxc : c = r₁ := by
          have : c ∈ ({r₁} : Finset F) := by rw [← hd]; simp [hr_eval c (by simp)]
          simpa using this
        have hmul : (X - C r₁) * Q = (X - C r₁) * ((X - C r₁) * (X - C r₁)) := by
          rw [← hQ, ← heq, hxa, hxb, hxc]; ring
        have hQeq : Q = (X - C r₁) * (X - C r₁) :=
          mul_left_cancel₀ (Polynomial.monic_X_sub_C r₁).ne_zero hmul
        exact hroot2 r₁ (by simp [hQeq])
      rw [hu, he, hd, ho]; simp
  · push_neg at hroot1
    obtain ⟨z, hz_not, hsplit⟩ := cubic_irred_splits_in_K h3 p hp_monic hp_deg hroot1
    have hd : (Finset.univ.filter fun r : F => p.eval r = 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _; exact hroot1 r
    have he : (if ∃ r : F, p = (X - C r) ^ 3 then 1 else 0) = 0 := by
      refine if_neg ?_
      rintro ⟨r, hr⟩
      exact hroot1 r (by simp [hr])
    have ho : (Finset.univ.filter fun r : F × F × F =>
        (X - C r.1) * (X - C r.2.1) * (X - C r.2.2) = p).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨a, b, c⟩ _ heq
      exact hroot1 a (by rw [← heq]; simp)
    have hne01 : z ≠ frobHom (F := F) z := by
      intro h; exact hz_not ((frobHom_fixed_iff (F := F) z).mp h.symm)
    have hne12 : frobHom (F := F) z ≠ frobHom (F := F) (frobHom (F := F) z) :=
      fun h => hne01 (frobHom_injective (F := F) h)
    have hne02 : z ≠ frobHom (F := F) (frobHom (F := F) z) := by
      intro h
      have h' := congrArg (frobHom (F := F) (K := K)) h
      rw [frobHom_three h3] at h'
      exact hne01 h'.symm
    have hnot1 : frobHom (F := F) z ∉ Set.range (algebraMap F K) := by
      rintro ⟨a, ha⟩
      have := congrArg (frobHom (F := F) (K := K)) ha
      have h2 := congrArg (frobHom (F := F) (K := K)) this
      rw [frobHom_three h3, (frobHom (F := F) (K := K)).commutes, (frobHom (F := F) (K := K)).commutes] at h2
      exact hz_not ⟨a, h2⟩
    have hnot2 : frobHom (F := F) (frobHom (F := F) z) ∉ Set.range (algebraMap F K) := by
      rintro ⟨a, ha⟩
      have := congrArg (frobHom (F := F) (K := K)) ha
      rw [frobHom_three h3, (frobHom (F := F) (K := K)).commutes] at this
      exact hz_not ⟨a, this⟩
    have hu_set : (Finset.univ.filter fun w : K =>
        Polynomial.aeval w p = 0 ∧ w ∉ Set.range (algebraMap F K)) =
        {z, frobHom (F := F) z, frobHom (F := F) (frobHom (F := F) z)} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [show Polynomial.aeval w p = (Polynomial.map (algebraMap F K) p).eval w by
        rw [Polynomial.aeval_def, Polynomial.eval_map]]
      rw [hsplit]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero]
      constructor
      · rintro ⟨(h | h) | h, _⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl (Or.inl rfl), hz_not⟩
        · exact ⟨Or.inl (Or.inr rfl), hnot1⟩
        · exact ⟨Or.inr rfl, hnot2⟩
    rw [hu_set, hd, he, ho]
    simp [hne01, hne02, hne12]

noncomputable def polyTS (A B t s : F) : Polynomial F :=
  X ^ 3 - C t * X ^ 2 + C s * X + C (A * t + B)

private lemma cubic_std_coeff {R : Type*} [CommRing R] (a b c : R) :
    (X ^ 3 - C a * X ^ 2 + C b * X - C c).coeff 2 = -a ∧
    (X ^ 3 - C a * X ^ 2 + C b * X - C c).coeff 1 = b ∧
    (X ^ 3 - C a * X ^ 2 + C b * X - C c).coeff 0 = -c := by
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  refine ⟨?_, ?_, ?_⟩ <;> simp

lemma polyTS_coeff (A B t s : F) :
    (polyTS A B t s).coeff 3 = 1 ∧
    (polyTS A B t s).coeff 2 = -t ∧
    (polyTS A B t s).coeff 1 = s ∧
    (polyTS A B t s).coeff 0 = A * t + B := by
  simp [polyTS, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]

lemma polyTS_natDegree (A B t s : F) : (polyTS A B t s).natDegree = 3 := by
  apply le_antisymm
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      refine le_trans (Polynomial.natDegree_mul_le) (by simp)
    · refine le_trans (Polynomial.natDegree_mul_le) (by simp)
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [(polyTS_coeff A B t s).1]; exact one_ne_zero

lemma polyTS_monic (A B t s : F) : (polyTS A B t s).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyTS_natDegree]
  exact (polyTS_coeff A B t s).1

lemma card_norm_trace_eq (h3 : Module.finrank F K = 3) (A : F) (hA : A ≠ 0) (B : F) :
    Nat.card {z : K | nmK h3 z + A * trK h3 z + B = 0} =
      Nat.card F ^ 2 - Nat.card F + 1 +
        Nat.card {x : F | A * x ^ 2 + B * x - A ^ 2 = 0} * Nat.card F := by
  haveI := Fintype.ofFinite F
  haveI := finite_of_finrank_three (F := F) (K := K) h3
  haveI := Fintype.ofFinite K
  classical
  let q := Fintype.card F
  have hq : Nat.card F = q := Nat.card_eq_fintype_card
  have hq2 : 2 ≤ q := by rw [← hq]; exact card_F_ge_two (F := F)
  let U : F × F → ℕ := fun p =>
    (Finset.univ.filter fun z : K =>
      Polynomial.aeval z (polyTS A B p.1 p.2) = 0 ∧ z ∉ Set.range (algebraMap F K)).card
  let E : F × F → ℕ := fun p =>
    if ∃ r : F, polyTS A B p.1 p.2 = (X - C r) ^ 3 then 1 else 0
  let D : F × F → ℕ := fun p =>
    (Finset.univ.filter fun r : F => (polyTS A B p.1 p.2).eval r = 0).card
  let O : F × F → ℕ := fun p =>
    (Finset.univ.filter fun r : F × F × F =>
      (X - C r.1) * (X - C r.2.1) * (X - C r.2.2) = polyTS A B p.1 p.2).card
  have hsum_id :
      (∑ p : F × F, U p) + (∑ p : F × F, E p) + 3 * (∑ p : F × F, D p) =
      (∑ p : F × F, O p) + 3 * q ^ 2 := by
    have hpt : ∀ p : F × F, U p + E p + 3 * D p = O p + 3 := fun p =>
      cubic_pointwise_identity h3 (polyTS A B p.1 p.2) (polyTS_monic A B p.1 p.2)
        (polyTS_natDegree A B p.1 p.2)
    have h1 := Finset.sum_congr (s₁ := (Finset.univ : Finset (F × F))) rfl (fun p _ => hpt p)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, smul_eq_mul] at h1
    have hqq : Fintype.card F * Fintype.card F * 3 = 3 * q ^ 2 := by simp only [q]; ring
    rw [hqq] at h1
    exact h1
  have hsum_D : ∑ p : F × F, D p = q ^ 2 := by
    simp only [D, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ r : F,
        (∑ p : F × F, if (polyTS A B p.1 p.2).eval r = 0 then 1 else 0) = q := by
      intro r
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      by_cases hr : r = 0
      · subst hr
        have hfilt : (Finset.univ.filter fun p : F × F => (polyTS A B p.1 p.2).eval 0 = 0) =
            Finset.univ.image (fun s : F => (-B * A⁻¹, s)) := by
          ext ⟨t, s⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
            polyTS, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C]
          constructor
          · intro h
            refine ⟨s, ?_, rfl⟩
            have h' : A * t = -B := by linear_combination h
            have ht : t = -B * A⁻¹ := by
              calc t = A⁻¹ * (A * t) := by rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]
                _ = A⁻¹ * (-B) := by rw [h']
                _ = -B * A⁻¹ := mul_comm _ _
            exact ht.symm
          · rintro ⟨s', rfl, rfl⟩
            have : A * (-B * A⁻¹) = -B := by
              rw [mul_comm (-B) A⁻¹, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
            linear_combination this
        rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_univ]
      · have hfilt : (Finset.univ.filter fun p : F × F => (polyTS A B p.1 p.2).eval r = 0) =
            Finset.univ.image (fun t : F => (t, -(r ^ 3 - t * r ^ 2 + A * t + B) * r⁻¹)) := by
          ext ⟨t, s⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
            polyTS, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C]
          constructor
          · intro h
            refine ⟨t, rfl, ?_⟩
            have h' : s * r = -(r ^ 3 - t * r ^ 2 + A * t + B) := by linear_combination h
            calc -(r ^ 3 - t * r ^ 2 + A * t + B) * r⁻¹
                = (s * r) * r⁻¹ := by rw [h']
              _ = s := by rw [mul_assoc, mul_inv_cancel₀ hr, mul_one]
          · rintro ⟨t', rfl, rfl⟩
            have : -(r ^ 3 - t' * r ^ 2 + A * t' + B) * r⁻¹ * r = -(r ^ 3 - t' * r ^ 2 + A * t' + B) := by
              rw [mul_assoc, inv_mul_cancel₀ hr, mul_one]
            linear_combination this
        rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]
    simp only [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
    rfl
  have hsum_U : ∑ p : F × F, U p =
      (Finset.univ.filter fun z : K =>
        nmK h3 z + A * trK h3 z + B = 0 ∧ z ∉ Set.range (algebraMap F K)).card := by
    simp only [U, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ z : K,
        (∑ p : F × F, if Polynomial.aeval z (polyTS A B p.1 p.2) = 0 ∧ z ∉ Set.range (algebraMap F K)
          then 1 else 0) =
        if nmK h3 z + A * trK h3 z + B = 0 ∧ z ∉ Set.range (algebraMap F K) then 1 else 0 := by
      intro z
      by_cases hz_not : z ∉ Set.range (algebraMap F K)
      · simp only [hz_not, not_false_eq_true, and_true]
        have huniq : ∀ t s : F,
            Polynomial.aeval z (polyTS A B t s) = 0 ↔
              (t = trK h3 z ∧ s = s2K h3 z ∧ nmK h3 z + A * trK h3 z + B = 0) := by
          intro t s
          constructor
          · intro h0
            have hno_root : ∀ r : F, (polyTS A B t s).eval r ≠ 0 := by
              intro r hr
              obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
              have hQ_monic : Q.Monic := by
                have h1 := congrArg Polynomial.leadingCoeff hQ
                rw [(polyTS_monic A B t s).leadingCoeff, Polynomial.leadingCoeff_mul,
                    (Polynomial.monic_X_sub_C r).leadingCoeff, one_mul] at h1
                exact h1.symm
              have hQ_deg : Q.natDegree = 2 := by
                have := Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero hQ_monic.ne_zero
                rw [← hQ, polyTS_natDegree, Polynomial.natDegree_X_sub_C] at this; omega
              rw [hQ, map_mul, mul_eq_zero] at h0
              rcases h0 with h1 | h2
              · simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at h1
                exact hz_not ⟨r, h1.symm⟩
              · by_cases hQroot : ∃ r' : F, Q.eval r' = 0
                · obtain ⟨r', hr'⟩ := hQroot
                  obtain ⟨L, hL⟩ := Polynomial.dvd_iff_isRoot.mpr hr'
                  have hL_monic : L.Monic := by
                    have h1 := congrArg Polynomial.leadingCoeff hL
                    rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
                        (Polynomial.monic_X_sub_C r').leadingCoeff, one_mul] at h1
                    exact h1.symm
                  have hL_deg : L.natDegree = 1 := by
                    have := Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r').ne_zero hL_monic.ne_zero
                    rw [← hL, hQ_deg, Polynomial.natDegree_X_sub_C] at this; omega
                  have hL_eq : L = X - C (-L.coeff 0) := by
                    ext n; rcases n with _ | _ | n
                    · simp
                    · have : L.coeff 1 = 1 := by simpa [Polynomial.leadingCoeff, hL_deg] using hL_monic.leadingCoeff
                      simp [this]
                    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
                      simp [Polynomial.coeff_X, Polynomial.coeff_C]
                  rw [hL, hL_eq, map_mul, mul_eq_zero] at h2
                  rcases h2 with h2a | h2b
                  · simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2a
                    exact hz_not ⟨r', h2a.symm⟩
                  · simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2b
                    exact hz_not ⟨-L.coeff 0, h2b.symm⟩
                · push_neg at hQroot
                  exact quad_irred_no_root_in_K h3 Q hQ_monic hQ_deg hQroot z h2
            obtain ⟨w, _, hsplit⟩ := cubic_irred_splits_in_K h3 (polyTS A B t s)
              (polyTS_monic A B t s) (polyTS_natDegree A B t s) hno_root
            have hz_root : (Polynomial.map (algebraMap F K) (polyTS A B t s)).eval z = 0 := by
              simpa [Polynomial.aeval_def, Polynomial.eval_map] using h0
            rw [hsplit] at hz_root
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              mul_eq_zero, sub_eq_zero] at hz_root
            have hprod_eq : (X - C w) * (X - C (frobHom (F := F) w)) *
                (X - C (frobHom (F := F) (frobHom (F := F) w))) =
                (X - C z) * (X - C (frobHom (F := F) z)) *
                (X - C (frobHom (F := F) (frobHom (F := F) z))) := by
              rcases hz_root with (rfl | rfl) | rfl
              · rfl
              · rw [frobHom_three h3]; ring
              · rw [frobHom_three h3]; ring
            rw [hprod_eq, ← poly_of_elem h3 z] at hsplit
            have hp_eq : polyTS A B t s = X ^ 3 - C (trK h3 z) * X ^ 2 + C (s2K h3 z) * X - C (nmK h3 z) :=
              Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective hsplit
            have hc2 := congrArg (fun q => q.coeff 2) hp_eq
            have hc1 := congrArg (fun q => q.coeff 1) hp_eq
            have hc0 := congrArg (fun q => q.coeff 0) hp_eq
            simp [(polyTS_coeff A B t s).2.1, (polyTS_coeff A B t s).2.2.1,
              (polyTS_coeff A B t s).2.2.2, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
            refine ⟨hc2, hc1, ?_⟩
            rw [hc2] at hc0
            linear_combination hc0
          · rintro ⟨rfl, rfl, hrel⟩
            have hpoly_eq : polyTS A B (trK h3 z) (s2K h3 z) =
                X ^ 3 - C (trK h3 z) * X ^ 2 + C (s2K h3 z) * X - C (nmK h3 z) := by
              have : A * trK h3 z + B = -nmK h3 z := by linear_combination hrel
              simp [polyTS, this, sub_eq_add_neg]
            rw [hpoly_eq, Polynomial.aeval_def, ← Polynomial.eval_map, poly_of_elem h3 z]
            simp
        by_cases hcond : nmK h3 z + A * trK h3 z + B = 0
        · rw [if_pos hcond, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          have hfilt : (Finset.univ.filter fun p : F × F => Polynomial.aeval z (polyTS A B p.1 p.2) = 0) =
              {(trK h3 z, s2K h3 z)} := by
            ext ⟨t, s⟩
            simp [huniq t s, hcond]
          rw [hfilt]; simp
        · rw [if_neg hcond]
          apply Finset.sum_eq_zero
          intro ⟨t, s⟩ _
          rw [if_neg]
          intro h0
          exact hcond ((huniq t s).mp h0).2.2
      · simp only [hz_not, and_false, ↓reduceIte, Finset.sum_const_zero]
    simp only [hinner]
  have hsum_E : ∑ p : F × F, E p =
      (Finset.univ.filter fun z : K =>
        nmK h3 z + A * trK h3 z + B = 0 ∧ z ∈ Set.range (algebraMap F K)).card := by
    have hE_eq : ∀ p : F × F,
        E p = (Finset.univ.filter fun r : F => polyTS A B p.1 p.2 = (X - C r) ^ 3).card := by
      intro p
      simp only [E]
      split_ifs with h
      · obtain ⟨r, hr⟩ := h
        have hfilt : (Finset.univ.filter fun r' : F => polyTS A B p.1 p.2 = (X - C r') ^ 3) = {r} := by
          ext r'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hr'
            have h1 : ((X - C r) ^ 3).eval r' = 0 := by rw [← hr, hr']; simp
            simpa [sub_eq_zero] using h1
          · rintro rfl; exact hr
        rw [hfilt]; simp
      · rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ hr; exact h ⟨r, hr⟩
    simp_rw [hE_eq, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ r : F,
        (∑ p : F × F, if polyTS A B p.1 p.2 = (X - C r) ^ 3 then 1 else 0) =
        if r ^ 3 + 3 * A * r + B = 0 then 1 else 0 := by
      intro r
      have hexp : (X - C r) ^ 3 = X ^ 3 - C (3 * r) * X ^ 2 + C (3 * r ^ 2) * X - C (r ^ 3) := by
        simp only [map_mul, map_ofNat, map_pow]; ring
      have hiff : ∀ t s : F,
          polyTS A B t s = (X - C r) ^ 3 ↔
            (t = 3 * r ∧ s = 3 * r ^ 2 ∧ r ^ 3 + 3 * A * r + B = 0) := by
        intro t s
        constructor
        · intro heq
          rw [hexp] at heq
          have hc2 := congrArg (fun q => q.coeff 2) heq
          have hc1 := congrArg (fun q => q.coeff 1) heq
          have hc0 := congrArg (fun q => q.coeff 0) heq
          rw [(polyTS_coeff A B t s).2.1, (cubic_std_coeff (3 * r) (3 * r ^ 2) (r ^ 3)).1] at hc2
          rw [(polyTS_coeff A B t s).2.2.1, (cubic_std_coeff (3 * r) (3 * r ^ 2) (r ^ 3)).2.1] at hc1
          rw [(polyTS_coeff A B t s).2.2.2, (cubic_std_coeff (3 * r) (3 * r ^ 2) (r ^ 3)).2.2] at hc0
          have ht : t = 3 * r := neg_inj.mp hc2
          refine ⟨ht, hc1, ?_⟩
          rw [ht] at hc0
          linear_combination hc0
        · rintro ⟨rfl, rfl, hrel⟩
          rw [hexp]
          have : A * (3 * r) + B = -(r ^ 3) := by linear_combination hrel
          simp [polyTS, this, sub_eq_add_neg]
      by_cases hcond : r ^ 3 + 3 * A * r + B = 0
      · rw [if_pos hcond, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        have hfilt : (Finset.univ.filter fun p : F × F => polyTS A B p.1 p.2 = (X - C r) ^ 3) =
            {(3 * r, 3 * r ^ 2)} := by
          ext ⟨t, s⟩; simp [hiff t s, hcond]
        rw [hfilt]; simp
      · rw [if_neg hcond]
        apply Finset.sum_eq_zero
        intro ⟨t, s⟩ _
        rw [if_neg]; intro h0; exact hcond ((hiff t s).mp h0).2.2
    simp_rw [hinner]
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have himg : (Finset.univ.filter fun z : K =>
        nmK h3 z + A * trK h3 z + B = 0 ∧ z ∈ Set.range (algebraMap F K)) =
        (Finset.univ.filter fun r : F => r ^ 3 + 3 * A * r + B = 0).image (algebraMap F K) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hz, r, rfl⟩
        refine ⟨r, ?_, rfl⟩
        rw [nmK_algebraMap, trK_algebraMap] at hz
        linear_combination hz
      · rintro ⟨r, hr, rfl⟩
        refine ⟨?_, r, rfl⟩
        rw [nmK_algebraMap, trK_algebraMap]
        linear_combination hr
    rw [himg, Finset.card_image_of_injective _ (algebraMap F K).injective]
  have hsum_UE : (∑ p : F × F, U p) + (∑ p : F × F, E p) =
      (Finset.univ.filter fun z : K => nmK h3 z + A * trK h3 z + B = 0).card := by
    rw [hsum_U, hsum_E, ← Finset.card_union_of_disjoint]
    · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_filter]; intro z _ h1 h2; exact h1.2 h2.2
  have hsum_O : ∑ p : F × F, O p =
      (Finset.univ.filter fun r : F × F × F =>
        r.1 * r.2.1 * r.2.2 + A * (r.1 + r.2.1 + r.2.2) + B = 0).card := by
    simp only [O, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ r : F × F × F,
        (∑ p : F × F, if (X - C r.1) * (X - C r.2.1) * (X - C r.2.2) = polyTS A B p.1 p.2 then 1 else 0) =
        if r.1 * r.2.1 * r.2.2 + A * (r.1 + r.2.1 + r.2.2) + B = 0 then 1 else 0 := by
      intro ⟨a, b, c⟩
      have hiff : ∀ t s : F,
          (X - C a) * (X - C b) * (X - C c) = polyTS A B t s ↔
            (t = a + b + c ∧ s = a * b + b * c + c * a ∧ a * b * c + A * (a + b + c) + B = 0) := by
        intro t s
        constructor
        · intro heq
          rw [expand_prod3] at heq
          have hc2 := congrArg (fun q => q.coeff 2) heq
          have hc1 := congrArg (fun q => q.coeff 1) heq
          have hc0 := congrArg (fun q => q.coeff 0) heq
          rw [(cubic_std_coeff (a + b + c) (a * b + b * c + c * a) (a * b * c)).1, (polyTS_coeff A B t s).2.1] at hc2
          rw [(cubic_std_coeff (a + b + c) (a * b + b * c + c * a) (a * b * c)).2.1, (polyTS_coeff A B t s).2.2.1] at hc1
          rw [(cubic_std_coeff (a + b + c) (a * b + b * c + c * a) (a * b * c)).2.2, (polyTS_coeff A B t s).2.2.2] at hc0
          have ht : t = a + b + c := (neg_inj.mp hc2).symm
          refine ⟨ht, hc1.symm, ?_⟩
          rw [ht] at hc0
          linear_combination -hc0
        · rintro ⟨rfl, rfl, hrel⟩
          rw [expand_prod3]
          have : A * (a + b + c) + B = -(a * b * c) := by linear_combination hrel
          simp [polyTS, this, sub_eq_add_neg]
      by_cases hcond : a * b * c + A * (a + b + c) + B = 0
      · rw [if_pos hcond, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        have hfilt : (Finset.univ.filter fun p : F × F =>
            (X - C a) * (X - C b) * (X - C c) = polyTS A B p.1 p.2) =
            {(a + b + c, a * b + b * c + c * a)} := by
          ext ⟨t, s⟩; simp [hiff t s, hcond]
        rw [hfilt]; simp
      · rw [if_neg hcond]
        apply Finset.sum_eq_zero
        intro ⟨t, s⟩ _
        rw [if_neg]; intro h0; exact hcond ((hiff t s).mp h0).2.2
    simp_rw [hinner]
  have hcount_triples :
      (Finset.univ.filter fun r : F × F × F =>
        r.1 * r.2.1 * r.2.2 + A * (r.1 + r.2.1 + r.2.2) + B = 0).card =
      q ^ 2 - q + 1 + (Finset.univ.filter fun x : F => A * x ^ 2 + B * x - A ^ 2 = 0).card * q := by
    let S_all := Finset.univ.filter fun r : F × F × F =>
      r.1 * r.2.1 * r.2.2 + A * (r.1 + r.2.1 + r.2.2) + B = 0
    let S_ne := S_all.filter fun r => r.1 * r.2.1 + A ≠ 0
    let S_eq := S_all.filter fun r => r.1 * r.2.1 + A = 0
    have hsplit : S_all.card = S_ne.card + S_eq.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext r; simp only [S_ne, S_eq, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_filter]; intro r _ h1 h2; exact h1 h2
    have hS_ne : S_ne.card = q ^ 2 - q + 1 := by
      let pairs_ne := Finset.univ.filter fun p : F × F => p.1 * p.2 + A ≠ 0
      let pairs_eq := Finset.univ.filter fun p : F × F => p.1 * p.2 + A = 0
      have hpairs_eq : pairs_eq.card = q - 1 := by
        have himg : pairs_eq = (Finset.univ.filter fun x : F => x ≠ 0).image (fun x => (x, -A * x⁻¹)) := by
          ext ⟨a, b⟩
          simp only [pairs_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          constructor
          · intro hab
            have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul, zero_add] at hab; exact hA hab
            refine ⟨a, ha0, rfl, ?_⟩
            have : a * b = -A := by linear_combination hab
            calc -A * a⁻¹ = (a * b) * a⁻¹ := by rw [this]
              _ = b := by rw [mul_comm a b, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
          · rintro ⟨a, ha0, rfl, rfl⟩
            have : a * (-A * a⁻¹) = -A := by
              rw [mul_comm (-A) a⁻¹, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
            linear_combination this
        rw [himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        have h1 : (Finset.univ.filter fun x : F => x ≠ 0) = Finset.univ.erase 0 := by
          ext x; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      have hpairs_sum : pairs_eq.card + pairs_ne.card = q ^ 2 := by
        rw [← Finset.card_union_of_disjoint]
        · have hunion : pairs_eq ∪ pairs_ne = Finset.univ := by
            ext p; simp only [pairs_eq, pairs_ne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [hunion, Finset.card_univ, Fintype.card_prod, sq]
        · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h2 h1
      have hq_sq : q ≤ q ^ 2 := by nlinarith
      have hpairs_ne : pairs_ne.card = q ^ 2 - q + 1 := by omega
      have hS_ne_img : S_ne = pairs_ne.image (fun p =>
          (p.1, p.2, -(A * (p.1 + p.2) + B) * (p.1 * p.2 + A)⁻¹)) := by
        ext ⟨a, b, c⟩
        simp only [S_ne, S_all, pairs_ne, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨h0, hne⟩
          refine ⟨(a, b), hne, rfl, rfl, ?_⟩
          have hc : c * (a * b + A) = -(A * (a + b) + B) := by linear_combination h0
          calc -(A * (a + b) + B) * (a * b + A)⁻¹
              = (c * (a * b + A)) * (a * b + A)⁻¹ := by rw [hc]
            _ = c := by rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
        · rintro ⟨⟨a', b'⟩, hne, rfl, rfl, rfl⟩
          refine ⟨?_, hne⟩
          have h1 : -(A * (a' + b') + B) * (a' * b' + A)⁻¹ * (a' * b' + A) = -(A * (a' + b') + B) := by
            rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
          linear_combination h1
      rw [hS_ne_img, Finset.card_image_of_injective _ (fun p₁ p₂ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1), hpairs_ne]
    have hS_eq : S_eq.card =
        (Finset.univ.filter fun x : F => A * x ^ 2 + B * x - A ^ 2 = 0).card * q := by
      let R := Finset.univ.filter fun x : F => A * x ^ 2 + B * x - A ^ 2 = 0
      have hS_eq_img : S_eq = (R ×ˢ (Finset.univ : Finset F)).image (fun p => (p.1, -A * p.1⁻¹, p.2)) := by
        ext ⟨a, b, c⟩
        simp only [S_eq, S_all, R, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨h0, heq⟩
          have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul, zero_add] at heq; exact hA heq
          have hb : b = -A * a⁻¹ := by
            have : a * b = -A := by linear_combination heq
            calc b = b * (a * a⁻¹) := by rw [mul_inv_cancel₀ ha0, mul_one]
              _ = (a * b) * a⁻¹ := by ring
              _ = -A * a⁻¹ := by rw [this]
          refine ⟨(a, c), ⟨?_, trivial⟩, rfl, hb.symm, rfl⟩
          have hlin : A * (a + b) + B = 0 := by linear_combination h0 - c * heq
          rw [hb] at hlin
          have hmul := congrArg (· * a) hlin
          simp only [zero_mul] at hmul
          have hinv : -A * a⁻¹ * a = -A := by rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
          linear_combination hmul - A * hinv
        · rintro ⟨⟨a', c'⟩, ⟨ha', _⟩, rfl, rfl, rfl⟩
          have ha0 : a' ≠ 0 := by
            intro h; rw [h] at ha'; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, mul_zero, add_zero, zero_sub, neg_eq_zero, sq_eq_zero_iff] at ha'
            exact hA ha'
          have heq : a' * (-A * a'⁻¹) + A = 0 := by
            have : a' * (-A * a'⁻¹) = -A := by
              rw [mul_comm (-A) a'⁻¹, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
            linear_combination this
          refine ⟨?_, heq⟩
          have hlin : A * (a' + -A * a'⁻¹) + B = 0 := by
            apply mul_right_cancel₀ ha0
            simp only [zero_mul]
            have hinv : -A * a'⁻¹ * a' = -A := by rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
            linear_combination ha' + A * hinv
          linear_combination c' * heq + hlin
      rw [hS_eq_img, Finset.card_image_of_injective _ (fun p₁ p₂ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2),
        Finset.card_product, Finset.card_univ]
    rw [hsplit, hS_ne, hS_eq]
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  have hL : ({z : K | nmK h3 z + A * trK h3 z + B = 0}).toFinset =
      Finset.univ.filter (fun z : K => nmK h3 z + A * trK h3 z + B = 0) := by
    ext z; simp
  have hR : Nat.card {x : F | A * x ^ 2 + B * x - A ^ 2 = 0} =
      (Finset.univ.filter fun x : F => A * x ^ 2 + B * x - A ^ 2 = 0).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    congr 1; ext x; simp
  rw [hL, hR, hq]
  linarith [hsum_id, hsum_D, hsum_UE, hsum_O, hcount_triples]

lemma card_quad_roots_le_two (A : F) (hA : A ≠ 0) (B : F) :
    Nat.card {x : F | A * x ^ 2 + B * x - A ^ 2 = 0} ≤ 2 := by
  haveI := Fintype.ofFinite F
  classical
  let poly : Polynomial F := C A * X ^ 2 + C B * X - C (A ^ 2)
  have hpoly_deg : poly.natDegree = 2 := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le (by simp)
      · refine le_trans Polynomial.natDegree_mul_le (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      simpa using hA
  have hpoly_ne : poly ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hpoly_deg; omega
  have hsub : ({x : F | A * x ^ 2 + B * x - A ^ 2 = 0}).toFinset ⊆ poly.roots.toFinset := by
    intro x hx
    rw [Set.mem_toFinset] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
    simpa [poly] using hx
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  calc ({x : F | A * x ^ 2 + B * x - A ^ 2 = 0}).toFinset.card
      ≤ poly.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ poly.roots.card := Multiset.toFinset_card_le _
    _ ≤ poly.natDegree := Polynomial.card_roots' _
    _ = 2 := hpoly_deg

lemma card_quad_roots_eq_one_iff (A : F) (hA : A ≠ 0) (δ : F) :
    Nat.card {x : F | A * x ^ 2 + (A * δ) * x - A ^ 2 = 0} = 1 ↔
      ∃ s : F, s ^ 2 = -A ∧ δ = -2 * s := by
  haveI := Fintype.ofFinite F
  classical
  have hset : {x : F | A * x ^ 2 + (A * δ) * x - A ^ 2 = 0} = {x : F | x ^ 2 + δ * x - A = 0} := by
    ext x
    simp only [Set.mem_setOf_eq]
    have hfac : A * x ^ 2 + A * δ * x - A ^ 2 = A * (x ^ 2 + δ * x - A) := by ring
    rw [hfac, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hA, fun h => Or.inr h⟩
  rw [hset]
  constructor
  · intro hcard
    have hpos : 0 < Nat.card {x : F | x ^ 2 + δ * x - A = 0} := by omega
    obtain ⟨⟨r, hr⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    have hsub : Set.Subsingleton {x : F | x ^ 2 + δ * x - A = 0} := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card'] at hcard
      obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcard
      intro a ha b hb
      have ha' : a ∈ ({x₀} : Finset F) := by rw [← hx₀, Set.mem_toFinset]; exact ha
      have hb' : b ∈ ({x₀} : Finset F) := by rw [← hx₀, Set.mem_toFinset]; exact hb
      simp only [Finset.mem_singleton] at ha' hb'
      exact ha'.trans hb'.symm
    have hr' : (-δ - r) ^ 2 + δ * (-δ - r) - A = 0 := by
      have hr0 : r ^ 2 + δ * r - A = 0 := hr
      linear_combination hr0
    have heq : -δ - r = r := hsub hr' hr
    refine ⟨r, ?_, ?_⟩
    · have hr0 : r ^ 2 + δ * r - A = 0 := hr
      linear_combination -hr0 - r * heq
    · linear_combination -heq
  · rintro ⟨s, hs, rfl⟩
    have heq : {x : F | x ^ 2 + -2 * s * x - A = 0} = {s} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      have hsq : x ^ 2 + -2 * s * x - A = (x - s) ^ 2 := by linear_combination -hs
      rw [hsq, sq_eq_zero_iff, sub_eq_zero]
    rw [heq, Nat.card_coe_set_eq, Set.ncard_singleton]

end FiniteCubic

section Irreducibility

open MvPolynomial

private lemma not_dvd_X_pow_of_deg_pos {E : Type} [Field E] {n : ℕ}
    (r : MvPolynomial (Fin n) E) (i : Fin n) (k : ℕ)
    (hdvd : r ∣ (MvPolynomial.X i) ^ k) (j : Fin n) (hj : j ≠ i) :
    MvPolynomial.degreeOf j r = 0 := by
  have hne : (MvPolynomial.X i : MvPolynomial (Fin n) E) ^ k ≠ 0 :=
    pow_ne_zero k (MvPolynomial.X_ne_zero i)
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at hdvd; exact hne hdvd
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hne hq
  have hdeg : MvPolynomial.degreeOf j ((MvPolynomial.X i : MvPolynomial (Fin n) E) ^ k) = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro m hm
    have hX : (MvPolynomial.X i : MvPolynomial (Fin n) E) ^ k = MvPolynomial.monomial (Finsupp.single i k) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    rw [hX] at hm
    have hm_eq := MvPolynomial.support_monomial_subset hm
    rw [Finset.mem_singleton] at hm_eq
    subst hm_eq
    simp [Finsupp.single_eq_of_ne hj]
  have hadd : MvPolynomial.degreeOf j (r * q) = MvPolynomial.degreeOf j r + MvPolynomial.degreeOf j q :=
    MvPolynomial.degreeOf_mul_eq hr_ne hq_ne
  rw [← hq, hdeg] at hadd
  omega

private lemma isUnit_of_degreeOf_all_zero {E : Type} [Field E] {n : ℕ}
    (r : MvPolynomial (Fin n) E) (hr : r ≠ 0) (h0 : ∀ i : Fin n, MvPolynomial.degreeOf i r = 0) :
    IsUnit r := by
  have htd : r.totalDegree = 0 := by
    rw [MvPolynomial.totalDegree]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro m hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hz : ∑ i : Fin n, m i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hle : m i ≤ MvPolynomial.degreeOf i r := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s i) hm
      have := h0 i
      omega
    omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd]
  refine (isUnit_iff_ne_zero.mpr ?_).map MvPolynomial.C
  intro hc
  apply hr
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd, hc, map_zero]

private lemma irred_X0X1_add_cX2sq {E : Type} [Field E] (c : E) (hc : c ≠ 0) :
    Irreducible (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 2 ^ 2 :
      MvPolynomial (Fin 3) E) := by
  let e := MvPolynomial.finSuccEquiv E 2
  let a : MvPolynomial (Fin 2) E := MvPolynomial.X 0
  let b : MvPolynomial (Fin 2) E := MvPolynomial.C c * MvPolynomial.X 1 ^ 2
  let f : MvPolynomial (Fin 3) E := MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 2 ^ 2
  have hef : e f = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    have h0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have h1 : e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
    have h2 : e (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := MvPolynomial.finSuccEquiv_X_succ (j := 1)
    have hC : ∀ r : E, e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := fun r => e.commutes r
    simp only [f, a, b, map_add, map_mul, map_pow, h0, h1, h2, hC]
    ring
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  change Irreducible (e f)
  rw [hef]
  have ha_ne : a ≠ 0 := MvPolynomial.X_ne_zero 0
  have hdeg1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp [Polynomial.coeff_X, Polynomial.coeff_C, ha_ne]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro P Q hPQ
    have hne : Polynomial.C a * Polynomial.X + Polynomial.C b ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg1; omega
    have hP0 : P ≠ 0 := by intro h0; rw [h0, zero_mul] at hPQ; exact hne hPQ
    have hQ0 : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hPQ; exact hne hPQ
    have hsum := Polynomial.natDegree_mul hP0 hQ0
    rw [← hPQ, hdeg1] at hsum
    have hconst : ∀ (R S : Polynomial (MvPolynomial (Fin 2) E)),
        Polynomial.C a * Polynomial.X + Polynomial.C b = R * S → R.natDegree = 0 → IsUnit R := by
      intro R S hRS hR0
      have hR_eq : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR0
      let r : MvPolynomial (Fin 2) E := R.coeff 0
      have hr_ne : r ≠ 0 := by
        intro h0; rw [hR_eq, show R.coeff 0 = 0 from h0, map_zero, zero_mul] at hRS; exact hne hRS
      have hdvd_a : r ∣ a := by
        refine ⟨S.coeff 1, ?_⟩
        have h1 := congrArg (fun p => p.coeff 1) hRS
        rw [hR_eq] at h1
        simpa [r, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] using h1
      have hdvd_b : r ∣ b := by
        refine ⟨S.coeff 0, ?_⟩
        have h0 := congrArg (fun p => p.coeff 0) hRS
        rw [hR_eq] at h0
        simpa [r, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] using h0
      have hd0 : MvPolynomial.degreeOf 0 r = 0 := by
        have hdvd_X1 : r ∣ (MvPolynomial.X 1 : MvPolynomial (Fin 2) E) ^ 2 := by
          rcases hdvd_b with ⟨q, hq⟩
          refine ⟨MvPolynomial.C c⁻¹ * q, ?_⟩
          have : MvPolynomial.C c⁻¹ * b = (MvPolynomial.X 1 : MvPolynomial (Fin 2) E) ^ 2 := by
            simp [b, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc]
          rw [← this, hq]; ring
        exact not_dvd_X_pow_of_deg_pos r 1 2 hdvd_X1 0 (by decide)
      have hd1 : MvPolynomial.degreeOf 1 r = 0 := by
        have hdvd_X0 : r ∣ (MvPolynomial.X 0 : MvPolynomial (Fin 2) E) ^ 1 := by simpa [a] using hdvd_a
        exact not_dvd_X_pow_of_deg_pos r 0 1 hdvd_X0 1 (by decide)
      have hur : IsUnit r := isUnit_of_degreeOf_all_zero r hr_ne (fun i => by fin_cases i <;> assumption)
      rw [hR_eq]
      exact hur.map Polynomial.C
    rcases (show P.natDegree = 0 ∨ Q.natDegree = 0 by omega) with hPdeg | hQdeg
    · exact Or.inl (hconst P Q hPQ hPdeg)
    · exact Or.inr (hconst Q P (by rw [hPQ, mul_comm]) hQdeg)

lemma canonical_cubic_irreducible {E : Type} [Field E] (c₀ c₁ c₂ d : E)
    (hcase : (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ d ≠ 0) ∨ (c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0)) :
    Irreducible (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 3 ^ 2 * (MvPolynomial.C c₀ * MvPolynomial.X 0 +
        MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 2) +
      MvPolynomial.C d * MvPolynomial.X 3 ^ 3 : MvPolynomial (Fin 4) E) := by
  let e := MvPolynomial.finSuccEquiv E 3
  let a : MvPolynomial (Fin 3) E := MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C c₀ * MvPolynomial.X 2 ^ 2
  let b : MvPolynomial (Fin 3) E := MvPolynomial.X 2 ^ 2 *
    (MvPolynomial.C c₁ * MvPolynomial.X 0 + MvPolynomial.C c₂ * MvPolynomial.X 1 + MvPolynomial.C d * MvPolynomial.X 2)
  have hef : e (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 3 ^ 2 * (MvPolynomial.C c₀ * MvPolynomial.X 0 +
        MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 2) +
      MvPolynomial.C d * MvPolynomial.X 3 ^ 3) = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    have h0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have h1 : e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
    have h2 : e (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := MvPolynomial.finSuccEquiv_X_succ (j := 1)
    have h3' : e (MvPolynomial.X 3) = Polynomial.C (MvPolynomial.X 2) := MvPolynomial.finSuccEquiv_X_succ (j := 2)
    have hC : ∀ r : E, e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := fun r => e.commutes r
    simp only [a, b, map_add, map_mul, map_pow, h0, h1, h2, h3', hC]
    ring
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  change Irreducible (e _)
  rw [hef]
  have ha_ne : a ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval ![1, 1, 0]) h0
    simp [a] at this
  have hdeg1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp [Polynomial.coeff_X, Polynomial.coeff_C, ha_ne]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro P Q hPQ
    have hne : Polynomial.C a * Polynomial.X + Polynomial.C b ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg1; omega
    have hP0 : P ≠ 0 := by intro h0; rw [h0, zero_mul] at hPQ; exact hne hPQ
    have hQ0 : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hPQ; exact hne hPQ
    have hsum := Polynomial.natDegree_mul hP0 hQ0
    rw [← hPQ, hdeg1] at hsum
    have hconst : ∀ (R S : Polynomial (MvPolynomial (Fin 3) E)),
        Polynomial.C a * Polynomial.X + Polynomial.C b = R * S → R.natDegree = 0 → IsUnit R := by
      intro R S hRS hR0
      have hR_eq : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR0
      let r : MvPolynomial (Fin 3) E := R.coeff 0
      have hr_ne : r ≠ 0 := by
        intro h0; rw [hR_eq, show R.coeff 0 = 0 from h0, map_zero, zero_mul] at hRS; exact hne hRS
      have hdvd_a : r ∣ a := by
        refine ⟨S.coeff 1, ?_⟩
        have h1 := congrArg (fun p => p.coeff 1) hRS
        rw [hR_eq] at h1
        simpa [r, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] using h1
      have hdvd_b : r ∣ b := by
        refine ⟨S.coeff 0, ?_⟩
        have h0 := congrArg (fun p => p.coeff 0) hRS
        rw [hR_eq] at h0
        simpa [r, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] using h0
      have hur : IsUnit r := by
        rcases hcase with ⟨rfl, rfl, rfl, hd⟩ | ⟨hc0, hc1, hc2⟩
        · have hb_eq : b = MvPolynomial.C d * (MvPolynomial.X 2 : MvPolynomial (Fin 3) E) ^ 3 := by
            simp [b]; ring
          have hdvd_X2 : r ∣ (MvPolynomial.X 2 : MvPolynomial (Fin 3) E) ^ 3 := by
            rcases hdvd_b with ⟨q, hq⟩
            refine ⟨MvPolynomial.C d⁻¹ * q, ?_⟩
            have : MvPolynomial.C d⁻¹ * b = (MvPolynomial.X 2 : MvPolynomial (Fin 3) E) ^ 3 := by
              rw [hb_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
            rw [← this, hq]; ring
          have hd0 : MvPolynomial.degreeOf 0 r = 0 := not_dvd_X_pow_of_deg_pos r 2 3 hdvd_X2 0 (by decide)
          have hd1 : MvPolynomial.degreeOf 1 r = 0 := not_dvd_X_pow_of_deg_pos r 2 3 hdvd_X2 1 (by decide)
          have hd2 : MvPolynomial.degreeOf 2 r = 0 := by
            have ha_eq : a = MvPolynomial.X 0 * MvPolynomial.X 1 := by simp [a]
            rw [ha_eq] at hdvd_a
            rcases hdvd_a with ⟨q, hq⟩
            have hq_ne : q ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hq
              have := congrArg (MvPolynomial.eval ![1, 1, 0]) hq; simp at this
            have hadd := MvPolynomial.degreeOf_mul_eq (n := 2) hr_ne hq_ne
            rw [← hq] at hadd
            have hdegX01 : MvPolynomial.degreeOf 2 (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) E) = 0 := by
              rw [MvPolynomial.degreeOf_mul_eq (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)]
              have h0' : MvPolynomial.degreeOf 2 (MvPolynomial.X 0 : MvPolynomial (Fin 3) E) = 0 :=
                not_dvd_X_pow_of_deg_pos (MvPolynomial.X 0 : MvPolynomial (Fin 3) E) 0 1 (by simp) 2 (by decide)
              have h1' : MvPolynomial.degreeOf 2 (MvPolynomial.X 1 : MvPolynomial (Fin 3) E) = 0 :=
                not_dvd_X_pow_of_deg_pos (MvPolynomial.X 1 : MvPolynomial (Fin 3) E) 1 1 (by simp) 2 (by decide)
              omega
            omega
          exact isUnit_of_degreeOf_all_zero r hr_ne (fun i => by fin_cases i <;> assumption)
        · have ha_irr : Irreducible a := irred_X0X1_add_cX2sq c₀ hc0
          rcases hdvd_a with ⟨q, hq⟩
          rcases ha_irr.isUnit_or_isUnit hq with hur | huq
          · exact hur
          · exfalso
            have ha_dvd_r : a ∣ r := by
              obtain ⟨u, rfl⟩ := huq
              exact ⟨(u⁻¹ : (MvPolynomial (Fin 3) E)ˣ).val, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
            have ha_dvd_b : a ∣ b := ha_dvd_r.trans hdvd_b
            have ha_prime : Prime a := UniqueFactorizationMonoid.irreducible_iff_prime.mp ha_irr
            have hdiv : a ∣ MvPolynomial.X 2 ^ 2 ∨
                a ∣ (MvPolynomial.C c₁ * MvPolynomial.X 0 + MvPolynomial.C c₂ * MvPolynomial.X 1 +
                  MvPolynomial.C d * MvPolynomial.X 2) :=
              ha_prime.dvd_or_dvd ha_dvd_b
            rcases hdiv with hX2 | hlin
            · have ha_dvd_X2 : a ∣ MvPolynomial.X 2 := ha_prime.dvd_of_dvd_pow hX2
              have hdeg0 : MvPolynomial.degreeOf 0 a = 0 :=
                not_dvd_X_pow_of_deg_pos a 2 1 (by simpa using ha_dvd_X2) 0 (by decide)
              let m01 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
              have hcoeff1 : a.coeff m01 = 1 := by
                have ha_mon : a = MvPolynomial.monomial m01 1 + MvPolynomial.monomial (Finsupp.single 2 2) c₀ := by
                  simp [a, m01, MvPolynomial.monomial_eq,
                    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
                    Finsupp.prod_single_index (pow_zero _)]
                rw [ha_mon, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
                have hne2 : (Finsupp.single (2 : Fin 3) 2) ≠ m01 := by
                  intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
                  simp [m01] at this
                simp [hne2]
              have hm_mem : m01 ∈ a.support := MvPolynomial.mem_support_iff.mpr (by rw [hcoeff1]; exact one_ne_zero)
              have hle : m01 0 ≤ MvPolynomial.degreeOf 0 a := by
                rw [MvPolynomial.degreeOf_eq_sup]
                exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s 0) hm_mem
              simp only [m01, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1), add_zero, hdeg0] at hle
              omega
            · rcases hlin with ⟨t, ht⟩
              have := congrArg (MvPolynomial.eval ![0, 1, 0]) ht
              simp [a, hc2] at this
      rw [hR_eq]
      exact hur.map Polynomial.C
    rcases (show P.natDegree = 0 ∨ Q.natDegree = 0 by omega) with hPdeg | hQdeg
    · exact Or.inl (hconst P Q hPQ hPdeg)
    · exact Or.inr (hconst Q P (by rw [hPQ, mul_comm]) hQdeg)

end Irreducibility

section LinSubst

open MvPolynomial

noncomputable def linSubst {L : Type} [CommRing L] (M : Matrix (Fin 4) (Fin 4) L) :
    MvPolynomial (Fin 4) L →ₐ[L] MvPolynomial (Fin 4) L :=
  MvPolynomial.aeval (fun i : Fin 4 => ∑ j : Fin 4, MvPolynomial.C (M i j) * MvPolynomial.X j)

lemma eval_linSubst {L : Type} [CommRing L] (M : Matrix (Fin 4) (Fin 4) L)
    (v : Fin 4 → L) (f : MvPolynomial (Fin 4) L) :
    MvPolynomial.eval v (linSubst M f) = MvPolynomial.eval (M.mulVec v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp only [linSubst, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    rfl

lemma linSubst_comp {L : Type} [CommRing L] (M N : Matrix (Fin 4) (Fin 4) L)
    (f : MvPolynomial (Fin 4) L) :
    linSubst N (linSubst M f) = linSubst (M * N) f := by
  have h : (linSubst N).comp (linSubst M) = linSubst (M * N) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, linSubst, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_assoc]
  exact congrArg (fun g => g f) h

lemma linSubst_one {L : Type} [CommRing L] (f : MvPolynomial (Fin 4) L) :
    linSubst (1 : Matrix (Fin 4) (Fin 4) L) f = f := by
  have h : linSubst (1 : Matrix (Fin 4) (Fin 4) L) = AlgHom.id L _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [linSubst, Matrix.one_apply]
  exact congrArg (fun g => g f) h

noncomputable def linSubstEquiv {L : Type} [CommRing L] (M : Matrix (Fin 4) (Fin 4) L)
    (hM : IsUnit M.det) : MvPolynomial (Fin 4) L ≃ₐ[L] MvPolynomial (Fin 4) L :=
  AlgEquiv.ofAlgHom (linSubst M) (linSubst M⁻¹)
    (by
      apply MvPolynomial.algHom_ext; intro i
      have h := linSubst_comp M⁻¹ M (MvPolynomial.X i)
      rw [Matrix.nonsing_inv_mul M hM, linSubst_one] at h
      exact h)
    (by
      apply MvPolynomial.algHom_ext; intro i
      have h := linSubst_comp M M⁻¹ (MvPolynomial.X i)
      rw [Matrix.mul_nonsing_inv M hM, linSubst_one] at h
      exact h)

lemma linSubst_map {L₁ L₂ : Type} [CommRing L₁] [CommRing L₂] (φ : L₁ →+* L₂)
    (M : Matrix (Fin 4) (Fin 4) L₁) (f : MvPolynomial (Fin 4) L₁) :
    MvPolynomial.map φ (linSubst M f) = linSubst (M.map φ) (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [linSubst, map_sum, map_mul, Matrix.map_apply]

lemma linSubst_isHomogeneous {L : Type} [CommRing L] (M : Matrix (Fin 4) (Fin 4) L)
    {f : MvPolynomial (Fin 4) L} {d : ℕ} (hf : f.IsHomogeneous d) :
    (linSubst M f).IsHomogeneous d := by
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : ∑ i : Fin 4, m i = d := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    simpa using h1
  rw [MvPolynomial.monomial_eq, map_mul, linSubst, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_prod]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  rw [← hdeg]
  refine MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun i => m i) fun i _ => ?_
  rw [map_pow]
  have hlin : (MvPolynomial.aeval (fun i : Fin 4 => ∑ j : Fin 4, MvPolynomial.C (M i j) * MvPolynomial.X j)
      (MvPolynomial.X i : MvPolynomial (Fin 4) L)).IsHomogeneous 1 := by
    rw [MvPolynomial.aeval_X]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    exact (MvPolynomial.isHomogeneous_X L j).C_mul (M i j)
  have hpow := hlin.pow (m i)
  rw [one_mul] at hpow
  exact hpow

lemma pderiv_linSubst {L : Type} [CommRing L] (M : Matrix (Fin 4) (Fin 4) L)
    (j : Fin 4) (f : MvPolynomial (Fin 4) L) :
    MvPolynomial.pderiv j (linSubst M f) =
      ∑ i : Fin 4, MvPolynomial.C (M i j) * linSubst M (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have hX : MvPolynomial.pderiv j (linSubst M (MvPolynomial.X k)) = MvPolynomial.C (M k j) := by
      simp only [linSubst, MvPolynomial.aeval_X, map_sum, Derivation.leibniz,
        MvPolynomial.pderiv_C, mul_zero, MvPolynomial.pderiv_X, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hterm : ∀ i : Fin 4,
        MvPolynomial.C (M i j) * linSubst M (MvPolynomial.pderiv i (p * MvPolynomial.X k)) =
        (if i = k then linSubst M p * MvPolynomial.C (M k j) else 0) +
        MvPolynomial.C (M i j) * linSubst M (MvPolynomial.pderiv i p) * linSubst M (MvPolynomial.X k) := by
      intro i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl, Pi.single_eq_same, map_one]; ring
      · rw [if_neg hik, Pi.single_eq_of_ne (Ne.symm hik), map_zero]; ring
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hX]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ k), Finset.mul_sum]
    apply congrArg (linSubst M p * MvPolynomial.C (M k j) + ·)
    refine Finset.sum_congr rfl fun i _ => by ring

lemma sing_linSubst_iff {L : Type} [Field L] (M : Matrix (Fin 4) (Fin 4) L) (hM : IsUnit M.det)
    (f : MvPolynomial (Fin 4) L) (v : Fin 4 → L) :
    (MvPolynomial.eval v (linSubst M f) = 0 ∧
      ∀ j : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv j (linSubst M f)) = 0) ↔
    (MvPolynomial.eval (M.mulVec v) f = 0 ∧
      ∀ i : Fin 4, MvPolynomial.eval (M.mulVec v) (MvPolynomial.pderiv i f) = 0) := by
  rw [eval_linSubst]
  refine and_congr_right fun _ => ?_
  let u : Fin 4 → L := fun i => MvPolynomial.eval (M.mulVec v) (MvPolynomial.pderiv i f)
  have heq : ∀ j : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv j (linSubst M f)) = M.transpose.mulVec u j := by
    intro j
    rw [pderiv_linSubst, map_sum]
    simp only [map_mul, MvPolynomial.eval_C, eval_linSubst, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, u]
  simp_rw [heq]
  have hMT : IsUnit M.transpose.det := by simpa using hM
  constructor
  · intro h i
    have hvec : M.transpose.mulVec u = 0 := funext h
    have hu : u = 0 := by
      have := congrArg (M.transpose⁻¹.mulVec) hvec
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMT, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    exact congrFun hu i
  · intro h j
    have hu : u = 0 := funext h
    rw [hu, Matrix.mulVec_zero]; rfl

lemma eval_map_comp {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin 4 → R) (f : MvPolynomial (Fin 4) R) :
    MvPolynomial.eval (fun i => φ (v i)) (MvPolynomial.map φ f) = φ (MvPolynomial.eval v f) := by
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.hom_eval₂ f (RingHom.id R) φ v).symm

lemma pderiv_map_ringHom {L₁ L₂ : Type} [CommRing L₁] [CommRing L₂] (φ : L₁ →+* L₂)
    (i : Fin 4) (f : MvPolynomial (Fin 4) L₁) :
    MvPolynomial.map φ (MvPolynomial.pderiv i f) = MvPolynomial.pderiv i (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, map_X, Derivation.leibniz, map_add, hp, MvPolynomial.pderiv_X, smul_eq_mul,
      Pi.single_apply]
    split_ifs <;> simp

lemma eval_smul_of_isHomogeneous {L : Type} [CommRing L] {f : MvPolynomial (Fin 4) L} {d : ℕ}
    (hf : f.IsHomogeneous d) (c : L) (v : Fin 4 → L) :
    MvPolynomial.eval (c • v) f = c ^ d * MvPolynomial.eval v f := by
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : Fin 4, m i = d := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    simpa using h1
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

lemma pderiv_isHomogeneous_two {L : Type} [CommRing L] {f : MvPolynomial (Fin 4) L}
    (hf : f.IsHomogeneous 3) (i : Fin 4) :
    (MvPolynomial.pderiv i f).IsHomogeneous 2 := by
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : ∑ j : Fin 4, m j = 3 := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    simpa using h1
  rw [MvPolynomial.pderiv_monomial]
  by_cases hmi : m i = 0
  · simp [hmi, MvPolynomial.isHomogeneous_zero]
  · intro m' hm'
    let d_m : Fin 4 →₀ ℕ := m - Finsupp.single i 1
    have hm'_eq : m' = d_m := by
      have h1 : m' ∈ (MvPolynomial.monomial d_m (f.coeff m * ↑(m i))).support :=
        MvPolynomial.mem_support_iff.mpr hm'
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
    rw [hm'_eq, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [smul_eq_mul, Pi.one_apply, mul_one]
    have hsub : ∑ j : Fin 4, d_m j = (∑ j : Fin 4, m j) - 1 := by
      rw [← Finset.add_sum_erase _ d_m (Finset.mem_univ i),
          ← Finset.add_sum_erase _ m (Finset.mem_univ i)]
      have hother : ∑ j ∈ Finset.univ.erase i, d_m j =
          ∑ j ∈ Finset.univ.erase i, m j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [d_m, Finsupp.single_eq_of_ne hji]
      rw [hother]
      simp only [d_m, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    omega

lemma rep_mk_eq (L : Type) [Field L] (v : Fin 4 → L) (hv : v ≠ 0) :
    ∃ c : Lˣ, (Projectivization.mk L v hv).rep = c • v := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep L v hv
  exact ⟨c, hc.symm⟩

lemma singPoints_mk_iff {F L : Type} [Field F] [Field L] [Algebra F L]
    {f : MvPolynomial (Fin 4) F} (hf : f.IsHomogeneous 3) {v : Fin 4 → L} (hv : v ≠ 0) :
    Projectivization.mk L v hv ∈ singPoints F L f ↔
      (MvPolynomial.eval v (MvPolynomial.map (algebraMap F L) f) = 0 ∧
        ∀ i : Fin 4, MvPolynomial.eval v (MvPolynomial.map (algebraMap F L) (MvPolynomial.pderiv i f)) = 0) := by
  obtain ⟨c, hc⟩ := rep_mk_eq L v hv
  have hhom_f : (MvPolynomial.map (algebraMap F L) f).IsHomogeneous 3 := hf.map _
  have hhom_p : ∀ i : Fin 4, (MvPolynomial.map (algebraMap F L) (MvPolynomial.pderiv i f)).IsHomogeneous 2 :=
    fun i => (pderiv_isHomogeneous_two hf i).map _
  simp only [singPoints, Set.mem_setOf_eq, hc, Units.smul_def, eval_smul_of_isHomogeneous hhom_f,
    eval_smul_of_isHomogeneous (hhom_p _), mul_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0),
    pow_eq_zero_iff (by decide : 2 ≠ 0), Units.ne_zero, false_or]

lemma singPoints_self_iff {F : Type} [Field F] {f : MvPolynomial (Fin 4) F}
    {P : ℙ F (Fin 4 → F)} :
    P ∈ singPoints F F f ↔
      (MvPolynomial.eval P.rep f = 0 ∧ ∀ i : Fin 4, MvPolynomial.eval P.rep (MvPolynomial.pderiv i f) = 0) := by
  have hid : algebraMap F F = RingHom.id F := rfl
  simp only [singPoints, Set.mem_setOf_eq, hid, MvPolynomial.map_id]

lemma singPoints_mk_self_iff {F : Type} [Field F] {f : MvPolynomial (Fin 4) F}
    (hf : f.IsHomogeneous 3) {v : Fin 4 → F} (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ singPoints F F f ↔
      (MvPolynomial.eval v f = 0 ∧ ∀ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i f) = 0) := by
  have hid : algebraMap F F = RingHom.id F := rfl
  simpa only [hid, MvPolynomial.map_id] using singPoints_mk_iff (L := F) hf hv

lemma points_mk_iff {F : Type} [Field F] {f : MvPolynomial (Fin 4) F} (hf : f.IsHomogeneous 3)
    {v : Fin 4 → F} (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ points F f ↔ MvPolynomial.eval v f = 0 := by
  obtain ⟨c, hc⟩ := rep_mk_eq F v hv
  simp only [points, Set.mem_setOf_eq, hc, Units.smul_def, eval_smul_of_isHomogeneous hf, mul_eq_zero,
    pow_eq_zero_iff (by decide : 3 ≠ 0), Units.ne_zero, false_or]

noncomputable def projLinEquiv {L : Type} [Field L] (M : Matrix (Fin 4) (Fin 4) L) (hM : IsUnit M.det) :
    ℙ L (Fin 4 → L) ≃ ℙ L (Fin 4 → L) :=
  let e : (Fin 4 → L) ≃ₗ[L] (Fin 4 → L) :=
    LinearEquiv.ofLinear (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (LinearMap.ext fun v => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM])
      (LinearMap.ext fun v => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM])
  { toFun := Projectivization.map e.toLinearMap e.injective
    invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
    left_inv := fun P => by
      induction P using Projectivization.ind with
      | h v hv =>
        simp only [Projectivization.map_mk]
        congr 1; exact e.symm_apply_apply v
    right_inv := fun P => by
      induction P using Projectivization.ind with
      | h v hv =>
        simp only [Projectivization.map_mk]
        congr 1; exact e.apply_symm_apply v }

lemma projLinEquiv_mk {L : Type} [Field L] (M : Matrix (Fin 4) (Fin 4) L) (hM : IsUnit M.det)
    (v : Fin 4 → L) (hv : v ≠ 0) :
    projLinEquiv M hM (Projectivization.mk L v hv) =
      Projectivization.mk L (M.mulVec v) (by
        intro h0; apply hv
        have := congrArg M⁻¹.mulVec h0
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec, Matrix.mulVec_zero] at this) := by
  rfl

end LinSubst

section Reduction

open MvPolynomial

variable {F K : Type} [Field F] [Finite F] [Field K] [Algebra F K]

private noncomputable def lineSubst {E : Type} [CommRing E] (u w : Fin 4 → E) :
    MvPolynomial (Fin 4) E →ₐ[E] Polynomial E :=
  MvPolynomial.aeval (fun i : Fin 4 => Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X)

private lemma eval_lineSubst {E : Type} [CommRing E] (u w : Fin 4 → E) (t : E)
    (p : MvPolynomial (Fin 4) E) :
    (lineSubst u w p).eval t = MvPolynomial.eval (u + t • w) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
    simp only [lineSubst, MvPolynomial.aeval_X, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma lineSubst_derivative {E : Type} [CommRing E] (u w : Fin 4 → E)
    (p : MvPolynomial (Fin 4) E) :
    (lineSubst u w p).derivative =
      ∑ i : Fin 4, Polynomial.C (w i) * lineSubst u w (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineSubst]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have hX : (lineSubst u w (MvPolynomial.X k)).derivative = Polynomial.C (w k) := by
      simp only [lineSubst, MvPolynomial.aeval_X, Polynomial.derivative_add,
        Polynomial.derivative_C, zero_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        mul_one, zero_mul]
    have hterm : ∀ i : Fin 4,
        Polynomial.C (w i) * lineSubst u w (MvPolynomial.pderiv i (p * MvPolynomial.X k)) =
        (if i = k then lineSubst u w p * Polynomial.C (w k) else 0) +
        Polynomial.C (w i) * lineSubst u w (MvPolynomial.pderiv i p) * lineSubst u w (MvPolynomial.X k) := by
      intro i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl, Pi.single_eq_same, map_one]; ring
      · rw [if_neg hik, Pi.single_eq_of_ne (Ne.symm hik), map_zero]; ring
    rw [map_mul, Polynomial.derivative_mul, hp, hX]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ k), Finset.sum_mul, add_comm]

private lemma lineSubst_deg_and_coeff {E : Type} [CommRing E] (u w : Fin 4 → E)
    {p : MvPolynomial (Fin 4) E} {d : ℕ} (hp : p.IsHomogeneous d) :
    (lineSubst u w p).natDegree ≤ d ∧ (lineSubst u w p).coeff d = MvPolynomial.eval w p := by
  have hmon : ∀ (m : Fin 4 →₀ ℕ) (a : E), (∑ i : Fin 4, m i = d) →
      (lineSubst u w (MvPolynomial.monomial m a)).natDegree ≤ d ∧
      (lineSubst u w (MvPolynomial.monomial m a)).coeff d = a * ∏ i : Fin 4, w i ^ m i := by
    intro m a hsum
    have hprod_aux : ∀ (s : Finset (Fin 4)),
        (∏ i ∈ s, (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ m i).natDegree ≤ ∑ i ∈ s, m i ∧
        (∏ i ∈ s, (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ m i).coeff (∑ i ∈ s, m i) =
          ∏ i ∈ s, w i ^ m i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
        have hlin : ∀ k : ℕ,
            ((Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ k).natDegree ≤ k ∧
            ((Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ k).coeff k = w i ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ, pow_succ]
            have hdeg1 : (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X).natDegree ≤ 1 := by
              refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
              refine le_trans Polynomial.natDegree_mul_le ?_
              rw [Polynomial.natDegree_C, zero_add]
              exact Polynomial.natDegree_X_le
            have hcoeff1 : (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X).coeff 1 = w i := by
              simp [Polynomial.coeff_C]
            refine ⟨le_trans Polynomial.natDegree_mul_le (by omega), ?_⟩
            rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ihk.1 hdeg1, ihk.2, hcoeff1]
        refine ⟨le_trans Polynomial.natDegree_mul_le (by have := (hlin (m i)).1; omega), ?_⟩
        rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hlin (m i)).1 ih.1, (hlin (m i)).2, ih.2]
    have hmeq : lineSubst u w (MvPolynomial.monomial m a) =
        Polynomial.C a * ∏ i : Fin 4, (Polynomial.C (u i) + Polynomial.C (w i) * Polynomial.X) ^ m i := by
      rw [MvPolynomial.monomial_eq, map_mul, lineSubst, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, MvPolynomial.aeval_X]
    rw [hmeq]
    have hp' := hprod_aux Finset.univ
    rw [hsum] at hp'
    refine ⟨le_trans (Polynomial.natDegree_C_mul_le a _) hp'.1, ?_⟩
    rw [Polynomial.coeff_C_mul, hp'.2]
  rw [p.as_sum, map_sum]
  constructor
  · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le fun m hm => ?_
    have hsum : ∑ i : Fin 4, m i = d := by
      have h1 := hp (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
      simpa using h1
    exact (hmon m (p.coeff m) hsum).1
  · rw [Polynomial.finset_sum_coeff, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hsum : ∑ i : Fin 4, m i = d := by
      have h1 := hp (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
      simpa using h1
    rw [(hmon m (p.coeff m) hsum).2, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private lemma conjugate_vecs_linearIndependent (h3 : Module.finrank F K = 3)
    {f : MvPolynomial (Fin 4) F} (hf : f.IsHomogeneous 3)
    (hfin_or_empty : (singPoints F (AlgebraicClosure F) f).Finite ∨ singPoints F F f = ∅)
    {P₀ : ℙ K (Fin 4 → K)} (hP₀ : P₀ ∈ singPoints F K f) (hP₀_not : ¬ isRational F K P₀) :
    LinearIndependent K ![P₀.rep, fun i => frobHom (F := F) (P₀.rep i),
      fun i => frobHom (F := F) (frobHom (F := F) (P₀.rep i))] := by
  let v₀ : Fin 4 → K := P₀.rep
  let v₁ : Fin 4 → K := fun i => frobHom (F := F) (v₀ i)
  let v₂ : Fin 4 → K := fun i => frobHom (F := F) (v₁ i)
  have hv₀_ne : v₀ ≠ 0 := P₀.rep_nonzero
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0; apply hv₀_ne; ext i
    exact frobHom_injective (F := F) (by simpa [v₁] using congrFun h0 i)
  have hv₂_ne : v₂ ≠ 0 := by
    intro h0; apply hv₁_ne; ext i
    exact frobHom_injective (F := F) (by simpa [v₂] using congrFun h0 i)
  have hsing_v₀ : MvPolynomial.eval v₀ (MvPolynomial.map (algebraMap F K) f) = 0 ∧
      ∀ i : Fin 4, MvPolynomial.eval v₀ (MvPolynomial.map (algebraMap F K) (MvPolynomial.pderiv i f)) = 0 := hP₀
  have hsing_map : ∀ (u : Fin 4 → K),
      (MvPolynomial.eval u (MvPolynomial.map (algebraMap F K) f) = 0 ∧
        ∀ i : Fin 4, MvPolynomial.eval u (MvPolynomial.map (algebraMap F K) (MvPolynomial.pderiv i f)) = 0) →
      (MvPolynomial.eval (fun i => frobHom (F := F) (u i)) (MvPolynomial.map (algebraMap F K) f) = 0 ∧
        ∀ i : Fin 4, MvPolynomial.eval (fun i => frobHom (F := F) (u i))
          (MvPolynomial.map (algebraMap F K) (MvPolynomial.pderiv i f)) = 0) := by
    intro u ⟨hf0, hp0⟩
    have hcomp : (frobHom (F := F) (K := K)).toRingHom.comp (algebraMap F K) = algebraMap F K := by
      ext a; exact (frobHom (F := F) (K := K)).commutes a
    have hstep : ∀ g : MvPolynomial (Fin 4) F,
        MvPolynomial.eval (fun i => frobHom (F := F) (u i)) (MvPolynomial.map (algebraMap F K) g) =
          frobHom (F := F) (MvPolynomial.eval u (MvPolynomial.map (algebraMap F K) g)) := by
      intro g
      rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
      have hhom := MvPolynomial.hom_eval₂ g (algebraMap F K) (frobHom (F := F) (K := K)).toRingHom u
      rw [hcomp] at hhom
      exact hhom.symm
    exact ⟨by rw [hstep, hf0, map_zero], fun i => by rw [hstep, hp0 i, map_zero]⟩
  have hsing_v₁ := hsing_map v₀ hsing_v₀
  have hsing_v₂ := hsing_map v₁ hsing_v₁
  have hnot_smul01 : ∀ c : K, v₁ ≠ c • v₀ := by
    intro c hc
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, v₀ i₀ ≠ 0 := Function.ne_iff.mp hv₀_ne
    have hc_ne : c ≠ 0 := by
      intro hc0; rw [hc0, zero_smul] at hc; exact hv₁_ne hc
    let w : Fin 4 → K := fun i => (v₀ i₀)⁻¹ * v₀ i
    have hw_fix : ∀ i : Fin 4, frobHom (F := F) (w i) = w i := by
      intro i
      have hci : frobHom (F := F) (v₀ i) = c * v₀ i := congrFun hc i
      have hci0 : frobHom (F := F) (v₀ i₀) = c * v₀ i₀ := congrFun hc i₀
      simp only [w, map_mul, map_inv₀, hci, hci0, mul_inv]
      field_simp [hc_ne, hi₀]
    have hex : ∀ i : Fin 4, ∃ a : F, algebraMap F K a = w i :=
      fun i => (frobHom_fixed_iff (F := F) (w i)).mp (hw_fix i)
    choose u hu using hex
    apply hP₀_not
    refine ⟨v₀ i₀, u, fun i => ?_⟩
    rw [hu i]; simp [w, ← mul_assoc, mul_inv_cancel₀ hi₀]; rfl
  have hli01 : LinearIndependent K ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h01 : g 0 • v₀ + g 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hg
    by_cases hg1 : g 1 = 0
    · rw [hg1, zero_smul, add_zero] at h01
      have hg0 : g 0 = 0 := (smul_eq_zero.mp h01).resolve_right hv₀_ne
      intro i; fin_cases i <;> assumption
    · exfalso
      apply hnot_smul01 (-(g 1)⁻¹ * g 0)
      ext i
      have hi := congrFun h01 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have h1 : g 1 * v₁ i = -(g 0 * v₀ i) := by linear_combination hi
      calc v₁ i = (g 1)⁻¹ * (g 1 * v₁ i) := by rw [← mul_assoc, inv_mul_cancel₀ hg1, one_mul]
        _ = (g 1)⁻¹ * (-(g 0 * v₀ i)) := by rw [h1]
        _ = -(g 1)⁻¹ * g 0 * v₀ i := by ring
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  push_neg at hdep
  obtain ⟨g, hg, k₀, hk₀⟩ := hdep
  have hsum : g 0 • v₀ + g 1 • v₁ + g 2 • v₂ = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hg
  have hg2 : g 2 ≠ 0 := by
    intro h2
    rw [h2, zero_smul, add_zero] at hsum
    have h01 : ∑ i : Fin 2, (![g 0, g 1] i) • (![v₀, v₁] i) = 0 := by
      simpa [Fin.sum_univ_two] using hsum
    have hall := Fintype.linearIndependent_iff.mp hli01 ![g 0, g 1] h01
    fin_cases k₀
    · exact hk₀ (hall 0)
    · exact hk₀ (hall 1)
    · exact hk₀ h2
  let a : K := -(g 2)⁻¹ * g 0
  let b : K := -(g 2)⁻¹ * g 1
  have hv₂_eq : v₂ = a • v₀ + b • v₁ := by
    ext i
    have hi := congrFun hsum i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    have h1 : g 2 * v₂ i = -(g 0 * v₀ i + g 1 * v₁ i) := by linear_combination hi
    calc v₂ i = (g 2)⁻¹ * (g 2 * v₂ i) := by rw [← mul_assoc, inv_mul_cancel₀ hg2, one_mul]
      _ = (g 2)⁻¹ * (-(g 0 * v₀ i + g 1 * v₁ i)) := by rw [h1]
      _ = a * v₀ i + b * v₁ i := by simp only [a, b]; ring
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_smul, zero_add] at hv₂_eq
    have hb_ne : b ≠ 0 := by intro hb0; rw [hb0, zero_smul] at hv₂_eq; exact hv₂_ne hv₂_eq
    apply hnot_smul01 (frobHom (F := F) (frobHom (F := F) b))
    ext i
    have h1 := congrArg (frobHom (F := F) (K := K)) (congrFun hv₂_eq i)
    have h2 := congrArg (frobHom (F := F) (K := K)) h1
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, v₂, v₁, frobHom_three h3] at h2
    exact h2
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul, add_zero] at hv₂_eq
    apply hnot_smul01 (frobHom (F := F) a)⁻¹
    ext i
    have h1 := congrArg (frobHom (F := F) (K := K)) (congrFun hv₂_eq i)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, v₂, v₁, frobHom_three h3] at h1
    have hfa_ne : frobHom (F := F) a ≠ 0 := fun h => ha_ne (frobHom_injective (F := F) (by simpa using h))
    calc frobHom (F := F) (v₀ i) = (frobHom (F := F) a)⁻¹ * (frobHom (F := F) a * frobHom (F := F) (v₀ i)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hfa_ne, one_mul]
      _ = (frobHom (F := F) a)⁻¹ * v₀ i := by rw [← h1]
  have hp_zero : ∀ i : Fin 4, lineSubst v₀ v₁ (MvPolynomial.map (algebraMap F K) (MvPolynomial.pderiv i f)) = 0 := by
    intro i
    let h := lineSubst v₀ v₁ (MvPolynomial.map (algebraMap F K) (MvPolynomial.pderiv i f))
    have hdeg_coeff := lineSubst_deg_and_coeff v₀ v₁ ((pderiv_isHomogeneous_two hf i).map (algebraMap F K))
    have hdeg2 : h.natDegree ≤ 2 := hdeg_coeff.1
    have hc2 : h.coeff 2 = 0 := hdeg_coeff.2.trans (hsing_v₁.2 i)
    have hc0 : h.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_lineSubst, zero_smul, add_zero]
      exact hsing_v₀.2 i
    have hform : h = Polynomial.C (h.coeff 1) * Polynomial.X := by
      ext n
      rcases n with _ | _ | _ | n
      · simp [hc0]
      · simp
      · simp [hc2]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have hev : h.eval (b * a⁻¹) = 0 := by
      rw [eval_lineSubst]
      have hv_eq : v₀ + (b * a⁻¹) • v₁ = a⁻¹ • v₂ := by
        rw [hv₂_eq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha_ne, one_smul, mul_comm a⁻¹ b]
      rw [hv_eq, eval_smul_of_isHomogeneous ((pderiv_isHomogeneous_two hf i).map _), hsing_v₂.2 i, mul_zero]
    rw [hform] at hev
    have hba : b * a⁻¹ ≠ 0 := mul_ne_zero hb_ne (inv_ne_zero ha_ne)
    have hc1 : h.coeff 1 = 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hev
      exact (mul_eq_zero.mp hev).resolve_right hba
    change h = 0
    rw [hform, hc1, map_zero, zero_mul]
  have hf_zero : lineSubst v₀ v₁ (MvPolynomial.map (algebraMap F K) f) = 0 := by
    let g := lineSubst v₀ v₁ (MvPolynomial.map (algebraMap F K) f)
    have hdeg_coeff := lineSubst_deg_and_coeff v₀ v₁ (hf.map (algebraMap F K))
    have hdeg3 : g.natDegree ≤ 3 := hdeg_coeff.1
    have hc3 : g.coeff 3 = 0 := hdeg_coeff.2.trans hsing_v₁.1
    have hc0 : g.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_lineSubst, zero_smul, add_zero]
      exact hsing_v₀.1
    have hc1 : g.coeff 1 = 0 := by
      have hderiv := lineSubst_derivative v₀ v₁ (MvPolynomial.map (algebraMap F K) f)
      have h0 : g.derivative.eval 0 = g.coeff 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
      rw [← h0, hderiv, Polynomial.eval_finset_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← pderiv_map_ringHom, eval_lineSubst,
        zero_smul, add_zero, hsing_v₀.2 i, mul_zero]
    have hform : g = Polynomial.C (g.coeff 2) * Polynomial.X ^ 2 := by
      ext n
      rcases n with _ | _ | _ | _ | n
      · simp [hc0]
      · simp [hc1, Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_X_pow]
      · simp [hc3, Polynomial.coeff_X_pow]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have hev : g.eval (b * a⁻¹) = 0 := by
      rw [eval_lineSubst]
      have hv_eq : v₀ + (b * a⁻¹) • v₁ = a⁻¹ • v₂ := by
        rw [hv₂_eq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha_ne, one_smul, mul_comm a⁻¹ b]
      rw [hv_eq, eval_smul_of_isHomogeneous (hf.map _), hsing_v₂.1, mul_zero]
    rw [hform] at hev
    have hba : b * a⁻¹ ≠ 0 := mul_ne_zero hb_ne (inv_ne_zero ha_ne)
    have hc2 : g.coeff 2 = 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hev
      exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero 2 hba)
    change g = 0
    rw [hform, hc2, map_zero, zero_mul]
  rcases hfin_or_empty with hfin | hempty
  · haveI : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
    haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
    let φ : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
    have hcomp : φ.toRingHom.comp (algebraMap F K) = algebraMap F (AlgebraicClosure F) := by
      ext r; exact φ.commutes r
    have hline_bar : ∀ (p : MvPolynomial (Fin 4) F),
        lineSubst v₀ v₁ (MvPolynomial.map (algebraMap F K) p) = 0 →
        ∀ t : AlgebraicClosure F,
          MvPolynomial.eval ((fun i => φ (v₀ i)) + t • (fun i => φ (v₁ i)))
            (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p) = 0 := by
      intro p hp0 t
      have hmap : Polynomial.map φ.toRingHom (lineSubst v₀ v₁ (MvPolynomial.map (algebraMap F K) p)) =
          lineSubst (fun i => φ (v₀ i)) (fun i => φ (v₁ i))
            (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p) := by
        rw [← hcomp, ← MvPolynomial.map_map]
        induction (MvPolynomial.map (algebraMap F K) p) using MvPolynomial.induction_on with
        | C c => simp [lineSubst]
        | add p1 p2 h1 h2 =>
          rw [map_add, map_add, map_add, Polynomial.map_add, h1, h2]
        | mul_X p1 i h1 =>
          rw [map_mul, map_mul, map_mul, Polynomial.map_mul, h1]
          simp [lineSubst, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      rw [← eval_lineSubst, ← hmap, hp0, Polynomial.map_zero, Polynomial.eval_zero]
    have hminor : ∃ i j : Fin 4, φ (v₀ i) * φ (v₁ j) - φ (v₀ j) * φ (v₁ i) ≠ 0 := by
      have hm : ∃ i j : Fin 4, v₀ i * v₁ j - v₀ j * v₁ i ≠ 0 := by
        by_contra h0; push_neg at h0
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, v₀ i₀ ≠ 0 := Function.ne_iff.mp hv₀_ne
        apply hnot_smul01 (v₁ i₀ * (v₀ i₀)⁻¹)
        ext j
        have heq : v₀ i₀ * v₁ j = v₀ j * v₁ i₀ := sub_eq_zero.mp (h0 i₀ j)
        simp only [Pi.smul_apply, smul_eq_mul]
        calc v₁ j = (v₀ i₀)⁻¹ * (v₀ i₀ * v₁ j) := by rw [← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
          _ = (v₀ i₀)⁻¹ * (v₀ j * v₁ i₀) := by rw [heq]
          _ = v₁ i₀ * (v₀ i₀)⁻¹ * v₀ j := by ring
      obtain ⟨i, j, hij⟩ := hm
      refine ⟨i, j, ?_⟩
      rw [← map_mul, ← map_mul, ← map_sub]
      exact fun h => hij (φ.injective (by simpa using h))
    have hli_bar : ∀ t : AlgebraicClosure F, (fun i => φ (v₀ i)) + t • (fun i => φ (v₁ i)) ≠ 0 := by
      intro t ht
      obtain ⟨i, j, hij⟩ := hminor
      have hi := congrFun ht i
      have hj := congrFun ht j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi hj
      have h1 : φ (v₀ i) * φ (v₁ j) - φ (v₀ j) * φ (v₁ i) = 0 := by
        linear_combination φ (v₁ j) * hi - φ (v₁ i) * hj
      exact hij h1
    let emb : AlgebraicClosure F → singPoints F (AlgebraicClosure F) f := fun t =>
      ⟨Projectivization.mk (AlgebraicClosure F) ((fun i => φ (v₀ i)) + t • (fun i => φ (v₁ i))) (hli_bar t),
        (singPoints_mk_iff hf (hli_bar t)).mpr ⟨hline_bar f hf_zero t, fun i => hline_bar (MvPolynomial.pderiv i f) (hp_zero i) t⟩⟩
    have hemb_inj : Function.Injective emb := by
      intro t₁ t₂ ht
      have hmk := congrArg Subtype.val ht
      rw [Projectivization.mk_eq_mk_iff] at hmk
      obtain ⟨c, hc⟩ := hmk
      have hdiff : ((c : AlgebraicClosure F) - 1) • (fun i => φ (v₀ i)) +
          ((c : AlgebraicClosure F) * t₂ - t₁) • (fun i => φ (v₁ i)) = 0 := by
        ext i
        have hi := congrFun hc i
        simp only [Units.smul_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linear_combination hi
      obtain ⟨i, j, hij⟩ := hminor
      have hi := congrFun hdiff i
      have hj := congrFun hdiff j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi hj
      have hc1 : ((c : AlgebraicClosure F) - 1) * (φ (v₀ i) * φ (v₁ j) - φ (v₀ j) * φ (v₁ i)) = 0 := by
        linear_combination φ (v₁ j) * hi - φ (v₁ i) * hj
      have hct : ((c : AlgebraicClosure F) * t₂ - t₁) * (φ (v₀ i) * φ (v₁ j) - φ (v₀ j) * φ (v₁ i)) = 0 := by
        linear_combination φ (v₀ i) * hj - φ (v₀ j) * hi
      have hc_eq : (c : AlgebraicClosure F) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right hij)
      have ht_eq : (c : AlgebraicClosure F) * t₂ = t₁ := sub_eq_zero.mp ((mul_eq_zero.mp hct).resolve_right hij)
      rw [hc_eq, one_mul] at ht_eq
      exact ht_eq.symm
    have : Finite (singPoints F (AlgebraicClosure F) f) := hfin.to_subtype
    have : Finite (AlgebraicClosure F) := Finite.of_injective emb hemb_inj
    exact (@Infinite.not_finite (AlgebraicClosure F) _ inferInstance)
  · have hex_α : ∃ α : K, α + frobHom (F := F) (frobHom (F := F) α) * a ≠ 0 := by
      by_contra hall; push Not at hall
      have ha_neg : a = -1 := by
        have h1 := hall 1
        simp only [map_one, one_mul] at h1
        linear_combination h1
      obtain ⟨x, hx⟩ := exists_not_in_range (F := F) (K := K) h3
      have hx0 := hall x
      rw [ha_neg] at hx0
      have hx2 : frobHom (F := F) (frobHom (F := F) x) = x := by linear_combination -hx0
      have hx1 : frobHom (F := F) x = x := by
        have := congrArg (frobHom (F := F) (K := K)) hx2
        rw [frobHom_three h3] at this
        exact this.symm
      exact hx ((frobHom_fixed_iff (F := F) x).mp hx1)
    obtain ⟨α, hα⟩ := hex_α
    let u : Fin 4 → K := α • v₀ + frobHom (F := F) α • v₁ + frobHom (F := F) (frobHom (F := F) α) • v₂
    have hu_fix : ∀ i : Fin 4, frobHom (F := F) (u i) = u i := by
      intro i
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, v₂, v₁, frobHom_three h3]
      ring
    choose uF huF using fun i => (frobHom_fixed_iff (F := F) (u i)).mp (hu_fix i)
    have hu_comb : u = (α + frobHom (F := F) (frobHom (F := F) α) * a) • v₀ +
        (frobHom (F := F) α + frobHom (F := F) (frobHom (F := F) α) * b) • v₁ := by
      ext i
      simp only [u, hv₂_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [hu_comb] at h0
      have hsum' : ∑ k : Fin 2,
          (![α + frobHom (F := F) (frobHom (F := F) α) * a,
             frobHom (F := F) α + frobHom (F := F) (frobHom (F := F) α) * b] k) • (![v₀, v₁] k) = 0 := by
        simpa [Fin.sum_univ_two] using h0
      exact hα (Fintype.linearIndependent_iff.mp hli01 _ hsum' 0)
    have huF_ne : uF ≠ 0 := by
      intro h0; apply hu_ne; ext i; rw [← huF i, h0]; simp
    let c₀ := α + frobHom (F := F) (frobHom (F := F) α) * a
    let c₁ := frobHom (F := F) α + frobHom (F := F) (frobHom (F := F) α) * b
    have hu_scaled : u = c₀ • (v₀ + (c₁ * c₀⁻¹) • v₁) := by
      rw [hu_comb, smul_add, smul_smul, mul_comm c₀ (c₁ * c₀⁻¹), mul_assoc, inv_mul_cancel₀ hα, mul_one]
    have hsing_uF : Projectivization.mk F uF huF_ne ∈ singPoints F F f := by
      rw [singPoints_mk_iff hf huF_ne]
      constructor
      · apply (algebraMap F K).injective
        rw [map_zero, show algebraMap F F = RingHom.id F from rfl, MvPolynomial.map_id, ← eval_map_comp]
        have hu_eq : (fun i => algebraMap F K (uF i)) = u := funext huF
        rw [hu_eq, hu_scaled, eval_smul_of_isHomogeneous (hf.map _), ← eval_lineSubst, hf_zero,
          Polynomial.eval_zero, mul_zero]
      · intro i
        apply (algebraMap F K).injective
        rw [map_zero, show algebraMap F F = RingHom.id F from rfl, MvPolynomial.map_id, ← eval_map_comp]
        have hu_eq : (fun j => algebraMap F K (uF j)) = u := funext huF
        rw [hu_eq, hu_scaled, eval_smul_of_isHomogeneous ((pderiv_isHomogeneous_two hf i).map _),
          ← eval_lineSubst, hp_zero i, Polynomial.eval_zero, mul_zero]
    rw [hempty] at hsing_uF
    exact hsing_uF

noncomputable def canonicalPoly (h3 : Module.finrank F K = 3) (γ : K) (δ : F) :
    MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
  MvPolynomial.X 3 ^ 2 * (MvPolynomial.C γ * MvPolynomial.X 0 +
    MvPolynomial.C (frobHom (F := F) γ) * MvPolynomial.X 1 +
    MvPolynomial.C (frobHom (F := F) (frobHom (F := F) γ)) * MvPolynomial.X 2) +
  MvPolynomial.C (algebraMap F K δ) * MvPolynomial.X 3 ^ 3

lemma canonicalPoly_isHomogeneous (h3 : Module.finrank F K = 3) (γ : K) (δ : F) :
    (canonicalPoly h3 γ δ).IsHomogeneous 3 := by
  unfold canonicalPoly
  refine MvPolynomial.IsHomogeneous.add (MvPolynomial.IsHomogeneous.add ?_ ?_) ?_
  · have h01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 4) K).IsHomogeneous 2 :=
      (MvPolynomial.isHomogeneous_X K 0).mul (MvPolynomial.isHomogeneous_X K 1)
    exact h01.mul (MvPolynomial.isHomogeneous_X K 2)
  · have hsq : ((MvPolynomial.X 3 : MvPolynomial (Fin 4) K) ^ 2).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X K 3).pow 2
    have hlin : (MvPolynomial.C γ * MvPolynomial.X 0 +
        MvPolynomial.C (frobHom (F := F) γ) * MvPolynomial.X 1 +
        MvPolynomial.C (frobHom (F := F) (frobHom (F := F) γ)) * MvPolynomial.X 2 : MvPolynomial (Fin 4) K).IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_X K 0).C_mul _ |>.add ((MvPolynomial.isHomogeneous_X K 1).C_mul _)).add
        ((MvPolynomial.isHomogeneous_X K 2).C_mul _)
    exact hsq.mul hlin
  · exact ((MvPolynomial.isHomogeneous_X K 3).pow 3 |>.C_mul _)

lemma canonical_sing_classify (h3 : Module.finrank F K = 3)
    {E : Type} [Field E] [Algebra F E] (φ : K →ₐ[F] E)
    (γ : K) (δ : F) (hcase : (γ = 0 ∧ δ ≠ 0) ∨ γ ≠ 0) :
    let hE : MvPolynomial (Fin 4) E := MvPolynomial.map φ.toRingHom (canonicalPoly h3 γ δ)
    let e0 : ℙ E (Fin 4 → E) := Projectivization.mk E ![1, 0, 0, 0] (by intro h0; simpa using congrFun h0 0)
    let e1 : ℙ E (Fin 4 → E) := Projectivization.mk E ![0, 1, 0, 0] (by intro h0; simpa using congrFun h0 1)
    let e2 : ℙ E (Fin 4 → E) := Projectivization.mk E ![0, 0, 1, 0] (by intro h0; simpa using congrFun h0 2)
    let S : Set (ℙ E (Fin 4 → E)) :=
      {P | MvPolynomial.eval P.rep hE = 0 ∧ ∀ i : Fin 4, MvPolynomial.eval P.rep (MvPolynomial.pderiv i hE) = 0}
    (e0 ≠ e1 ∧ e1 ≠ e2 ∧ e0 ≠ e2) ∧
    (e0 ∈ S ∧ e1 ∈ S ∧ e2 ∈ S) ∧
    ((∀ s : F, ¬ (γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s)) → S = {e0, e1, e2}) ∧
    (∀ s : F, γ ≠ 0 → s ^ 2 = -nmK h3 γ → δ = -2 * s →
      let p4 : ℙ E (Fin 4 → E) :=
        Projectivization.mk E ![φ (algebraMap F K s * γ⁻¹),
          φ (algebraMap F K s * (frobHom (F := F) γ)⁻¹),
          φ (algebraMap F K s * (frobHom (F := F) (frobHom (F := F) γ))⁻¹), 1]
          (by intro h0; simpa using congrFun h0 3)
      p4 ∉ ({e0, e1, e2} : Set (ℙ E (Fin 4 → E))) ∧ S = {e0, e1, e2, p4}) := by
  intro hE e0 e1 e2 S
  have hcomp : φ.toRingHom.comp (algebraMap F K) = algebraMap F E := by
    ext a; exact φ.commutes a
  let c₀ : E := φ γ
  let c₁ : E := φ (frobHom (F := F) γ)
  let c₂ : E := φ (frobHom (F := F) (frobHom (F := F) γ))
  let dE : E := algebraMap F E δ
  have hhE : hE = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 3 ^ 2 * (MvPolynomial.C c₀ * MvPolynomial.X 0 +
        MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 2) +
      MvPolynomial.C dE * MvPolynomial.X 3 ^ 3 := by
    simp only [hE, canonicalPoly, map_add, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_C,
      c₀, c₁, c₂, dE, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ.commutes]
  have hp0 : MvPolynomial.pderiv 0 hE = MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.C c₀ * MvPolynomial.X 3 ^ 2 := by
    rw [hhE]; simp [MvPolynomial.pderiv_X]; ring
  have hp1 : MvPolynomial.pderiv 1 hE = MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.C c₁ * MvPolynomial.X 3 ^ 2 := by
    rw [hhE]; simp [MvPolynomial.pderiv_X]; ring
  have hp2 : MvPolynomial.pderiv 2 hE = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 3 ^ 2 := by
    rw [hhE]; simp [MvPolynomial.pderiv_X]; ring
  have hp3 : MvPolynomial.pderiv 3 hE = 2 * MvPolynomial.X 3 *
      (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 2) +
      3 * MvPolynomial.C dE * MvPolynomial.X 3 ^ 2 := by
    rw [hhE]; simp [MvPolynomial.pderiv_X]; ring
  have hhom_hE : hE.IsHomogeneous 3 := (canonicalPoly_isHomogeneous h3 γ δ).map _
  have hS_mk : ∀ (v : Fin 4 → E) (hv : v ≠ 0),
      Projectivization.mk E v hv ∈ S ↔
        (MvPolynomial.eval v hE = 0 ∧ ∀ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i hE) = 0) := by
    intro v hv
    obtain ⟨c, hc⟩ := rep_mk_eq E v hv
    simp only [S, Set.mem_ofPred_eq, hc, Units.smul_def, eval_smul_of_isHomogeneous hhom_hE,
      eval_smul_of_isHomogeneous (pderiv_isHomogeneous_two hhom_hE _), mul_eq_zero,
      pow_eq_zero_iff (by decide : 3 ≠ 0), pow_eq_zero_iff (by decide : 2 ≠ 0), Units.ne_zero, false_or]
  have hne_01 : e0 ≠ e1 := by
    intro h; rw [Projectivization.mk_eq_mk_iff] at h
    rcases h with ⟨c, hc⟩; have := congrFun hc 0; simp at this
  have hne_12 : e1 ≠ e2 := by
    intro h; rw [Projectivization.mk_eq_mk_iff] at h
    rcases h with ⟨c, hc⟩; have := congrFun hc 1; simp at this
  have hne_02 : e0 ≠ e2 := by
    intro h; rw [Projectivization.mk_eq_mk_iff] at h
    rcases h with ⟨c, hc⟩; have := congrFun hc 0; simp at this
  have he0 : e0 ∈ S := by
    rw [hS_mk]; refine ⟨by simp [hhE], fun i => ?_⟩
    fin_cases i <;> simp [hp0, hp1, hp2, hp3]
  have he1 : e1 ∈ S := by
    rw [hS_mk]; refine ⟨by simp [hhE], fun i => ?_⟩
    fin_cases i <;> simp [hp0, hp1, hp2, hp3]
  have he2 : e2 ∈ S := by
    rw [hS_mk]; refine ⟨by simp [hhE], fun i => ?_⟩
    fin_cases i <;> simp [hp0, hp1, hp2, hp3]
  -- Analyze any P ∈ S
  have hclassify : ∀ P ∈ S,
      P = e0 ∨ P = e1 ∨ P = e2 ∨
      (γ ≠ 0 ∧ ∃ s : F, s ^ 2 = -nmK h3 γ ∧ δ = -2 * s ∧
        P = Projectivization.mk E ![φ (algebraMap F K s * γ⁻¹),
          φ (algebraMap F K s * (frobHom (F := F) γ)⁻¹),
          φ (algebraMap F K s * (frobHom (F := F) (frobHom (F := F) γ))⁻¹), 1]
          (by intro h0; simpa using congrFun h0 3)) := by
    intro P hP
    let v := P.rep
    have hv_ne : v ≠ 0 := P.rep_nonzero
    have hfv : MvPolynomial.eval v hE = 0 := hP.1
    have h0v : v 1 * v 2 + c₀ * v 3 ^ 2 = 0 := by simpa [hp0] using hP.2 0
    have h1v : v 0 * v 2 + c₁ * v 3 ^ 2 = 0 := by simpa [hp1] using hP.2 1
    have h2v : v 0 * v 1 + c₂ * v 3 ^ 2 = 0 := by simpa [hp2] using hP.2 2
    by_cases hv3 : v 3 = 0
    · rw [hv3] at h0v h1v h2v
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h0v h1v h2v
      have hmk : P = Projectivization.mk E v hv_ne := (Projectivization.mk_rep P).symm
      by_cases hv0 : v 0 = 0
      · by_cases hv1 : v 1 = 0
        · have hv2 : v 2 ≠ 0 := by
            intro h2; apply hv_ne; ext i; fin_cases i <;> assumption
          right; right; left
          rw [hmk, Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 (v 2) hv2, ?_⟩
          ext i; fin_cases i <;> simp [hv0, hv1, hv3]
        · have hv2 : v 2 = 0 := (mul_eq_zero.mp h0v).resolve_left hv1
          right; left
          rw [hmk, Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 (v 1) hv1, ?_⟩
          ext i; fin_cases i <;> simp [hv0, hv2, hv3]
      · have hv1 : v 1 = 0 := (mul_eq_zero.mp h2v).resolve_left hv0
        have hv2 : v 2 = 0 := (mul_eq_zero.mp h1v).resolve_left hv0
        left
        rw [hmk, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (v 0) hv0, ?_⟩
        ext i; fin_cases i <;> simp [hv1, hv2, hv3]
    · -- Normalize w = (v 3)⁻¹ • v so w 3 = 1
      let w : Fin 4 → E := (v 3)⁻¹ • v
      have hw3 : w 3 = 1 := inv_mul_cancel₀ hv3
      have hw_ne : w ≠ 0 := by intro h0; have := congrFun h0 3; rw [hw3] at this; exact one_ne_zero this
      have hP_eq : P = Projectivization.mk E w hw_ne := by
        rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 (v 3) hv3, by ext i; simp [w, Units.smul_def, ← mul_assoc, mul_inv_cancel₀ hv3]; rfl⟩
      have hSw := (hS_mk w hw_ne).mp (hP_eq ▸ hP)
      have hfw : w 0 * w 1 * w 2 + (c₀ * w 0 + c₁ * w 1 + c₂ * w 2) + dE = 0 := by
        simpa [hhE, hw3] using hSw.1
      have h0w : w 1 * w 2 + c₀ = 0 := by simpa [hp0, hw3] using hSw.2 0
      have h1w : w 0 * w 2 + c₁ = 0 := by simpa [hp1, hw3] using hSw.2 1
      have h2w : w 0 * w 1 + c₂ = 0 := by simpa [hp2, hw3] using hSw.2 2
      rcases hcase with ⟨rfl, hδ⟩ | hγ
      · exfalso
        have hc0 : c₀ = 0 := by simp [c₀]
        have hc1 : c₁ = 0 := by simp [c₁]
        have hc2 : c₂ = 0 := by simp [c₂]
        rw [hc0] at h0w; rw [hc1] at h1w; rw [hc2] at h2w
        simp only [add_zero] at h0w h1w h2w
        rw [hc0, hc1, hc2] at hfw
        have hprod0 : w 0 * w 1 * w 2 = 0 := by
          rcases mul_eq_zero.mp h2w with h | h <;> simp [h]
        simp only [hprod0, zero_mul, add_zero, zero_add] at hfw
        exact hδ ((algebraMap F E).injective (by simpa [dE] using hfw))
      · right; right; right
        have hc0_ne : c₀ ≠ 0 := fun h => hγ (φ.injective (by simpa [c₀] using h))
        have hc1_ne : c₁ ≠ 0 := fun h => hγ (frobHom_injective (F := F) (φ.injective (by simpa [c₁] using h)))
        have hc2_ne : c₂ ≠ 0 := fun h => hγ (frobHom_injective (F := F) (frobHom_injective (F := F) (φ.injective (by simpa [c₂] using h))))
        have hc_prod : c₀ * c₁ * c₂ = algebraMap F E (nmK h3 γ) := by
          simp only [c₀, c₁, c₂, ← map_mul, ← algebraMap_nmK h3, φ.commutes]
        let sE : E := -(w 0 * w 1 * w 2)
        have hsE_sq : sE ^ 2 = -(algebraMap F E (nmK h3 γ)) := by
          have h1 : (w 1 * w 2) * (w 0 * w 2) * (w 0 * w 1) = (-c₀) * (-c₁) * (-c₂) := by
            rw [show w 1 * w 2 = -c₀ by linear_combination h0w,
                show w 0 * w 2 = -c₁ by linear_combination h1w,
                show w 0 * w 1 = -c₂ by linear_combination h2w]
          have h2 : sE ^ 2 = (w 1 * w 2) * (w 0 * w 2) * (w 0 * w 1) := by simp only [sE]; ring
          rw [h2, h1, ← hc_prod]; ring
        have hcw0 : c₀ * w 0 = sE := by
          simp only [sE]; linear_combination w 0 * h0w
        have hcw1 : c₁ * w 1 = sE := by
          simp only [sE]; linear_combination w 1 * h1w
        have hcw2 : c₂ * w 2 = sE := by
          simp only [sE]; linear_combination w 2 * h2w
        have hd_eq : dE = -2 * sE := by
          have hsum : c₀ * w 0 + c₁ * w 1 + c₂ * w 2 = 3 * sE := by rw [hcw0, hcw1, hcw2]; ring
          rw [hsum] at hfw
          have hwprod : w 0 * w 1 * w 2 = -sE := by simp [sE]
          rw [hwprod] at hfw
          linear_combination hfw
        have hsE_in_F : ∃ s : F, algebraMap F E s = sE := by
          by_cases h2 : (2 : F) = 0
          · -- In char 2, squaring on finite field F is injective hence surjective
            have := Fintype.ofFinite F
            have hsq_inj : Function.Injective (fun x : F => x ^ 2) := by
              intro x y hxy
              have hdiff : (x - y) ^ 2 = 0 := by linear_combination hxy - (x * y - y ^ 2) * h2
              exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
            obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.mp hsq_inj) (-nmK h3 γ)
            dsimp only at hs
            refine ⟨s, ?_⟩
            have h2E : (2 : E) = 0 := by
              rw [← map_ofNat (algebraMap F E) 2, h2, map_zero]
            have hdiff : (algebraMap F E s - sE) ^ 2 = 0 := by
              have hsq : algebraMap F E s ^ 2 = sE ^ 2 := by rw [← map_pow, hs, map_neg, hsE_sq]
              linear_combination hsq - (algebraMap F E s * sE - sE ^ 2) * h2E
            exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
          · refine ⟨-δ * (2 : F)⁻¹, ?_⟩
            have h2E : (2 : E) ≠ 0 := by
              intro h; apply h2; apply (algebraMap F E).injective
              rw [map_ofNat, map_zero]; exact h
            apply mul_left_cancel₀ h2E
            rw [map_mul, map_neg, map_inv₀, map_ofNat]
            have : (2 : E) * (-dE * (2 : E)⁻¹) = -dE := by
              rw [mul_comm (-dE) (2 : E)⁻¹, ← mul_assoc, mul_inv_cancel₀ h2E, one_mul]
            change (2 : E) * (-dE * (2 : E)⁻¹) = (2 : E) * sE
            rw [this, hd_eq]; ring
        obtain ⟨s, hs⟩ := hsE_in_F
        have hs_sq : s ^ 2 = -nmK h3 γ := by
          apply (algebraMap F E).injective
          rw [map_pow, map_neg, hs, hsE_sq]
        have hδ_eq : δ = -2 * s := by
          apply (algebraMap F E).injective
          have h1 : algebraMap F E (-2 * s) = -2 * sE := by
            rw [map_mul, map_neg, map_ofNat, hs]
          rw [h1]; exact hd_eq
        refine ⟨hγ, s, hs_sq, hδ_eq, ?_⟩
        rw [hP_eq]
        congr 1
        ext i; fin_cases i
        · simp only [map_mul, map_inv₀, φ.commutes, hs]
          calc w 0 = c₀⁻¹ * (c₀ * w 0) := by rw [← mul_assoc, inv_mul_cancel₀ hc0_ne, one_mul]
            _ = c₀⁻¹ * sE := by rw [hcw0]
            _ = sE * c₀⁻¹ := mul_comm _ _
        · simp only [map_mul, map_inv₀, φ.commutes, hs]
          calc w 1 = c₁⁻¹ * (c₁ * w 1) := by rw [← mul_assoc, inv_mul_cancel₀ hc1_ne, one_mul]
            _ = c₁⁻¹ * sE := by rw [hcw1]
            _ = sE * c₁⁻¹ := mul_comm _ _
        · simp only [map_mul, map_inv₀, φ.commutes, hs]
          calc w 2 = c₂⁻¹ * (c₂ * w 2) := by rw [← mul_assoc, inv_mul_cancel₀ hc2_ne, one_mul]
            _ = c₂⁻¹ * sE := by rw [hcw2]
            _ = sE * c₂⁻¹ := mul_comm _ _
        · simp [hw3]
  refine ⟨⟨hne_01, hne_12, hne_02⟩, ⟨he0, he1, he2⟩, ?_, ?_⟩
  · intro hno
    ext P
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hP
      rcases hclassify P hP with rfl | rfl | rfl | ⟨hγ, s, hs1, hs2, _⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd ⟨hγ, hs1, hs2⟩ (hno s)
    · rintro (rfl | rfl | rfl) <;> assumption
  · intro s hγ hs_sq hδ_eq p4
    have hp4_not : p4 ∉ ({e0, e1, e2} : Set (ℙ E (Fin 4 → E))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h; rw [Projectivization.mk_eq_mk_iff] at h
        rcases h with ⟨c, hc⟩; have := congrFun hc 3; simp at this
      · intro h; rw [Projectivization.mk_eq_mk_iff] at h
        rcases h with ⟨c, hc⟩; have := congrFun hc 3; simp at this
      · intro h; rw [Projectivization.mk_eq_mk_iff] at h
        rcases h with ⟨c, hc⟩; have := congrFun hc 3; simp at this
    have hc0_ne : c₀ ≠ 0 := fun h => hγ (φ.injective (by simpa [c₀] using h))
    have hc1_ne : c₁ ≠ 0 := fun h => hγ (frobHom_injective (F := F) (φ.injective (by simpa [c₁] using h)))
    have hc2_ne : c₂ ≠ 0 := fun h => hγ (frobHom_injective (F := F) (frobHom_injective (F := F) (φ.injective (by simpa [c₂] using h))))
    have hc_prod : c₀ * c₁ * c₂ = algebraMap F E (nmK h3 γ) := by
      simp only [c₀, c₁, c₂, ← map_mul, ← algebraMap_nmK h3, φ.commutes]
    have hsE_sq : (algebraMap F E s) ^ 2 = -(c₀ * c₁ * c₂) := by
      rw [hc_prod, ← map_pow, hs_sq, map_neg]
    have hdE_eq : dE = -2 * algebraMap F E s := by
      simp only [dE, hδ_eq, map_mul, map_neg, map_ofNat]
    have hp4_mem : p4 ∈ S := by
      rw [hS_mk]
      have h0 : φ (algebraMap F K s * γ⁻¹) = algebraMap F E s * c₀⁻¹ := by simp [c₀, φ.commutes]
      have h1 : φ (algebraMap F K s * (frobHom (F := F) γ)⁻¹) = algebraMap F E s * c₁⁻¹ := by simp [c₁, φ.commutes]
      have h2 : φ (algebraMap F K s * (frobHom (F := F) (frobHom (F := F) γ))⁻¹) = algebraMap F E s * c₂⁻¹ := by simp [c₂, φ.commutes]
      constructor
      · simp only [hhE, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, h0, h1, h2, one_pow, one_mul, mul_one]
        have hm0 : c₀ * (algebraMap F E s * c₀⁻¹) = algebraMap F E s := by
          rw [mul_comm (algebraMap F E s) c₀⁻¹, ← mul_assoc, mul_inv_cancel₀ hc0_ne, one_mul]
        have hm1 : c₁ * (algebraMap F E s * c₁⁻¹) = algebraMap F E s := by
          rw [mul_comm (algebraMap F E s) c₁⁻¹, ← mul_assoc, mul_inv_cancel₀ hc1_ne, one_mul]
        have hm2 : c₂ * (algebraMap F E s * c₂⁻¹) = algebraMap F E s := by
          rw [mul_comm (algebraMap F E s) c₂⁻¹, ← mul_assoc, mul_inv_cancel₀ hc2_ne, one_mul]
        have hprod : (algebraMap F E s * c₀⁻¹) * (algebraMap F E s * c₁⁻¹) * (algebraMap F E s * c₂⁻¹) =
            -(algebraMap F E s) := by
          have hc_ne : c₀ * c₁ * c₂ ≠ 0 := mul_ne_zero (mul_ne_zero hc0_ne hc1_ne) hc2_ne
          apply mul_right_cancel₀ hc_ne
          have hinv : ((algebraMap F E s * c₀⁻¹) * (algebraMap F E s * c₁⁻¹) * (algebraMap F E s * c₂⁻¹)) *
              (c₀ * c₁ * c₂) = (algebraMap F E s) ^ 3 := by
            field_simp [hc0_ne, hc1_ne, hc2_ne]
          rw [hinv, pow_succ, hsE_sq]; ring
        rw [hm0, hm1, hm2, hprod, hdE_eq]; ring
      · intro i; fin_cases i
        · change MvPolynomial.eval _ (MvPolynomial.pderiv 0 hE) = 0
          simp only [hp0, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, h1, h2, one_pow, mul_one]
          have hinv : (algebraMap F E s * c₁⁻¹) * (algebraMap F E s * c₂⁻¹) = -c₀ := by
            apply mul_right_cancel₀ (mul_ne_zero hc1_ne hc2_ne)
            have : (algebraMap F E s * c₁⁻¹) * (algebraMap F E s * c₂⁻¹) * (c₁ * c₂) = (algebraMap F E s) ^ 2 := by
              field_simp [hc1_ne, hc2_ne]
            rw [this, hsE_sq]; ring
          rw [hinv, neg_add_cancel]
        · change MvPolynomial.eval _ (MvPolynomial.pderiv 1 hE) = 0
          simp only [hp1, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, h0, h2, one_pow, mul_one]
          have hinv : (algebraMap F E s * c₀⁻¹) * (algebraMap F E s * c₂⁻¹) = -c₁ := by
            apply mul_right_cancel₀ (mul_ne_zero hc0_ne hc2_ne)
            have : (algebraMap F E s * c₀⁻¹) * (algebraMap F E s * c₂⁻¹) * (c₀ * c₂) = (algebraMap F E s) ^ 2 := by
              field_simp [hc0_ne, hc2_ne]
            rw [this, hsE_sq]; ring
          rw [hinv, neg_add_cancel]
        · change MvPolynomial.eval _ (MvPolynomial.pderiv 2 hE) = 0
          simp only [hp2, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, h0, h1, one_pow, mul_one]
          have hinv : (algebraMap F E s * c₀⁻¹) * (algebraMap F E s * c₁⁻¹) = -c₂ := by
            apply mul_right_cancel₀ (mul_ne_zero hc0_ne hc1_ne)
            have : (algebraMap F E s * c₀⁻¹) * (algebraMap F E s * c₁⁻¹) * (c₀ * c₁) = (algebraMap F E s) ^ 2 := by
              field_simp [hc0_ne, hc1_ne]
            rw [this, hsE_sq]; ring
          rw [hinv, neg_add_cancel]
        · change MvPolynomial.eval _ (MvPolynomial.pderiv 3 hE) = 0
          simp only [hp3, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, h0, h1, h2, one_pow, mul_one]
          have hm0 : c₀ * (algebraMap F E s * c₀⁻¹) = algebraMap F E s := by
            rw [mul_comm (algebraMap F E s) c₀⁻¹, ← mul_assoc, mul_inv_cancel₀ hc0_ne, one_mul]
          have hm1 : c₁ * (algebraMap F E s * c₁⁻¹) = algebraMap F E s := by
            rw [mul_comm (algebraMap F E s) c₁⁻¹, ← mul_assoc, mul_inv_cancel₀ hc1_ne, one_mul]
          have hm2 : c₂ * (algebraMap F E s * c₂⁻¹) = algebraMap F E s := by
            rw [mul_comm (algebraMap F E s) c₂⁻¹, ← mul_assoc, mul_inv_cancel₀ hc2_ne, one_mul]
          rw [hm0, hm1, hm2, hdE_eq]; ring
    refine ⟨hp4_not, ?_⟩
    ext P
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hP
      rcases hclassify P hP with rfl | rfl | rfl | ⟨_, s', hs'1, hs'2, hPeq⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · right; right; right
        have hs_eq : s' = s := by
          by_cases h2 : (2 : F) = 0
          · have hdiff : (s' - s) ^ 2 = 0 := by
              linear_combination hs'1 - hs_sq - (s' * s - s ^ 2) * h2
            exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
          · apply mul_left_cancel₀ h2
            linear_combination -(hs'2.symm.trans hδ_eq)
        subst hs_eq
        exact hPeq
    · rintro (rfl | rfl | rfl | rfl) <;> assumption

private lemma finsupp4_ne_of_apply {m₁ m₂ : Fin 4 →₀ ℕ} (i : Fin 4) (h : m₁ i ≠ m₂ i) : m₁ ≠ m₂ :=
  fun heq => h (congrArg (fun f => f i) heq)

private lemma cubic_8_coeff {R : Type} [CommRing R] (a0 a1 a2 a3 a4 a5 a6 a7 : R) :
    let p : MvPolynomial (Fin 4) R :=
      MvPolynomial.C a0 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 3 * (MvPolynomial.C a1 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.C a2 * MvPolynomial.X 2 * MvPolynomial.X 0 +
        MvPolynomial.C a3 * MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.X 3 ^ 2 * (MvPolynomial.C a4 * MvPolynomial.X 0 +
        MvPolynomial.C a5 * MvPolynomial.X 1 + MvPolynomial.C a6 * MvPolynomial.X 2) +
      MvPolynomial.C a7 * MvPolynomial.X 3 ^ 3
    p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) = a0 ∧
    p.coeff (Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) = a1 ∧
    p.coeff (Finsupp.single 2 1 + Finsupp.single 0 1 + Finsupp.single 3 1) = a2 ∧
    p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1) = a3 ∧
    p.coeff (Finsupp.single 0 1 + Finsupp.single 3 2) = a4 ∧
    p.coeff (Finsupp.single 1 1 + Finsupp.single 3 2) = a5 ∧
    p.coeff (Finsupp.single 2 1 + Finsupp.single 3 2) = a6 ∧
    p.coeff (Finsupp.single 3 3) = a7 := by
  intro p
  let m012 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  let m123 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  let m203 : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 0 1 + Finsupp.single 3 1
  let m013 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1
  let m033 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 3 2
  let m133 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 2
  let m233 : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 2
  let m333 : Fin 4 →₀ ℕ := Finsupp.single 3 3
  have hp : p =
      MvPolynomial.monomial m012 a0 + MvPolynomial.monomial m123 a1 + MvPolynomial.monomial m203 a2 +
      MvPolynomial.monomial m013 a3 + MvPolynomial.monomial m033 a4 + MvPolynomial.monomial m133 a5 +
      MvPolynomial.monomial m233 a6 + MvPolynomial.monomial m333 a7 := by
    simp only [p, m012, m123, m203, m013, m033, m133, m233, m333, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    simp
    ring
  have hcheck : ∀ m : Fin 4 →₀ ℕ,
      p.coeff m =
        (if m012 = m then a0 else 0) + (if m123 = m then a1 else 0) +
        (if m203 = m then a2 else 0) + (if m013 = m then a3 else 0) +
        (if m033 = m then a4 else 0) + (if m133 = m then a5 else 0) +
        (if m233 = m then a6 else 0) + (if m333 = m then a7 else 0) := by
    intro m; rw [hp]; simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
  have hne : ∀ (m₁ m₂ : Fin 4 →₀ ℕ) (i : Fin 4), m₁ i ≠ m₂ i → m₁ ≠ m₂ :=
    fun _ _ i hi heq => hi (congrArg (fun f => f i) heq)
  have h01 : m012 ≠ m123 := hne _ _ 0 (by simp [m012, m123])
  have h02 : m012 ≠ m203 := hne _ _ 1 (by simp [m012, m203])
  have h03 : m012 ≠ m013 := hne _ _ 2 (by simp [m012, m013])
  have h04 : m012 ≠ m033 := hne _ _ 1 (by simp [m012, m033])
  have h05 : m012 ≠ m133 := hne _ _ 0 (by simp [m012, m133])
  have h06 : m012 ≠ m233 := hne _ _ 0 (by simp [m012, m233])
  have h07 : m012 ≠ m333 := hne _ _ 0 (by simp [m012, m333])
  have h12 : m123 ≠ m203 := hne _ _ 0 (by simp [m123, m203])
  have h13 : m123 ≠ m013 := hne _ _ 0 (by simp [m123, m013])
  have h14 : m123 ≠ m033 := hne _ _ 0 (by simp [m123, m033])
  have h15 : m123 ≠ m133 := hne _ _ 2 (by simp [m123, m133])
  have h16 : m123 ≠ m233 := hne _ _ 1 (by simp [m123, m233])
  have h17 : m123 ≠ m333 := hne _ _ 1 (by simp [m123, m333])
  have h23 : m203 ≠ m013 := hne _ _ 1 (by simp [m203, m013])
  have h24 : m203 ≠ m033 := hne _ _ 2 (by simp [m203, m033])
  have h25 : m203 ≠ m133 := hne _ _ 0 (by simp [m203, m133])
  have h26 : m203 ≠ m233 := hne _ _ 0 (by simp [m203, m233])
  have h27 : m203 ≠ m333 := hne _ _ 0 (by simp [m203, m333])
  have h34 : m013 ≠ m033 := hne _ _ 1 (by simp [m013, m033])
  have h35 : m013 ≠ m133 := hne _ _ 0 (by simp [m013, m133])
  have h36 : m013 ≠ m233 := hne _ _ 0 (by simp [m013, m233])
  have h37 : m013 ≠ m333 := hne _ _ 0 (by simp [m013, m333])
  have h45 : m033 ≠ m133 := hne _ _ 0 (by simp [m033, m133])
  have h46 : m033 ≠ m233 := hne _ _ 0 (by simp [m033, m233])
  have h47 : m033 ≠ m333 := hne _ _ 0 (by simp [m033, m333])
  have h56 : m133 ≠ m233 := hne _ _ 1 (by simp [m133, m233])
  have h57 : m133 ≠ m333 := hne _ _ 1 (by simp [m133, m333])
  have h67 : m233 ≠ m333 := hne _ _ 2 (by simp [m233, m333])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change p.coeff m012 = a0; rw [hcheck]
    simp only [ite_true, if_neg h01.symm, if_neg h02.symm, if_neg h03.symm, if_neg h04.symm, if_neg h05.symm, if_neg h06.symm, if_neg h07.symm, add_zero]
  · change p.coeff m123 = a1; rw [hcheck]
    simp only [ite_true, if_neg h01, if_neg h12.symm, if_neg h13.symm, if_neg h14.symm, if_neg h15.symm, if_neg h16.symm, if_neg h17.symm, add_zero, zero_add]
  · change p.coeff m203 = a2; rw [hcheck]
    simp only [ite_true, if_neg h02, if_neg h12, if_neg h23.symm, if_neg h24.symm, if_neg h25.symm, if_neg h26.symm, if_neg h27.symm, add_zero, zero_add]
  · change p.coeff m013 = a3; rw [hcheck]
    simp only [ite_true, if_neg h03, if_neg h13, if_neg h23, if_neg h34.symm, if_neg h35.symm, if_neg h36.symm, if_neg h37.symm, add_zero, zero_add]
  · change p.coeff m033 = a4; rw [hcheck]
    simp only [ite_true, if_neg h04, if_neg h14, if_neg h24, if_neg h34, if_neg h45.symm, if_neg h46.symm, if_neg h47.symm, add_zero, zero_add]
  · change p.coeff m133 = a5; rw [hcheck]
    simp only [ite_true, if_neg h05, if_neg h15, if_neg h25, if_neg h35, if_neg h45, if_neg h56.symm, if_neg h57.symm, add_zero, zero_add]
  · change p.coeff m233 = a6; rw [hcheck]
    simp only [ite_true, if_neg h06, if_neg h16, if_neg h26, if_neg h36, if_neg h46, if_neg h56, if_neg h67.symm, add_zero, zero_add]
  · change p.coeff m333 = a7; rw [hcheck]
    simp only [ite_true, if_neg h07, if_neg h17, if_neg h27, if_neg h37, if_neg h47, if_neg h57, if_neg h67, add_zero, zero_add]

private lemma cubic_vanishing_monomials (g : MvPolynomial (Fin 4) K) (hg_hom : g.IsHomogeneous 3)
    (hsing_g : ∀ k : Fin 3,
      MvPolynomial.eval (Pi.single k.castSucc (1 : K)) g = 0 ∧
      ∀ j : Fin 4, MvPolynomial.eval (Pi.single k.castSucc (1 : K)) (MvPolynomial.pderiv j g) = 0) :
    ∃ αK b₀ b₁ b₂ c₀ c₁ c₂ dK : K,
      g =
        MvPolynomial.C αK * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 3 * (MvPolynomial.C b₀ * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.C b₁ * MvPolynomial.X 2 * MvPolynomial.X 0 +
          MvPolynomial.C b₂ * MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.X 3 ^ 2 * (MvPolynomial.C c₀ * MvPolynomial.X 0 +
          MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 2) +
        MvPolynomial.C dK * MvPolynomial.X 3 ^ 3 := by
  have hdeg_le_one : ∀ m ∈ g.support, ∀ k : Fin 3, m k.castSucc ≤ 1 := by
    intro m hm k
    have hsum_all : ∑ i : Fin 4, m i = 3 := by
      have h1 := hg_hom (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
      simpa using h1
    by_contra hgt; push Not at hgt
    have hmk : m k.castSucc = 2 ∨ m k.castSucc = 3 := by
      have : m k.castSucc ≤ ∑ i : Fin 4, m i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    rcases hmk with h2 | h3'
    · have hsum_er : ∑ j ∈ Finset.univ.erase k.castSucc, m j = 1 := by
        have hadd : m k.castSucc + ∑ j ∈ Finset.univ.erase k.castSucc, m j = ∑ j : Fin 4, m j :=
          Finset.add_sum_erase Finset.univ (fun l => m l) (Finset.mem_univ k.castSucc)
        rw [hsum_all] at hadd; omega
      obtain ⟨j, hj_mem, hj1⟩ : ∃ j ∈ Finset.univ.erase k.castSucc, m j = 1 := by
        by_contra hno; push Not at hno
        have hall0 : ∀ j ∈ Finset.univ.erase k.castSucc, m j = 0 := by
          intro j hj
          have hle : m j ≤ ∑ l ∈ Finset.univ.erase k.castSucc, m l :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
          have hne := hno j hj
          rw [hsum_er] at hle; omega
        rw [Finset.sum_eq_zero hall0] at hsum_er; omega
      have hjk : j ≠ k.castSucc := (Finset.mem_erase.mp hj_mem).1
      have hm_eq : m = Finsupp.single k.castSucc 2 + Finsupp.single j 1 := by
        ext i
        by_cases hik : i = k.castSucc
        · subst hik; simp [h2, Finsupp.single_eq_of_ne hjk.symm]
        · by_cases hij : i = j
          · subst hij; simp [hj1, Finsupp.single_eq_of_ne hjk]
          · have hi_mem : i ∈ (Finset.univ.erase k.castSucc).erase j :=
              Finset.mem_erase.mpr ⟨hij, Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩⟩
            have hle : m i ≤ ∑ l ∈ (Finset.univ.erase k.castSucc).erase j, m l :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_mem
            have hadd : m j + ∑ l ∈ (Finset.univ.erase k.castSucc).erase j, m l =
                ∑ l ∈ Finset.univ.erase k.castSucc, m l :=
              Finset.add_sum_erase (Finset.univ.erase k.castSucc) (fun l => m l) hj_mem
            rw [hsum_er] at hadd
            simp [Finsupp.single_eq_of_ne hik, Finsupp.single_eq_of_ne hij]; omega
      have hev := (hsing_g k).2 j
      have heval_pderiv : MvPolynomial.eval (Pi.single k.castSucc (1 : K)) (MvPolynomial.pderiv j g) = g.coeff m := by
        rw [g.as_sum, map_sum, map_sum]
        rw [Finset.sum_eq_single m]
        · rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial, hm_eq]
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hjk,
            zero_add, Nat.cast_one, mul_one, add_tsub_cancel_right]
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rw [Finset.prod_eq_single k.castSucc]
          · simp
          · intro i _ hik; simp [Finsupp.single_eq_of_ne hik]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro m' hm' hne
          rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial]
          by_cases hm'j : m' j = 0
          · simp [hm'j]
          · have hsum' : ∑ i : Fin 4, m' i = 3 := by
              have h1 := hg_hom (MvPolynomial.mem_support_iff.mp hm')
              rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
              simpa using h1
            let dm' : Fin 4 →₀ ℕ := m' - Finsupp.single j 1
            have hex_l : ∃ l : Fin 4, l ≠ k.castSucc ∧ dm' l ≠ 0 := by
              by_contra hall; push Not at hall
              have hmj1 : m' j = 1 := by
                have := hall j hjk
                simp only [dm', Finsupp.tsub_apply, Finsupp.single_eq_same] at this
                omega
              have hrest : ∀ l : Fin 4, l ≠ k.castSucc → l ≠ j → m' l = 0 := by
                intro l hlk hlj
                have := hall l hlk
                simpa [dm', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hlj] using this
              have hother : ∑ l ∈ Finset.univ.erase k.castSucc, m' l = 1 := by
                rw [← Finset.add_sum_erase _ _ hj_mem]
                have h0 : ∑ l ∈ (Finset.univ.erase k.castSucc).erase j, m' l = 0 :=
                  Finset.sum_eq_zero fun l hl =>
                    hrest l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
                omega
              have hk2 : m' k.castSucc = 2 := by
                have hadd : m' k.castSucc + ∑ l ∈ Finset.univ.erase k.castSucc, m' l = ∑ l : Fin 4, m' l :=
                  Finset.add_sum_erase Finset.univ (fun l => m' l) (Finset.mem_univ k.castSucc)
                rw [hother, hsum'] at hadd; omega
              have hm'_eq : m' = Finsupp.single k.castSucc 2 + Finsupp.single j 1 := by
                ext i
                by_cases hik : i = k.castSucc
                · subst hik; simp [hk2, Finsupp.single_eq_of_ne hjk.symm]
                · by_cases hij : i = j
                  · subst hij; simp [hmj1, Finsupp.single_eq_of_ne hjk]
                  · simp [hrest i hik hij, Finsupp.single_eq_of_ne hik, Finsupp.single_eq_of_ne hij]
              exact hne (hm'_eq.trans hm_eq.symm)
            obtain ⟨l, hlk, hl_ne⟩ := hex_l
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            have hprod0 : (∏ i : Fin 4, ((Pi.single k.castSucc (1 : K) : Fin 4 → K) i) ^ (dm' i)) = (0 : K) :=
              Finset.prod_eq_zero (Finset.mem_univ l) (by rw [Pi.single_eq_of_ne hlk, zero_pow hl_ne])
            change g.coeff m' * ↑(m' j) * (∏ i : Fin 4, ((Pi.single k.castSucc (1 : K) : Fin 4 → K) i) ^ (dm' i)) = 0
            rw [hprod0, mul_zero]
        · intro hnot; exact absurd hm hnot
      rw [heval_pderiv] at hev
      exact MvPolynomial.mem_support_iff.mp hm hev
    · have hm_eq : m = Finsupp.single k.castSucc 3 := by
        ext i
        by_cases hik : i = k.castSucc
        · subst hik; simp [h3']
        · have hle : m i ≤ ∑ l ∈ Finset.univ.erase k.castSucc, m l :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩)
          have hadd : m k.castSucc + ∑ l ∈ Finset.univ.erase k.castSucc, m l = ∑ l : Fin 4, m l :=
            Finset.add_sum_erase Finset.univ (fun l => m l) (Finset.mem_univ k.castSucc)
          rw [hsum_all] at hadd
          simp [Finsupp.single_eq_of_ne hik]; omega
      have hev := (hsing_g k).1
      have heval_g : MvPolynomial.eval (Pi.single k.castSucc (1 : K)) g = g.coeff m := by
        rw [g.as_sum, map_sum]
        rw [Finset.sum_eq_single m]
        · rw [MvPolynomial.eval_monomial, hm_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rw [Finset.prod_eq_single k.castSucc]
          · simp
          · intro i _ hik; simp [Finsupp.single_eq_of_ne hik]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro m' hm' hne
          rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          have hsum' : ∑ i : Fin 4, m' i = 3 := by
            have h1 := hg_hom (MvPolynomial.mem_support_iff.mp hm')
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
            simpa using h1
          have hex_l : ∃ l : Fin 4, l ≠ k.castSucc ∧ m' l ≠ 0 := by
            by_contra hall; push Not at hall
            have hsum0 : ∑ l ∈ Finset.univ.erase k.castSucc, m' l = 0 :=
              Finset.sum_eq_zero fun l hl => hall l (Finset.mem_erase.mp hl).1
            have hk3 : m' k.castSucc = 3 := by
              have hadd : m' k.castSucc + ∑ l ∈ Finset.univ.erase k.castSucc, m' l = ∑ l : Fin 4, m' l :=
                Finset.add_sum_erase Finset.univ (fun l => m' l) (Finset.mem_univ k.castSucc)
              rw [hsum0, hsum'] at hadd; omega
            have hm'_eq : m' = Finsupp.single k.castSucc 3 := by
              ext i; by_cases hik : i = k.castSucc
              · subst hik; simp [hk3]
              · simp [hall i hik, Finsupp.single_eq_of_ne hik]
            exact hne (hm'_eq.trans hm_eq.symm)
          obtain ⟨l, hlk, hl_ne⟩ := hex_l
          rw [Finset.prod_eq_zero (Finset.mem_univ l) (by rw [Pi.single_eq_of_ne hlk, zero_pow hl_ne]), mul_zero]
        · intro hnot; exact absurd hm hnot
      rw [heval_g] at hev
      exact MvPolynomial.mem_support_iff.mp hm hev
  let m012 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  let m123 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  let m203 : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 0 1 + Finsupp.single 3 1
  let m013 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1
  let m033 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 3 2
  let m133 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 2
  let m233 : Fin 4 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 2
  let m333 : Fin 4 →₀ ℕ := Finsupp.single 3 3
  refine ⟨g.coeff m012, g.coeff m123, g.coeff m203, g.coeff m013, g.coeff m033, g.coeff m133, g.coeff m233, g.coeff m333, ?_⟩
  have h8 := cubic_8_coeff (g.coeff m012) (g.coeff m123) (g.coeff m203) (g.coeff m013)
    (g.coeff m033) (g.coeff m133) (g.coeff m233) (g.coeff m333)
  ext m
  by_cases hm : m ∈ g.support
  · have h0 : m 0 ≤ 1 := hdeg_le_one m hm 0
    have h1 : m 1 ≤ 1 := hdeg_le_one m hm 1
    have h2 : m 2 ≤ 1 := hdeg_le_one m hm 2
    have hsum : m 0 + m 1 + m 2 + m 3 = 3 := by
      have hs := hg_hom (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hs
      simpa using hs
    have hcases : m = m012 ∨ m = m123 ∨ m = m203 ∨ m = m013 ∨
        m = m033 ∨ m = m133 ∨ m = m233 ∨ m = m333 := by
      rcases (show m 0 = 0 ∨ m 0 = 1 by omega) with h0' | h0' <;>
      rcases (show m 1 = 0 ∨ m 1 = 1 by omega) with h1' | h1' <;>
      rcases (show m 2 = 0 ∨ m 2 = 1 by omega) with h2' | h2'
      · right; right; right; right; right; right; right
        ext i; fin_cases i <;> simp [m333] <;> omega
      · right; right; right; right; right; right; left
        ext i; fin_cases i <;> simp [m233] <;> omega
      · right; right; right; right; right; left
        ext i; fin_cases i <;> simp [m133] <;> omega
      · right; left
        ext i; fin_cases i <;> simp [m123] <;> omega
      · right; right; right; right; left
        ext i; fin_cases i <;> simp [m033] <;> omega
      · right; right; left
        ext i; fin_cases i <;> simp [m203] <;> omega
      · right; right; right; left
        ext i; fin_cases i <;> simp [m013] <;> omega
      · left
        ext i; fin_cases i <;> simp [m012] <;> omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h8.1.symm
    · exact h8.2.1.symm
    · exact h8.2.2.1.symm
    · exact h8.2.2.2.1.symm
    · exact h8.2.2.2.2.1.symm
    · exact h8.2.2.2.2.2.1.symm
    · exact h8.2.2.2.2.2.2.1.symm
    · exact h8.2.2.2.2.2.2.2.symm
  · have hg0 : g.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hg0]
    have hmon_eq :
        MvPolynomial.C (g.coeff m012) * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 3 * (MvPolynomial.C (g.coeff m123) * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.C (g.coeff m203) * MvPolynomial.X 2 * MvPolynomial.X 0 +
          MvPolynomial.C (g.coeff m013) * MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.X 3 ^ 2 * (MvPolynomial.C (g.coeff m033) * MvPolynomial.X 0 +
          MvPolynomial.C (g.coeff m133) * MvPolynomial.X 1 + MvPolynomial.C (g.coeff m233) * MvPolynomial.X 2) +
        MvPolynomial.C (g.coeff m333) * MvPolynomial.X 3 ^ 3 =
        MvPolynomial.monomial m012 (g.coeff m012) + MvPolynomial.monomial m123 (g.coeff m123) +
        MvPolynomial.monomial m203 (g.coeff m203) + MvPolynomial.monomial m013 (g.coeff m013) +
        MvPolynomial.monomial m033 (g.coeff m033) + MvPolynomial.monomial m133 (g.coeff m133) +
        MvPolynomial.monomial m233 (g.coeff m233) + MvPolynomial.monomial m333 (g.coeff m333) := by
      simp only [m012, m123, m203, m013, m033, m133, m233, m333, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      simp
      ring
    rw [hmon_eq]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
    have hite : ∀ m' : Fin 4 →₀ ℕ, (if m' = m then g.coeff m' else 0) = 0 := fun m' => by
      by_cases h : m' = m <;> simp [h, hg0]
    simp only [hite, add_zero]

private lemma canonical_reduction_points_card (h3 : Module.finrank F K = 3)
    (f : MvPolynomial (Fin 4) F) (hf_hom : f.IsHomogeneous 3)
    (M_tot : Matrix (Fin 4) (Fin 4) K) (αK : K) (hαK_ne : αK ≠ 0) (γ : K) (δ : F)
    (hlin_canon : linSubst M_tot (MvPolynomial.map (algebraMap F K) f) =
      MvPolynomial.C αK * canonicalPoly h3 γ δ)
    (ΨEquiv : (K × F) ≃ₗ[F] (Fin 4 → F))
    (hΨFun : ∀ (p : K × F) (i : Fin 4),
      algebraMap F K (ΨEquiv p i) =
        M_tot.mulVec ![p.1, frobHom (F := F) p.1, frobHom (F := F) (frobHom (F := F) p.1),
          algebraMap F K p.2] i) :
    Nat.card (points F f) = Nat.card {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} := by
  have heval_Ψ : ∀ (y : K) (w : F),
      MvPolynomial.eval (ΨEquiv (y, w)) f = 0 ↔
        nmK h3 y + w ^ 2 * trK h3 (γ * y) + δ * w ^ 3 = 0 := by
    intro y w
    constructor <;> intro h0
    · apply (algebraMap F K).injective
      rw [map_zero, map_add, map_add, map_mul, map_mul, map_pow, map_pow, algebraMap_nmK, algebraMap_trK]
      have hfK : MvPolynomial.eval (fun i => algebraMap F K (ΨEquiv (y, w) i))
          (MvPolynomial.map (algebraMap F K) f) = 0 := by
        rw [eval_map_comp, h0, map_zero]
      have hvec : (fun i => algebraMap F K (ΨEquiv (y, w) i)) =
          M_tot.mulVec ![y, frobHom (F := F) y, frobHom (F := F) (frobHom (F := F) y), algebraMap F K w] :=
        funext (hΨFun (y, w))
      rw [hvec, ← eval_linSubst, hlin_canon, map_mul, MvPolynomial.eval_C, mul_eq_zero] at hfK
      have hcan := hfK.resolve_left hαK_ne
      simp only [canonicalPoly, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] at hcan
      simp only [map_mul]
      linear_combination hcan
    · apply (algebraMap F K).injective
      rw [map_zero, ← eval_map_comp]
      have hvec : (fun i => algebraMap F K (ΨEquiv (y, w) i)) =
          M_tot.mulVec ![y, frobHom (F := F) y, frobHom (F := F) (frobHom (F := F) y), algebraMap F K w] :=
        funext (hΨFun (y, w))
      rw [hvec, ← eval_linSubst, hlin_canon, map_mul, MvPolynomial.eval_C]
      have h0K := congrArg (algebraMap F K) h0
      simp only [map_zero, map_add, map_mul, map_pow, algebraMap_nmK, algebraMap_trK] at h0K
      have hcan : MvPolynomial.eval ![y, frobHom (F := F) y, frobHom (F := F) (frobHom (F := F) y), algebraMap F K w]
          (canonicalPoly h3 γ δ) = 0 := by
        simp only [canonicalPoly, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination h0K
      rw [hcan, mul_zero]
  let toP : {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} → points F f := fun ⟨y, hy⟩ =>
    have hne : ΨEquiv (y, (1 : F)) ≠ 0 := by
      intro h0
      have h1 := ΨEquiv.injective (h0.trans (map_zero ΨEquiv).symm)
      exact one_ne_zero (congrArg Prod.snd h1)
    ⟨Projectivization.mk F (ΨEquiv (y, 1)) hne, by
      rw [points_mk_iff hf_hom hne, heval_Ψ]
      simpa using hy⟩
  have htoP_bij : Function.Bijective toP := by
    constructor
    · intro ⟨y₁, _⟩ ⟨y₂, _⟩ h
      have hmk := congrArg Subtype.val h
      rw [Projectivization.mk_eq_mk_iff] at hmk
      obtain ⟨c, hc⟩ := hmk
      rw [Units.smul_def, ← map_smul] at hc
      have hp := ΨEquiv.injective hc
      have hc1 : (c : F) = 1 := by simpa using congrArg Prod.snd hp
      ext
      have hy := congrArg Prod.fst hp
      simpa [hc1] using hy.symm
    · intro ⟨P, hP⟩
      let p := ΨEquiv.symm P.rep
      have hp_ne : p ≠ 0 := by
        intro h0; exact P.rep_nonzero (by rw [← ΨEquiv.apply_symm_apply P.rep]; change ΨEquiv p = 0; rw [h0, map_zero])
      have hp_eval : nmK h3 p.1 + p.2 ^ 2 * trK h3 (γ * p.1) + δ * p.2 ^ 3 = 0 := by
        rw [← heval_Ψ, Prod.mk.eta, ΨEquiv.apply_symm_apply]
        exact hP
      have hw_ne : p.2 ≠ 0 := by
        intro hw0
        rw [hw0] at hp_eval
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
          mul_zero] at hp_eval
        have hy0 : p.1 = 0 := (nmK_eq_zero_iff h3 p.1).mp hp_eval
        exact hp_ne (Prod.ext hy0 hw0)
      let y : K := algebraMap F K p.2⁻¹ * p.1
      have hy_mem : nmK h3 y + trK h3 (γ * y) + δ = 0 := by
        have h1 : nmK h3 y = p.2⁻¹ ^ 3 * nmK h3 p.1 := by
          rw [nmK_mul, nmK_algebraMap]
        have h2 : trK h3 (γ * y) = p.2⁻¹ * trK h3 (γ * p.1) := by
          rw [show γ * y = algebraMap F K p.2⁻¹ * (γ * p.1) by simp [y]; ring, trK_algebraMap_mul]
        rw [h1, h2]
        apply mul_left_cancel₀ (pow_ne_zero 3 hw_ne)
        rw [mul_zero]
        have hi3 : p.2 ^ 3 * p.2⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw_ne, one_pow]
        have hi1 : p.2 ^ 3 * p.2⁻¹ = p.2 ^ 2 := by
          rw [pow_succ, mul_assoc, mul_inv_cancel₀ hw_ne, mul_one]
        calc p.2 ^ 3 * (p.2⁻¹ ^ 3 * nmK h3 p.1 + p.2⁻¹ * trK h3 (γ * p.1) + δ)
            = (p.2 ^ 3 * p.2⁻¹ ^ 3) * nmK h3 p.1 + (p.2 ^ 3 * p.2⁻¹) * trK h3 (γ * p.1) + δ * p.2 ^ 3 := by ring
          _ = nmK h3 p.1 + p.2 ^ 2 * trK h3 (γ * p.1) + δ * p.2 ^ 3 := by rw [hi3, one_mul, hi1]
          _ = 0 := hp_eval
      refine ⟨⟨y, hy_mem⟩, ?_⟩
      ext1
      dsimp [toP]
      rw [← Projectivization.mk_rep P, eq_comm, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 p.2 hw_ne, ?_⟩
      rw [Units.smul_def, Units.val_mk0, ← map_smul, ← ΨEquiv.apply_symm_apply P.rep]
      congr 1
      apply Prod.ext
      · change p.2 • (algebraMap F K p.2⁻¹ * p.1) = p.1
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hw_ne, map_one, one_mul]
      · change p.2 * 1 = p.2; ring
  exact (Nat.card_congr (Equiv.ofBijective toP htoP_bij)).symm

private lemma set_card_four_insert {α : Type*} (a b c d : α)
    (hd : d ∉ ({a, b, c} : Set α)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Nat.card ({a, b, c, d} : Set α) = 4 := by
  have hcomm : ({a, b, c, d} : Set α) = insert d {a, b, c} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hcomm, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hd,
    Set.ncard_insert_of_notMem (by simp [hab, hac]),
    Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]

private lemma canonical_reduction_sing_classify (h3 : Module.finrank F K = 3)
    (f : MvPolynomial (Fin 4) F) (hf_hom : f.IsHomogeneous 3)
    (P₀ : ℙ K (Fin 4 → K)) (hP₀_not : ¬ isRational F K P₀)
    (M_tot : Matrix (Fin 4) (Fin 4) K) (hMtot_det : IsUnit M_tot.det)
    (αK : K) (hαK_ne : αK ≠ 0) (γ : K) (δ : F)
    (hcase : (γ = 0 ∧ δ ≠ 0) ∨ γ ≠ 0)
    (hlin_canon : linSubst M_tot (MvPolynomial.map (algebraMap F K) f) =
      MvPolynomial.C αK * canonicalPoly h3 γ δ)
    (ΨEquiv : (K × F) ≃ₗ[F] (Fin 4 → F))
    (hΨFun : ∀ (p : K × F) (i : Fin 4),
      algebraMap F K (ΨEquiv p i) =
        M_tot.mulVec ![p.1, frobHom (F := F) p.1, frobHom (F := F) (frobHom (F := F) p.1),
          algebraMap F K p.2] i)
    (hcol : ∀ k : Fin 3, M_tot.mulVec (Pi.single k.castSucc (1 : K)) =
      ![P₀.rep, fun i => frobHom (F := F) (P₀.rep i),
        fun i => frobHom (F := F) (frobHom (F := F) (P₀.rep i))] k) :
    (singPoints F (AlgebraicClosure F) f).Finite ∧
    ((∀ s : F, ¬ (γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s)) →
      Nat.card (singPoints F (AlgebraicClosure F) f) = 3 ∧
      Nat.card (singPoints F K f) = 3 ∧
      singPoints F F f = ∅) ∧
    ((∃ s : F, γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s) →
      Nat.card (singPoints F (AlgebraicClosure F) f) = 4 ∧
      (singPoints F F f).Nonempty) := by
  let v₀ : Fin 4 → K := P₀.rep
  let v₁ : Fin 4 → K := fun i => frobHom (F := F) (v₀ i)
  let v₂ : Fin 4 → K := fun i => frobHom (F := F) (v₁ i)
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  let φ : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hφ_comp : φ.toRingHom.comp (algebraMap F K) = algebraMap F (AlgebraicClosure F) := by
    ext a; exact φ.commutes a
  have hMtot_bar : IsUnit (M_tot.map φ.toRingHom).det := by
    change IsUnit (φ.toRingHom.mapMatrix M_tot).det
    rw [← RingHom.map_det]; exact hMtot_det.map φ.toRingHom
  let hbar_sing_equiv :
      {P : ℙ (AlgebraicClosure F) (Fin 4 → AlgebraicClosure F) |
        MvPolynomial.eval P.rep (MvPolynomial.map φ.toRingHom (canonicalPoly h3 γ δ)) = 0 ∧
        ∀ i : Fin 4, MvPolynomial.eval P.rep
          (MvPolynomial.pderiv i (MvPolynomial.map φ.toRingHom (canonicalPoly h3 γ δ))) = 0} ≃
      singPoints F (AlgebraicClosure F) f :=
    Equiv.subtypeEquiv (projLinEquiv (M_tot.map φ.toRingHom) hMtot_bar) (by
      intro P
      induction P using Projectivization.ind with
      | h v hv =>
        have hv_bar : (M_tot.map φ.toRingHom).mulVec v ≠ 0 := by
          intro h0; apply hv
          have := congrArg (M_tot.map φ.toRingHom)⁻¹.mulVec h0
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMtot_bar, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        rw [projLinEquiv_mk, singPoints_mk_iff hf_hom hv_bar]
        obtain ⟨c, hc⟩ := rep_mk_eq (AlgebraicClosure F) v hv
        have hhom_c : (MvPolynomial.map φ.toRingHom (canonicalPoly h3 γ δ)).IsHomogeneous 3 :=
          (canonicalPoly_isHomogeneous h3 γ δ).map _
        simp only [Set.mem_ofPred_eq, hc, Units.smul_def, eval_smul_of_isHomogeneous hhom_c,
          eval_smul_of_isHomogeneous (pderiv_isHomogeneous_two hhom_c _),
          mul_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0), pow_eq_zero_iff (by decide : 2 ≠ 0),
          Units.ne_zero, false_or]
        have hlin_bar : linSubst (M_tot.map φ.toRingHom) (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) =
            MvPolynomial.C (φ αK) * MvPolynomial.map φ.toRingHom (canonicalPoly h3 γ δ) := by
          have := congrArg (MvPolynomial.map φ.toRingHom) hlin_canon
          simpa [linSubst_map, MvPolynomial.map_map, hφ_comp] using this
        have hφα_ne : φ αK ≠ 0 := fun h => hαK_ne (φ.injective (by simpa using h))
        have hscale :
            (MvPolynomial.eval v (MvPolynomial.map φ.toRingHom (canonicalPoly h3 γ δ)) = 0 ∧
              ∀ i : Fin 4, MvPolynomial.eval v
                (MvPolynomial.pderiv i (MvPolynomial.map φ.toRingHom (canonicalPoly h3 γ δ))) = 0) ↔
            (MvPolynomial.eval v (linSubst (M_tot.map φ.toRingHom) (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f)) = 0 ∧
              ∀ i : Fin 4, MvPolynomial.eval v
                (MvPolynomial.pderiv i (linSubst (M_tot.map φ.toRingHom) (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f))) = 0) := by
          rw [hlin_bar]
          simp only [Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero,
            map_mul, MvPolynomial.eval_C, mul_eq_zero, hφα_ne, false_or]
        rw [hscale, sing_linSubst_iff _ hMtot_bar]
        simp_rw [pderiv_map_ringHom])
  let hK_sing_equiv :
      {P : ℙ K (Fin 4 → K) |
        MvPolynomial.eval P.rep (MvPolynomial.map (AlgHom.id F K).toRingHom (canonicalPoly h3 γ δ)) = 0 ∧
        ∀ i : Fin 4, MvPolynomial.eval P.rep
          (MvPolynomial.pderiv i (MvPolynomial.map (AlgHom.id F K).toRingHom (canonicalPoly h3 γ δ))) = 0} ≃
      singPoints F K f :=
    Equiv.subtypeEquiv (projLinEquiv M_tot hMtot_det) (by
      intro P
      induction P using Projectivization.ind with
      | h v hv =>
        have hv_K : M_tot.mulVec v ≠ 0 := by
          intro h0; apply hv
          have := congrArg M_tot⁻¹.mulVec h0
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMtot_det, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        rw [projLinEquiv_mk, singPoints_mk_iff hf_hom hv_K]
        obtain ⟨c, hc⟩ := rep_mk_eq K v hv
        have hhom_c : (canonicalPoly h3 γ δ).IsHomogeneous 3 := canonicalPoly_isHomogeneous h3 γ δ
        have hidK : (AlgHom.id F K).toRingHom = RingHom.id K := rfl
        simp only [Set.mem_ofPred_eq, hidK, MvPolynomial.map_id, hc, Units.smul_def,
          eval_smul_of_isHomogeneous hhom_c, eval_smul_of_isHomogeneous (pderiv_isHomogeneous_two hhom_c _),
          mul_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0), pow_eq_zero_iff (by decide : 2 ≠ 0),
          Units.ne_zero, false_or]
        have hscale :
            (MvPolynomial.eval v (canonicalPoly h3 γ δ) = 0 ∧
              ∀ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i (canonicalPoly h3 γ δ)) = 0) ↔
            (MvPolynomial.eval v (linSubst M_tot (MvPolynomial.map (algebraMap F K) f)) = 0 ∧
              ∀ i : Fin 4, MvPolynomial.eval v
                (MvPolynomial.pderiv i (linSubst M_tot (MvPolynomial.map (algebraMap F K) f))) = 0) := by
          rw [hlin_canon]
          simp only [Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero,
            map_mul, MvPolynomial.eval_C, mul_eq_zero, hαK_ne, false_or]
        rw [hscale, sing_linSubst_iff _ hMtot_det]
        simp_rw [pderiv_map_ringHom])
  have hcl_bar := canonical_sing_classify h3 φ γ δ hcase
  have hcl_K := canonical_sing_classify h3 (AlgHom.id F K) γ δ hcase
  have hfin_bar : (singPoints F (AlgebraicClosure F) f).Finite := by
    by_cases hex : ∃ s : F, γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s
    · obtain ⟨s, hγ, hs1, hs2⟩ := hex
      have hS_eq := (hcl_bar.2.2.2 s hγ hs1 hs2).2
      have : Finite {P : ℙ (AlgebraicClosure F) (Fin 4 → AlgebraicClosure F) |
          MvPolynomial.eval P.rep (MvPolynomial.map φ.toRingHom (canonicalPoly h3 γ δ)) = 0 ∧
          ∀ i : Fin 4, MvPolynomial.eval P.rep
            (MvPolynomial.pderiv i (MvPolynomial.map φ.toRingHom (canonicalPoly h3 γ δ))) = 0} := by
        rw [hS_eq]; exact Set.Finite.to_subtype (by simp)
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ hbar_sing_equiv)
    · push Not at hex
      have hS_eq := hcl_bar.2.2.1 (fun s h => hex s h.1 h.2.1 h.2.2)
      have : Finite {P : ℙ (AlgebraicClosure F) (Fin 4 → AlgebraicClosure F) |
          MvPolynomial.eval P.rep (MvPolynomial.map φ.toRingHom (canonicalPoly h3 γ δ)) = 0 ∧
          ∀ i : Fin 4, MvPolynomial.eval P.rep
            (MvPolynomial.pderiv i (MvPolynomial.map φ.toRingHom (canonicalPoly h3 γ δ))) = 0} := by
        rw [hS_eq]; exact Set.Finite.to_subtype (by simp)
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ hbar_sing_equiv)
  refine ⟨hfin_bar, ?_, ?_⟩
  · intro hno
    have hS_bar := hcl_bar.2.2.1 hno
    have hS_K := hcl_K.2.2.1 hno
    have hcard_bar : Nat.card (singPoints F (AlgebraicClosure F) f) = 3 := by
      rw [← Nat.card_congr hbar_sing_equiv, hS_bar]
      rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · simp [hcl_bar.1.2.1]
      · simp [hcl_bar.1.1, hcl_bar.1.2.2]
    have hcard_K : Nat.card (singPoints F K f) = 3 := by
      rw [← Nat.card_congr hK_sing_equiv, hS_K]
      rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · simp [hcl_K.1.2.1]
      · simp [hcl_K.1.1, hcl_K.1.2.2]
    have hempty_F : singPoints F F f = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro PF hPF
      rw [singPoints_self_iff] at hPF
      let vF := PF.rep
      have hvF_ne : vF ≠ 0 := PF.rep_nonzero
      have hvK_ne : (fun i => algebraMap F K (vF i)) ≠ 0 := by
        intro h0; apply hvF_ne; ext i; exact (algebraMap F K).injective (by simpa using congrFun h0 i)
      let PK : ℙ K (Fin 4 → K) := Projectivization.mk K (fun i => algebraMap F K (vF i)) hvK_ne
      have hPK_mem : PK ∈ singPoints F K f := by
        rw [singPoints_mk_iff hf_hom hvK_ne]
        refine ⟨by rw [eval_map_comp, hPF.1, map_zero],
          fun i => by rw [eval_map_comp, hPF.2 i, map_zero]⟩
      have hPK_rat : isRational F K PK := by
        obtain ⟨c, hc⟩ := rep_mk_eq K (fun i => algebraMap F K (vF i)) hvK_ne
        exact ⟨c, vF, fun i => by simpa [Units.smul_def] using congrFun hc i⟩
      let Q := hK_sing_equiv.symm ⟨PK, hPK_mem⟩
      have hQ_mem : Q.1 ∈ ({Projectivization.mk K ![1, 0, 0, 0] (by intro h0; simpa using congrFun h0 0),
          Projectivization.mk K ![0, 1, 0, 0] (by intro h0; simpa using congrFun h0 1),
          Projectivization.mk K ![0, 0, 1, 0] (by intro h0; simpa using congrFun h0 2)} : Set (ℙ K (Fin 4 → K))) := by
        rw [← hS_K]; exact Q.2
      have hPK_eq : PK = projLinEquiv M_tot hMtot_det Q.1 := by
        have := congrArg Subtype.val (hK_sing_equiv.apply_symm_apply ⟨PK, hPK_mem⟩)
        exact this.symm
      have hrat_not : ∀ (w : Fin 4 → K) (hw : w ≠ 0),
          (w = v₀ ∨ w = v₁ ∨ w = v₂) → ¬ isRational F K (Projectivization.mk K w hw) := by
        intro w hw hw_cases ⟨c, uF, huF⟩
        obtain ⟨d, hd⟩ := rep_mk_eq K w hw
        have hw_rat : ∀ i, w i = ((d : K)⁻¹ * c) * algebraMap F K (uF i) := by
          intro i
          have h1 := congrFun hd i
          simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at h1
          have h2 := huF i
          rw [h1] at h2
          calc w i = (d : K)⁻¹ * ((d : K) * w i) := by rw [← mul_assoc, inv_mul_cancel₀ d.ne_zero, one_mul]
            _ = (d : K)⁻¹ * (c * algebraMap F K (uF i)) := by rw [h2]
            _ = ((d : K)⁻¹ * c) * algebraMap F K (uF i) := by ring
        apply hP₀_not
        rcases hw_cases with rfl | rfl | rfl
        · exact ⟨(d : K)⁻¹ * c, uF, hw_rat⟩
        · refine ⟨frobHom (F := F) (frobHom (F := F) ((d : K)⁻¹ * c)), uF, fun i => ?_⟩
          have h1 := congrArg (frobHom (F := F) (K := K)) (congrArg (frobHom (F := F) (K := K)) (hw_rat i))
          simpa [v₁, frobHom_three h3, AlgHom.commutes] using h1
        · refine ⟨frobHom (F := F) ((d : K)⁻¹ * c), uF, fun i => ?_⟩
          have h1 := congrArg (frobHom (F := F) (K := K)) (hw_rat i)
          simpa [v₂, v₁, frobHom_three h3, AlgHom.commutes] using h1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQ_mem
      rcases hQ_mem with hq | hq | hq
      · rw [hq, projLinEquiv_mk] at hPK_eq
        have heq0 : M_tot.mulVec ![1, 0, 0, 0] = v₀ := by
          rw [show (![1, 0, 0, 0] : Fin 4 → K) = Pi.single (0 : Fin 3).castSucc 1 by ext i; fin_cases i <;> rfl]
          exact hcol 0
        have : PK = Projectivization.mk K v₀ P₀.rep_nonzero := by
          rw [hPK_eq]; congr 1
        rw [this] at hPK_rat
        exact hrat_not v₀ P₀.rep_nonzero (Or.inl rfl) hPK_rat
      · rw [hq, projLinEquiv_mk] at hPK_eq
        have hv1_ne : v₁ ≠ 0 := by
          intro h0; apply P₀.rep_nonzero; ext i
          exact frobHom_injective (F := F) (by simpa [v₁] using congrFun h0 i)
        have heq1 : M_tot.mulVec ![0, 1, 0, 0] = v₁ := by
          rw [show (![0, 1, 0, 0] : Fin 4 → K) = Pi.single (1 : Fin 3).castSucc 1 by ext i; fin_cases i <;> rfl]
          exact hcol 1
        have : PK = Projectivization.mk K v₁ hv1_ne := by
          rw [hPK_eq]; congr 1
        rw [this] at hPK_rat
        exact hrat_not v₁ hv1_ne (Or.inr (Or.inl rfl)) hPK_rat
      · rw [hq, projLinEquiv_mk] at hPK_eq
        have hv2_ne : v₂ ≠ 0 := by
          intro h0; apply P₀.rep_nonzero; ext i
          exact frobHom_injective (F := F) (frobHom_injective (F := F) (by simpa [v₂, v₁] using congrFun h0 i))
        have heq2 : M_tot.mulVec ![0, 0, 1, 0] = v₂ := by
          rw [show (![0, 0, 1, 0] : Fin 4 → K) = Pi.single (2 : Fin 3).castSucc 1 by ext i; fin_cases i <;> rfl]
          exact hcol 2
        have : PK = Projectivization.mk K v₂ hv2_ne := by
          rw [hPK_eq]; congr 1
        rw [this] at hPK_rat
        exact hrat_not v₂ hv2_ne (Or.inr (Or.inr rfl)) hPK_rat
    exact ⟨hcard_bar, hcard_K, hempty_F⟩
  · rintro ⟨s, hγ, hs1, hs2⟩
    have h4 := hcl_bar.2.2.2 s hγ hs1 hs2
    have hcard_bar : Nat.card (singPoints F (AlgebraicClosure F) f) = 4 := by
      rw [← Nat.card_congr hbar_sing_equiv, h4.2]
      exact set_card_four_insert _ _ _ _ h4.1 hcl_bar.1.1 hcl_bar.1.2.1 hcl_bar.1.2.2
    let y4 : K := algebraMap F K s * γ⁻¹
    let v4F : Fin 4 → F := ΨEquiv (y4, 1)
    have hv4F_ne : v4F ≠ 0 := by
      intro h0
      have h1 := ΨEquiv.injective (h0.trans (map_zero ΨEquiv).symm)
      exact one_ne_zero (congrArg Prod.snd h1)
    have h4K := hcl_K.2.2.2 s hγ hs1 hs2
    let p4K : ℙ K (Fin 4 → K) := Projectivization.mk K ![y4, frobHom (F := F) y4,
      frobHom (F := F) (frobHom (F := F) y4), 1] (by intro h0; simpa using congrFun h0 3)
    have hp4K_eq : p4K = Projectivization.mk K ![(AlgHom.id F K) (algebraMap F K s * γ⁻¹),
        (AlgHom.id F K) (algebraMap F K s * (frobHom (F := F) γ)⁻¹),
        (AlgHom.id F K) (algebraMap F K s * (frobHom (F := F) (frobHom (F := F) γ))⁻¹), 1]
        (by intro h0; simpa using congrFun h0 3) := by
      dsimp only [p4K]
      congr 1; ext i; fin_cases i <;>
      simp [y4, map_mul, map_inv₀, AlgHom.commutes]
    have hp4K_mem : p4K ∈ {P : ℙ K (Fin 4 → K) |
        MvPolynomial.eval P.rep (MvPolynomial.map (AlgHom.id F K).toRingHom (canonicalPoly h3 γ δ)) = 0 ∧
        ∀ i : Fin 4, MvPolynomial.eval P.rep
          (MvPolynomial.pderiv i (MvPolynomial.map (AlgHom.id F K).toRingHom (canonicalPoly h3 γ δ))) = 0} := by
      rw [h4K.2, hp4K_eq]; simp
    have hsing_v4K := (hK_sing_equiv ⟨p4K, hp4K_mem⟩).2
    have hv4_eq : M_tot.mulVec ![y4, frobHom (F := F) y4, frobHom (F := F) (frobHom (F := F) y4), 1] =
        fun i => algebraMap F K (v4F i) := by
      ext i; simpa [v4F, map_one] using (hΨFun (y4, 1) i).symm
    have hv4_sing : Projectivization.mk F v4F hv4F_ne ∈ singPoints F F f := by
      rw [singPoints_mk_self_iff hf_hom hv4F_ne]
      have hK_mk : projLinEquiv M_tot hMtot_det p4K ∈ singPoints F K f := hsing_v4K
      rw [projLinEquiv_mk, singPoints_mk_iff hf_hom] at hK_mk
      rw [hv4_eq] at hK_mk
      exact ⟨(algebraMap F K).injective (by rw [map_zero, ← eval_map_comp]; exact hK_mk.1),
        fun i => (algebraMap F K).injective (by rw [map_zero, ← eval_map_comp]; exact hK_mk.2 i)⟩
    exact ⟨hcard_bar, ⟨Projectivization.mk F v4F hv4F_ne, hv4_sing⟩⟩

private lemma canonical_complete_cube (h3 : Module.finrank F K = 3)
    (g : MvPolynomial (Fin 4) K) (αK b₀ b₁ b₂ c₀ c₁ c₂ dK : K)
    (hαK_ne : αK ≠ 0) (hα_fix : frobHom (F := F) αK = αK)
    (hb1_eq : b₁ = frobHom (F := F) b₀) (hb2_eq : b₂ = frobHom (F := F) b₁)
    (hc1_eq : c₁ = frobHom (F := F) c₀) (hc2_eq : c₂ = frobHom (F := F) c₁)
    (hg_form : g =
      MvPolynomial.C αK * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 3 * (MvPolynomial.C b₀ * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.C b₁ * MvPolynomial.X 2 * MvPolynomial.X 0 +
        MvPolynomial.C b₂ * MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.X 3 ^ 2 * (MvPolynomial.C c₀ * MvPolynomial.X 0 +
        MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 2) +
      MvPolynomial.C dK * MvPolynomial.X 3 ^ 3)
    (δ : F)
    (hδ_eq : algebraMap F K δ =
      αK⁻¹ * dK + 2 * (αK⁻¹ * b₀) * frobHom (F := F) (αK⁻¹ * b₀) *
        frobHom (F := F) (frobHom (F := F) (αK⁻¹ * b₀)) -
      ((αK⁻¹ * b₀) * (αK⁻¹ * c₀) + frobHom (F := F) (αK⁻¹ * b₀) * (αK⁻¹ * c₁) +
        frobHom (F := F) (frobHom (F := F) (αK⁻¹ * b₀)) * (αK⁻¹ * c₂))) :
    let β : K := αK⁻¹ * b₀
    let S_mat : Matrix (Fin 4) (Fin 4) K :=
      Matrix.of ![![1, 0, 0, -β], ![0, 1, 0, -(frobHom (F := F) β)],
                  ![0, 0, 1, -(frobHom (F := F) (frobHom (F := F) β))], ![0, 0, 0, 1]]
    let γ : K := αK⁻¹ * c₀ - frobHom (F := F) β * frobHom (F := F) (frobHom (F := F) β)
    linSubst S_mat g = MvPolynomial.C αK * canonicalPoly h3 γ δ := by
  intro β S_mat γ
  let δK : K := αK⁻¹ * dK + 2 * β * frobHom (F := F) β * frobHom (F := F) (frobHom (F := F) β) -
    (β * (αK⁻¹ * c₀) + frobHom (F := F) β * (αK⁻¹ * c₁) + frobHom (F := F) (frobHom (F := F) β) * (αK⁻¹ * c₂))
  have hS_X :
      linSubst S_mat (MvPolynomial.X 0) = MvPolynomial.X 0 - MvPolynomial.C β * MvPolynomial.X 3 ∧
      linSubst S_mat (MvPolynomial.X 1) = MvPolynomial.X 1 - MvPolynomial.C (frobHom (F := F) β) * MvPolynomial.X 3 ∧
      linSubst S_mat (MvPolynomial.X 2) = MvPolynomial.X 2 - MvPolynomial.C (frobHom (F := F) (frobHom (F := F) β)) * MvPolynomial.X 3 ∧
      linSubst S_mat (MvPolynomial.X 3) = MvPolynomial.X 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [linSubst, S_mat, Fin.sum_univ_four, sub_eq_add_neg]
  rw [hg_form]
  simp only [map_add, map_mul, map_pow, linSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hS0 := hS_X.1; have hS1 := hS_X.2.1; have hS2 := hS_X.2.2.1; have hS3 := hS_X.2.2.2
  simp only [linSubst] at hS0 hS1 hS2 hS3
  rw [hS0, hS1, hS2, hS3]
  have hb0' : b₀ = αK * β := by simp [β, ← mul_assoc, mul_inv_cancel₀ hαK_ne]
  have hb1' : b₁ = αK * frobHom (F := F) β := by
    rw [hb1_eq, hb0', map_mul, hα_fix]
  have hb2' : b₂ = αK * frobHom (F := F) (frobHom (F := F) β) := by
    rw [hb2_eq, hb1', map_mul, hα_fix]
  have hγ1 : frobHom (F := F) γ = αK⁻¹ * c₁ - frobHom (F := F) (frobHom (F := F) β) * β := by
    simp only [γ, map_sub, map_mul, map_inv₀, hα_fix, ← hc1_eq, frobHom_three h3]
  have hγ2 : frobHom (F := F) (frobHom (F := F) γ) = αK⁻¹ * c₂ - β * frobHom (F := F) β := by
    rw [hγ1]; simp only [map_sub, map_mul, map_inv₀, hα_fix, ← hc2_eq, frobHom_three h3]
  have hc0' : αK * γ = c₀ - αK * frobHom (F := F) β * frobHom (F := F) (frobHom (F := F) β) := by
    simp only [γ, mul_sub, ← mul_assoc, mul_inv_cancel₀ hαK_ne, one_mul]
  have hc1' : αK * frobHom (F := F) γ = c₁ - αK * frobHom (F := F) (frobHom (F := F) β) * β := by
    rw [hγ1]; simp only [mul_sub, ← mul_assoc, mul_inv_cancel₀ hαK_ne, one_mul]
  have hc2' : αK * frobHom (F := F) (frobHom (F := F) γ) = c₂ - αK * β * frobHom (F := F) β := by
    rw [hγ2]; simp only [mul_sub, ← mul_assoc, mul_inv_cancel₀ hαK_ne, one_mul]
  have hd' : αK * δK = dK + 2 * αK * β * frobHom (F := F) β * frobHom (F := F) (frobHom (F := F) β) -
      (β * c₀ + frobHom (F := F) β * c₁ + frobHom (F := F) (frobHom (F := F) β) * c₂) := by
    have h0 : αK * (αK⁻¹ * dK) = dK := by
      rw [← mul_assoc, mul_inv_cancel₀ hαK_ne, one_mul]
    have h1 : αK * (β * (αK⁻¹ * c₀)) = β * c₀ := by
      calc αK * (β * (αK⁻¹ * c₀)) = β * ((αK * αK⁻¹) * c₀) := by ring
        _ = β * c₀ := by rw [mul_inv_cancel₀ hαK_ne, one_mul]
    have h2 : αK * (frobHom (F := F) β * (αK⁻¹ * c₁)) = frobHom (F := F) β * c₁ := by
      calc αK * (frobHom (F := F) β * (αK⁻¹ * c₁)) = frobHom (F := F) β * ((αK * αK⁻¹) * c₁) := by ring
        _ = frobHom (F := F) β * c₁ := by rw [mul_inv_cancel₀ hαK_ne, one_mul]
    have h3'' : αK * (frobHom (F := F) (frobHom (F := F) β) * (αK⁻¹ * c₂)) =
        frobHom (F := F) (frobHom (F := F) β) * c₂ := by
      calc αK * (frobHom (F := F) (frobHom (F := F) β) * (αK⁻¹ * c₂)) =
            frobHom (F := F) (frobHom (F := F) β) * ((αK * αK⁻¹) * c₂) := by ring
        _ = frobHom (F := F) (frobHom (F := F) β) * c₂ := by rw [mul_inv_cancel₀ hαK_ne, one_mul]
    simp only [δK, mul_sub, mul_add, h0, h1, h2, h3'']
    ring
  have hδ_eq' : algebraMap F K δ = δK := hδ_eq
  have hrhs : MvPolynomial.C αK * canonicalPoly h3 γ δ =
      MvPolynomial.C αK * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 3 ^ 2 * (MvPolynomial.C (αK * γ) * MvPolynomial.X 0 +
        MvPolynomial.C (αK * frobHom (F := F) γ) * MvPolynomial.X 1 +
        MvPolynomial.C (αK * frobHom (F := F) (frobHom (F := F) γ)) * MvPolynomial.X 2) +
      MvPolynomial.C (αK * δK) * MvPolynomial.X 3 ^ 3 := by
    simp only [canonicalPoly, hδ_eq', map_mul]; ring
  rw [hrhs, hb0', hb1', hb2', hc0', hc1', hc2', hd']
  simp only [map_sub, map_add, map_mul, map_ofNat]
  ring

private lemma canonical_galois_coeffs (h3 : Module.finrank F K = 3)
    (g : MvPolynomial (Fin 4) K) (αK b₀ b₁ b₂ c₀ c₁ c₂ dK : K)
    (hg_form : g =
      MvPolynomial.C αK * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 3 * (MvPolynomial.C b₀ * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.C b₁ * MvPolynomial.X 2 * MvPolynomial.X 0 +
        MvPolynomial.C b₂ * MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.X 3 ^ 2 * (MvPolynomial.C c₀ * MvPolynomial.X 0 +
        MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 2) +
      MvPolynomial.C dK * MvPolynomial.X 3 ^ 3)
    (hg_sym : MvPolynomial.map (frobHom (F := F)).toRingHom g =
      linSubst (Matrix.of ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]) g) :
    frobHom (F := F) αK = αK ∧
    b₁ = frobHom (F := F) b₀ ∧
    b₂ = frobHom (F := F) b₁ ∧
    c₁ = frobHom (F := F) c₀ ∧
    c₂ = frobHom (F := F) c₁ ∧
    frobHom (F := F) dK = dK := by
  let _ := h3
  let P_cyc : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]
  have hPcyc_X :
      linSubst P_cyc (MvPolynomial.X 0) = MvPolynomial.X 2 ∧
      linSubst P_cyc (MvPolynomial.X 1) = MvPolynomial.X 0 ∧
      linSubst P_cyc (MvPolynomial.X 2) = MvPolynomial.X 1 ∧
      linSubst P_cyc (MvPolynomial.X 3) = MvPolynomial.X 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [linSubst, P_cyc, Fin.sum_univ_four]
  have hg_sym_eval :
      (MvPolynomial.C (frobHom (F := F) αK) : MvPolynomial (Fin 4) K) * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 3 * (MvPolynomial.C (frobHom (F := F) b₀) * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.C (frobHom (F := F) b₁) * MvPolynomial.X 2 * MvPolynomial.X 0 +
        MvPolynomial.C (frobHom (F := F) b₂) * MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.X 3 ^ 2 * (MvPolynomial.C (frobHom (F := F) c₀) * MvPolynomial.X 0 +
        MvPolynomial.C (frobHom (F := F) c₁) * MvPolynomial.X 1 +
        MvPolynomial.C (frobHom (F := F) c₂) * MvPolynomial.X 2) +
      MvPolynomial.C (frobHom (F := F) dK) * MvPolynomial.X 3 ^ 3 =
      MvPolynomial.C αK * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 3 * (MvPolynomial.C b₁ * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.C b₂ * MvPolynomial.X 2 * MvPolynomial.X 0 +
        MvPolynomial.C b₀ * MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.X 3 ^ 2 * (MvPolynomial.C c₁ * MvPolynomial.X 0 +
        MvPolynomial.C c₂ * MvPolynomial.X 1 + MvPolynomial.C c₀ * MvPolynomial.X 2) +
      MvPolynomial.C dK * MvPolynomial.X 3 ^ 3 := by
    have h1 : MvPolynomial.map (frobHom (F := F)).toRingHom g = linSubst P_cyc g := hg_sym
    rw [hg_form] at h1
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      linSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at h1
    have hP0 := hPcyc_X.1; have hP1 := hPcyc_X.2.1; have hP2 := hPcyc_X.2.2.1; have hP3 := hPcyc_X.2.2.2
    simp only [linSubst] at hP0 hP1 hP2 hP3
    rw [hP0, hP1, hP2, hP3] at h1
    have hmid :
        (MvPolynomial.C αK : MvPolynomial (Fin 4) K) * MvPolynomial.X 2 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 3 * (MvPolynomial.C b₀ * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C b₁ * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.C b₂ * MvPolynomial.X 2 * MvPolynomial.X 0) +
        MvPolynomial.X 3 ^ 2 * (MvPolynomial.C c₀ * MvPolynomial.X 2 +
          MvPolynomial.C c₁ * MvPolynomial.X 0 + MvPolynomial.C c₂ * MvPolynomial.X 1) +
        MvPolynomial.C dK * MvPolynomial.X 3 ^ 3 =
        MvPolynomial.C αK * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 3 * (MvPolynomial.C b₁ * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.C b₂ * MvPolynomial.X 2 * MvPolynomial.X 0 +
          MvPolynomial.C b₀ * MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.X 3 ^ 2 * (MvPolynomial.C c₁ * MvPolynomial.X 0 +
          MvPolynomial.C c₂ * MvPolynomial.X 1 + MvPolynomial.C c₀ * MvPolynomial.X 2) +
        MvPolynomial.C dK * MvPolynomial.X 3 ^ 3 := by ring
    exact h1.trans hmid
  have hL := cubic_8_coeff (frobHom (F := F) αK) (frobHom (F := F) b₀) (frobHom (F := F) b₁)
    (frobHom (F := F) b₂) (frobHom (F := F) c₀) (frobHom (F := F) c₁) (frobHom (F := F) c₂) (frobHom (F := F) dK)
  have hR := cubic_8_coeff αK b₁ b₂ b₀ c₁ c₂ c₀ dK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hL.1.symm.trans ((congrArg (MvPolynomial.coeff _) hg_sym_eval).trans hR.1)
  · exact hR.2.1.symm.trans ((congrArg (MvPolynomial.coeff _) hg_sym_eval.symm).trans hL.2.1)
  · exact hR.2.2.1.symm.trans ((congrArg (MvPolynomial.coeff _) hg_sym_eval.symm).trans hL.2.2.1)
  · exact hR.2.2.2.2.1.symm.trans ((congrArg (MvPolynomial.coeff _) hg_sym_eval.symm).trans hL.2.2.2.2.1)
  · exact hR.2.2.2.2.2.1.symm.trans ((congrArg (MvPolynomial.coeff _) hg_sym_eval.symm).trans hL.2.2.2.2.2.1)
  · exact hL.2.2.2.2.2.2.2.symm.trans ((congrArg (MvPolynomial.coeff _) hg_sym_eval).trans hR.2.2.2.2.2.2.2)

private lemma canonical_psi_equiv (h3 : Module.finrank F K = 3)
    (M_tot : Matrix (Fin 4) (Fin 4) K) (hMtot_det : IsUnit M_tot.det)
    (hMtot_frob_vec : ∀ (y : K) (w : F) (i : Fin 4),
      frobHom (F := F) (M_tot.mulVec ![y, frobHom (F := F) y, frobHom (F := F) (frobHom (F := F) y),
        algebraMap F K w] i) =
      M_tot.mulVec ![y, frobHom (F := F) y, frobHom (F := F) (frobHom (F := F) y),
        algebraMap F K w] i) :
    ∃ ΨEquiv : (K × F) ≃ₗ[F] (Fin 4 → F),
      ∀ (p : K × F) (i : Fin 4),
        algebraMap F K (ΨEquiv p i) =
          M_tot.mulVec ![p.1, frobHom (F := F) p.1, frobHom (F := F) (frobHom (F := F) p.1),
            algebraMap F K p.2] i := by
  let ΨFun : K × F → (Fin 4 → F) := fun p i =>
    ((frobHom_fixed_iff (F := F) _).mp (hMtot_frob_vec p.1 p.2 i)).choose
  have hΨFun : ∀ (p : K × F) (i : Fin 4),
      algebraMap F K (ΨFun p i) =
        M_tot.mulVec ![p.1, frobHom (F := F) p.1, frobHom (F := F) (frobHom (F := F) p.1),
          algebraMap F K p.2] i := fun p i =>
    ((frobHom_fixed_iff (F := F) _).mp (hMtot_frob_vec p.1 p.2 i)).choose_spec
  have hΨ_add : ∀ p₁ p₂ : K × F, ΨFun (p₁ + p₂) = ΨFun p₁ + ΨFun p₂ := by
    intro p₁ p₂; ext i; apply (algebraMap F K).injective
    rw [hΨFun, Pi.add_apply, map_add, hΨFun, hΨFun]
    change M_tot.mulVec _ i = (M_tot.mulVec _ + M_tot.mulVec _) i
    rw [← Matrix.mulVec_add]
    congr 2; ext j; fin_cases j <;> simp [map_add]
  have hΨ_smul : ∀ (r : F) (p : K × F), ΨFun (r • p) = r • ΨFun p := by
    intro r p; ext i; apply (algebraMap F K).injective
    rw [hΨFun, Pi.smul_apply, smul_eq_mul, map_mul, hΨFun]
    have hsmul : algebraMap F K r *
        M_tot.mulVec ![p.1, frobHom (F := F) p.1, frobHom (F := F) (frobHom (F := F) p.1), algebraMap F K p.2] i =
        M_tot.mulVec ((algebraMap F K r) •
          ![p.1, frobHom (F := F) p.1, frobHom (F := F) (frobHom (F := F) p.1), algebraMap F K p.2]) i := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsmul]
    congr 2; ext j; fin_cases j <;>
    simp [Algebra.smul_def, map_mul, AlgHom.commutes]
  let ΨLin : (K × F) →ₗ[F] (Fin 4 → F) :=
    { toFun := ΨFun
      map_add' := hΨ_add
      map_smul' := hΨ_smul }
  have hΨ_inj : Function.Injective ΨLin := by
    intro p₁ p₂ h
    have hvec : M_tot.mulVec ![p₁.1, frobHom (F := F) p₁.1, frobHom (F := F) (frobHom (F := F) p₁.1), algebraMap F K p₁.2] =
        M_tot.mulVec ![p₂.1, frobHom (F := F) p₂.1, frobHom (F := F) (frobHom (F := F) p₂.1), algebraMap F K p₂.2] := by
      ext i; rw [← hΨFun, ← hΨFun]; exact congrArg (fun v => algebraMap F K (v i)) h
    have heq := congrArg M_tot⁻¹.mulVec hvec
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMtot_det,
      Matrix.one_mulVec, Matrix.one_mulVec] at heq
    have h1 : p₁.1 = p₂.1 := by simpa using congrFun heq 0
    have h2 : p₁.2 = p₂.2 := (algebraMap F K).injective (by simpa using congrFun heq 3)
    exact Prod.ext h1 h2
  have hΨ_bij : Function.Bijective ΨLin := by
    have := Fintype.ofFinite F
    have := finite_of_finrank_three (F := F) (K := K) h3
    have := Fintype.ofFinite K
    have hcard_eq : Fintype.card (K × F) = Fintype.card (Fin 4 → F) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        card_K_eq h3, Nat.card_eq_fintype_card]
      ring
    exact (Fintype.bijective_iff_injective_and_card ΨLin).mpr ⟨hΨ_inj, hcard_eq⟩
  exact ⟨LinearEquiv.ofBijective ΨLin hΨ_bij, hΨFun⟩

lemma canonical_reduction (h3 : Module.finrank F K = 3)
    (f : MvPolynomial (Fin 4) F) (hf_hom : f.IsHomogeneous 3)
    (hf_irr : Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f))
    (hfin_or_empty : (singPoints F (AlgebraicClosure F) f).Finite ∨ singPoints F F f = ∅)
    (hP₀_ex : ∃ P ∈ singPoints F K f, ¬ isRational F K P) :
    ∃ (γ : K) (δ : F), ((γ = 0 ∧ δ ≠ 0) ∨ γ ≠ 0) ∧
      Nat.card (points F f) = Nat.card {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} ∧
      (singPoints F (AlgebraicClosure F) f).Finite ∧
      ((∀ s : F, ¬ (γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s)) →
        Nat.card (singPoints F (AlgebraicClosure F) f) = 3 ∧
        Nat.card (singPoints F K f) = 3 ∧
        singPoints F F f = ∅) ∧
      ((∃ s : F, γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s) →
        Nat.card (singPoints F (AlgebraicClosure F) f) = 4 ∧
        (singPoints F F f).Nonempty) := by
  obtain ⟨P₀, hP₀, hP₀_not⟩ := hP₀_ex
  let v₀ : Fin 4 → K := P₀.rep
  let v₁ : Fin 4 → K := fun i => frobHom (F := F) (v₀ i)
  let v₂ : Fin 4 → K := fun i => frobHom (F := F) (v₁ i)
  have hli3 : LinearIndependent K ![v₀, v₁, v₂] :=
    conjugate_vecs_linearIndependent h3 hf_hom hfin_or_empty hP₀ hP₀_not
  -- Find standard basis vector e₃ = Pi.single i₀ 1 not in span {v₀, v₁, v₂}
  have hex_i0 : ∃ i₀ : Fin 4, Pi.single i₀ (1 : K) ∉ Submodule.span K (Set.range ![v₀, v₁, v₂]) := by
    by_contra hall; push Not at hall
    have htop : Submodule.span K (Set.range ![v₀, v₁, v₂]) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hw : w = ∑ i : Fin 4, w i • Pi.single i (1 : K) := by
        ext j; simp [Pi.single_apply]
      rw [hw]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hall i)
    have hdim := finrank_span_eq_card hli3
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hdim
    omega
  obtain ⟨i₀, hi₀⟩ := hex_i0
  let e₃F : Fin 4 → F := Pi.single i₀ 1
  let e₃ : Fin 4 → K := Pi.single i₀ 1
  have he₃_eq : (fun i => algebraMap F K (e₃F i)) = e₃ := by
    ext i; simp only [e₃F, e₃, Pi.single_apply]; split_ifs <;> simp
  have hli4 : LinearIndependent K ![v₀, v₁, v₂, e₃] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • e₃ = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hc
    have hc3 : c 3 = 0 := by
      by_contra hne
      have he₃_mem : e₃ ∈ Submodule.span K (Set.range ![v₀, v₁, v₂]) := by
        have heq : e₃ = (-(c 3)⁻¹ * c 0) • v₀ + (-(c 3)⁻¹ * c 1) • v₁ + (-(c 3)⁻¹ * c 2) • v₂ := by
          ext j
          have hj := congrFun hsum j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
          have h1 : c 3 * e₃ j = -(c 0 * v₀ j + c 1 * v₁ j + c 2 * v₂ j) := by linear_combination hj
          calc e₃ j = (c 3)⁻¹ * (c 3 * e₃ j) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
            _ = (c 3)⁻¹ * (-(c 0 * v₀ j + c 1 * v₁ j + c 2 * v₂ j)) := by rw [h1]
            _ = -(c 3)⁻¹ * c 0 * v₀ j + -(c 3)⁻¹ * c 1 * v₁ j + -(c 3)⁻¹ * c 2 * v₂ j := by ring
        rw [heq]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
      exact hi₀ he₃_mem
    rw [hc3, zero_smul, add_zero] at hsum
    have h012 : ∑ k : Fin 3, (![c 0, c 1, c 2] k) • (![v₀, v₁, v₂] k) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have hall := Fintype.linearIndependent_iff.mp hli3 ![c 0, c 1, c 2] h012
    intro k; fin_cases k
    · exact hall 0
    · exact hall 1
    · exact hall 2
    · exact hc3
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j => ![v₀, v₁, v₂, e₃] j i
  have hM_det : IsUnit M.det := by
    have hMT : M.transpose = ![v₀, v₁, v₂, e₃] := by ext j i; rfl
    have hli_cols : LinearIndependent K M.transpose := by rw [hMT]; exact hli4
    have hU : IsUnit M.transpose := Matrix.linearIndependent_rows_iff_isUnit.mp hli_cols
    have hdet : IsUnit M.transpose.det := (Matrix.isUnit_iff_isUnit_det _).mp hU
    rwa [Matrix.det_transpose] at hdet
  let g : MvPolynomial (Fin 4) K := linSubst M (MvPolynomial.map (algebraMap F K) f)
  have hg_hom : g.IsHomogeneous 3 := linSubst_isHomogeneous M (hf_hom.map _)
  -- Singular points of f at v₀, v₁, v₂ give singular points of g at e0, e1, e2
  have hsing_v₀ : MvPolynomial.eval v₀ (MvPolynomial.map (algebraMap F K) f) = 0 ∧
      ∀ i : Fin 4, MvPolynomial.eval v₀ (MvPolynomial.map (algebraMap F K) (MvPolynomial.pderiv i f)) = 0 := hP₀
  have hsing_map : ∀ (u : Fin 4 → K),
      (MvPolynomial.eval u (MvPolynomial.map (algebraMap F K) f) = 0 ∧
        ∀ i : Fin 4, MvPolynomial.eval u (MvPolynomial.map (algebraMap F K) (MvPolynomial.pderiv i f)) = 0) →
      (MvPolynomial.eval (fun i => frobHom (F := F) (u i)) (MvPolynomial.map (algebraMap F K) f) = 0 ∧
        ∀ i : Fin 4, MvPolynomial.eval (fun i => frobHom (F := F) (u i))
          (MvPolynomial.map (algebraMap F K) (MvPolynomial.pderiv i f)) = 0) := by
    intro u ⟨hf0, hp0⟩
    have hcomp : (frobHom (F := F) (K := K)).toRingHom.comp (algebraMap F K) = algebraMap F K := by
      ext a; exact (frobHom (F := F) (K := K)).commutes a
    have hstep : ∀ p : MvPolynomial (Fin 4) F,
        MvPolynomial.eval (fun i => frobHom (F := F) (u i)) (MvPolynomial.map (algebraMap F K) p) =
          frobHom (F := F) (MvPolynomial.eval u (MvPolynomial.map (algebraMap F K) p)) := by
      intro p
      rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
      have hhom := MvPolynomial.hom_eval₂ p (algebraMap F K) (frobHom (F := F) (K := K)).toRingHom u
      rw [hcomp] at hhom
      exact hhom.symm
    exact ⟨by rw [hstep, hf0, map_zero], fun i => by rw [hstep, hp0 i, map_zero]⟩
  have hsing_v₁ := hsing_map v₀ hsing_v₀
  have hsing_v₂ := hsing_map v₁ hsing_v₁
  have hsing_g : ∀ k : Fin 3,
      MvPolynomial.eval (Pi.single k.castSucc (1 : K)) g = 0 ∧
      ∀ j : Fin 4, MvPolynomial.eval (Pi.single k.castSucc (1 : K)) (MvPolynomial.pderiv j g) = 0 := by
    intro k
    rw [sing_linSubst_iff M hM_det]
    have hmul : M.mulVec (Pi.single k.castSucc (1 : K)) = ![v₀, v₁, v₂] k := by
      ext i; simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      fin_cases k <;> rfl
    rw [hmul]
    simp_rw [← pderiv_map_ringHom]
    fin_cases k
    · exact hsing_v₀
    · exact hsing_v₁
    · exact hsing_v₂
  obtain ⟨αK, b₀, b₁, b₂, c₀, c₁, c₂, dK, hg_form⟩ :=
    cubic_vanishing_monomials g hg_hom hsing_g
  -- Galois symmetry of g: map frobHom g = linSubst P_cyc g
  let P_cyc : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]
  have hM_frob : M.map (frobHom (F := F)).toRingHom = M * P_cyc := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_four, M, P_cyc, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    fin_cases j
    · simp [v₁]
    · simp [v₂]
    · simp [v₂, v₁, frobHom_three h3]
    · simp [← he₃_eq]
  have hg_sym : MvPolynomial.map (frobHom (F := F)).toRingHom g = linSubst P_cyc g := by
    have hcomp : (frobHom (F := F) (K := K)).toRingHom.comp (algebraMap F K) = algebraMap F K := by
      ext a; exact (frobHom (F := F) (K := K)).commutes a
    simp only [g, linSubst_map, MvPolynomial.map_map, hcomp, hM_frob, ← linSubst_comp]
  obtain ⟨hα_fix, hb1_eq, hb2_eq, hc1_eq, hc2_eq, hd_fix⟩ :=
    canonical_galois_coeffs h3 g αK b₀ b₁ b₂ c₀ c₁ c₂ dK hg_form hg_sym
  obtain ⟨α, hα_eq⟩ := (frobHom_fixed_iff (F := F) αK).mp hα_fix
  obtain ⟨dF, hd_eq⟩ := (frobHom_fixed_iff (F := F) dK).mp hd_fix
  -- Irreducibility over AlgebraicClosure F transfers to g
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  let φ : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hφ_comp : φ.toRingHom.comp (algebraMap F K) = algebraMap F (AlgebraicClosure F) := by
    ext a; exact φ.commutes a
  have hMbar_det : IsUnit (M.map φ.toRingHom).det := by
    change IsUnit (φ.toRingHom.mapMatrix M).det
    rw [← RingHom.map_det]; exact hM_det.map φ.toRingHom
  have hg_bar_eq : MvPolynomial.map φ.toRingHom g =
      linSubst (M.map φ.toRingHom) (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) := by
    simp only [g, linSubst_map, MvPolynomial.map_map, hφ_comp]
  have hg_bar_irr : Irreducible (MvPolynomial.map φ.toRingHom g) := by
    rw [hg_bar_eq]
    change Irreducible ((linSubstEquiv (M.map φ.toRingHom) hMbar_det).toMulEquiv _)
    exact (MulEquiv.irreducible_iff (linSubstEquiv (M.map φ.toRingHom) hMbar_det).toMulEquiv).mpr hf_irr
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hαK0 : αK = 0 := by rw [← hα_eq, hα0, map_zero]
    rw [hαK0, map_zero, zero_mul, zero_mul, zero_mul, zero_add] at hg_form
    -- X 3 divides map φ g!
    have hfac : MvPolynomial.map φ.toRingHom g = MvPolynomial.X 3 *
        (MvPolynomial.C (φ b₀) * MvPolynomial.X 1 * MvPolynomial.X 2 +
         MvPolynomial.C (φ b₁) * MvPolynomial.X 2 * MvPolynomial.X 0 +
         MvPolynomial.C (φ b₂) * MvPolynomial.X 0 * MvPolynomial.X 1 +
         MvPolynomial.X 3 * (MvPolynomial.C (φ c₀) * MvPolynomial.X 0 +
           MvPolynomial.C (φ c₁) * MvPolynomial.X 1 + MvPolynomial.C (φ c₂) * MvPolynomial.X 2) +
         MvPolynomial.C (φ dK) * MvPolynomial.X 3 ^ 2) := by
      rw [hg_form]; simp [map_add, map_mul, map_pow]; ring
    rcases hg_bar_irr.isUnit_or_isUnit hfac with hu1 | hu2
    · obtain ⟨q, hq⟩ := hu1.exists_right_inv
      have h0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) hq
      simp at h0
    · obtain ⟨q, hq⟩ := hu2.exists_right_inv
      have h0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) hq
      simp at h0
  have hαK_ne : αK ≠ 0 := by rw [← hα_eq]; exact fun h => hα_ne ((algebraMap F K).injective (by simpa using h))
  -- Complete the cube: shift X_i ↦ X_i - (α⁻¹ * b_i) * X_3
  let β : K := αK⁻¹ * b₀
  let S_mat : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of ![![1, 0, 0, -β], ![0, 1, 0, -(frobHom (F := F) β)],
                ![0, 0, 1, -(frobHom (F := F) (frobHom (F := F) β))], ![0, 0, 0, 1]]
  have hS_det : IsUnit S_mat.det := by
    let S_inv : Matrix (Fin 4) (Fin 4) K :=
      Matrix.of ![![1, 0, 0, β], ![0, 1, 0, frobHom (F := F) β],
                  ![0, 0, 1, frobHom (F := F) (frobHom (F := F) β)], ![0, 0, 0, 1]]
    have hmul : S_mat * S_inv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, S_mat, S_inv]
    have hdet : S_mat.det * S_inv.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨S_inv.det, hdet⟩
  let M_tot : Matrix (Fin 4) (Fin 4) K := M * S_mat
  have hMtot_det : IsUnit M_tot.det := by
    rw [Matrix.det_mul]; exact hM_det.mul hS_det
  let γ : K := αK⁻¹ * c₀ - frobHom (F := F) β * frobHom (F := F) (frobHom (F := F) β)
  let δK : K := αK⁻¹ * dK + 2 * β * frobHom (F := F) β * frobHom (F := F) (frobHom (F := F) β) -
    (β * (αK⁻¹ * c₀) + frobHom (F := F) β * (αK⁻¹ * c₁) + frobHom (F := F) (frobHom (F := F) β) * (αK⁻¹ * c₂))
  have hδK_fix : frobHom (F := F) δK = δK := by
    simp only [δK, map_sub, map_add, map_mul, map_inv₀, map_ofNat, hα_fix, hd_fix,
      frobHom_three h3, ← hc1_eq, ← hc2_eq]
    have hc0_eq : frobHom (F := F) c₂ = c₀ := by
      rw [hc2_eq, hc1_eq, frobHom_three h3]
    rw [hc0_eq]
    ring
  obtain ⟨δ, hδ_eq⟩ := (frobHom_fixed_iff (F := F) δK).mp hδK_fix
  have hlin_canon : linSubst M_tot (MvPolynomial.map (algebraMap F K) f) =
      MvPolynomial.C αK * canonicalPoly h3 γ δ := by
    rw [← linSubst_comp]
    exact canonical_complete_cube h3 g αK b₀ b₁ b₂ c₀ c₁ c₂ dK hαK_ne hα_fix
      hb1_eq hb2_eq hc1_eq hc2_eq hg_form δ hδ_eq
  -- Check (γ = 0 ∧ δ ≠ 0) ∨ γ ≠ 0 from irreducibility
  have hcase : (γ = 0 ∧ δ ≠ 0) ∨ γ ≠ 0 := by
    by_cases hγ : γ = 0
    · left; refine ⟨hγ, ?_⟩
      intro hδ0
      have hcanon0 : canonicalPoly h3 γ δ = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
        simp [canonicalPoly, hγ, hδ0]
      have hMtot_bar : IsUnit (M_tot.map φ.toRingHom).det := by
        change IsUnit (φ.toRingHom.mapMatrix M_tot).det
        rw [← RingHom.map_det]; exact hMtot_det.map φ.toRingHom
      have hirr_tot : Irreducible (MvPolynomial.map φ.toRingHom (linSubst M_tot (MvPolynomial.map (algebraMap F K) f))) := by
        rw [linSubst_map, MvPolynomial.map_map, hφ_comp]
        change Irreducible ((linSubstEquiv (M_tot.map φ.toRingHom) hMtot_bar).toMulEquiv _)
        exact (MulEquiv.irreducible_iff (linSubstEquiv (M_tot.map φ.toRingHom) hMtot_bar).toMulEquiv).mpr hf_irr
      rw [hlin_canon, hcanon0, map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_X,
        MvPolynomial.map_X, MvPolynomial.map_C] at hirr_tot
      have hfac : (MvPolynomial.C (φ.toRingHom αK) : MvPolynomial (Fin 4) (AlgebraicClosure F)) *
            (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X (1 : Fin 4) * MvPolynomial.X (2 : Fin 4)) =
          (MvPolynomial.C (φ.toRingHom αK) * MvPolynomial.X (0 : Fin 4)) *
            (MvPolynomial.X (1 : Fin 4) * MvPolynomial.X (2 : Fin 4)) := by ring
      have hres : IsUnit ((MvPolynomial.C (φ.toRingHom αK) : MvPolynomial (Fin 4) (AlgebraicClosure F)) *
            MvPolynomial.X (0 : Fin 4)) ∨
          IsUnit ((MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) (AlgebraicClosure F)) *
            MvPolynomial.X (2 : Fin 4)) :=
        hirr_tot.isUnit_or_isUnit hfac
      rcases hres with hu1 | hu2
      · obtain ⟨q, hq⟩ := hu1.exists_right_inv
        have h0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) hq
        simp at h0
      · obtain ⟨q, hq⟩ := hu2.exists_right_inv
        have h0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) hq
        simp at h0
    · exact Or.inr hγ
  -- Build F-linear equivalence Ψ : K × F ≃ₗ[F] (Fin 4 → F) corresponding to M_tot.mulVec ![y, σ y, σ² y, w]
  have hMtot_frob_vec : ∀ (y : K) (w : F) (i : Fin 4),
      frobHom (F := F) (M_tot.mulVec ![y, frobHom (F := F) y, frobHom (F := F) (frobHom (F := F) y),
        algebraMap F K w] i) =
      M_tot.mulVec ![y, frobHom (F := F) y, frobHom (F := F) (frobHom (F := F) y),
        algebraMap F K w] i := by
    intro y w i
    have hSv : S_mat.mulVec ![y, frobHom (F := F) y, frobHom (F := F) (frobHom (F := F) y), algebraMap F K w] =
        ![y - β * algebraMap F K w, frobHom (F := F) (y - β * algebraMap F K w),
          frobHom (F := F) (frobHom (F := F) (y - β * algebraMap F K w)), algebraMap F K w] := by
      ext j; fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, S_mat, map_sub, map_mul, AlgHom.commutes] <;> ring
    have hmul : M_tot.mulVec ![y, frobHom (F := F) y, frobHom (F := F) (frobHom (F := F) y), algebraMap F K w] i =
        (y - β * algebraMap F K w) * v₀ i +
        frobHom (F := F) (y - β * algebraMap F K w) * v₁ i +
        frobHom (F := F) (frobHom (F := F) (y - β * algebraMap F K w)) * v₂ i +
        algebraMap F K w * algebraMap F K (e₃F i) := by
      rw [show M_tot.mulVec _ = M.mulVec (S_mat.mulVec _) from (Matrix.mulVec_mulVec _ _ _).symm, hSv]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, show e₃ i = algebraMap F K (e₃F i) from (congrFun he₃_eq i).symm]
      ring
    rw [hmul]
    simp only [map_add, map_mul, v₁, v₂, frobHom_three h3, AlgHom.commutes]
    ring
  obtain ⟨ΨEquiv, hΨFun⟩ := canonical_psi_equiv h3 M_tot hMtot_det hMtot_frob_vec
  have hcard_pts : Nat.card (points F f) = Nat.card {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} :=
    canonical_reduction_points_card h3 f hf_hom M_tot αK hαK_ne γ δ hlin_canon ΨEquiv hΨFun
  have hcol : ∀ k : Fin 3, M_tot.mulVec (Pi.single k.castSucc (1 : K)) = ![v₀, v₁, v₂] k := by
    intro k
    have hS_col : S_mat.mulVec (Pi.single k.castSucc (1 : K)) = Pi.single k.castSucc (1 : K) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, S_mat, Matrix.of_apply, Pi.single_apply]
      fin_cases k <;> fin_cases i <;> simp
    rw [show M_tot.mulVec _ = M.mulVec (S_mat.mulVec _) from (Matrix.mulVec_mulVec _ _ _).symm, hS_col]
    ext i; simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    fin_cases k <;> rfl
  obtain ⟨hfin_bar, hno4, hyes4⟩ :=
    canonical_reduction_sing_classify h3 f hf_hom P₀ hP₀_not M_tot hMtot_det αK hαK_ne γ δ hcase
      hlin_canon ΨEquiv hΨFun hcol
  exact ⟨γ, δ, hcase, hcard_pts, hfin_bar, hno4, hyes4⟩

end Reduction

section Sharpness

open MvPolynomial

variable {F K : Type} [Field F] [Finite F] [Field K] [Algebra F K]

private noncomputable def buildCanonicalMatrix (_h3 : Module.finrank F K = 3)
    (b : Module.Basis (Fin 3) F K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j =>
    match i, j with
    | 0, ⟨k, _⟩ => if hlt : k < 3 then b ⟨k, hlt⟩ else 0
    | 1, ⟨k, _⟩ => if hlt : k < 3 then frobHom (F := F) (b ⟨k, hlt⟩) else 0
    | 2, ⟨k, _⟩ => if hlt : k < 3 then frobHom (F := F) (frobHom (F := F) (b ⟨k, hlt⟩)) else 0
    | 3, 3 => 1
    | 3, _ => 0

private lemma buildCanonicalMatrix_det (h3 : Module.finrank F K = 3)
    (b : Module.Basis (Fin 3) F K) : IsUnit (buildCanonicalMatrix h3 b).det := by
  classical
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc3 : c 3 = 0 := by
    have h3' := congrFun hc 3
    simp [Fin.sum_univ_four, buildCanonicalMatrix] at h3'
    exact h3'
  have h012 : ∀ k : Fin 3,
      c 0 * b k + c 1 * frobHom (F := F) (b k) + c 2 * frobHom (F := F) (frobHom (F := F) (b k)) = 0 := by
    intro k
    have hk := congrFun hc k.castSucc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_four,
      hc3, zero_mul, add_zero, buildCanonicalMatrix] at hk
    fin_cases k <;> simpa using hk
  have hall : ∀ x : K,
      c 0 * x + c 1 * frobHom (F := F) x + c 2 * frobHom (F := F) (frobHom (F := F) x) = 0 := by
    intro x
    have hx := b.sum_repr x
    rw [← hx]
    simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := h012 k
    linear_combination (algebraMap F K (b.repr x k)) * hk
  let σ0 : K →ₐ[F] K := AlgHom.id F K
  let σ1 : K →ₐ[F] K := frobHom (F := F)
  let σ2 : K →ₐ[F] K := (frobHom (F := F)).comp (frobHom (F := F))
  obtain ⟨x₀, hx₀⟩ := exists_not_in_range (F := F) (K := K) h3
  have hne01 : σ0 ≠ σ1 := by
    intro h; exact hx₀ ((frobHom_fixed_iff (F := F) x₀).mp (congrArg (fun g => g x₀) h).symm)
  have hne12 : σ1 ≠ σ2 := by
    intro h; apply hne01; ext x
    exact frobHom_injective (F := F) (congrArg (fun g => g x) h)
  have hne02 : σ0 ≠ σ2 := by
    intro h; apply hne01; ext x
    have h1 := congrArg (frobHom (F := F) (K := K)) (congrArg (fun g => g x) h)
    simpa [σ0, σ1, σ2, frobHom_three h3] using h1.symm
  have hli_hom := linearIndependent_algHom_toLinearMap F K K
  have hsum_lin : ∑ σ ∈ ({σ0, σ1, σ2} : Finset (K →ₐ[F] K)),
      (if σ = σ0 then c 0 else if σ = σ1 then c 1 else c 2) • σ.toLinearMap = 0 := by
    ext x
    simp only [LinearMap.zero_apply, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hne01, hne02, hne12, or_self, not_false_eq_true, Finset.sum_singleton, ↓reduceIte,
      hne01.symm, hne02.symm, hne12.symm]
    simpa [σ0, σ1, σ2, add_assoc] using hall x
  have hzero := linearIndependent_iff'.mp hli_hom {σ0, σ1, σ2}
    (fun σ => if σ = σ0 then c 0 else if σ = σ1 then c 1 else c 2) hsum_lin
  have hc0 : c 0 = 0 := by simpa using hzero σ0 (by simp)
  have hc1 : c 1 = 0 := by simpa [hne01.symm] using hzero σ1 (by simp)
  have hc2 : c 2 = 0 := by simpa [hne02.symm, hne12.symm] using hzero σ2 (by simp)
  intro i; fin_cases i <;> assumption

private lemma build_canonical_points_card (h3 : Module.finrank F K = 3)
    (b : Module.Basis (Fin 3) F K) (γ : K) (δ : F)
    (f : MvPolynomial (Fin 4) F) (hf_hom : f.IsHomogeneous 3)
    (hf_map : MvPolynomial.map (algebraMap F K) f =
      linSubst (buildCanonicalMatrix h3 b) (canonicalPoly h3 γ δ)) :
    Nat.card (points F f) = Nat.card {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} := by
  let B := buildCanonicalMatrix h3 b
  let h := canonicalPoly h3 γ δ
  let Φ : (Fin 4 → F) ≃ₗ[F] (K × F) :=
    { toFun := fun v => (v 0 • b 0 + v 1 • b 1 + v 2 • b 2, v 3)
      map_add' := fun v w => by
        apply Prod.ext
        · simp only [Prod.fst_add, Pi.add_apply, add_smul]; abel
        · rfl
      map_smul' := fun r v => by
        apply Prod.ext
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]
        · rfl
      invFun := fun p => ![b.repr p.1 0, b.repr p.1 1, b.repr p.1 2, p.2]
      left_inv := fun v => by
        ext i
        have hrepr : ∀ k : Fin 3, b.repr (v 0 • b 0 + v 1 • b 1 + v 2 • b 2) k = v k.castSucc := by
          intro k; simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply,
            Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
          fin_cases k <;> simp
        fin_cases i
        · exact hrepr 0
        · exact hrepr 1
        · exact hrepr 2
        · simp
      right_inv := fun ⟨y, w⟩ => by
        apply Prod.ext
        · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have hy := b.sum_repr y
          rw [Fin.sum_univ_three] at hy
          exact hy
        · rfl }
  have heval_Φ : ∀ v : Fin 4 → F,
      MvPolynomial.eval v f = 0 ↔
        nmK h3 (Φ v).1 + (Φ v).2 ^ 2 * trK h3 (γ * (Φ v).1) + δ * (Φ v).2 ^ 3 = 0 := by
    intro v
    have hBv : B.mulVec (fun i => algebraMap F K (v i)) =
        ![(Φ v).1, frobHom (F := F) (Φ v).1, frobHom (F := F) (frobHom (F := F) (Φ v).1),
          algebraMap F K (Φ v).2] := by
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B, buildCanonicalMatrix, Φ, Algebra.smul_def, mul_comm]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B, buildCanonicalMatrix, Φ, map_add, Algebra.smul_def,
          map_mul, AlgHom.commutes, mul_comm]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B, buildCanonicalMatrix, Φ, map_add, Algebra.smul_def,
          map_mul, AlgHom.commutes, mul_comm]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B, buildCanonicalMatrix, Φ]
    have hiff : MvPolynomial.eval v f = 0 ↔
        MvPolynomial.eval ![(Φ v).1, frobHom (F := F) (Φ v).1, frobHom (F := F) (frobHom (F := F) (Φ v).1),
          algebraMap F K (Φ v).2] h = 0 := by
      rw [← (algebraMap F K).injective.eq_iff, map_zero, ← eval_map_comp, hf_map]
      change MvPolynomial.eval (fun i => algebraMap F K (v i)) (linSubst B h) = 0 ↔ _
      rw [eval_linSubst, hBv]
    rw [hiff, ← (algebraMap F K).injective.eq_iff, map_zero]
    simp only [h, canonicalPoly, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, algebraMap_nmK, algebraMap_trK]
  let toP : {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} → points F f := fun ⟨y, hy⟩ =>
    have hne : Φ.symm (y, 1) ≠ 0 := by
      intro h0; have := congrArg Φ h0; rw [Φ.apply_symm_apply, map_zero] at this
      exact one_ne_zero (congrArg Prod.snd this)
    ⟨Projectivization.mk F (Φ.symm (y, 1)) hne, by
      rw [points_mk_iff hf_hom hne, heval_Φ, Φ.apply_symm_apply]
      simpa using hy⟩
  have htoP_bij : Function.Bijective toP := by
    constructor
    · intro ⟨y₁, _⟩ ⟨y₂, _⟩ h0
      have hmk := congrArg Subtype.val h0
      rw [Projectivization.mk_eq_mk_iff] at hmk
      obtain ⟨c, hc⟩ := hmk
      rw [Units.smul_def, ← map_smul] at hc
      have hp := Φ.symm.injective hc
      have hc1 : (c : F) = 1 := by simpa using congrArg Prod.snd hp
      ext
      have hy := congrArg Prod.fst hp
      simpa [hc1] using hy.symm
    · intro ⟨P, hP⟩
      let p := Φ P.rep
      have hp_ne : p ≠ 0 := by intro h0; exact P.rep_nonzero (Φ.injective (h0.trans (map_zero Φ).symm))
      have hp_eval : nmK h3 p.1 + p.2 ^ 2 * trK h3 (γ * p.1) + δ * p.2 ^ 3 = 0 :=
        (heval_Φ P.rep).mp hP
      have hw_ne : p.2 ≠ 0 := by
        intro hw0
        rw [hw0] at hp_eval
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
          mul_zero] at hp_eval
        exact hp_ne (Prod.ext ((nmK_eq_zero_iff h3 p.1).mp hp_eval) hw0)
      let y : K := algebraMap F K p.2⁻¹ * p.1
      have hy_mem : nmK h3 y + trK h3 (γ * y) + δ = 0 := by
        have h1 : nmK h3 y = p.2⁻¹ ^ 3 * nmK h3 p.1 := by rw [nmK_mul, nmK_algebraMap]
        have h2 : trK h3 (γ * y) = p.2⁻¹ * trK h3 (γ * p.1) := by
          rw [show γ * y = algebraMap F K p.2⁻¹ * (γ * p.1) by simp [y]; ring, trK_algebraMap_mul]
        rw [h1, h2]
        apply mul_left_cancel₀ (pow_ne_zero 3 hw_ne)
        rw [mul_zero]
        have hi3 : p.2 ^ 3 * p.2⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw_ne, one_pow]
        have hi1 : p.2 ^ 3 * p.2⁻¹ = p.2 ^ 2 := by
          rw [pow_succ, mul_assoc, mul_inv_cancel₀ hw_ne, mul_one]
        calc p.2 ^ 3 * (p.2⁻¹ ^ 3 * nmK h3 p.1 + p.2⁻¹ * trK h3 (γ * p.1) + δ)
            = (p.2 ^ 3 * p.2⁻¹ ^ 3) * nmK h3 p.1 + (p.2 ^ 3 * p.2⁻¹) * trK h3 (γ * p.1) + δ * p.2 ^ 3 := by ring
          _ = nmK h3 p.1 + p.2 ^ 2 * trK h3 (γ * p.1) + δ * p.2 ^ 3 := by rw [hi3, one_mul, hi1]
          _ = 0 := hp_eval
      refine ⟨⟨y, hy_mem⟩, ?_⟩
      ext1
      dsimp [toP]
      rw [← Projectivization.mk_rep P, eq_comm, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 p.2 hw_ne, ?_⟩
      rw [Units.smul_def, Units.val_mk0, ← map_smul, ← Φ.symm_apply_apply P.rep]
      congr 1
      apply Prod.ext
      · change p.2 • (algebraMap F K p.2⁻¹ * p.1) = p.1
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hw_ne, map_one, one_mul]
      · change p.2 * 1 = p.2; ring
  exact (Nat.card_congr (Equiv.ofBijective toP htoP_bij)).symm

private lemma build_canonical_surface (h3 : Module.finrank F K = 3)
    (γ : K) (δ : F) (hcase : (γ = 0 ∧ δ ≠ 0) ∨ γ ≠ 0)
    (hno4 : ∀ s : F, ¬ (γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s)) :
    ∃ f : MvPolynomial (Fin 4) F,
      f.IsHomogeneous 3 ∧
      Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∧
      (∃ P ∈ singPoints F K f, ¬ isRational F K P) ∧
      singPoints F F f = ∅ ∧
      Nat.card (singPoints F (AlgebraicClosure F) f) = 3 ∧
      Nat.card (points F f) = Nat.card {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} := by
  have : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 3) F K := Module.finBasisOfFinrankEq F K h3
  let B : Matrix (Fin 4) (Fin 4) K := buildCanonicalMatrix h3 b
  have hB_det : IsUnit B.det := buildCanonicalMatrix_det h3 b
  let h := canonicalPoly h3 γ δ
  let fK : MvPolynomial (Fin 4) K := linSubst B h
  have hB_frob :
      MvPolynomial.map (frobHom (F := F)).toRingHom (linSubst B (MvPolynomial.X 0)) = linSubst B (MvPolynomial.X 1) ∧
      MvPolynomial.map (frobHom (F := F)).toRingHom (linSubst B (MvPolynomial.X 1)) = linSubst B (MvPolynomial.X 2) ∧
      MvPolynomial.map (frobHom (F := F)).toRingHom (linSubst B (MvPolynomial.X 2)) = linSubst B (MvPolynomial.X 0) ∧
      MvPolynomial.map (frobHom (F := F)).toRingHom (linSubst B (MvPolynomial.X 3)) = linSubst B (MvPolynomial.X 3) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [linSubst, B, buildCanonicalMatrix, Fin.sum_univ_four, map_add, map_mul, frobHom_three h3]
  have hfK_fix : MvPolynomial.map (frobHom (F := F)).toRingHom fK = fK := by
    simp only [fK, h, canonicalPoly, map_add, map_mul, map_pow, linSubst, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    have h0 := hB_frob.1; have h1 := hB_frob.2.1; have h2 := hB_frob.2.2.1; have h3' := hB_frob.2.2.2
    simp only [linSubst] at h0 h1 h2 h3'
    rw [h0, h1, h2, h3', AlgHom.toRingHom_eq_coe, RingHom.coe_coe, frobHom_three h3,
      (frobHom (F := F) (K := K)).commutes δ]
    ring
  have hcoeff_fix : ∀ m : Fin 4 →₀ ℕ, frobHom (F := F) (fK.coeff m) = fK.coeff m := by
    intro m
    have := congrArg (MvPolynomial.coeff m) hfK_fix
    simpa [MvPolynomial.coeff_map] using this
  classical
  let toF : K → F := fun x =>
    if hx : frobHom (F := F) x = x then ((frobHom_fixed_iff (F := F) x).mp hx).choose else 0
  let f : MvPolynomial (Fin 4) F := ∑ m ∈ fK.support, MvPolynomial.monomial m (toF (fK.coeff m))
  have hf_map : MvPolynomial.map (algebraMap F K) f = fK := by
    rw [fK.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial]
    congr 1
    simp only [toF, hcoeff_fix m, ↓reduceDIte]
    exact ((frobHom_fixed_iff (F := F) (fK.coeff m)).mp (hcoeff_fix m)).choose_spec
  have hf_hom : f.IsHomogeneous 3 := by
    have hfK_hom : fK.IsHomogeneous 3 := linSubst_isHomogeneous B (canonicalPoly_isHomogeneous h3 γ δ)
    intro m hm
    have hm' : fK.coeff m ≠ 0 := by
      rw [← hf_map, MvPolynomial.coeff_map]
      exact fun h => hm ((algebraMap F K).injective (by simpa using h))
    exact hfK_hom hm'
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  let φ : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hφ_comp : φ.toRingHom.comp (algebraMap F K) = algebraMap F (AlgebraicClosure F) := by
    ext a; exact φ.commutes a
  have hBbar_det : IsUnit (B.map φ.toRingHom).det := by
    change IsUnit (φ.toRingHom.mapMatrix B).det
    rw [← RingHom.map_det]; exact hB_det.map φ.toRingHom
  have hf_irr : Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) := by
    rw [← hφ_comp, ← MvPolynomial.map_map, hf_map]
    simp only [fK, linSubst_map]
    change Irreducible ((linSubstEquiv (B.map φ.toRingHom) hBbar_det).toMulEquiv _)
    rw [MulEquiv.irreducible_iff]
    have hmap_h : MvPolynomial.map φ.toRingHom h =
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 3 ^ 2 * (MvPolynomial.C (φ γ) * MvPolynomial.X 0 +
          MvPolynomial.C (φ (frobHom (F := F) γ)) * MvPolynomial.X 1 +
          MvPolynomial.C (φ (frobHom (F := F) (frobHom (F := F) γ))) * MvPolynomial.X 2) +
        MvPolynomial.C (φ (algebraMap F K δ)) * MvPolynomial.X 3 ^ 3 := by
      simp [h, canonicalPoly, map_add, map_mul, map_pow]
    rw [hmap_h]
    refine canonical_cubic_irreducible _ _ _ _ ?_
    rcases hcase with ⟨rfl, hδ⟩ | hγ
    · left
      refine ⟨by simp, by simp, by simp, ?_⟩
      rw [φ.commutes]; exact fun h => hδ ((algebraMap F (AlgebraicClosure F)).injective (by simpa using h))
    · right
      refine ⟨fun h => hγ (φ.injective (by simpa using h)),
        fun h => hγ (frobHom_injective (F := F) (φ.injective (by simpa using h))),
        fun h => hγ (frobHom_injective (F := F) (frobHom_injective (F := F) (φ.injective (by simpa using h))))⟩
  let u₀ : Fin 4 → K := B⁻¹.mulVec ![1, 0, 0, 0]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have h1 := congrArg B.mulVec h0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_det, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    simpa using congrFun h1 0
  let P₀ : ℙ K (Fin 4 → K) := Projectivization.mk K u₀ hu₀_ne
  have hP₀_mem : P₀ ∈ singPoints F K f := by
    rw [singPoints_mk_iff hf_hom hu₀_ne]
    simp_rw [pderiv_map_ringHom, hf_map]
    change MvPolynomial.eval u₀ (linSubst B h) = 0 ∧
      ∀ i : Fin 4, MvPolynomial.eval u₀ (MvPolynomial.pderiv i (linSubst B h)) = 0
    rw [sing_linSubst_iff B hB_det]
    have hBu : B.mulVec u₀ = ![1, 0, 0, 0] := by
      simp [u₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_det]
    rw [hBu]
    have hcl := canonical_sing_classify h3 (AlgHom.id F K) γ δ hcase
    have he0 := hcl.2.1.1
    obtain ⟨c, hc⟩ := rep_mk_eq K ![1, 0, 0, 0] (by intro h0; simpa using congrFun h0 0)
    have hhom_h : (canonicalPoly h3 γ δ).IsHomogeneous 3 := canonicalPoly_isHomogeneous h3 γ δ
    have hidK : (AlgHom.id F K).toRingHom = RingHom.id K := rfl
    simpa only [h, hidK, MvPolynomial.map_id, Set.mem_ofPred_eq, hc, Units.smul_def,
      eval_smul_of_isHomogeneous hhom_h, eval_smul_of_isHomogeneous (pderiv_isHomogeneous_two hhom_h _),
      mul_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0), pow_eq_zero_iff (by decide : 2 ≠ 0),
      Units.ne_zero, false_or] using he0
  have hP₀_not : ¬ isRational F K P₀ := by
    rintro ⟨c, vF, hvF⟩
    obtain ⟨d, hd⟩ := rep_mk_eq K u₀ hu₀_ne
    have hu_eq : u₀ = ((d : K)⁻¹ * c) • (fun i => algebraMap F K (vF i)) := by
      ext i
      have h1 := congrFun hd i
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      have h2 := hvF i; rw [h1] at h2
      calc u₀ i = (d : K)⁻¹ * ((d : K) * u₀ i) := by rw [← mul_assoc, inv_mul_cancel₀ d.ne_zero, one_mul]
        _ = (d : K)⁻¹ * (c * algebraMap F K (vF i)) := by rw [h2]
        _ = ((d : K)⁻¹ * c) * algebraMap F K (vF i) := by ring
    have hBu : B.mulVec u₀ = ![1, 0, 0, 0] := by
      simp [u₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_det]
    rw [hu_eq, Matrix.mulVec_smul] at hBu
    let x : K := vF 0 • b 0 + vF 1 • b 1 + vF 2 • b 2
    have hrow0 : B.mulVec (fun i => algebraMap F K (vF i)) 0 = x := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B, buildCanonicalMatrix, x, Algebra.smul_def, mul_comm]
    have hrow1 : B.mulVec (fun i => algebraMap F K (vF i)) 1 = frobHom (F := F) x := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B, buildCanonicalMatrix, x, map_add, Algebra.smul_def,
        map_mul, AlgHom.commutes, mul_comm]
    have h0 := congrFun hBu 0
    have h1 := congrFun hBu 1
    simp only [Pi.smul_apply, smul_eq_mul, hrow0, hrow1, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hcoef_ne : (d : K)⁻¹ * c ≠ 0 := by intro hz; rw [hz, zero_mul] at h0; exact zero_ne_one h0
    have hfx0 : frobHom (F := F) x = 0 := (mul_eq_zero.mp h1).resolve_left hcoef_ne
    have hx0 : x = 0 := frobHom_injective (F := F) (by simpa using hfx0)
    rw [hx0, mul_zero] at h0
    exact zero_ne_one h0
  let hbar_sing_equiv :
      singPoints F (AlgebraicClosure F) f ≃
      {P : ℙ (AlgebraicClosure F) (Fin 4 → AlgebraicClosure F) |
        MvPolynomial.eval P.rep (MvPolynomial.map φ.toRingHom h) = 0 ∧
        ∀ i : Fin 4, MvPolynomial.eval P.rep
          (MvPolynomial.pderiv i (MvPolynomial.map φ.toRingHom h)) = 0} :=
    Equiv.subtypeEquiv (projLinEquiv (B.map φ.toRingHom) hBbar_det) (by
      intro P
      induction P using Projectivization.ind with
      | h v hv =>
        have hv_bar : (B.map φ.toRingHom).mulVec v ≠ 0 := by
          intro h0; apply hv
          have := congrArg (B.map φ.toRingHom)⁻¹.mulVec h0
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBbar_det, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        rw [singPoints_mk_iff hf_hom hv, projLinEquiv_mk]
        obtain ⟨c, hc⟩ := rep_mk_eq (AlgebraicClosure F) _ hv_bar
        have hhom_h : (MvPolynomial.map φ.toRingHom h).IsHomogeneous 3 :=
          (canonicalPoly_isHomogeneous h3 γ δ).map _
        simp only [Set.mem_ofPred_eq, hc, Units.smul_def, eval_smul_of_isHomogeneous hhom_h,
          eval_smul_of_isHomogeneous (pderiv_isHomogeneous_two hhom_h _),
          mul_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0), pow_eq_zero_iff (by decide : 2 ≠ 0),
          Units.ne_zero, false_or]
        have hf_bar : MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f =
            linSubst (B.map φ.toRingHom) (MvPolynomial.map φ.toRingHom h) := by
          rw [← hφ_comp, ← MvPolynomial.map_map, hf_map, linSubst_map]
        simp_rw [pderiv_map_ringHom, hf_bar]
        exact sing_linSubst_iff (B.map φ.toRingHom) hBbar_det (MvPolynomial.map φ.toRingHom h) v)
  have hcl_bar := canonical_sing_classify h3 φ γ δ hcase
  have hS_bar := hcl_bar.2.2.1 hno4
  have hcard_bar : Nat.card (singPoints F (AlgebraicClosure F) f) = 3 := by
    rw [Nat.card_congr hbar_sing_equiv, hS_bar]
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hcl_bar.1.2.1]
    · simp [hcl_bar.1.1, hcl_bar.1.2.2]
  have hempty_F : singPoints F F f = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro PF hPF
    rw [singPoints_self_iff] at hPF
    let vF := PF.rep
    have hvF_ne : vF ≠ 0 := PF.rep_nonzero
    have hv_bar_ne : (fun i => algebraMap F (AlgebraicClosure F) (vF i)) ≠ 0 := by
      intro h0; apply hvF_ne; ext i
      exact (algebraMap F (AlgebraicClosure F)).injective (by simpa using congrFun h0 i)
    let Pbar : ℙ (AlgebraicClosure F) (Fin 4 → AlgebraicClosure F) :=
      Projectivization.mk (AlgebraicClosure F) (fun i => algebraMap F (AlgebraicClosure F) (vF i)) hv_bar_ne
    have hPbar_mem : Pbar ∈ singPoints F (AlgebraicClosure F) f := by
      rw [singPoints_mk_iff hf_hom hv_bar_ne]
      exact ⟨by rw [eval_map_comp, hPF.1, map_zero],
        fun i => by rw [eval_map_comp, hPF.2 i, map_zero]⟩
    have hQ : (hbar_sing_equiv ⟨Pbar, hPbar_mem⟩).1 ∈
        ({Projectivization.mk (AlgebraicClosure F) ![1, 0, 0, 0] (by intro h0; simpa using congrFun h0 0),
          Projectivization.mk (AlgebraicClosure F) ![0, 1, 0, 0] (by intro h0; simpa using congrFun h0 1),
          Projectivization.mk (AlgebraicClosure F) ![0, 0, 1, 0] (by intro h0; simpa using congrFun h0 2)} :
          Set (ℙ (AlgebraicClosure F) (Fin 4 → AlgebraicClosure F))) := by
      rw [← hS_bar]; exact (hbar_sing_equiv ⟨Pbar, hPbar_mem⟩).2
    let x : K := vF 0 • b 0 + vF 1 • b 1 + vF 2 • b 2
    have hBv : (B.map φ.toRingHom).mulVec (fun i => algebraMap F (AlgebraicClosure F) (vF i)) =
        ![φ x, φ (frobHom (F := F) x), φ (frobHom (F := F) (frobHom (F := F) x)),
          algebraMap F (AlgebraicClosure F) (vF 3)] := by
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B, buildCanonicalMatrix, x, map_add, Algebra.smul_def,
          map_mul, φ.commutes, mul_comm]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B, buildCanonicalMatrix, x, map_add, Algebra.smul_def,
          map_mul, φ.commutes, AlgHom.commutes, mul_comm]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B, buildCanonicalMatrix, x, map_add, Algebra.smul_def,
          map_mul, φ.commutes, AlgHom.commutes, mul_comm]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B, buildCanonicalMatrix]
    have hQ_eq : (hbar_sing_equiv ⟨Pbar, hPbar_mem⟩).1 =
        Projectivization.mk (AlgebraicClosure F)
          ![φ x, φ (frobHom (F := F) x), φ (frobHom (F := F) (frobHom (F := F) x)),
            algebraMap F (AlgebraicClosure F) (vF 3)] (by
            rw [← hBv]
            intro h0; apply hv_bar_ne
            have := congrArg (B.map φ.toRingHom)⁻¹.mulVec h0
            rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBbar_det, Matrix.one_mulVec, Matrix.mulVec_zero] at this) := by
      change projLinEquiv (B.map φ.toRingHom) hBbar_det Pbar = _
      rw [projLinEquiv_mk]
      congr 1
    rw [hQ_eq] at hQ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff] at hQ
    rcases hQ with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
    · have h0 := congrFun hc 0; have h1 := congrFun hc 1
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero] at h0 h1
      have hx0 : x = 0 := frobHom_injective (F := F) (φ.injective (by simpa using h1.symm))
      rw [hx0, map_zero] at h0; exact c.ne_zero h0
    · have h0 := congrFun hc 0; have h1 := congrFun hc 1
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero] at h0 h1
      have hx0 : x = 0 := φ.injective (by simpa using h0.symm)
      rw [hx0, map_zero, map_zero] at h1; exact c.ne_zero h1
    · have h0 := congrFun hc 0; have h2 := congrFun hc 2
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero] at h0 h2
      have hx0 : x = 0 := φ.injective (by simpa using h0.symm)
      rw [hx0, map_zero, map_zero, map_zero] at h2; exact c.ne_zero h2
  have hcard_pts := build_canonical_points_card h3 b γ δ f hf_hom hf_map
  exact ⟨f, hf_hom, hf_irr, ⟨P₀, hP₀_mem, hP₀_not⟩, hempty_F, hcard_bar, hcard_pts⟩

lemma exists_max_surface (h3 : Module.finrank F K = 3) :
    ∃ f : MvPolynomial (Fin 4) F,
      f.IsHomogeneous 3 ∧
      Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∧
      (∃ P ∈ singPoints F K f, ¬ isRational F K P) ∧
      singPoints F F f = ∅ ∧
      Nat.card (singPoints F (AlgebraicClosure F) f) = 3 ∧
      Nat.card (points F f) = Nat.card F ^ 2 + Nat.card F + 1 := by
  obtain ⟨f, h1, h2, h3', h4, h5, h6⟩ :=
    build_canonical_surface h3 0 1 (Or.inl ⟨rfl, one_ne_zero⟩) (fun _ h => h.1 rfl)
  refine ⟨f, h1, h2, h3', h4, h5, ?_⟩
  rw [h6]
  have hset : {y : K | nmK h3 y + trK h3 (0 * y) + 1 = 0} = {y : K | nmK h3 y = -1} := by
    ext y
    have htr0 : trK h3 0 = 0 := by
      apply (algebraMap F K).injective; simp [algebraMap_trK]
    simp only [Set.mem_ofPred_eq, zero_mul, htr0, add_zero]
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [hset]
  exact nmK_fiber_card h3 (-1) (neg_ne_zero.mpr one_ne_zero)

lemma exists_min_surface (h3 : Module.finrank F K = 3) :
    ∃ f : MvPolynomial (Fin 4) F,
      f.IsHomogeneous 3 ∧
      Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∧
      (∃ P ∈ singPoints F K f, ¬ isRational F K P) ∧
      singPoints F F f = ∅ ∧
      Nat.card (singPoints F (AlgebraicClosure F) f) = 3 ∧
      Nat.card (points F f) = Nat.card F ^ 2 - Nat.card F + 1 := by
  have := Fintype.ofFinite F
  have hparams : ∃ (A : F) (δ : F), A ≠ 0 ∧ ∀ x : F, x ^ 2 + δ * x - A ≠ 0 := by
    by_cases h2 : (2 : F) = 0
    · -- In char 2, x ↦ x^2 + x is not injective (0 and 1 both map to 0), hence not surjective
      have hnot_inj : ¬ Function.Injective (fun x : F => x ^ 2 + x) := by
        intro hinj
        have h01 : (0 : F) = 1 := hinj (by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow]
          exact (show (1 : F) + 1 = 0 by linear_combination h2).symm)
        exact zero_ne_one h01
      have hnot_surj : ¬ Function.Surjective (fun x : F => x ^ 2 + x) :=
        fun hs => hnot_inj (Finite.injective_iff_surjective.mpr hs)
      rw [Function.Surjective] at hnot_surj
      push Not at hnot_surj
      obtain ⟨A, hA⟩ := hnot_surj
      have hA_ne : A ≠ 0 := by
        intro h0; exact hA 0 (by simp [h0])
      refine ⟨A, 1, hA_ne, fun x hx => hA x ?_⟩
      linear_combination hx
    · -- In odd char, x ↦ x^2 on Fˣ is not injective (1 and -1), hence not surjective
      have hnot_inj : ¬ Function.Injective (fun u : Fˣ => u ^ 2) := by
        intro hinj
        have h1 : (1 : Fˣ) = -1 := hinj (by simp)
        have h1' : (1 : F) = -1 := congrArg Units.val h1
        exact h2 (by linear_combination h1')
      have hnot_surj : ¬ Function.Surjective (fun u : Fˣ => u ^ 2) :=
        fun hs => hnot_inj (Finite.injective_iff_surjective.mpr hs)
      rw [Function.Surjective] at hnot_surj
      push Not at hnot_surj
      obtain ⟨u, hu⟩ := hnot_surj
      refine ⟨u.1, 0, u.ne_zero, fun x hx => ?_⟩
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0] at hx
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
          zero_sub, neg_eq_zero] at hx
        exact u.ne_zero hx
      exact hu (Units.mk0 x hx0) (by ext; simp only [Units.val_pow_eq_pow_val, Units.val_mk0]; linear_combination hx)
  obtain ⟨A, δ, hA, hno_root⟩ := hparams
  obtain ⟨γ, hγ_nm⟩ := nmK_surjective (F := F) (K := K) h3 A hA
  have hγ_ne : γ ≠ 0 := by
    intro h0; rw [h0, (nmK_eq_zero_iff h3 0).mpr rfl] at hγ_nm; exact hA hγ_nm.symm
  have hquad_empty : {x : F | A * x ^ 2 + (A * δ) * x - A ^ 2 = 0} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have hfac : A * (x ^ 2 + δ * x - A) = 0 := by linear_combination hx
    exact hno_root x ((mul_eq_zero.mp hfac).resolve_left hA)
  have hno4 : ∀ s : F, ¬ (γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s) := by
    intro s ⟨_, hs1, hs2⟩
    have hcard1 : Nat.card {x : F | A * x ^ 2 + (A * δ) * x - A ^ 2 = 0} = 1 :=
      (card_quad_roots_eq_one_iff A hA δ).mpr ⟨s, by rw [← hγ_nm]; exact hs1, hs2⟩
    rw [hquad_empty, Nat.card_coe_set_eq, Set.ncard_empty] at hcard1
    omega
  obtain ⟨f, h1, h2, h3', h4, h5, h6⟩ :=
    build_canonical_surface h3 γ δ (Or.inr hγ_ne) hno4
  refine ⟨f, h1, h2, h3', h4, h5, ?_⟩
  rw [h6]
  -- Bijection y ↦ γ * y
  have hbij : Nat.card {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} =
      Nat.card {z : K | nmK h3 z + A * trK h3 z + A * δ = 0} := by
    let e : {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} ≃
        {z : K | nmK h3 z + A * trK h3 z + A * δ = 0} :=
      { toFun := fun ⟨y, hy⟩ => ⟨γ * y, by
          simp only [Set.mem_ofPred_eq] at hy ⊢
          rw [nmK_mul, hγ_nm]; linear_combination A * hy⟩
        invFun := fun ⟨z, hz⟩ => ⟨γ⁻¹ * z, by
          simp only [Set.mem_ofPred_eq] at hz ⊢
          have hgz : γ * (γ⁻¹ * z) = z := by rw [← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul]
          rw [hgz]
          apply mul_left_cancel₀ hA
          rw [mul_zero, ← hγ_nm]
          rw [← hγ_nm] at hz
          have hnm : nmK h3 γ * nmK h3 (γ⁻¹ * z) = nmK h3 z := by
            rw [← nmK_mul, hgz]
          linear_combination hnm + hz⟩
        left_inv := fun ⟨y, _⟩ => by ext; simp [← mul_assoc, inv_mul_cancel₀ hγ_ne]
        right_inv := fun ⟨z, _⟩ => by ext; simp [← mul_assoc, mul_inv_cancel₀ hγ_ne] }
    exact Nat.card_congr e
  rw [hbij, card_norm_trace_eq h3 A hA (A * δ), hquad_empty, Nat.card_coe_set_eq,
    Set.ncard_empty, zero_mul, add_zero]

end Sharpness

end OMA.P_mo_285854_c3

theorem OMA.solution : type_of% @OMA.S_mo_285854_c3.main := by
  intro F K _ _ _ _ h3
  open OMA.P_mo_285854_c3 in
  have hq2 : 2 ≤ Nat.card F := card_F_ge_two (F := F)
  have hcount_of_canon : ∀ (γ : K) (δ : F), ((γ = 0 ∧ δ ≠ 0) ∨ γ ≠ 0) →
      ((∀ s : F, ¬ (γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s)) →
        Nat.card {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} = Nat.card F ^ 2 - Nat.card F + 1 ∨
        Nat.card {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} = Nat.card F ^ 2 + Nat.card F + 1) ∧
      ((∃ s : F, γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s) →
        Nat.card {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} = Nat.card F ^ 2 + 1) := by
    intro γ δ hcase
    rcases hcase with ⟨rfl, hδ⟩ | hγ
    · constructor
      · intro _
        right
        have hset : {y : K | nmK h3 y + trK h3 (0 * y) + δ = 0} = {y : K | nmK h3 y = -δ} := by
          ext y
          have htr0 : trK h3 0 = 0 := by apply (algebraMap F K).injective; simp [algebraMap_trK]
          simp only [Set.mem_ofPred_eq, zero_mul, htr0, add_zero]
          exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
        rw [hset]
        exact nmK_fiber_card h3 (-δ) (neg_ne_zero.mpr hδ)
      · rintro ⟨_, h0, _⟩; exact absurd rfl h0
    · let A : F := nmK h3 γ
      have hA : A ≠ 0 := by rw [ne_eq, nmK_eq_zero_iff]; exact hγ
      have hbij : Nat.card {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} =
          Nat.card {z : K | nmK h3 z + A * trK h3 z + A * δ = 0} := by
        let e : {y : K | nmK h3 y + trK h3 (γ * y) + δ = 0} ≃
            {z : K | nmK h3 z + A * trK h3 z + A * δ = 0} :=
          { toFun := fun ⟨y, hy⟩ => ⟨γ * y, by
              simp only [Set.mem_ofPred_eq] at hy ⊢
              rw [nmK_mul]; simp only [A]; linear_combination (nmK h3 γ) * hy⟩
            invFun := fun ⟨z, hz⟩ => ⟨γ⁻¹ * z, by
              simp only [Set.mem_ofPred_eq] at hz ⊢
              have hgz : γ * (γ⁻¹ * z) = z := by rw [← mul_assoc, mul_inv_cancel₀ hγ, one_mul]
              rw [hgz]
              apply mul_left_cancel₀ hA
              rw [mul_zero]
              have hnm : A * nmK h3 (γ⁻¹ * z) = nmK h3 z := by
                change nmK h3 γ * nmK h3 (γ⁻¹ * z) = nmK h3 z
                rw [← nmK_mul, hgz]
              linear_combination hnm + hz⟩
            left_inv := fun ⟨y, _⟩ => by ext; simp [← mul_assoc, inv_mul_cancel₀ hγ]
            right_inv := fun ⟨z, _⟩ => by ext; simp [← mul_assoc, mul_inv_cancel₀ hγ] }
        exact Nat.card_congr e
      have hcnt := hbij.trans (card_norm_trace_eq h3 A hA (A * δ))
      let m := Nat.card {x : F | A * x ^ 2 + (A * δ) * x - A ^ 2 = 0}
      have hm_le : m ≤ 2 := card_quad_roots_le_two A hA (A * δ)
      have hm1_iff := card_quad_roots_eq_one_iff A hA δ
      constructor
      · intro hno
        have hm_ne1 : m ≠ 1 := fun hm1 => by
          obtain ⟨s, hs1, hs2⟩ := hm1_iff.mp hm1
          exact hno s ⟨hγ, hs1, hs2⟩
        have hm02 : m = 0 ∨ m = 2 := by omega
        rcases hm02 with hm0 | hm2
        · left; rw [hcnt]; change Nat.card F ^ 2 - Nat.card F + 1 + m * Nat.card F = _; rw [hm0]; omega
        · right; rw [hcnt]; change Nat.card F ^ 2 - Nat.card F + 1 + m * Nat.card F = _; rw [hm2]
          have : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
          omega
      · rintro ⟨s, _, hs1, hs2⟩
        have hm1 : m = 1 := hm1_iff.mpr ⟨s, hs1, hs2⟩
        rw [hcnt]; change Nat.card F ^ 2 - Nat.card F + 1 + m * Nat.card F = _; rw [hm1]
        have : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
        omega
  refine ⟨?_, ?_, exists_min_surface h3, exists_max_surface h3⟩
  · intro f hf_hom hf_irr hP₀ hempty
    obtain ⟨γ, δ, hcase, hcard_pts, hfin_bar, hno4, hyes4⟩ :=
      canonical_reduction h3 f hf_hom hf_irr (Or.inr hempty) hP₀
    have hno : ∀ s : F, ¬ (γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s) := by
      intro s hs
      have hne := (hyes4 ⟨s, hs⟩).2
      rw [hempty] at hne
      exact Set.not_nonempty_empty hne
    obtain ⟨hcard_bar, hcard_K, _⟩ := hno4 hno
    refine ⟨hfin_bar, hcard_bar, hcard_K, ?_⟩
    rw [hcard_pts]
    exact (hcount_of_canon γ δ hcase).1 hno
  · intro f hf_hom hf_irr hfin_bar hP₀
    obtain ⟨γ, δ, hcase, hcard_pts, _, hno4, hyes4⟩ :=
      canonical_reduction h3 f hf_hom hf_irr (Or.inl hfin_bar) hP₀
    by_cases hex : ∃ s : F, γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s
    · obtain ⟨hcard4, _⟩ := hyes4 hex
      have hpts : Nat.card (OMA.S_mo_285854_c3.points F f) = Nat.card F ^ 2 + 1 := by
        rw [hcard_pts]; exact (hcount_of_canon γ δ hcase).2 hex
      have hsq : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
      refine ⟨by omega, by omega, fun _ => ⟨hcard4, hpts⟩⟩
    · push Not at hex
      have hno : ∀ s : F, ¬ (γ ≠ 0 ∧ s ^ 2 = -nmK h3 γ ∧ δ = -2 * s) := fun s h => hex s h.1 h.2.1 h.2.2
      obtain ⟨_, _, hempty⟩ := hno4 hno
      have hpts := (hcount_of_canon γ δ hcase).1 hno
      rw [← hcard_pts] at hpts
      have hsq : Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
      refine ⟨?_, ?_, fun hne => by rw [hempty] at hne; exact absurd hne Set.not_nonempty_empty⟩
      · rcases hpts with h | h <;> omega
      · rcases hpts with h | h <;> omega
