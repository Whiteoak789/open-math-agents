import OMAStatements.S_mo_279780_c2
import Mathlib

open WeierstrassCurve Polynomial OMA.S_mo_279780_c2

namespace KBSchoof

lemma two_case {K : Type} [Field K] (h2 : (2 : K) = 0) (W : WeierstrassCurve K) [hW : W.IsElliptic] :
    ¬ HasShortForm W := by
  rintro ⟨C, hC⟩
  have hd : IsUnit (C • W).Δ := (inferInstance : (C • W).IsElliptic).isUnit
  apply hd.ne_zero
  have h1 := (C • W).a₁_of_isShortNF
  have h3 := (C • W).a₃_of_isShortNF
  have h4 := (C • W).a₂_of_isShortNF
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, h1, h3, h4]
  linear_combination (-32 * (C • W).a₄ ^ 3 - 216 * (C • W).a₆ ^ 2) * h2

lemma c4_three {K : Type} [Field K] (h3 : (3 : K) = 0) (W : WeierstrassCurve K) :
    W.c₄ = W.b₂ ^ 2 := by
  simp only [c₄]; linear_combination (-8 * W.b₄) * h3

lemma three_j {K : Type} [Field K] (h3 : (3 : K) = 0) (W : WeierstrassCurve K) [W.IsElliptic] :
    HasShortForm W ↔ W.b₂ = 0 := by
  haveI : CharP K 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by exact_mod_cast h3)
  constructor
  · rintro ⟨C, hC⟩
    have e : (C • W).b₂ = 0 := by
      simp [b₂, (C • W).a₁_of_isShortNF, (C • W).a₂_of_isShortNF]
    rw [variableChange_b₂] at e
    have hu : ((C.u⁻¹ : Kˣ) : K) ^ 2 ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
    have := (mul_eq_zero.mp e).resolve_left hu
    linear_combination this - 4 * C.r * h3
  · intro hb
    exact ⟨_, W.toShortNFOfCharThree_spec hb⟩

lemma three_psi {K : Type} [Field K] (h3 : (3 : K) = 0) (W : WeierstrassCurve K) :
    W.Ψ₃.natDegree = 0 ↔ W.b₂ = 0 := by
  have h3' : (3 : K[X]) = 0 := by
    rw [← map_ofNat (C : K →+* K[X]) 3, h3, map_zero]
  have e : W.Ψ₃ = C W.b₂ * X ^ 3 + C W.b₈ := by
    simp only [Ψ₃]
    linear_combination (X ^ 4 + C W.b₄ * X ^ 2 + C W.b₆ * X) * h3'
  rw [e]
  constructor
  · intro h
    have := coeff_eq_zero_of_natDegree_lt (n := 3) (by rw [h]; norm_num)
    simpa [coeff_X_pow, coeff_C] using this
  · intro h; simp [h]

end KBSchoof
open KBSchoof

theorem OMA.solution : type_of% @OMA.S_mo_279780_c2.main := by
  intro K _
  refine ⟨⟨fun h => ⟨fun h2 => ?_, fun h3 => ?_⟩, fun ⟨h2, h3⟩ W _ => ?_⟩, fun h2 W _ => two_case h2 W,
    fun h3 W _ => ⟨?_, ?_⟩⟩
  · let W : WeierstrassCurve K := ⟨0, 0, 1, 0, 0⟩
    haveI : W.IsElliptic := ⟨by
      have : W.Δ = 1 := by
        simp only [W, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; linear_combination (-14) * h2
      rw [this]; exact isUnit_one⟩
    exact two_case h2 W (h W)
  · let W : WeierstrassCurve K := ⟨0, 1, 0, 0, 1⟩
    haveI : W.IsElliptic := ⟨by
      have : W.Δ = -1 := by
        simp only [W, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; linear_combination (-165) * h3
      rw [this]; exact isUnit_one.neg⟩
    have := (three_j h3 W).mp (h W)
    have h1 : (1 : K) = 0 := by
      simp only [W, b₂] at this
      linear_combination this - h3
    exact one_ne_zero h1
  · letI := invertibleOfNonzero h2
    letI := invertibleOfNonzero h3
    exact W.exists_variableChange_isShortNF
  · rw [three_j h3, j_eq_zero_iff, c4_three h3, sq_eq_zero_iff]
  · rw [three_j h3, three_psi h3]
