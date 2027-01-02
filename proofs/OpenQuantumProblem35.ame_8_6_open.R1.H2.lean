import OMAReductions.R_OpenQuantumProblem35_ame_8_6_open_R1

-- Reused by lts-wiki: OMA.R_OpenQuantumProblem35_ame_8_6_open_R1.H2 states the same proposition as OMA.R_OpenQuantumProblem35_ame_8_4_open_R1.H2,
-- solved in proofs/OpenQuantumProblem35.ame_8_4_open.R1.H2.lean (LTS ddcec1d). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddcec1dc226f213b248f851b08e1c305b81e7c17/proofs/OpenQuantumProblem35.ame_8_4_open.R1.H2.lean (via LTS Wiki)

/-!
Step H2 of OpenQuantumProblem35.ame_8_4_open.R1: Fourier inversion for the qudit
Heisenberg-Weyl operators. With rho the reduced density matrix on the first m parties, the
expectation of X^a Z^b equals the sum over u of omega^(b.u) rho(u+a, u); vanishing for all
nontrivial (a, b), together with normalization, forces rho = d^(-m) I by orthogonality of the
characters of (Z/d)^m.
-/

open OpenQuantumProblem35 ZMod in
theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_6_open_R1.H2 := by
  intro n d m hd hm ψ hψ hyp
  obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  -- the state and the merging of configurations, typed over `ZMod (d + 1)`
  let f : (Fin n → ZMod (d + 1)) → ℂ := ψ
  let c : (Fin m → ZMod (d + 1)) → (Fin (n - m) → ZMod (d + 1)) → Fin n → ZMod (d + 1) :=
    fun u z j => if h : j.1 < m then u ⟨j, h⟩ else z ⟨j - m, by omega⟩
  have cl (u z i) : c u z (leftIndex hm i) = u i := combineFirst_leftIndex hm u z i
  have cr (u z i) : c u z (rightIndex hm i) = z i := combineFirst_rightIndex hm u z i
  have h1 : ∑ w, f w * star (f w) = 1 :=
    (PiLp.inner_apply ψ ψ).symm.trans <| (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).trans <| by
      simp [show ‖ψ‖ = 1 from hψ]
  -- the expectation of `X^a Z^b` vanishes unless `a = b = 0`
  have hS (a b : Fin m → ZMod (d + 1)) :
      ∑ w, star (f w) * (∏ i, stdAddChar (b i * w (leftIndex hm i))) *
        f (fun j => if hj : j.1 < m then w j + a ⟨j, hj⟩ else w j) =
      if a = 0 ∧ b = 0 then 1 else 0 := by
    split_ifs with h
    · simpa [h, mul_comm] using h1
    · have he (u v : ZMod (d + 1)) : stdAddChar (u * v) =
          Complex.exp (2 * Real.pi * Complex.I * (u.val * v.val : ℕ) / (d + 1 : ℕ)) := by
        rw [← toCircle_natCast]
        simp [stdAddChar_apply]
      simp only [he]
      refine hyp a b ?_
      by_contra! H
      exact h ⟨funext fun i => Fin.ext (H i).1, funext fun i => Fin.ext (H i).2⟩
  have key (x y : Fin m → ZMod (d + 1)) : ∑ z, f (c x z) * star (f (c y z)) =
      (if x = y then 1 else 0) * ((d + 1 : ℂ) ^ m)⁻¹ := by
    -- orthogonality of the characters
    have ho (t : Fin m → ZMod (d + 1)) :
        ∑ b : Fin m → ZMod (d + 1), (∏ i, stdAddChar (b i * -y i)) * ∏ i, stdAddChar (b i * t i) =
          if t = y then (d + 1 : ℂ) ^ m else 0 := by
      simp_rw [← Finset.prod_mul_distrib, ← AddChar.map_add_eq_mul, ← mul_add, neg_add_eq_sub]
      rw [← Fintype.prod_sum fun i c => stdAddChar (c * (t i - y i))]
      simp [AddChar.sum_mulShift _ (isPrimitive_stdAddChar _), Finset.prod_ite_zero, sub_eq_zero,
        funext_iff]
    have H : ∑ w, star (f w) * f (fun j => if hj : j.1 < m then w j + (x - y) ⟨j, hj⟩ else w j) *
          (if (fun i => w (leftIndex hm i)) = y then (d + 1 : ℂ) ^ m else 0) =
        if x = y then 1 else 0 := by
      simp_rw [← ho, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ b : Fin m → ZMod (d + 1), (∏ i, stdAddChar (b i * -y i)) *
        if x - y = 0 ∧ b = 0 then 1 else 0
      · simp_rw [← hS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · simp [ite_and, sub_eq_zero]
    have hr (F : (Fin n → ZMod (d + 1)) → ℂ) :
        ∑ w, F w * (if (fun i => w (leftIndex hm i)) = y then (d + 1 : ℂ) ^ m else 0) =
          ∑ z, F (c y z) * (d + 1 : ℂ) ^ m := by
      refine (Fintype.sum_of_injective (c y)
        (fun z z' h => funext fun i => by simpa [cr] using congrFun h (rightIndex hm i))
        _ _ (fun w hw => ?_) fun z => ?_).symm
      · rw [if_neg, mul_zero]
        rintro rfl
        refine hw ⟨fun i => w (rightIndex hm i), funext fun j => ?_⟩
        exact dite_eq_iff'.2 ⟨fun _ => rfl, fun _ =>
          congrArg w (Fin.ext (by simp [rightIndex]; omega))⟩
      · simp [cl]
    have hsh (z) : (fun j => if hj : j.1 < m then c y z j + (x - y) ⟨j, hj⟩ else c y z j) =
        c x z := by
      funext j
      simp only [c]
      split_ifs <;> simp
    rw [hr] at H
    simp only [hsh, ← Finset.sum_mul, mul_comm (star _)] at H
    rwa [← eq_mul_inv_iff_mul_eq₀ (pow_ne_zero m (Nat.cast_add_one_ne_zero d))] at H
  ext x y
  exact (key x y).trans (by simp [maximallyMixed_apply]; rfl)
