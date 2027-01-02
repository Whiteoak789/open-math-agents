import OMAStatements.S_mo_453124_c2
-- Problem: mo-453124-c2
-- Upstream: open-math-agents statements/mo-453124-c2.lean (declaration OMA.S_mo_453124_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
By induction on j: after differentiating in the first j coordinates the function is y ↦ ∏_i φ_j,i(y_i), where φ_j,i(t) = (∏_{k<m_i}(m_i(s+1)-k))·t^{m_i s} for i < j and t^{m_i(s+1)} otherwise. In the step, the slice t ↦ ∏_i φ_j,i(update x j t) is t^{m_j(s+1)} times a constant, and iter_deriv_pow gives the m_j-th derivative (∏_{k<m_j}(m_j(s+1)-k))·t^{m_j s}. At j = n this is monomialBS m s · (∏ x_i^{m_i})^s. The root description and the bounds -1 ≤ s < 0 follow from m_i(s+1) = k with 0 ≤ k < m_i; at s = -1 the factor i = 0, k = 0 vanishes.
-/
namespace OMA.S_mo_453124_c2

noncomputable def phi {n : ℕ} (m : Fin n → ℕ) (s : ℕ) (j : ℕ) (i : Fin n) (t : ℝ) : ℝ :=
  if (i : ℕ) < j then
    (∏ k ∈ Finset.range (m i), ((m i : ℝ) * ((s : ℝ) + 1) - (k : ℝ))) * t ^ (m i * s)
  else t ^ (m i * (s + 1))

theorem step {n : ℕ} (m : Fin n → ℕ) (s : ℕ) : ∀ (j : ℕ) (hj : j ≤ n),
    multiPartialDeriv m j hj (fun y => (∏ i : Fin n, y i ^ m i) ^ (s + 1)) =
      fun y => ∏ i : Fin n, phi m s j i (y i)
  | 0, _ => by
    funext y
    simp only [multiPartialDeriv, phi, Nat.not_lt_zero, if_false]
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm
  | j + 1, hj => by
    funext x
    simp only [multiPartialDeriv]
    rw [step m s j (Nat.le_of_succ_le hj)]
    unfold partialIterDeriv
    set J : Fin n := ⟨j, hj⟩ with hJ
    have hsplit : ∀ t, ∏ i : Fin n, phi m s j i (Function.update x J t i) =
        t ^ (m J * (s + 1)) * ∏ i ∈ Finset.univ.erase J, phi m s j i (x i) := by
      intro t
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ J)]
      simp only [Function.update_self]
      congr 1
      · simp [phi, J]
      · apply Finset.prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [hsplit]
    rw [iteratedDeriv_mul_const_field, iteratedDeriv_eq_iterate, iter_deriv_pow]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => phi m s (j + 1) i (x i)) (Finset.mem_univ J)]
    have hrest : ∏ i ∈ Finset.univ.erase J, phi m s j i (x i) =
        ∏ i ∈ Finset.univ.erase J, phi m s (j + 1) i (x i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have : (i : ℕ) ≠ j := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
      simp only [phi]
      split_ifs <;> first | rfl | omega
    rw [hrest]
    have hJJ : phi m s (j + 1) J (x J) =
        (∏ k ∈ Finset.range (m J), ((m J : ℝ) * ((s : ℝ) + 1) - (k : ℝ))) * x J ^ (m J * s) := by
      simp [phi, J]
    rw [hJJ]
    congr 1
    rw [show m J * (s + 1) - m J = m J * s by rw [Nat.mul_succ, Nat.add_sub_cancel]]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    push_cast
    ring

theorem sol_aux :
    ∀ (n : ℕ) (m : Fin n → ℕ), (∀ i, 0 < m i) →
      (∀ (s : ℕ) (x : Fin n → ℝ),
        multiPartialDeriv m n le_rfl (fun y => (∏ i : Fin n, y i ^ m i) ^ (s + 1)) x =
          monomialBS m (s : ℝ) * (∏ i : Fin n, x i ^ m i) ^ s) ∧
      (∀ s : ℝ, monomialBS m s = 0 ↔
        ∃ i : Fin n, ∃ k : ℕ, k < m i ∧ s = ((k : ℝ) - (m i : ℝ)) / (m i : ℝ)) ∧
      (∀ s : ℝ, monomialBS m s = 0 → -1 ≤ s ∧ s < 0) ∧
      (1 ≤ n → monomialBS m (-1) = 0)
 := by
  intro n m hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s x
    rw [step m s n le_rfl]
    simp only [phi, Fin.is_lt, if_true, monomialBS]
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun i _ => pow_mul _ _ _
  · intro s
    simp only [monomialBS, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Finset.mem_range,
      sub_eq_zero]
    constructor
    · rintro ⟨i, k, hk, h⟩
      refine ⟨i, k, hk, ?_⟩
      have : (0 : ℝ) < m i := by exact_mod_cast hm i
      rw [eq_div_iff this.ne']
      linarith
    · rintro ⟨i, k, hk, h⟩
      refine ⟨i, k, hk, ?_⟩
      have : (0 : ℝ) < m i := by exact_mod_cast hm i
      rw [h]
      field_simp
      ring
  · intro s hs
    simp only [monomialBS, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Finset.mem_range,
      sub_eq_zero] at hs
    obtain ⟨i, k, hk, h⟩ := hs
    have hmi : (0 : ℝ) < m i := by exact_mod_cast hm i
    have hk' : (k : ℝ) < m i := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := by positivity
    constructor <;> nlinarith
  · intro hn
    simp only [monomialBS]
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩)
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (hm _))
    simp

end OMA.S_mo_453124_c2

theorem OMA.solution : type_of% @OMA.S_mo_453124_c2.main := OMA.S_mo_453124_c2.sol_aux
