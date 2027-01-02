import OMAStatements.S_oeis_a069208

-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)

open ArithmeticFunction OMA.S_oeis_a069208

theorem OMA.solution : type_of% @OMA.S_oeis_a069208.main := by
  intro f h1 hmul
  have hchi {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : Nat.Coprime m n) :
      chi (m * n) = chi m * chi n := by
    have hpow : (∀ p ∈ (m * n).primeFactors, p ^ 2 ∣ m * n) ↔
        (∀ p ∈ m.primeFactors, p ^ 2 ∣ m) ∧ (∀ p ∈ n.primeFactors, p ^ 2 ∣ n) := by
      simp only [Nat.primeFactors_mul hm hn, Finset.mem_union, or_imp, forall_and]
      refine and_congr (forall₂_congr fun p hp => ?_) (forall₂_congr fun p hp => ?_)
      · exact ((h.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)).pow_left 2).dvd_mul_right
      · exact ((h.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)).pow_left 2).dvd_mul_left
    simp only [chi, hpow]
    split_ifs <;> simp_all
  have hPeq (n : ℕ) : P f n = ∑ d ∈ n.divisors, chi d * f d := by
    simp [P, chi, Finset.sum_filter, ite_mul]
  let g : ArithmeticFunction ℤ := ⟨fun d => if d = 0 then 0 else chi d * f d, rfl⟩
  have hg : g.IsMultiplicative := ⟨by simp [g, chi, h1], fun {x y} hxy => by
    by_cases hx : x = 0; · simp [g, hx]
    by_cases hy : y = 0; · simp [g, hy]
    simp only [g, ArithmeticFunction.coe_mk, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy),
      hmul x y hxy, hchi hx hy hxy]
    ring⟩
  have hG := hg.mul isMultiplicative_zeta.natCast
  have hP (n : ℕ) : P f n = (g * (zeta : ArithmeticFunction ℕ)) n := by
    rw [coe_mul_zeta_apply, hPeq]
    exact Finset.sum_congr rfl fun d hd => by simp [g, (Nat.pos_of_mem_divisors hd).ne']
  exact ⟨⟨by rw [hP, hG.1], fun m n _ _ h => by simp only [hP]; exact hG.2 h⟩, fun n _ => hPeq n⟩
