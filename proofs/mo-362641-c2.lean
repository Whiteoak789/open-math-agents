import OMAStatements.S_mo_362641_c2
-- Problem: mo-362641-c2
-- Upstream: open-math-agents statements/mo-362641-c2.lean (declaration OMA.S_mo_362641_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write n = p^v * m with p not dividing m (v = n.factorization p). The small-diagonal value e_j(a,...,a) equals C(n,j) * a^j. In characteristic p, (X+1)^n = expand (p^v) ((X+1)^m) by Frobenius (add_pow_char_pow), so comparing coefficients, C(n,j) in k is C(m, j/p^v) when p^v divides j and 0 otherwise. Hence every generator C(n,j) a^j is a scalar times a power of a^(p^v), and conversely a^(p^v) = m^(-1) * (C(n,p^v) a^(p^v)) with C(n,p^v) = m nonzero in k.
-/
namespace OMA.S_mo_362641_c2

open Polynomial in
theorem choose_cast (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p] (v m j : ℕ) :
    (((p ^ v * m).choose j : ℕ) : k) =
      if p ^ v ∣ j then ((m.choose (j / p ^ v) : ℕ) : k) else 0 := by
  have hq : 0 < p ^ v := pow_pos hp.out.pos v
  have h : ((X + 1 : k[X]) ^ (p ^ v * m)) = expand k (p ^ v) ((X + 1) ^ m) := by
    rw [map_pow, map_add, expand_X, map_one, pow_mul, add_pow_char_pow, one_pow]
  have := congrArg (fun f => Polynomial.coeff f j) h
  simp only [coeff_X_add_one_pow, coeff_expand hq] at this
  rw [this]

theorem aeval_esymm_const (k A : Type) [Field k] [CommRing A] [Algebra k A] (n j : ℕ) (a : A) :
    MvPolynomial.aeval (fun _ : Fin n => a) (MvPolynomial.esymm (Fin n) k j) =
      ((n.choose j : ℕ) : A) * a ^ j := by
  rw [MvPolynomial.esymm, map_sum]
  simp only [map_prod, MvPolynomial.aeval_X, Finset.prod_const]
  rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_powersetCard.mp ht).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sol_aux :
    ∀ (p : ℕ), p.Prime →
      ∀ (k A : Type) [Field k] [CharP k p] [CommRing A] [Algebra k A]
        (n : ℕ), 0 < n → ∀ (S : Set A),
        Algebra.adjoin k
          {x : A | ∃ a ∈ S, ∃ j : Fin n,
            x = MvPolynomial.aeval (fun _ : Fin n => a)
                  (MvPolynomial.esymm (Fin n) k (j.val + 1))}
        = Algebra.adjoin k ((fun a : A => a ^ (p ^ (n.factorization p))) '' S) := by
  intro p hp k A _ _ _ _ n hn S
  have : Fact p.Prime := ⟨hp⟩
  set v := n.factorization p
  set m := n / p ^ v
  have hnm : n = p ^ v * m := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
  have hq : 0 < p ^ v := pow_pos hp.pos v
  have hC : ∀ i, ((n.choose i : ℕ) : k) =
      if p ^ v ∣ i then ((m.choose (i / p ^ v) : ℕ) : k) else 0 := by
    intro i; rw [← choose_cast p k v m, ← hnm]
  have hcast : ∀ c : ℕ, ((c : ℕ) : A) = algebraMap k A (c : k) := fun c => (map_natCast _ c).symm
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x ⟨a, ha, j, rfl⟩
    rw [aeval_esymm_const, hcast, hC]
    split_ifs with hd
    · obtain ⟨r, hr⟩ := hd
      rw [hr, pow_mul]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem _ ha)) _)
    · rw [map_zero, zero_mul]; exact Subalgebra.zero_mem _
  · rw [Algebra.adjoin_le_iff]
    rintro x ⟨a, ha, rfl⟩
    have hle : p ^ v ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
    have hmem : ((n.choose (p ^ v) : ℕ) : A) * a ^ (p ^ v) ∈ Algebra.adjoin k
        {x : A | ∃ a ∈ S, ∃ j : Fin n,
            x = MvPolynomial.aeval (fun _ : Fin n => a)
                  (MvPolynomial.esymm (Fin n) k (j.val + 1))} := by
      apply Algebra.subset_adjoin
      refine ⟨a, ha, (⟨p ^ v - 1, by omega⟩ : Fin n), ?_⟩
      rw [aeval_esymm_const]
      congr 3 <;> simp only [] <;> omega
    have hc : ((n.choose (p ^ v) : ℕ) : k) = (m : k) := by
      rw [hC, if_pos dvd_rfl, Nat.div_self hq, Nat.choose_one_right]
    have hm0 : (m : k) ≠ 0 := by
      rwa [Ne, CharP.cast_eq_zero_iff k p]
    rw [hcast, hc] at hmem
    have := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ ((m : k)⁻¹)) hmem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm0, map_one, one_mul] at this

end OMA.S_mo_362641_c2

theorem OMA.solution : type_of% @OMA.S_mo_362641_c2.main := OMA.S_mo_362641_c2.sol_aux
