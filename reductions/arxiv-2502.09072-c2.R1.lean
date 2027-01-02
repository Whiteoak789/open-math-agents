import OMAStatements.S_arxiv_2502_09072_c2
import Mathlib

-- Credit: @bigdegenenergy
/-!
Reduction of Conjectures 5.5 and 5.6 (arXiv:2502.09072v2) to a Concrete Matrix-Trace Identity

This 2-step reduction factors `OMA.S_arxiv_2502_09072_c2.main` into:
- `H1`: Universal Hecke trace reduction to `blockProduct`, Matsumoto reduced-word independence
  of `yangBaxter`, the explicit tensor-power representation on `Matrix (Fin n → Fin M) (Fin n → Fin M) K`,
  super-HHL parity factorization, sign-reversing involution at `x_{a,m} = q^m y_a`, telescoping
  generating functions for `thetaX`, and `X_0^D` divisibility lifting to `TraceIsMacdonald`.
  (Proved in `proofs/arxiv-2502.09072-c2.R1.H1.lean`.)
- `H2`: Concrete matrix-trace evaluation of `yangBaxter` for a single explicit reduced word `w0`
  of `sigma μ` in the explicit tensor representation on `Fin μ.card → Fin M`, matching the local
  cell-by-cell product up to a nonzero `M`-independent scalar `s`.

Why `H2` is strictly easier than the target: `H2` eliminates all quantification over arbitrary
Hecke algebras `A`, arbitrary equivariant traces `τ`, all reduced words `w` of `sigma μ`,
elementary symmetric functions `esymm` / `theta`, and the plethystic change of variables to
`macdonald`. It asks only for a direct matrix calculation for one explicit reduced word of
`sigma μ` (namely `tildeWord ++ tauAWord`, where `tauAWord` pulls out as a scalar via the
row-0 `q`-symmetrizer and `tildeWord` evaluates filling-by-filling via the fused `L`-operator).
-/

open OMA.S_arxiv_2502_09072_c2

namespace OMA.R_arxiv_2502_09072_c2_R1

private lemma var_ne_zero (i : ℕ) : var i ≠ 0 := by
  unfold var
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ ℚ) K)).2
    (MvPolynomial.X_ne_zero i)

private lemma q_ne_zero : q ≠ 0 := var_ne_zero 0

private lemma multiT_ne_zero (i : ℕ) : multiT i ≠ 0 := by
  simp only [multiT]
  split
  · exact one_ne_zero
  · exact var_ne_zero i

private lemma q_zpow_mul_var_pow_ne_one (m : ℤ) {i d : ℕ} (hi : i ≠ 0) (hd : 0 < d) :
    q ^ m * var i ^ d ≠ 1 := by
  intro h
  have hnat : ∃ a b : ℕ, q ^ a * var i ^ d = q ^ b := by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact ⟨k, 0, by simpa using h⟩
    · refine ⟨0, k, ?_⟩
      have hq : (q ^ k : K) ≠ 0 := pow_ne_zero _ q_ne_zero
      calc (q ^ 0 : K) * var i ^ d = q ^ k * (q ^ (-(k : ℤ)) * var i ^ d) := by
              rw [pow_zero, one_mul, ← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ hq, one_mul]
        _ = q ^ k := by rw [h, mul_one]
  rcases hnat with ⟨a, b, hab⟩
  have hpoly : (MvPolynomial.X 0 ^ a * MvPolynomial.X i ^ d : MvPolynomial ℕ ℚ) =
      MvPolynomial.X 0 ^ b := by
    apply IsFractionRing.injective (MvPolynomial ℕ ℚ) K
    simpa [q, var] using hab
  have hev := congrArg (MvPolynomial.eval (fun j => if j = i then (2 : ℚ) else 1)) hpoly
  simp [hi.symm] at hev
  exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hd.ne').ne' hev

private lemma q_zpow_mul_var_div_ne_one (m : ℤ) {a b : ℕ} (ha : a ≠ 0) (hab : a ≠ b) :
    q ^ m * (var a / multiT b) ≠ 1 := by
  by_cases hb : b = 0
  · subst hb
    simpa [multiT, pow_one] using q_zpow_mul_var_pow_ne_one m ha one_pos
  · intro h
    have hnat : ∃ e1 e2 : ℕ, q ^ e1 * var a = q ^ e2 * var b := by
      have hmb : multiT b = var b := by simp [multiT, hb]
      rw [hmb] at h
      have hvb : var b ≠ 0 := var_ne_zero b
      have h1 : q ^ m * var a = var b := by
        have := congrArg (· * var b) h
        simpa [mul_assoc, div_mul_cancel₀ _ hvb] using this
      rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
      · exact ⟨k, 0, by simpa using h1⟩
      · refine ⟨0, k, ?_⟩
        have hq : (q ^ k : K) ≠ 0 := pow_ne_zero _ q_ne_zero
        calc (q ^ 0 : K) * var a = q ^ k * (q ^ (-(k : ℤ)) * var a) := by
                rw [pow_zero, one_mul, ← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ hq, one_mul]
          _ = q ^ k * var b := by rw [h1]
    rcases hnat with ⟨e1, e2, he⟩
    have hpoly : (MvPolynomial.X 0 ^ e1 * MvPolynomial.X a : MvPolynomial ℕ ℚ) =
        MvPolynomial.X 0 ^ e2 * MvPolynomial.X b := by
      apply IsFractionRing.injective (MvPolynomial ℕ ℚ) K
      simpa [q, var] using he
    have hev := congrArg (MvPolynomial.eval (fun j => if j = a then (2 : ℚ) else 1)) hpoly
    simp [ha.symm, hab.symm] at hev

private lemma ordinary_ratio_pointwise (μ : YoungDiagram) (N : ℕ) (f : μ.cells → Fin N)
    (u : μ.cells) (hd : IsDescent f u) :
    var 1 ^ (μ.colLen u.1.2 - 1) / var 1 ^ (u.1.1 - 1) = var 1 ^ (μ.colLen u.1.2 - u.1.1) := by
  rcases hd with ⟨w, hw, _, _⟩
  have hi : u.1.1 < μ.colLen u.1.2 := YoungDiagram.mem_iff_lt_colLen.mp u.2
  have he : μ.colLen u.1.2 - 1 = (μ.colLen u.1.2 - u.1.1) + (u.1.1 - 1) := by omega
  conv_lhs => rw [he, pow_add]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (var_ne_zero 1))

private lemma rectangular_ratio_pointwise (μ : YoungDiagram) (k N : ℕ)
    (hrect : ∀ i < μ.colLen 0, μ.rowLen i = k)
    (f : μ.cells → Fin N) (u : μ.cells) (hd : IsDescent f u) :
    (multiT (μ.colLen 0 - 1) / multiT (μ.colLen 0 - 1 - (μ.colLen u.1.2 - 1))) /
      (multiT (μ.colLen 0 - 1) / multiT (μ.colLen 0 - 1 - (u.1.1 - 1))) =
      multiT (μ.colLen u.1.2 - u.1.1) := by
  rcases hd with ⟨w, hw, _, _⟩
  have hi : u.1.1 < μ.colLen u.1.2 := YoungDiagram.mem_iff_lt_colLen.mp u.2
  have hup := μ.colLen_anti 0 u.1.2 (Nat.zero_le _)
  have hcol : μ.colLen u.1.2 = μ.colLen 0 := by
    apply Nat.le_antisymm hup
    apply Nat.le_of_not_gt
    intro hlt
    have hm : (μ.colLen u.1.2, u.1.2) ∈ μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by
        have hj := YoungDiagram.mem_iff_lt_rowLen.mp u.2
        rw [hrect _ (hi.trans_le hup)] at hj
        rwa [hrect _ hlt])
    exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp hm)
  have he : μ.colLen 0 - 1 - (u.1.1 - 1) = μ.colLen 0 - u.1.1 := by omega
  rw [hcol, Nat.sub_self, he, show multiT 0 = 1 by simp [multiT], div_one]
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (multiT_ne_zero _)]

def H1 : Prop :=
  ∀ (μ : YoungDiagram) (c t : ℕ → K), (∀ i, c i ≠ 0) →
    (∀ (N : ℕ) (f : μ.cells → Fin N) (u : μ.cells), IsDescent f u →
      c (μ.colLen u.1.2 - 1) / c (u.1.1 - 1) = t (μ.colLen u.1.2 - u.1.1)) →
    (∃ s : K, s ≠ 0 ∧ ∃ w0 : List ℕ, IsReducedWord μ.card (sigma μ) w0 ∧ ∀ M : ℕ,
      (∑ w : Fin μ.card → Fin M,
        MvPolynomial.C (yangBaxter (A := Matrix (Fin μ.card → Fin M) (Fin μ.card → Fin M) K)
          (fun i => if hi : i + 1 < μ.card then Matrix.of fun w1 w2 =>
            let a := w1 ⟨i, by omega⟩; let b := w1 ⟨i + 1, hi⟩
            let sw : Fin μ.card → Fin M := w1 ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
            if a = b then (if w2 = w1 then q else 0)
            else if b < a then (if w2 = sw then 1 else 0)
            else (if w2 = sw then q else 0) + (if w2 = w1 then q - 1 else 0)
          else 0) (parameters μ c) w0 id w w) * ∏ i : Fin μ.card, MvPolynomial.X (w i)) =
      MvPolynomial.C s * ∑ f : μ.cells → Fin M, MvPolynomial.C (∏ u : μ.cells,
        let att := Finset.univ.filter fun v : μ.cells =>
          (u.1.1 = v.1.1 ∧ u.1.2 < v.1.2) ∨ (u.1.1 = v.1.1 + 1 ∧ v.1.2 < u.1.2)
        let sg := (att.filter fun v => f v < f u).card
        let se := (att.filter fun v => f v = f u).card
        let W := (c (μ.colLen u.1.2 - 1) / c (u.1.1 - 1)) * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹
        if h : u.1.1 = 0 then q ^ sg * (1 - q ^ (1 + se))
        else let b := f ⟨(u.1.1 - 1, u.1.2), μ.up_left_mem (Nat.sub_le _ _) le_rfl u.2⟩
          if f u < b then q ^ sg * (1 - q ^ (1 + se))
          else if b < f u then q ^ sg * W * (1 - q ^ (1 + se))
          else q ^ sg * (1 - q ^ (1 + se) * W)) * ∏ u : μ.cells, MvPolynomial.X (f u)) →
    TraceIsMacdonald μ c t

def H2 : Prop :=
  ∀ (μ : YoungDiagram) (c : ℕ → K), (∀ i, c i ≠ 0) →
    (∀ i j, i < j → j < μ.colLen 0 → ∀ k : ℤ, q ^ k * (c j / c i) ≠ 1) →
    ∃ s : K, s ≠ 0 ∧ ∃ w0 : List ℕ, IsReducedWord μ.card (sigma μ) w0 ∧ ∀ M : ℕ,
      (∑ w : Fin μ.card → Fin M,
        MvPolynomial.C (yangBaxter (A := Matrix (Fin μ.card → Fin M) (Fin μ.card → Fin M) K)
          (fun i => if hi : i + 1 < μ.card then Matrix.of fun w1 w2 =>
            let a := w1 ⟨i, by omega⟩; let b := w1 ⟨i + 1, hi⟩
            let sw : Fin μ.card → Fin M := w1 ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
            if a = b then (if w2 = w1 then q else 0)
            else if b < a then (if w2 = sw then 1 else 0)
            else (if w2 = sw then q else 0) + (if w2 = w1 then q - 1 else 0)
          else 0) (parameters μ c) w0 id w w) * ∏ i : Fin μ.card, MvPolynomial.X (w i)) =
      MvPolynomial.C s * ∑ f : μ.cells → Fin M, MvPolynomial.C (∏ u : μ.cells,
        let att := Finset.univ.filter fun v : μ.cells =>
          (u.1.1 = v.1.1 ∧ u.1.2 < v.1.2) ∨ (u.1.1 = v.1.1 + 1 ∧ v.1.2 < u.1.2)
        let sg := (att.filter fun v => f v < f u).card
        let se := (att.filter fun v => f v = f u).card
        let W := (c (μ.colLen u.1.2 - 1) / c (u.1.1 - 1)) * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹
        if h : u.1.1 = 0 then q ^ sg * (1 - q ^ (1 + se))
        else let b := f ⟨(u.1.1 - 1, u.1.2), μ.up_left_mem (Nat.sub_le _ _) le_rfl u.2⟩
          if f u < b then q ^ sg * (1 - q ^ (1 + se))
          else if b < f u then q ^ sg * W * (1 - q ^ (1 + se))
          else q ^ sg * (1 - q ^ (1 + se) * W)) * ∏ u : μ.cells, MvPolynomial.X (f u)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_09072_c2.main := by
  intro h1 h2
  refine ⟨fun μ => ?_, fun μ k hrect => ?_⟩
  · have hc : ∀ i, (var 1 ^ i : K) ≠ 0 := fun i => pow_ne_zero _ (var_ne_zero 1)
    apply h1 μ (fun i => var 1 ^ i) (fun j => var 1 ^ j) hc (ordinary_ratio_pointwise μ)
    apply h2 μ (fun i => var 1 ^ i) hc
    intro i j hij _ m
    have hdiv : var 1 ^ j / var 1 ^ i = var 1 ^ (j - i) := by
      rw [div_eq_iff (pow_ne_zero _ (var_ne_zero 1)), ← pow_add, Nat.sub_add_cancel hij.le]
    rw [hdiv]
    exact q_zpow_mul_var_pow_ne_one m one_ne_zero (by omega)
  · let r := μ.colLen 0 - 1
    have hc : ∀ i, (multiT r / multiT (r - i) : K) ≠ 0 :=
      fun i => div_ne_zero (multiT_ne_zero _) (multiT_ne_zero _)
    apply h1 μ (fun i => multiT r / multiT (r - i)) multiT hc (fun N => rectangular_ratio_pointwise μ k N hrect)
    apply h2 μ (fun i => multiT r / multiT (r - i)) hc
    intro i j hij hj m
    have hr : j ≤ r := by omega
    have hdiv : (multiT r / multiT (r - j)) / (multiT r / multiT (r - i)) =
        var (r - i) / multiT (r - j) := by
      have hri : r - i ≠ 0 := by omega
      have h1' : multiT r ≠ 0 := multiT_ne_zero r
      have h2' : multiT (r - j) ≠ 0 := multiT_ne_zero (r - j)
      have h3' : var (r - i) ≠ 0 := var_ne_zero (r - i)
      rw [show multiT (r - i) = var (r - i) by simp [multiT, hri]]
      field_simp [h1', h2', h3']
    rw [hdiv]
    exact q_zpow_mul_var_div_ne_one m (by omega) (by omega)

end OMA.R_arxiv_2502_09072_c2_R1
