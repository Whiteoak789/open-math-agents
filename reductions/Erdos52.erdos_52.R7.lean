import FormalConjectures.ErdosProblems.«52»

/-!
Reduction of the sum-product conjecture over the integers to four steps.

* H1: no asymptotic local resolution of a crossing of wires with exponential heights.
* H2: the shifted crossing identity, with all dimension rates.
* H3: from H1 and H2, a Jacobian bound for integer points on rational charts.
* H4: from that bound, sum-product for all large finite sets of positive integers.

The file itself proves the passage from large positive sets to all finite sets of integers.
The cut follows the structure of the Lean proof of Erdos52.erdos_52 published on Prove2Me by
vincentmele (Apache-2.0), https://prove2.me/theorems/587ac0e3-e774-4fc8-901f-9649291e53fa .
This is a declared port: the steps are known there and will be ported with the same credit.
-/

namespace OMA.R_Erdos52_erdos_52_R7

open Finset Filter Topology MvPolynomial
open scoped Pointwise

def H1 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (t : (i : Fin r) → Fin 4 → Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w ∧ |e i| ≤ (C * w : ℕ) ∧ ∀ k x a b, |t i k x a b| ≤ 2 ^ (C * w)) ∧
      ∀ x : Fin 4 → Fin (2 ^ w), ∃ z : ℤ,
        |(if x 0 = x 2 ∧ x 1 = x 3 then (1 : ℝ) else 0)
          - (∑ i, (2 : ℝ) ^ e i * ((∑ a, ∑ b, ∑ c, ∑ d,
              t i 0 (x 0) a d * t i 1 (x 1) a c * t i 2 (x 2) b c * t i 3 (x 3) b d : ℤ) : ℝ))
          - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹

def H2 : Prop :=
  ∀ t u δ : ℝ, 0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    ∃ a b c d : ℕ → ℕ,
      Tendsto (fun n => Real.logb 2 (a n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n => Real.logb 2 (b n) / n) atTop (𝓝 u) ∧
      Tendsto (fun n => Real.logb 2 (c n) / n) atTop (𝓝 √(t ^ 2 + u ^ 2 + δ)) ∧
      Tendsto (fun n => Real.logb 2 (d n) / n) atTop (𝓝 √(t ^ 2 + u ^ 2 - δ)) ∧
      ∀ᶠ n in atTop, ∃ (f f' : Fin (a n) → Fin (b n) → Fin (c n) → ℂ)
        (g g' : Fin (a n) → Fin (b n) → Fin (d n) → ℂ), ∀ x x' y y',
          (if x = x' ∧ y = y' then (1 : ℂ) else 0) =
            ∑ r, f x y r * f' x' y' r + ∑ r, g x y' r * g' x' y r

def H3 : Prop :=
  (¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
  ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
   (t : (i : Fin r) → Fin 4 → Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
   r ≤ 2 ^ (w / D) ∧
   (∀ i, u i + v i ≤ w ∧ |e i| ≤ (C * w : ℕ) ∧ ∀ k x a b, |t i k x a b| ≤ 2 ^ (C * w)) ∧
   ∀ x : Fin 4 → Fin (2 ^ w), ∃ z : ℤ,
    |(if x 0 = x 2 ∧ x 1 = x 3 then (1 : ℝ) else 0)
     - (∑ i, (2 : ℝ) ^ e i * ((∑ a, ∑ b, ∑ c, ∑ d,
       t i 0 (x 0) a d * t i 1 (x 1) a c * t i 2 (x 2) b c * t i 3 (x 3) b d : ℤ) : ℝ))
     - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹) →
  (∀ t u δ : ℝ, 0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
  ∃ a b c d : ℕ → ℕ,
   Tendsto (fun n => Real.logb 2 (a n) / n) atTop (𝓝 t) ∧
   Tendsto (fun n => Real.logb 2 (b n) / n) atTop (𝓝 u) ∧
   Tendsto (fun n => Real.logb 2 (c n) / n) atTop (𝓝 √(t ^ 2 + u ^ 2 + δ)) ∧
   Tendsto (fun n => Real.logb 2 (d n) / n) atTop (𝓝 √(t ^ 2 + u ^ 2 - δ)) ∧
   ∀ᶠ n in atTop, ∃ (f f' : Fin (a n) → Fin (b n) → Fin (c n) → ℂ)
    (g g' : Fin (a n) → Fin (b n) → Fin (d n) → ℂ), ∀ x x' y y',
     (if x = x' ∧ y = y' then (1 : ℂ) else 0) =
      ∑ r, f x y r * f' x' y' r + ∑ r, g x y' r * g' x' y r) →
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [DecidableEq A] [Nontrivial A]
  (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (J : A → MvPolynomial I ℤ),
  (∀ a, J a = Matrix.det (.of fun i j =>
   Z * pderiv j (N a i) - N a i * pderiv j Z)) →
  Z ≠ 0 → (∀ a i, N a i ≠ 0) → (∀ a, J a ≠ 0) → ∀ ε : ℝ, 0 < ε →
  ∃ (P : MvPolynomial I ℤ) (h : ℝ), P ≠ 0 ∧ ∀ (x : I → ℤ) (y : A → I → ℤ),
   P.eval x ≠ 0 → (∀ i, x i ≠ 0) → (∀ a i, y a i ≠ 0) → Z.eval x ≠ 0 →
   (∀ a, (J a).eval x ≠ 0) → (∀ a i, (N a i).eval x = Z.eval x * y a i) →
   ∀ H : ℝ, h ≤ H → (∀ i, |(x i : ℝ)| ≤ H.exp) → (∀ a i, |(y a i : ℝ)| ≤ H.exp) →
   ∀ (o : A) (c : Nat.Primes → A),
    Real.log |((J o).eval x : ℝ)| - ∑ i, Real.log |(y o i : ℝ)|
     + ∑ᶠ p : Nat.Primes, Real.log (padicNorm p ((J (c p)).eval x) : ℝ) ≤ ε * H

def H4 : Prop :=
  (∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [DecidableEq A] [Nontrivial A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (J : A → MvPolynomial I ℤ),
    (∀ a, J a = Matrix.det (.of fun i j =>
      Z * pderiv j (N a i) - N a i * pderiv j Z)) →
    Z ≠ 0 → (∀ a i, N a i ≠ 0) → (∀ a, J a ≠ 0) → ∀ ε : ℝ, 0 < ε →
    ∃ (P : MvPolynomial I ℤ) (h : ℝ), P ≠ 0 ∧ ∀ (x : I → ℤ) (y : A → I → ℤ),
      P.eval x ≠ 0 → (∀ i, x i ≠ 0) → (∀ a i, y a i ≠ 0) → Z.eval x ≠ 0 →
      (∀ a, (J a).eval x ≠ 0) → (∀ a i, (N a i).eval x = Z.eval x * y a i) →
      ∀ H : ℝ, h ≤ H → (∀ i, |(x i : ℝ)| ≤ H.exp) → (∀ a i, |(y a i : ℝ)| ≤ H.exp) →
      ∀ (o : A) (c : Nat.Primes → A),
        Real.log |((J o).eval x : ℝ)| - ∑ i, Real.log |(y o i : ℝ)|
          + ∑ᶠ p : Nat.Primes, Real.log (padicNorm p ((J (c p)).eval x) : ℝ) ≤ ε * H) →
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n : ℕ, ∀ B : Finset ℤ, (∀ b ∈ B, 0 < b) → n ≤ B.card →
    (B.card : ℝ) ^ (2 - ε) ≤ (max (B + B).card (B * B).card : ℝ)


lemma monoSP {A B : Finset ℤ} (h : A ⊆ B) :
    (max (A + A).card (A * A).card : ℝ) ≤ (max (B + B).card (B * B).card : ℝ) :=
  max_le_max (Nat.cast_le.mpr (card_le_card (add_subset_add h h)))
    (Nat.cast_le.mpr (card_le_card (mul_subset_mul h h)))

lemma negSP (N : Finset ℤ) :
    (max (-N + -N).card (-N * -N).card : ℝ) = (max (N + N).card (N * N).card : ℝ) := by
  rw [← neg_add, card_neg, neg_mul_neg]

/-- At least a third of a set with two or more elements lies, up to sign, in the positive integers. -/
lemma positivePart (A : Finset ℤ) (ha : 2 ≤ A.card) :
    ∃ Q : Finset ℤ, (∀ x ∈ Q, 0 < x) ∧ A.card ≤ 3 * Q.card ∧
      (max (Q + Q).card (Q * Q).card : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
  have hc : A.card ≤ (A.filter (0 < ·)).card + (A.filter (· < 0)).card + 1 := by
    have h : A ⊆ insert 0 (A.filter (0 < ·) ∪ A.filter (· < 0)) := by
      intro x hx
      simp only [mem_insert, mem_union, mem_filter, hx, true_and]
      omega
    exact (card_le_card h).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  by_cases h : (A.filter (· < 0)).card ≤ (A.filter (0 < ·)).card
  · exact ⟨A.filter (0 < ·), fun _ hx => (mem_filter.mp hx).2, by omega, monoSP (filter_subset _ _)⟩
  · refine ⟨-(A.filter (· < 0)), fun x hx => ?_, by rw [card_neg]; omega, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem_neg.mp hx
      exact neg_pos.mpr (mem_filter.mp hy).2
    · rw [negSP]
      exact monoSP (filter_subset _ _)

/-- Large sets of positive integers suffice. -/
lemma all_sets {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {n : ℕ}
    (h : ∀ B : Finset ℤ, (∀ b ∈ B, 0 < b) → n ≤ B.card →
      (B.card : ℝ) ^ (2 - ε) ≤ (max (B + B).card (B * B).card : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  have hm : (1 : ℝ) ≤ 3 * n + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨((3 * n + 3 : ℝ) ^ (2 - ε))⁻¹, by positivity, fun A => ?_⟩
  rw [ge_iff_le, inv_mul_le_iff₀ (by positivity)]
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow (show 2 - ε ≠ 0 by linarith)]
  have h1 : (1 : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) :=
    le_max_of_le_left (by exact_mod_cast (hne.add hne).card_pos)
  by_cases hA : (A.card : ℝ) ≤ 3 * n + 3
  · calc (A.card : ℝ) ^ (2 - ε) ≤ (3 * n + 3 : ℝ) ^ (2 - ε) :=
          Real.rpow_le_rpow (by positivity) hA (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1
  · have hA' : 3 * n + 3 < A.card := by exact_mod_cast not_le.mp hA
    obtain ⟨Q, hQ, hc, hs⟩ := positivePart A (by omega)
    calc (A.card : ℝ) ^ (2 - ε) ≤ ((3 * n + 3) * Q.card : ℝ) ^ (2 - ε) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
          have : (A.card : ℝ) ≤ 3 * Q.card := by exact_mod_cast hc
          nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) Q.card]
      _ = (3 * n + 3 : ℝ) ^ (2 - ε) * (Q.card : ℝ) ^ (2 - ε) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := by
          gcongr
          exact (h Q hQ (by omega)).trans hs

theorem main : H1 → H2 → H3 → H4 →
    type_of% @Erdos52.erdos_52 := by
  intro h1 h2 h3 h4 ε hε hε'
  obtain ⟨n, h⟩ := h4 (h3 h1 h2) ε hε hε'
  exact all_sets hε hε' h

end OMA.R_Erdos52_erdos_52_R7
