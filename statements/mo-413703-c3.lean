-- corrects: mo-413703-c2
import Mathlib

/-!
# Coefficients of the product of signed linear forms

Source https://mathoverflow.net/questions/413703

The correction includes the factorial formula for lengths two and three and the
terminating very-well-poised series for length four. For length five it gives
a multinomial sum using the twelve terms of the five-variable base
polynomial in the elementary symmetric functions. In general it gives a sum over multiplicities of even vectors.
The general formula uses factorial moments of independent signs.
-/

namespace OMA.S_mo_413703_c3

open Finset MvPolynomial

noncomputable def Q (d : ℕ) : MvPolynomial (Fin (d + 1)) ℚ :=
  ∏ s : Fin d → Bool, (X (Fin.last d) +
    ∑ i : Fin d, if s i then X i.castSucc else -X i.castSucc)

noncomputable def twice {n : ℕ} (p : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => 2 * p i)

def length {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  (univ.filter fun i => p i ≠ 0).card

def fallTwo (x : ℚ) (t : ℕ) : ℚ :=
  ∏ j ∈ range t, (x - 2 * j)

def rise (x : ℚ) (t : ℕ) : ℚ :=
  ∏ j ∈ range t, (x + j)

noncomputable def R {n : ℕ} (M : ℕ) (p : Fin n → ℕ) : ℚ :=
  (M.factorial : ℚ) / (∏ i, ((p i).factorial : ℚ)) *
    (fallTwo ((M : ℚ) - 1) M / (∏ i, fallTwo ((M : ℚ) - 1) (p i)))

/-- The upper parameter of each positive part terminates its rising factorial.
Zero parts are omitted from both parameter lists. The parameter `-M/4`
terminates the sum, with `4 ∣ M` in the length-four case. -/
noncomputable def hyperFour {n : ℕ} (M : ℕ) (p : Fin n → ℕ) : ℚ :=
  let a : ℚ := -((M : ℚ) - 1) / 2 - 1
  ∑ j ∈ range (M / 4 + 1),
    (rise a j * rise (1 + a / 2) j * rise (-(M : ℚ) / 4) j *
      (∏ i ∈ univ.filter (fun i => p i ≠ 0), rise (-(p i : ℚ)) j)) /
    ((j.factorial : ℚ) * rise (a / 2) j * rise (a + (M : ℚ) / 4 + 1) j *
      (∏ i ∈ univ.filter (fun i => p i ≠ 0), rise (a + p i + 1) j))

def degree {n : ℕ} (p : Fin n → ℕ) : ℕ := ∑ i, p i

/-- Multiplicities of members of a finite list of exponent vectors, with
each multiplicity at most the given bound. -/
def multiplicities (A : Type*) [Fintype A] [DecidableEq A] (bound : ℕ) :
    Finset (A → ℕ) :=
  Fintype.piFinset (fun _ => range (bound + 1))

def weightsFive : Fin 12 → ℤ :=
  ![1, -16, 96, -256, -128, 256, 1024, -2048, -2048, 8192, 4096, -16384]

/-- The entries are powers of the elementary symmetric functions of degrees one
through five, in the five squared variables. -/
def shapesFive : Fin 12 → (Fin 5 → ℕ) :=
  ![![8,0,0,0,0], ![6,1,0,0,0], ![4,2,0,0,0], ![2,3,0,0,0],
    ![4,0,0,1,0], ![0,4,0,0,0], ![2,1,0,1,0], ![3,0,0,0,1],
    ![0,2,0,1,0], ![1,1,0,0,1], ![0,0,0,2,0], ![0,0,1,0,1]]

abbrev subsetsFive (r : Fin 5) := ↥((univ : Finset (Fin 5)).powersetCard (r.val+1))

/-- The margin of column `i` counts the selected subsets that contain `i`,
with their multiplicities. -/
def elementaryCount (t p : Fin 5 → ℕ) : ℚ :=
  ∑ m ∈ Fintype.piFinset (fun r => piAntidiag (univ : Finset (subsetsFive r)) (t r))
      with (∀ i, (∑ r, ∑ s : subsetsFive r, if i ∈ s.val then m r s else 0) = p i),
    ∏ r, (Nat.multinomial univ (m r) : ℚ)

def fiveFormula (k : ℕ) (p : Fin 5 → ℕ) : ℚ :=
  ∑ b ∈ piAntidiag (univ : Finset (Fin 12)) k,
    (Nat.multinomial univ b : ℚ) * (∏ j, (weightsFive j : ℚ) ^ b j) *
      elementaryCount (fun r => ∑ j, b j * shapesFive j r) p

def evenVectors {n : ℕ} (p : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i => range (p i + 1)).filter (fun a => a ≠ 0)

/-- Expand the exponential of the logarithm of the product after
dehomogenizing the last coordinate. For a nonzero vector `a`, the
coefficient in the logarithm is the negative even moment divided by
`2 * degree a`. The total degree determines the last exponent. -/
def momentFormula (d : ℕ) (p : Fin d → ℕ) : ℚ :=
  let A := ↥(evenVectors p)
  ∑ m ∈ multiplicities A (degree p) with (∀ i, (∑ a, m a * a.val i) = p i),
    ∏ a, ((-(2 : ℚ)^d * ((2 * degree a.val - 1).factorial : ℚ) /
        (∏ i, ((2 * a.val i).factorial : ℚ))) ^ (m a) / (m a).factorial)

noncomputable def coeff {d : ℕ} (p : Fin (d + 1) → ℕ) : ℚ :=
  (Q d).coeff (twice p)

theorem main :
    (∀ (d : ℕ), 2 ≤ d → ∀ (p : Fin (d + 1) → ℕ),
      Antitone p → degree p = 2^(d-1) →
      ((length p = 2 ∨ length p = 3) → coeff p = R (2^(d-1)) p) ∧
      (length p = 4 → coeff p = R (2^(d-1)) p * hyperFour (2^(d-1)) p) ∧
      (length p = 5 → ∀ h : 5 ≤ d + 1,
        coeff p = fiveFormula (2^(d-4)) (fun i => p (Fin.castLE h i))) ∧
      coeff p = momentFormula d (fun i => p i.castSucc)) ∧
    (∀ (k : ℕ) (p : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)),
      fiveFormula k (p ∘ σ) = fiveFormula k p) := by
  sorry

end OMA.S_mo_413703_c3
