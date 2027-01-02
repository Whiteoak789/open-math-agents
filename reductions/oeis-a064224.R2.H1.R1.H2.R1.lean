import OMAReductions.R_oeis_a064224_R2_H1_R1

-- Reduction oeis-a064224.R2.H1.R1.H2.R1 of the step oeis-a064224.R2.H1.R1.H2.
-- Credit: @PaulClark4AWC
--
-- The step asks that none of three explicit polynomials f1(z), f2(z), f3(z) (degrees 5, 7, 9)
-- is a perfect square at a nonsquare z. What is proved here, with no gaps, by congruences:
-- if u^2 = fi(z) then for each prime p ≤ 47 the value fi(z mod p) is a square modulo p.
-- This rules out every z outside an explicit set of residue classes, which keeps only about
-- 0.2%, 0.9% and 2.6% of all residues modulo 7·11·...·47 for f1, f2 and f3.
-- What is left: H1, H2, H3, the three equations restricted to those surviving classes.

namespace OMA.R_oeis_a064224_R2_H1_R1_H2_R1

/-- f1 = z(2z^2-5)^2-9z+1 is not a square at a nonsquare z ≥ 4 in the residue classes
where it is a square modulo every prime 7 ≤ p ≤ 47 (all other classes are ruled out below). -/
def H1 : Prop := ∀ z : ℕ, (∀ s : ℕ, z≠s^2) → 4 ≤ z →
    z % 7 ∈ ({0, 1, 2, 4, 5, 6} : Finset ℕ) →
    z % 11 ∈ ({0, 1, 2, 5, 7, 8, 9, 10} : Finset ℕ) →
    z % 13 ∈ ({0, 1, 2, 3, 6, 8, 11, 12} : Finset ℕ) →
    z % 17 ∈ ({0, 1, 2, 4, 5, 6, 9, 11, 12, 15, 16} : Finset ℕ) →
    z % 19 ∈ ({0, 1, 2, 3, 5, 7, 8, 10, 12, 13, 15, 17, 18} : Finset ℕ) →
    z % 23 ∈ ({0, 1, 2, 4, 8, 9, 11, 13, 17, 18, 20, 21, 22} : Finset ℕ) →
    z % 29 ∈ ({0, 1, 2, 7, 10, 13, 14, 16, 18, 20, 21, 23, 24, 27, 28} : Finset ℕ) →
    z % 31 ∈ ({0, 1, 2, 3, 6, 7, 9, 10, 14, 15, 19, 20, 21, 24, 27, 29, 30} : Finset ℕ) →
    z % 37 ∈ ({0, 1, 2, 3, 11, 12, 14, 17, 18, 20, 22, 23, 24, 26, 27, 30, 33, 35, 36} : Finset ℕ) →
    z % 41 ∈ ({0, 1, 2, 5, 9, 10, 13, 15, 19, 20, 23, 28, 29, 32, 33, 34, 37, 39, 40} : Finset ℕ) →
    z % 43 ∈ ({0, 1, 2, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 26, 27, 29, 33, 34, 35, 41, 42} : Finset ℕ) →
    z % 47 ∈ ({0, 1, 2, 4, 10, 14, 16, 17, 19, 20, 21, 24, 27, 28, 29, 31, 34, 35, 36, 37, 38, 45, 46} : Finset ℕ) →
    ∀ u : ℤ, u^2 ≠ (z:ℤ)*(2*(z:ℤ)^2-5)^2-9*z+1

/-- f2 = z(2z^3-14z)^2-144z+1 is not a square at a nonsquare z ≥ 5 in the residue classes
where it is a square modulo every prime 7 ≤ p ≤ 47 (all other classes are ruled out below). -/
def H2 : Prop := ∀ z : ℕ, (∀ s : ℕ, z≠s^2) → 5 ≤ z →
    z % 11 ∈ ({0, 1, 2, 3, 4, 6, 7, 8, 9, 10} : Finset ℕ) →
    z % 13 ∈ ({0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12} : Finset ℕ) →
    z % 17 ∈ ({0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 14, 15, 16} : Finset ℕ) →
    z % 19 ∈ ({0, 1, 2, 3, 5, 7, 10, 15, 16, 17, 18} : Finset ℕ) →
    z % 23 ∈ ({0, 1, 2, 3, 4, 9, 10, 17, 19, 20, 21, 22} : Finset ℕ) →
    z % 29 ∈ ({0, 1, 2, 3, 4, 6, 11, 13, 14, 17, 18, 19, 21, 23, 25, 26, 27, 28} : Finset ℕ) →
    z % 31 ∈ ({0, 1, 2, 3, 5, 6, 9, 10, 11, 14, 16, 19, 23, 24, 26, 28, 29, 30} : Finset ℕ) →
    z % 37 ∈ ({0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 20, 22, 24, 26, 27, 30, 31, 32, 34, 35, 36} : Finset ℕ) →
    z % 41 ∈ ({0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 17, 20, 23, 24, 27, 29, 30, 33, 35, 38, 39, 40} : Finset ℕ) →
    z % 43 ∈ ({0, 1, 2, 3, 5, 7, 8, 9, 11, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 42} : Finset ℕ) →
    z % 47 ∈ ({0, 1, 2, 3, 5, 6, 7, 16, 18, 22, 23, 24, 25, 26, 27, 29, 32, 33, 35, 36, 38, 39, 40, 42, 43, 44, 45, 46} : Finset ℕ) →
    ∀ u : ℤ, u^2 ≠ (z:ℤ)*(2*(z:ℤ)^3-14*z)^2-144*z+1

/-- f3 = z(2z^4-30z^2+48)^2-400z^3+1 is not a square at a nonsquare z ≥ 6 in the residue classes
where it is a square modulo every prime 7 ≤ p ≤ 47 (all other classes are ruled out below). -/
def H3 : Prop := ∀ z : ℕ, (∀ s : ℕ, z≠s^2) → 6 ≤ z →
    z % 11 ∈ ({0, 1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ) →
    z % 13 ∈ ({0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) →
    z % 17 ∈ ({0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 15, 16} : Finset ℕ) →
    z % 19 ∈ ({0, 1, 2, 3, 4, 5, 7, 10, 11, 14, 15, 16, 17, 18} : Finset ℕ) →
    z % 23 ∈ ({0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 15, 17, 19, 20, 21, 22} : Finset ℕ) →
    z % 29 ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 17, 18, 20, 21, 25, 26, 27, 28} : Finset ℕ) →
    z % 31 ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 12, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30} : Finset ℕ) →
    z % 37 ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 19, 21, 22, 24, 26, 29, 31, 32, 33, 34, 35, 36} : Finset ℕ) →
    z % 41 ∈ ({0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 17, 18, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40} : Finset ℕ) →
    z % 43 ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 21, 24, 25, 30, 33, 34, 37, 39, 40, 41, 42} : Finset ℕ) →
    z % 47 ∈ ({0, 1, 2, 3, 4, 6, 7, 9, 10, 17, 21, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 43, 44, 45, 46} : Finset ℕ) →
    ∀ u : ℤ, u^2 ≠ (z:ℤ)*(2*(z:ℤ)^4-30*(z:ℤ)^2+48)^2-400*(z:ℤ)^3+1

/-- A square value modulo p pins z modulo p to the listed residues. -/
lemma res (p : ℕ) [NeZero p] (F : ZMod p → ZMod p) (A : Finset ℕ)
    (hd : ∀ r : Fin p, ∀ b : ZMod p, b^2 = F ((r.val : ℕ) : ZMod p) → r.val ∈ A)
    (z : ℕ) (b : ZMod p) (h : b^2 = F (z : ZMod p)) : z % p ∈ A := by
  have h' : b^2 = F (((z % p : ℕ)) : ZMod p) := by rw [ZMod.natCast_mod]; exact h
  exact hd ⟨z % p, Nat.mod_lt _ (NeZero.pos p)⟩ b h'

lemma c1_7 : ∀ r : Fin 7, ∀ b : ZMod 7, b^2 = ((r.val : ℕ) : ZMod 7)*(2*((r.val : ℕ) : ZMod 7)^2-5)^2-9*((r.val : ℕ) : ZMod 7)+1 →
    r.val ∈ ({0, 1, 2, 4, 5, 6} : Finset ℕ) := by
  decide +kernel

lemma c1_11 : ∀ r : Fin 11, ∀ b : ZMod 11, b^2 = ((r.val : ℕ) : ZMod 11)*(2*((r.val : ℕ) : ZMod 11)^2-5)^2-9*((r.val : ℕ) : ZMod 11)+1 →
    r.val ∈ ({0, 1, 2, 5, 7, 8, 9, 10} : Finset ℕ) := by
  decide +kernel

lemma c1_13 : ∀ r : Fin 13, ∀ b : ZMod 13, b^2 = ((r.val : ℕ) : ZMod 13)*(2*((r.val : ℕ) : ZMod 13)^2-5)^2-9*((r.val : ℕ) : ZMod 13)+1 →
    r.val ∈ ({0, 1, 2, 3, 6, 8, 11, 12} : Finset ℕ) := by
  decide +kernel

lemma c1_17 : ∀ r : Fin 17, ∀ b : ZMod 17, b^2 = ((r.val : ℕ) : ZMod 17)*(2*((r.val : ℕ) : ZMod 17)^2-5)^2-9*((r.val : ℕ) : ZMod 17)+1 →
    r.val ∈ ({0, 1, 2, 4, 5, 6, 9, 11, 12, 15, 16} : Finset ℕ) := by
  decide +kernel

lemma c1_19 : ∀ r : Fin 19, ∀ b : ZMod 19, b^2 = ((r.val : ℕ) : ZMod 19)*(2*((r.val : ℕ) : ZMod 19)^2-5)^2-9*((r.val : ℕ) : ZMod 19)+1 →
    r.val ∈ ({0, 1, 2, 3, 5, 7, 8, 10, 12, 13, 15, 17, 18} : Finset ℕ) := by
  decide +kernel

lemma c1_23 : ∀ r : Fin 23, ∀ b : ZMod 23, b^2 = ((r.val : ℕ) : ZMod 23)*(2*((r.val : ℕ) : ZMod 23)^2-5)^2-9*((r.val : ℕ) : ZMod 23)+1 →
    r.val ∈ ({0, 1, 2, 4, 8, 9, 11, 13, 17, 18, 20, 21, 22} : Finset ℕ) := by
  decide +kernel

lemma c1_29 : ∀ r : Fin 29, ∀ b : ZMod 29, b^2 = ((r.val : ℕ) : ZMod 29)*(2*((r.val : ℕ) : ZMod 29)^2-5)^2-9*((r.val : ℕ) : ZMod 29)+1 →
    r.val ∈ ({0, 1, 2, 7, 10, 13, 14, 16, 18, 20, 21, 23, 24, 27, 28} : Finset ℕ) := by
  decide +kernel

lemma c1_31 : ∀ r : Fin 31, ∀ b : ZMod 31, b^2 = ((r.val : ℕ) : ZMod 31)*(2*((r.val : ℕ) : ZMod 31)^2-5)^2-9*((r.val : ℕ) : ZMod 31)+1 →
    r.val ∈ ({0, 1, 2, 3, 6, 7, 9, 10, 14, 15, 19, 20, 21, 24, 27, 29, 30} : Finset ℕ) := by
  decide +kernel

lemma c1_37 : ∀ r : Fin 37, ∀ b : ZMod 37, b^2 = ((r.val : ℕ) : ZMod 37)*(2*((r.val : ℕ) : ZMod 37)^2-5)^2-9*((r.val : ℕ) : ZMod 37)+1 →
    r.val ∈ ({0, 1, 2, 3, 11, 12, 14, 17, 18, 20, 22, 23, 24, 26, 27, 30, 33, 35, 36} : Finset ℕ) := by
  decide +kernel

lemma c1_41 : ∀ r : Fin 41, ∀ b : ZMod 41, b^2 = ((r.val : ℕ) : ZMod 41)*(2*((r.val : ℕ) : ZMod 41)^2-5)^2-9*((r.val : ℕ) : ZMod 41)+1 →
    r.val ∈ ({0, 1, 2, 5, 9, 10, 13, 15, 19, 20, 23, 28, 29, 32, 33, 34, 37, 39, 40} : Finset ℕ) := by
  decide +kernel

lemma c1_43 : ∀ r : Fin 43, ∀ b : ZMod 43, b^2 = ((r.val : ℕ) : ZMod 43)*(2*((r.val : ℕ) : ZMod 43)^2-5)^2-9*((r.val : ℕ) : ZMod 43)+1 →
    r.val ∈ ({0, 1, 2, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 26, 27, 29, 33, 34, 35, 41, 42} : Finset ℕ) := by
  decide +kernel

lemma c1_47 : ∀ r : Fin 47, ∀ b : ZMod 47, b^2 = ((r.val : ℕ) : ZMod 47)*(2*((r.val : ℕ) : ZMod 47)^2-5)^2-9*((r.val : ℕ) : ZMod 47)+1 →
    r.val ∈ ({0, 1, 2, 4, 10, 14, 16, 17, 19, 20, 21, 24, 27, 28, 29, 31, 34, 35, 36, 37, 38, 45, 46} : Finset ℕ) := by
  decide +kernel

lemma cast1 (z : ℕ) (u : ℤ) (h : u^2 = (z:ℤ)*(2*(z:ℤ)^2-5)^2-9*z+1) (p : ℕ) :
    ((u : ZMod p))^2 = ((z : ℕ) : ZMod p)*(2*((z : ℕ) : ZMod p)^2-5)^2-9*((z : ℕ) : ZMod p)+1 := by
  have := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at this; exact this

lemma c2_11 : ∀ r : Fin 11, ∀ b : ZMod 11, b^2 = ((r.val : ℕ) : ZMod 11)*(2*((r.val : ℕ) : ZMod 11)^3-14*((r.val : ℕ) : ZMod 11))^2-144*((r.val : ℕ) : ZMod 11)+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 6, 7, 8, 9, 10} : Finset ℕ) := by
  decide +kernel

lemma c2_13 : ∀ r : Fin 13, ∀ b : ZMod 13, b^2 = ((r.val : ℕ) : ZMod 13)*(2*((r.val : ℕ) : ZMod 13)^3-14*((r.val : ℕ) : ZMod 13))^2-144*((r.val : ℕ) : ZMod 13)+1 →
    r.val ∈ ({0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12} : Finset ℕ) := by
  decide +kernel

lemma c2_17 : ∀ r : Fin 17, ∀ b : ZMod 17, b^2 = ((r.val : ℕ) : ZMod 17)*(2*((r.val : ℕ) : ZMod 17)^3-14*((r.val : ℕ) : ZMod 17))^2-144*((r.val : ℕ) : ZMod 17)+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 14, 15, 16} : Finset ℕ) := by
  decide +kernel

lemma c2_19 : ∀ r : Fin 19, ∀ b : ZMod 19, b^2 = ((r.val : ℕ) : ZMod 19)*(2*((r.val : ℕ) : ZMod 19)^3-14*((r.val : ℕ) : ZMod 19))^2-144*((r.val : ℕ) : ZMod 19)+1 →
    r.val ∈ ({0, 1, 2, 3, 5, 7, 10, 15, 16, 17, 18} : Finset ℕ) := by
  decide +kernel

lemma c2_23 : ∀ r : Fin 23, ∀ b : ZMod 23, b^2 = ((r.val : ℕ) : ZMod 23)*(2*((r.val : ℕ) : ZMod 23)^3-14*((r.val : ℕ) : ZMod 23))^2-144*((r.val : ℕ) : ZMod 23)+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 9, 10, 17, 19, 20, 21, 22} : Finset ℕ) := by
  decide +kernel

lemma c2_29 : ∀ r : Fin 29, ∀ b : ZMod 29, b^2 = ((r.val : ℕ) : ZMod 29)*(2*((r.val : ℕ) : ZMod 29)^3-14*((r.val : ℕ) : ZMod 29))^2-144*((r.val : ℕ) : ZMod 29)+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 6, 11, 13, 14, 17, 18, 19, 21, 23, 25, 26, 27, 28} : Finset ℕ) := by
  decide +kernel

lemma c2_31 : ∀ r : Fin 31, ∀ b : ZMod 31, b^2 = ((r.val : ℕ) : ZMod 31)*(2*((r.val : ℕ) : ZMod 31)^3-14*((r.val : ℕ) : ZMod 31))^2-144*((r.val : ℕ) : ZMod 31)+1 →
    r.val ∈ ({0, 1, 2, 3, 5, 6, 9, 10, 11, 14, 16, 19, 23, 24, 26, 28, 29, 30} : Finset ℕ) := by
  decide +kernel

lemma c2_37 : ∀ r : Fin 37, ∀ b : ZMod 37, b^2 = ((r.val : ℕ) : ZMod 37)*(2*((r.val : ℕ) : ZMod 37)^3-14*((r.val : ℕ) : ZMod 37))^2-144*((r.val : ℕ) : ZMod 37)+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 20, 22, 24, 26, 27, 30, 31, 32, 34, 35, 36} : Finset ℕ) := by
  decide +kernel

lemma c2_41 : ∀ r : Fin 41, ∀ b : ZMod 41, b^2 = ((r.val : ℕ) : ZMod 41)*(2*((r.val : ℕ) : ZMod 41)^3-14*((r.val : ℕ) : ZMod 41))^2-144*((r.val : ℕ) : ZMod 41)+1 →
    r.val ∈ ({0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 17, 20, 23, 24, 27, 29, 30, 33, 35, 38, 39, 40} : Finset ℕ) := by
  decide +kernel

lemma c2_43 : ∀ r : Fin 43, ∀ b : ZMod 43, b^2 = ((r.val : ℕ) : ZMod 43)*(2*((r.val : ℕ) : ZMod 43)^3-14*((r.val : ℕ) : ZMod 43))^2-144*((r.val : ℕ) : ZMod 43)+1 →
    r.val ∈ ({0, 1, 2, 3, 5, 7, 8, 9, 11, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 42} : Finset ℕ) := by
  decide +kernel

lemma c2_47 : ∀ r : Fin 47, ∀ b : ZMod 47, b^2 = ((r.val : ℕ) : ZMod 47)*(2*((r.val : ℕ) : ZMod 47)^3-14*((r.val : ℕ) : ZMod 47))^2-144*((r.val : ℕ) : ZMod 47)+1 →
    r.val ∈ ({0, 1, 2, 3, 5, 6, 7, 16, 18, 22, 23, 24, 25, 26, 27, 29, 32, 33, 35, 36, 38, 39, 40, 42, 43, 44, 45, 46} : Finset ℕ) := by
  decide +kernel

lemma cast2 (z : ℕ) (u : ℤ) (h : u^2 = (z:ℤ)*(2*(z:ℤ)^3-14*z)^2-144*z+1) (p : ℕ) :
    ((u : ZMod p))^2 = ((z : ℕ) : ZMod p)*(2*((z : ℕ) : ZMod p)^3-14*((z : ℕ) : ZMod p))^2-144*((z : ℕ) : ZMod p)+1 := by
  have := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at this; exact this

lemma c3_11 : ∀ r : Fin 11, ∀ b : ZMod 11, b^2 = ((r.val : ℕ) : ZMod 11)*(2*((r.val : ℕ) : ZMod 11)^4-30*((r.val : ℕ) : ZMod 11)^2+48)^2-400*((r.val : ℕ) : ZMod 11)^3+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 5, 7, 8, 9, 10} : Finset ℕ) := by
  decide +kernel

lemma c3_13 : ∀ r : Fin 13, ∀ b : ZMod 13, b^2 = ((r.val : ℕ) : ZMod 13)*(2*((r.val : ℕ) : ZMod 13)^4-30*((r.val : ℕ) : ZMod 13)^2+48)^2-400*((r.val : ℕ) : ZMod 13)^3+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) := by
  decide +kernel

lemma c3_17 : ∀ r : Fin 17, ∀ b : ZMod 17, b^2 = ((r.val : ℕ) : ZMod 17)*(2*((r.val : ℕ) : ZMod 17)^4-30*((r.val : ℕ) : ZMod 17)^2+48)^2-400*((r.val : ℕ) : ZMod 17)^3+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 15, 16} : Finset ℕ) := by
  decide +kernel

lemma c3_19 : ∀ r : Fin 19, ∀ b : ZMod 19, b^2 = ((r.val : ℕ) : ZMod 19)*(2*((r.val : ℕ) : ZMod 19)^4-30*((r.val : ℕ) : ZMod 19)^2+48)^2-400*((r.val : ℕ) : ZMod 19)^3+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 5, 7, 10, 11, 14, 15, 16, 17, 18} : Finset ℕ) := by
  decide +kernel

lemma c3_23 : ∀ r : Fin 23, ∀ b : ZMod 23, b^2 = ((r.val : ℕ) : ZMod 23)*(2*((r.val : ℕ) : ZMod 23)^4-30*((r.val : ℕ) : ZMod 23)^2+48)^2-400*((r.val : ℕ) : ZMod 23)^3+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 15, 17, 19, 20, 21, 22} : Finset ℕ) := by
  decide +kernel

lemma c3_29 : ∀ r : Fin 29, ∀ b : ZMod 29, b^2 = ((r.val : ℕ) : ZMod 29)*(2*((r.val : ℕ) : ZMod 29)^4-30*((r.val : ℕ) : ZMod 29)^2+48)^2-400*((r.val : ℕ) : ZMod 29)^3+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 17, 18, 20, 21, 25, 26, 27, 28} : Finset ℕ) := by
  decide +kernel

lemma c3_31 : ∀ r : Fin 31, ∀ b : ZMod 31, b^2 = ((r.val : ℕ) : ZMod 31)*(2*((r.val : ℕ) : ZMod 31)^4-30*((r.val : ℕ) : ZMod 31)^2+48)^2-400*((r.val : ℕ) : ZMod 31)^3+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 12, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30} : Finset ℕ) := by
  decide +kernel

lemma c3_37 : ∀ r : Fin 37, ∀ b : ZMod 37, b^2 = ((r.val : ℕ) : ZMod 37)*(2*((r.val : ℕ) : ZMod 37)^4-30*((r.val : ℕ) : ZMod 37)^2+48)^2-400*((r.val : ℕ) : ZMod 37)^3+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 19, 21, 22, 24, 26, 29, 31, 32, 33, 34, 35, 36} : Finset ℕ) := by
  decide +kernel

lemma c3_41 : ∀ r : Fin 41, ∀ b : ZMod 41, b^2 = ((r.val : ℕ) : ZMod 41)*(2*((r.val : ℕ) : ZMod 41)^4-30*((r.val : ℕ) : ZMod 41)^2+48)^2-400*((r.val : ℕ) : ZMod 41)^3+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 17, 18, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40} : Finset ℕ) := by
  decide +kernel

lemma c3_43 : ∀ r : Fin 43, ∀ b : ZMod 43, b^2 = ((r.val : ℕ) : ZMod 43)*(2*((r.val : ℕ) : ZMod 43)^4-30*((r.val : ℕ) : ZMod 43)^2+48)^2-400*((r.val : ℕ) : ZMod 43)^3+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 21, 24, 25, 30, 33, 34, 37, 39, 40, 41, 42} : Finset ℕ) := by
  decide +kernel

lemma c3_47 : ∀ r : Fin 47, ∀ b : ZMod 47, b^2 = ((r.val : ℕ) : ZMod 47)*(2*((r.val : ℕ) : ZMod 47)^4-30*((r.val : ℕ) : ZMod 47)^2+48)^2-400*((r.val : ℕ) : ZMod 47)^3+1 →
    r.val ∈ ({0, 1, 2, 3, 4, 6, 7, 9, 10, 17, 21, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 43, 44, 45, 46} : Finset ℕ) := by
  decide +kernel

lemma cast3 (z : ℕ) (u : ℤ) (h : u^2 = (z:ℤ)*(2*(z:ℤ)^4-30*(z:ℤ)^2+48)^2-400*(z:ℤ)^3+1) (p : ℕ) :
    ((u : ZMod p))^2 = ((z : ℕ) : ZMod p)*(2*((z : ℕ) : ZMod p)^4-30*((z : ℕ) : ZMod p)^2+48)^2-400*((z : ℕ) : ZMod p)^3+1 := by
  have := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at this; exact this

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064224_R2_H1_R1.H2 := by
  intro h1 h2 h3 z hz u
  refine ⟨fun hz4 he => ?_, fun hz5 he => ?_, fun hz6 he => ?_⟩
  · exact h1 z hz hz4 (res 7 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_7 z _ (cast1 z u he 7)) (res 11 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_11 z _ (cast1 z u he 11)) (res 13 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_13 z _ (cast1 z u he 13)) (res 17 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_17 z _ (cast1 z u he 17)) (res 19 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_19 z _ (cast1 z u he 19)) (res 23 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_23 z _ (cast1 z u he 23)) (res 29 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_29 z _ (cast1 z u he 29)) (res 31 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_31 z _ (cast1 z u he 31)) (res 37 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_37 z _ (cast1 z u he 37)) (res 41 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_41 z _ (cast1 z u he 41)) (res 43 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_43 z _ (cast1 z u he 43)) (res 47 (fun x => x*(2*x^2-5)^2-9*x+1) _ c1_47 z _ (cast1 z u he 47)) u he
  · exact h2 z hz hz5 (res 11 (fun x => x*(2*x^3-14*x)^2-144*x+1) _ c2_11 z _ (cast2 z u he 11)) (res 13 (fun x => x*(2*x^3-14*x)^2-144*x+1) _ c2_13 z _ (cast2 z u he 13)) (res 17 (fun x => x*(2*x^3-14*x)^2-144*x+1) _ c2_17 z _ (cast2 z u he 17)) (res 19 (fun x => x*(2*x^3-14*x)^2-144*x+1) _ c2_19 z _ (cast2 z u he 19)) (res 23 (fun x => x*(2*x^3-14*x)^2-144*x+1) _ c2_23 z _ (cast2 z u he 23)) (res 29 (fun x => x*(2*x^3-14*x)^2-144*x+1) _ c2_29 z _ (cast2 z u he 29)) (res 31 (fun x => x*(2*x^3-14*x)^2-144*x+1) _ c2_31 z _ (cast2 z u he 31)) (res 37 (fun x => x*(2*x^3-14*x)^2-144*x+1) _ c2_37 z _ (cast2 z u he 37)) (res 41 (fun x => x*(2*x^3-14*x)^2-144*x+1) _ c2_41 z _ (cast2 z u he 41)) (res 43 (fun x => x*(2*x^3-14*x)^2-144*x+1) _ c2_43 z _ (cast2 z u he 43)) (res 47 (fun x => x*(2*x^3-14*x)^2-144*x+1) _ c2_47 z _ (cast2 z u he 47)) u he
  · exact h3 z hz hz6 (res 11 (fun x => x*(2*x^4-30*x^2+48)^2-400*x^3+1) _ c3_11 z _ (cast3 z u he 11)) (res 13 (fun x => x*(2*x^4-30*x^2+48)^2-400*x^3+1) _ c3_13 z _ (cast3 z u he 13)) (res 17 (fun x => x*(2*x^4-30*x^2+48)^2-400*x^3+1) _ c3_17 z _ (cast3 z u he 17)) (res 19 (fun x => x*(2*x^4-30*x^2+48)^2-400*x^3+1) _ c3_19 z _ (cast3 z u he 19)) (res 23 (fun x => x*(2*x^4-30*x^2+48)^2-400*x^3+1) _ c3_23 z _ (cast3 z u he 23)) (res 29 (fun x => x*(2*x^4-30*x^2+48)^2-400*x^3+1) _ c3_29 z _ (cast3 z u he 29)) (res 31 (fun x => x*(2*x^4-30*x^2+48)^2-400*x^3+1) _ c3_31 z _ (cast3 z u he 31)) (res 37 (fun x => x*(2*x^4-30*x^2+48)^2-400*x^3+1) _ c3_37 z _ (cast3 z u he 37)) (res 41 (fun x => x*(2*x^4-30*x^2+48)^2-400*x^3+1) _ c3_41 z _ (cast3 z u he 41)) (res 43 (fun x => x*(2*x^4-30*x^2+48)^2-400*x^3+1) _ c3_43 z _ (cast3 z u he 43)) (res 47 (fun x => x*(2*x^4-30*x^2+48)^2-400*x^3+1) _ c3_47 z _ (cast3 z u he 47)) u he

end OMA.R_oeis_a064224_R2_H1_R1_H2_R1
