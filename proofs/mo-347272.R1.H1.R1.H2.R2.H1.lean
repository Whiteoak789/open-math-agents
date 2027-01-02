import OMAReductions.R_mo_347272_R1_H1_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_347272_R1_H1_R1_H2_R2_H1

open Filter Matrix Polynomial OMA.R_mo_347272_R1_H1_R1_H2_R2

/-- 4-column inflation mapping {-1, 0, 1} to {-1, 1} while multiplying A * B by 4. -/
def inflateAVal (v : ℤ) (t : Fin 4) : ℤ :=
  if v = 1 then 1
  else if v = -1 then -1
  else if t.val < 2 then 1 else -1

def inflateBVal (v : ℤ) (t : Fin 4) : ℤ :=
  if v = 1 then 1
  else if v = -1 then -1
  else if t.val % 2 = 0 then 1 else -1

lemma inflateAVal_pm1 (v : ℤ) (t : Fin 4) : inflateAVal v t = 1 ∨ inflateAVal v t = -1 := by
  unfold inflateAVal
  split_ifs <;> simp

lemma inflateBVal_pm1 (v : ℤ) (t : Fin 4) : inflateBVal v t = 1 ∨ inflateBVal v t = -1 := by
  unfold inflateBVal
  split_ifs <;> simp

lemma sum_inflate_mul (u v : ℤ) (hu : u = -1 ∨ u = 0 ∨ u = 1) (hv : v = -1 ∨ v = 0 ∨ v = 1) :
    ∑ t : Fin 4, inflateAVal u t * inflateBVal v t = 4 * (u * v) := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    decide

def inflateA {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) : Matrix (Fin m) (Fin k × Fin 4) ℤ :=
  Matrix.of fun i jt => inflateAVal (A i jt.1) jt.2

def inflateB {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℤ) : Matrix (Fin k × Fin 4) (Fin m) ℤ :=
  Matrix.of fun it j => inflateBVal (B it.1 j) it.2

lemma inflateA_mul_inflateB {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (B : Matrix (Fin k) (Fin m) ℤ)
    (hA : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1)
    (hB : ∀ i j, B i j = -1 ∨ B i j = 0 ∨ B i j = 1) :
    inflateA A * inflateB B = (4 : ℤ) • (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, inflateA, inflateB, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact sum_inflate_mul (A i l) (B l j) (hA i l) (hB l j)

/-- 2-lift turning a {-1, 0, 1}-matrix S into a (0, 1)-matrix of twice the size. -/
def posPart {N : Type} (S : Matrix N N ℤ) : Matrix N N ℤ :=
  Matrix.of fun i j => if S i j = 1 then 1 else 0

def negPart {N : Type} (S : Matrix N N ℤ) : Matrix N N ℤ :=
  Matrix.of fun i j => if S i j = -1 then 1 else 0

def absPart {N : Type} (S : Matrix N N ℤ) : Matrix N N ℤ :=
  posPart S + negPart S

def twoLift {N : Type} (S : Matrix N N ℤ) : Matrix (N ⊕ N) (N ⊕ N) ℤ :=
  Matrix.fromBlocks (posPart S) (negPart S) (negPart S) (posPart S)

lemma twoLift_bits {N : Type} (S : Matrix N N ℤ) (i j : N ⊕ N) :
    twoLift S i j = 0 ∨ twoLift S i j = 1 := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [twoLift, posPart, negPart, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply] <;>
    split_ifs <;> simp

lemma posPart_sub_negPart {N : Type} (S : Matrix N N ℤ)
    (hS : ∀ i j, S i j = -1 ∨ S i j = 0 ∨ S i j = 1) :
    posPart S - negPart S = S := by
  ext i j
  simp only [Matrix.sub_apply, posPart, negPart, Matrix.of_apply]
  rcases hS i j with h | h | h <;> rw [h] <;> simp

/-- Block diagonalization of twoLift over Q[X]. -/
lemma twoLift_charpoly {N : Type} [Fintype N] [DecidableEq N] (S : Matrix N N ℤ)
    (hS : ∀ i j, S i j = -1 ∨ S i j = 0 ∨ S i j = 1) :
    (twoLift S).charpoly = (absPart S).charpoly * S.charpoly := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_mul, ← charpoly_map_ringHom, ← charpoly_map_ringHom, ← charpoly_map_ringHom]
  let P : Matrix (N ⊕ N) (N ⊕ N) (Polynomial ℚ) := Matrix.fromBlocks 1 1 1 (-1)
  have hP2 : P * P = (2 : Polynomial ℚ) • (1 : Matrix (N ⊕ N) (N ⊕ N) (Polynomial ℚ)) := by
    simp only [P, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, add_neg_cancel]
    apply Matrix.ext; rintro (i | i) (j | j) <;>
      (simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, Sum.inl.injEq,
        Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, ite_false, smul_eq_mul];
       (try split_ifs) <;> ring)
  let X0 : Matrix N N (Polynomial ℚ) := ((posPart S).map (Int.castRingHom ℚ)).charmatrix
  let Y0 : Matrix N N (Polynomial ℚ) := -(((negPart S).map (Int.castRingHom ℚ)).map Polynomial.C)
  have hMblk : ((twoLift S).map (Int.castRingHom ℚ)).charmatrix =
      Matrix.fromBlocks X0 Y0 Y0 X0 := by
    apply Matrix.ext; rintro (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [X0, twoLift, Matrix.charmatrix_apply]
      · simp [X0, twoLift, Matrix.charmatrix_apply, hij]
    · simp [Y0, twoLift, Matrix.charmatrix_apply]
    · simp [Y0, twoLift, Matrix.charmatrix_apply]
    · by_cases hij : i = j
      · subst hij; simp [X0, twoLift, Matrix.charmatrix_apply]
      · simp [X0, twoLift, Matrix.charmatrix_apply, hij]
  have hAblk : ((absPart S).map (Int.castRingHom ℚ)).charmatrix = X0 + Y0 := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp only [X0, Y0, absPart, Matrix.charmatrix_apply_eq, Matrix.add_apply,
        Matrix.map_apply, Matrix.neg_apply, map_add]; ring
    · simp only [X0, Y0, absPart, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.add_apply,
        Matrix.map_apply, Matrix.neg_apply, map_add]; ring
  have hBblk : (S.map (Int.castRingHom ℚ)).charmatrix = X0 - Y0 := by
    have hsub := posPart_sub_negPart S hS
    apply Matrix.ext; intro i j
    have hij' : S i j = posPart S i j - negPart S i j := congrFun (congrFun hsub.symm i) j
    by_cases hij : i = j
    · subst hij; simp only [X0, Y0, Matrix.charmatrix_apply_eq, Matrix.sub_apply,
        Matrix.map_apply, Matrix.neg_apply, hij', map_sub]; ring
    · simp only [X0, Y0, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.sub_apply,
        Matrix.map_apply, Matrix.neg_apply, hij', map_sub]; ring
  have hconj : P * ((twoLift S).map (Int.castRingHom ℚ)).charmatrix * P =
      (2 : Polynomial ℚ) • Matrix.fromBlocks
        (((absPart S).map (Int.castRingHom ℚ)).charmatrix) 0 0
        ((S.map (Int.castRingHom ℚ)).charmatrix) := by
    rw [hMblk, hAblk, hBblk]
    simp only [P, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg]
    apply Matrix.ext; rintro (i | i) (j | j) <;> simp only [Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] <;> ring
  have hdet := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_fromBlocks_zero₁₂] at hdet
  have hdetP2 : P.det * P.det = (2 : Polynomial ℚ) ^ Fintype.card (N ⊕ N) := by
    rw [← Matrix.det_mul, hP2, Matrix.det_smul, Matrix.det_one, mul_one]
  have h2ne : ((2 : Polynomial ℚ) ^ Fintype.card (N ⊕ N)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h2ne
  calc (2 : Polynomial ℚ) ^ Fintype.card (N ⊕ N) * ((twoLift S).map (Int.castRingHom ℚ)).charpoly
      = P.det * ((twoLift S).map (Int.castRingHom ℚ)).charmatrix.det * P.det := by
        rw [← hdetP2, Matrix.charpoly]; ring
    _ = (2 : Polynomial ℚ) ^ Fintype.card (N ⊕ N) *
        (((absPart S).map (Int.castRingHom ℚ)).charpoly *
          (S.map (Int.castRingHom ℚ)).charpoly) := by simpa only [Matrix.charpoly] using hdet

/-- Adjugate identity for twoLift on the first copy (inl a, inl b). -/
lemma twoLift_adjugate {N : Type} [Fintype N] [DecidableEq N] (S : Matrix N N ℤ)
    (hS : ∀ i j, S i j = -1 ∨ S i j = 0 ∨ S i j = 1) (a b : N) :
    2 * (twoLift S).charmatrix.adjugate (Sum.inl a) (Sum.inl b) =
      S.charpoly * (absPart S).charmatrix.adjugate a b +
      (absPart S).charpoly * S.charmatrix.adjugate a b := by
  let M := (twoLift S).charmatrix
  let A := (absPart S).charmatrix
  let B := S.charmatrix
  let X0 : Matrix N N (Polynomial ℤ) := (posPart S).charmatrix
  let Y0 : Matrix N N (Polynomial ℤ) := -((negPart S).map Polynomial.C)
  let G1 : Matrix N N (Polynomial ℤ) := B.det • A.adjugate + A.det • B.adjugate
  let G2 : Matrix N N (Polynomial ℤ) := B.det • A.adjugate - A.det • B.adjugate
  let G : Matrix (N ⊕ N) (N ⊕ N) (Polynomial ℤ) := Matrix.fromBlocks G1 G2 G2 G1
  have hsub := posPart_sub_negPart S hS
  have hM : M = Matrix.fromBlocks X0 Y0 Y0 X0 := by
    apply Matrix.ext; rintro (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [M, X0, twoLift, Matrix.charmatrix_apply]
      · simp [M, X0, twoLift, Matrix.charmatrix_apply, hij]
    · simp [M, Y0, twoLift, Matrix.charmatrix_apply]
    · simp [M, Y0, twoLift, Matrix.charmatrix_apply]
    · by_cases hij : i = j
      · subst hij; simp [M, X0, twoLift, Matrix.charmatrix_apply]
      · simp [M, X0, twoLift, Matrix.charmatrix_apply, hij]
  have hA : A = X0 + Y0 := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp only [A, X0, Y0, absPart, Matrix.charmatrix_apply_eq, Matrix.add_apply,
        Matrix.map_apply, Matrix.neg_apply, map_add]; ring
    · simp only [A, X0, Y0, absPart, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.add_apply,
        Matrix.map_apply, Matrix.neg_apply, map_add]; ring
  have hB : B = X0 - Y0 := by
    apply Matrix.ext; intro i j
    have hij' : S i j = posPart S i j - negPart S i j := congrFun (congrFun hsub.symm i) j
    by_cases hij : i = j
    · subst hij; simp only [B, X0, Y0, Matrix.charmatrix_apply_eq, Matrix.sub_apply,
        Matrix.map_apply, Matrix.neg_apply, hij', map_sub]; ring
    · simp only [B, X0, Y0, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.sub_apply,
        Matrix.map_apply, Matrix.neg_apply, hij', map_sub]; ring
  have h11 : X0 * G1 + Y0 * G2 = (2 * (A.det * B.det)) • (1 : Matrix N N (Polynomial ℤ)) := by
    have h1 : (X0 + Y0) * A.adjugate = A.det • 1 := by rw [← hA]; exact Matrix.mul_adjugate A
    have h2 : (X0 - Y0) * B.adjugate = B.det • 1 := by rw [← hB]; exact Matrix.mul_adjugate B
    have hlhs : X0 * G1 + Y0 * G2 =
        B.det • ((X0 + Y0) * A.adjugate) + A.det • ((X0 - Y0) * B.adjugate) := by
      dsimp only [G1, G2]
      rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        smul_add, smul_sub]
      apply Matrix.ext; intro i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hlhs, h1, h2]
    apply Matrix.ext; intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h12 : X0 * G2 + Y0 * G1 = 0 := by
    have h1 : (X0 + Y0) * A.adjugate = A.det • 1 := by rw [← hA]; exact Matrix.mul_adjugate A
    have h2 : (X0 - Y0) * B.adjugate = B.det • 1 := by rw [← hB]; exact Matrix.mul_adjugate B
    have hlhs : X0 * G2 + Y0 * G1 =
        B.det • ((X0 + Y0) * A.adjugate) - A.det • ((X0 - Y0) * B.adjugate) := by
      dsimp only [G1, G2]
      rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        smul_add, smul_sub]
      apply Matrix.ext; intro i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hlhs, h1, h2]
    apply Matrix.ext; intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have hMG : M * G = (2 * (twoLift S).charpoly) • (1 : Matrix (N ⊕ N) (N ⊕ N) (Polynomial ℤ)) := by
    rw [hM]
    simp only [G, Matrix.fromBlocks_multiply]
    rw [h11, h12, add_comm (Y0 * G1), h12, add_comm (Y0 * G2), h11, twoLift_charpoly S hS]
    ext (i | i) (j | j) <;> simp [A, B, Matrix.charpoly, Matrix.one_apply]
  have hmul : M.det • G = (2 * (twoLift S).charpoly) • M.adjugate := by
    calc M.det • G = (M.adjugate * M) * G := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = M.adjugate * (M * G) := Matrix.mul_assoc _ _ _
      _ = M.adjugate * ((2 * (twoLift S).charpoly) • 1) := by rw [hMG]
      _ = (2 * (twoLift S).charpoly) • M.adjugate := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hdetne : (twoLift S).charpoly ≠ 0 := (twoLift S).charpoly_monic.ne_zero
  have hentry := congrArg (fun X : Matrix (N ⊕ N) (N ⊕ N) (Polynomial ℤ) =>
    X (Sum.inl a) (Sum.inl b)) hmul
  simp only [Matrix.smul_apply, smul_eq_mul, G, G1, Matrix.fromBlocks_apply₁₁, Matrix.add_apply] at hentry
  change (twoLift S).charpoly * (S.charpoly * (absPart S).charmatrix.adjugate a b +
    (absPart S).charpoly * S.charmatrix.adjugate a b) =
    2 * (twoLift S).charpoly * (twoLift S).charmatrix.adjugate (Sum.inl a) (Sum.inl b) at hentry
  apply mul_left_cancel₀ hdetne
  linear_combination -hentry

/-- Bipartite matrix S = [[0, A], [B, 0]] with m <= N: charpoly and top-left adjugate. -/
def bipMat {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) (B : Matrix (Fin N) (Fin m) ℤ) :
    Matrix (Fin m ⊕ Fin N) (Fin m ⊕ Fin N) ℤ :=
  Matrix.fromBlocks 0 A B 0

/-- Characteristic matrix of X^2 * I - C. -/
noncomputable def sqCharMat {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) (Polynomial ℤ) :=
  Matrix.scalar (Fin m) (Polynomial.X ^ 2) - C.map Polynomial.C

lemma sqCharMat_det_ne_zero {m : ℕ} (C : Matrix (Fin m) (Fin m) ℤ) :
    (sqCharMat C).det ≠ 0 := by
  let f : Polynomial ℤ →+* Polynomial ℤ := Polynomial.compRingHom (Polynomial.X ^ 2)
  have hmat : sqCharMat C = f.mapMatrix C.charmatrix := by
    ext i j
    by_cases hij : i = j <;> simp [sqCharMat, Matrix.charmatrix_apply, hij, f]
  have heq : (sqCharMat C).det = C.charpoly.comp (Polynomial.X ^ 2) := by
    rw [hmat, ← RingHom.map_det f C.charmatrix]
    rfl
  rw [heq]
  have hmon : (C.charpoly.comp (Polynomial.X ^ 2)).Monic :=
    C.charpoly_monic.comp (Polynomial.monic_X_pow 2) (by norm_num)
  exact hmon.ne_zero

lemma bipMat_charpoly {m N : ℕ} (hmn : m ≤ N)
    (A : Matrix (Fin m) (Fin N) ℤ) (B : Matrix (Fin N) (Fin m) ℤ) :
    (bipMat A B).charpoly = Polynomial.X ^ (N - m) * (sqCharMat (A * B)).det := by
  let U : Matrix (Fin m ⊕ Fin N) (Fin m ⊕ Fin N) (Polynomial ℤ) :=
    Matrix.fromBlocks (Matrix.scalar (Fin m) Polynomial.X) 0 (B.map Polynomial.C) 1
  have hUdet : U.det = Polynomial.X ^ m := by
    simp [U, Matrix.det_fromBlocks_zero₁₂, Matrix.scalar_apply, Matrix.det_diagonal]
  have hmul : (bipMat A B).charmatrix * U =
      Matrix.fromBlocks (sqCharMat (A * B)) (-(A.map Polynomial.C)) 0
        (Matrix.scalar (Fin N) Polynomial.X) := by
    have hch : (bipMat A B).charmatrix =
        Matrix.fromBlocks (Matrix.scalar (Fin m) Polynomial.X) (-(A.map Polynomial.C))
          (-(B.map Polynomial.C)) (Matrix.scalar (Fin N) Polynomial.X) := by
      apply Matrix.ext; rintro (i | i) (j | j)
      · by_cases hij : i = j <;> simp [bipMat, Matrix.charmatrix_apply, hij]
      · simp [bipMat, Matrix.charmatrix_apply]
      · simp [bipMat, Matrix.charmatrix_apply]
      · by_cases hij : i = j <;> simp [bipMat, Matrix.charmatrix_apply, hij]
    rw [hch]
    simp only [U, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, add_zero, zero_add, Matrix.neg_mul, Matrix.map_mul]
    congr 1
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [sqCharMat, Matrix.scalar_apply, Matrix.diagonal_mul, sq, sub_eq_add_neg]
      · simp [sqCharMat, Matrix.scalar_apply, Matrix.diagonal_mul, hij, sub_eq_add_neg]
    · ext i j
      simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hUdet, Matrix.det_fromBlocks_zero₂₁, Matrix.scalar_apply,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdet
  have hXne : (Polynomial.X : Polynomial ℤ) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  apply mul_right_cancel₀ hXne
  change (bipMat A B).charmatrix.det * Polynomial.X ^ m = _
  rw [hdet]
  calc (sqCharMat (A * B)).det * Polynomial.X ^ N
      = (sqCharMat (A * B)).det * (Polynomial.X ^ (N - m) * Polynomial.X ^ m) := by
        rw [← pow_add, Nat.sub_add_cancel hmn]
    _ = Polynomial.X ^ (N - m) * (sqCharMat (A * B)).det * Polynomial.X ^ m := by ring

lemma bipMat_adjugate {m N : ℕ} (hmn : m ≤ N)
    (A : Matrix (Fin m) (Fin N) ℤ) (B : Matrix (Fin N) (Fin m) ℤ) (a b : Fin m) :
    (bipMat A B).charmatrix.adjugate (Sum.inl a) (Sum.inl b) =
      Polynomial.X ^ (N - m + 1) * (sqCharMat (A * B)).adjugate a b := by
  let G : Matrix (Fin m) (Fin m) (Polynomial ℤ) :=
    Matrix.of fun i j => (bipMat A B).charmatrix.adjugate (Sum.inl i) (Sum.inl j)
  let H : Matrix (Fin N) (Fin m) (Polynomial ℤ) :=
    Matrix.of fun i j => (bipMat A B).charmatrix.adjugate (Sum.inr i) (Sum.inl j)
  have hma := Matrix.mul_adjugate (bipMat A B).charmatrix
  have h1 : (Polynomial.X : Polynomial ℤ) • G - A.map Polynomial.C * H =
      (bipMat A B).charpoly • (1 : Matrix (Fin m) (Fin m) (Polynomial ℤ)) := by
    apply Matrix.ext; intro i j
    have hij := congrArg (fun M => M (Sum.inl i) (Sum.inl j)) hma
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply,
      Matrix.sub_apply, G, H, Matrix.of_apply, smul_eq_mul, Sum.inl.injEq] at hij ⊢
    change Polynomial.X * (bipMat A B).charmatrix.adjugate (Sum.inl i) (Sum.inl j) -
      ∑ x : Fin N, Polynomial.C (A i x) * (bipMat A B).charmatrix.adjugate (Sum.inr x) (Sum.inl j) =
      (bipMat A B).charmatrix.det * if i = j then 1 else 0
    rw [← hij]
    have hL : ∑ x : Fin m, (bipMat A B).charmatrix (Sum.inl i) (Sum.inl x) *
        (bipMat A B).charmatrix.adjugate (Sum.inl x) (Sum.inl j) =
        Polynomial.X * (bipMat A B).charmatrix.adjugate (Sum.inl i) (Sum.inl j) := by
      rw [Finset.sum_eq_single i]
      · simp [bipMat, Matrix.charmatrix_apply]
      · intro x _ hxi
        simp [bipMat, Matrix.charmatrix_apply, hxi.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hR : ∑ x : Fin N, (bipMat A B).charmatrix (Sum.inl i) (Sum.inr x) *
        (bipMat A B).charmatrix.adjugate (Sum.inr x) (Sum.inl j) =
        - ∑ x : Fin N, Polynomial.C (A i x) *
          (bipMat A B).charmatrix.adjugate (Sum.inr x) (Sum.inl j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp [bipMat, Matrix.charmatrix_apply]
    rw [hL, hR, sub_eq_add_neg]
  have h2 : (Polynomial.X : Polynomial ℤ) • H = B.map Polynomial.C * G := by
    apply Matrix.ext; intro i j
    have hij := congrArg (fun M => M (Sum.inr i) (Sum.inl j)) hma
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply,
      G, H, Matrix.of_apply, Matrix.map_apply, smul_eq_mul] at hij ⊢
    have hL : ∑ x : Fin m, (bipMat A B).charmatrix (Sum.inr i) (Sum.inl x) *
        (bipMat A B).charmatrix.adjugate (Sum.inl x) (Sum.inl j) =
        - ∑ x : Fin m, Polynomial.C (B i x) *
          (bipMat A B).charmatrix.adjugate (Sum.inl x) (Sum.inl j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp [bipMat, Matrix.charmatrix_apply]
    have hR : ∑ x : Fin N, (bipMat A B).charmatrix (Sum.inr i) (Sum.inr x) *
        (bipMat A B).charmatrix.adjugate (Sum.inr x) (Sum.inl j) =
        Polynomial.X * (bipMat A B).charmatrix.adjugate (Sum.inr i) (Sum.inl j) := by
      rw [Finset.sum_eq_single i]
      · simp [bipMat, Matrix.charmatrix_apply]
      · intro x _ hxi
        simp [bipMat, Matrix.charmatrix_apply, hxi.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hL, hR] at hij
    simp only [Sum.inr_ne_inl, ite_false, mul_zero] at hij
    linear_combination hij
  have h3 : sqCharMat (A * B) * G = (Polynomial.X * (bipMat A B).charpoly) • 1 := by
    have h1X := congrArg (fun M => (Polynomial.X : Polynomial ℤ) • M) h1
    simp only [smul_sub, smul_smul, ← sq, Matrix.mul_smul] at h1X
    rw [← Matrix.mul_smul, h2, ← Matrix.mul_assoc, ← Matrix.map_mul] at h1X
    calc sqCharMat (A * B) * G
        = (Polynomial.X ^ 2 : Polynomial ℤ) • G - (A * B).map Polynomial.C * G := by
          ext i j
          simp [sqCharMat, Matrix.sub_mul, Matrix.scalar_apply, Matrix.diagonal_mul]
      _ = (Polynomial.X * (bipMat A B).charpoly) • 1 := h1X
  have h4 := congrArg (fun M => (sqCharMat (A * B)).adjugate * M) h3
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, bipMat_charpoly hmn A B] at h4
  have hentry := congrArg (fun M => M a b) h4
  simp only [Matrix.smul_apply, smul_eq_mul, G, Matrix.of_apply] at hentry
  apply mul_left_cancel₀ (sqCharMat_det_ne_zero (A * B))
  rw [hentry, pow_succ']
  ring



/-- Determinant of X^2 * I - N * J_{m,m} is X^(2*(m-1)) * (X^2 - m*N). -/
lemma sqCharMat_allOnes_det {m N : ℕ} (hm : 0 < m) :
    (sqCharMat (Matrix.of (fun (_ _ : Fin m) => (N : ℤ)))).det =
      Polynomial.X ^ (2 * (m - 1)) * (Polynomial.X ^ 2 - Polynomial.C ((m : ℤ) * (N : ℤ))) := by
  let A := sqCharMat (Matrix.of (fun (_ _ : Fin m) => (N : ℤ)))
  let i0 : Fin m := ⟨0, hm⟩
  let U : Matrix (Fin m) (Fin m) (Polynomial ℤ) :=
    Matrix.of fun i j => if i = j then 1 else if j = i0 then 1 else 0
  let L : Matrix (Fin m) (Fin m) (Polynomial ℤ) :=
    Matrix.of fun i j => if i = j then 1 else if j = i0 then -1 else 0
  have hUdet : U.det = 1 := by
    have htri : Matrix.BlockTriangular U OrderDual.toDual := by
      intro i j hij
      have hlt : i.val < j.val := hij
      simp only [U, Matrix.of_apply]
      have hne : i ≠ j := ne_of_lt hlt
      have hj0 : j ≠ i0 := by intro h; rw [h] at hlt; exact Nat.not_lt_zero _ hlt
      simp [hne, hj0]
    rw [Matrix.det_of_lowerTriangular U htri]
    simp [U]
  have hLdet : L.det = 1 := by
    have htri : Matrix.BlockTriangular L OrderDual.toDual := by
      intro i j hij
      have hlt : i.val < j.val := hij
      simp only [L, Matrix.of_apply]
      have hne : i ≠ j := ne_of_lt hlt
      have hj0 : j ≠ i0 := by intro h; rw [h] at hlt; exact Nat.not_lt_zero _ hlt
      simp [hne, hj0]
    rw [Matrix.det_of_lowerTriangular L htri]
    simp [L]
  have hAU : ∀ i j : Fin m, (A * U) i j =
      if j = i0 then Polynomial.X ^ 2 - Polynomial.C ((m : ℤ) * (N : ℤ))
      else A i j := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hj : j = i0
    · subst hj
      have hU1 : ∀ x : Fin m, U x i0 = 1 := fun x => by
        simp only [U, Matrix.of_apply]; split_ifs <;> rfl
      simp only [hU1, mul_one, ite_true]
      have hsum : ∑ x : Fin m, A i x = Polynomial.X ^ 2 - ∑ _x : Fin m, Polynomial.C (N : ℤ) := by
        have : ∀ x : Fin m, A i x = (if i = x then Polynomial.X ^ 2 else 0) - Polynomial.C (N : ℤ) := by
          intro x; simp [A, sqCharMat, Matrix.scalar_apply, Matrix.diagonal_apply]
        simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hsum]
      simp [Finset.sum_const, nsmul_eq_mul]
    · rw [Finset.sum_eq_single j]
      · simp [U, hj]
      · intro x _ hxj; simp [U, hxj, hj]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hLAU : ∀ i j : Fin m, (L * (A * U)) i j =
      if i = i0 then (if j = i0 then Polynomial.X ^ 2 - Polynomial.C ((m : ℤ) * (N : ℤ)) else -Polynomial.C (N : ℤ))
      else if i = j then Polynomial.X ^ 2 else 0 := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hi : i = i0
    · subst hi
      rw [Finset.sum_eq_single i0]
      · simp only [L, Matrix.of_apply, ite_true, one_mul, hAU]
        by_cases hj : j = i0
        · simp [hj]
        · simp [hj, A, sqCharMat, Matrix.scalar_apply, Matrix.diagonal_apply, Ne.symm hj]
      · intro x _ hx; simp [L, hx, hx.symm]
      · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    · have hLrow : ∀ x : Fin m, L i x = if x = i then 1 else if x = i0 then -1 else 0 := by
        intro x; simp only [L, Matrix.of_apply]; by_cases h1 : i = x
        · subst h1; simp
        · simp [h1, Ne.symm h1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hmem0 : i0 ∈ (Finset.univ : Finset (Fin m)).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i0⟩
      rw [← Finset.add_sum_erase _ _ hmem0]
      have hrest : ∑ x ∈ ((Finset.univ : Finset (Fin m)).erase i).erase i0, L i x * (A * U) x j = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hx0 : x ≠ i0 := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        rw [hLrow x, if_neg hxi, if_neg hx0, zero_mul]
      rw [hrest, add_zero, hLrow i, if_pos rfl, one_mul, hLrow i0, if_neg (Ne.symm hi), if_pos rfl,
        neg_one_mul, hAU i j, hAU i0 j]
      by_cases hj : j = i0
      · subst hj; simp [hi]
      · simp only [hj, ite_false, hi]
        by_cases hij : i = j
        · subst hij; simp [A, sqCharMat, Matrix.scalar_apply, Matrix.diagonal_apply, Ne.symm hi]
        · simp [A, sqCharMat, Matrix.scalar_apply, Matrix.diagonal_apply, hij, Ne.symm hj]
  have htri : Matrix.BlockTriangular (L * (A * U)) id := by
    intro i j hij
    have hji : j < i := hij
    have hi0 : i ≠ i0 := by
      intro h; rw [h] at hji; exact Nat.not_lt_zero _ hji
    have hij' : i ≠ j := ne_of_gt hji
    rw [hLAU i j, if_neg hi0, if_neg hij']
  have hdet := Matrix.det_of_upperTriangular htri
  rw [Matrix.det_mul, Matrix.det_mul, hLdet, hUdet, one_mul, mul_one] at hdet
  rw [hdet, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  rw [hLAU i0 i0, if_pos rfl, if_pos rfl]
  have hprod : ∏ i ∈ Finset.univ.erase i0, (L * (A * U)) i i = Polynomial.X ^ (2 * (m - 1)) := by
    have heq : ∀ i ∈ Finset.univ.erase i0, (L * (A * U)) i i = Polynomial.X ^ 2 := by
      intro i hi; rw [hLAU i i, if_neg (Finset.mem_erase.mp hi).1, if_pos rfl]
    rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [hprod, mul_comm]

/-- Companion matrix C_a of size m x m with last row c : Fin m -> Z. -/
def compMat {m : ℕ} (c : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j =>
    if i.val + 1 < m then (if i.val + 1 = j.val then 1 else 0)
    else c j

noncomputable def compDpol {m : ℕ} (c : Fin m → ℤ) : Polynomial ℤ :=
  Polynomial.X ^ (2 * m) - ∑ j : Fin m, Polynomial.C (4 ^ (m - j.val) * c j) * Polynomial.X ^ (2 * j.val)

lemma compDpol_monic {m : ℕ} (c : Fin m → ℤ) : (compDpol c).Monic := by
  unfold compDpol
  apply Polynomial.monic_X_pow_sub
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro d hd
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

lemma compDpol_natDegree_le {m : ℕ} (c : Fin m → ℤ) : (compDpol c).natDegree ≤ 2 * m := by
  unfold compDpol
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
  omega

lemma compDpol_coeff_even {m : ℕ} (c : Fin m → ℤ) (j : Fin m) :
    (compDpol c).coeff (2 * j.val) = -(4 ^ (m - j.val) * c j) := by
  unfold compDpol
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (by omega), zero_sub,
    Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
  · intro x _ hxj
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : 2 * j.val ≠ 2 * x.val := fun h => hxj (Fin.ext (by omega))
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

lemma compDpol_coeff_bound {m g : ℕ} (c : Fin m → ℤ) (hc : ∀ j, |c j| ≤ g) (d : ℕ) :
    |(compDpol c).coeff d| ≤ 4 ^ m * (g : ℤ) + 1 := by
  unfold compDpol
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  by_cases hd : d = 2 * m
  · subst hd
    rw [if_pos rfl]
    have h0 : ∑ j : Fin m, (Polynomial.C (4 ^ (m - j.val) * c j) * Polynomial.X ^ (2 * j.val)).coeff (2 * m) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : 2 * m ≠ 2 * j.val := by omega
      simp [hne]
    rw [h0, sub_zero, abs_one]
    have : (0 : ℤ) ≤ 4 ^ m * (g : ℤ) := by positivity
    omega
  · rw [if_neg hd, zero_sub, abs_neg]
    by_cases heven : ∃ j : Fin m, d = 2 * j.val
    · rcases heven with ⟨j, rfl⟩
      rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one, abs_mul]
        have h4 : |(4 : ℤ) ^ (m - j.val)| = (4 : ℤ) ^ (m - j.val) := abs_of_nonneg (by positivity)
        rw [h4]
        have hpow : (4 : ℤ) ^ (m - j.val) ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        have hcj := hc j
        have hmul : (4 : ℤ) ^ (m - j.val) * |c j| ≤ 4 ^ m * (g : ℤ) :=
          mul_le_mul hpow hcj (abs_nonneg _) (by positivity)
        omega
      · intro x _ hxj
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : 2 * j.val ≠ 2 * x.val := fun h => hxj (Fin.ext (by omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    · have h0 : ∑ j : Fin m, (Polynomial.C (4 ^ (m - j.val) * c j) * Polynomial.X ^ (2 * j.val)).coeff d = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : d ≠ 2 * j.val := fun h => heven ⟨j, h⟩
        simp [hne]
      rw [h0, abs_zero]
      positivity

/-- Determinant and (0, m-1) adjugate of sqCharMat (4 • compMat c). -/
lemma sqCharMat_compMat_det_adj {m : ℕ} (hm : 0 < m) (c : Fin m → ℤ) :
    (sqCharMat ((4 : ℤ) • compMat c)).det = compDpol c ∧
    (sqCharMat ((4 : ℤ) • compMat c)).adjugate ⟨0, hm⟩ ⟨m - 1, by omega⟩ =
      Polynomial.C ((4 : ℤ) ^ (m - 1)) := by
  let M := sqCharMat ((4 : ℤ) • compMat c)
  let im : Fin m := ⟨m - 1, by omega⟩
  let w : Fin m → Polynomial ℤ := fun j =>
    Polynomial.C ((4 : ℤ) ^ (m - 1 - j.val)) * Polynomial.X ^ (2 * j.val)
  have hMw : M.mulVec w = fun i => if i = im then compDpol c else 0 := by
    funext i
    rw [Matrix.mulVec, dotProduct]
    by_cases hi : i = im
    · subst hi
      rw [if_pos rfl]
      have hrow : ∀ j : Fin m, M im j =
          (if j = im then Polynomial.X ^ 2 else 0) - Polynomial.C (4 * c j) := by
        intro j
        simp only [M, sqCharMat, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, compMat, Matrix.of_apply, im]
        have hnot : ¬ (m - 1 + 1 < m) := by omega
        rw [if_neg hnot]
        by_cases hj : j = ⟨m - 1, by omega⟩
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      simp_rw [hrow, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin m, (if j = im then Polynomial.X ^ 2 else 0) * w j =
          Polynomial.X ^ (2 * m) := by
        rw [Finset.sum_eq_single im]
        · simp only [ite_true, w, im, Nat.sub_self, pow_zero, map_one, one_mul, ← pow_add]
          congr 1; omega
        · intro j _ hj; simp [hj]
        · intro hmem; exact absurd (Finset.mem_univ im) hmem
      have h2 : ∑ j : Fin m, Polynomial.C (4 * c j) * w j =
          ∑ j : Fin m, Polynomial.C (4 ^ (m - j.val) * c j) * Polynomial.X ^ (2 * j.val) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [w, ← mul_assoc, ← Polynomial.C_mul]
        congr 2
        have hexp : m - j.val = (m - 1 - j.val) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [h1, h2]
      rfl
    · rw [if_neg hi]
      have hilt : i.val + 1 < m := by
        have := i.isLt
        have hne : i.val ≠ m - 1 := fun h => hi (Fin.ext h)
        omega
      let i1 : Fin m := ⟨i.val + 1, hilt⟩
      have hne1 : i ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i1] at this; omega
      have hrow : ∀ j : Fin m, M i j =
          if j = i then Polynomial.X ^ 2
          else if j = i1 then -Polynomial.C 4
          else 0 := by
        intro j
        simp only [M, sqCharMat, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, compMat, Matrix.of_apply, hilt,
          ite_true]
        by_cases hji : j = i
        · subst hji
          have hne' : j.val + 1 ≠ j.val := by omega
          simp [hne']
        · by_cases hji1 : j = i1
          · subst hji1; rw [if_neg (Ne.symm hji)]; simp [i1, hji]
          · have hne' : i.val + 1 ≠ j.val := fun h => hji1 (Fin.ext h.symm)
            simp [Ne.symm hji, hji, hji1, hne']
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hmem1 : i1 ∈ (Finset.univ : Finset (Fin m)).erase i :=
        Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_univ i1⟩
      rw [← Finset.add_sum_erase _ _ hmem1]
      have hrest : ∑ x ∈ ((Finset.univ : Finset (Fin m)).erase i).erase i1, M i x * w x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        rw [hrow x, if_neg hxi, if_neg hx1, zero_mul]
      rw [hrest, add_zero, hrow i, if_pos rfl, hrow i1, if_neg hne1.symm, if_pos rfl]
      simp only [w, i1]
      have hexp : m - 1 - i.val = (m - 1 - (i.val + 1)) + 1 := by omega
      have hexp2 : 2 * (i.val + 1) = 2 + 2 * i.val := by omega
      rw [hexp, pow_succ, hexp2, pow_add]
      simp only [map_mul]
      ring
  let W : Matrix (Fin m) (Fin m) (Polynomial ℤ) :=
    Matrix.of fun i j => if j = im then w i else if i = j then 1 else 0
  have hWdet : W.det = Polynomial.X ^ (2 * (m - 1)) := by
    have htri : Matrix.BlockTriangular W id := by
      intro i j hij
      have hji : j < i := hij
      have hjne : j ≠ im := by
        intro h
        have hval : j.val < i.val := hji
        rw [h] at hval; have := i.isLt; dsimp only [im] at hval; omega
      have hij' : i ≠ j := ne_of_gt hji
      simp [W, hjne, hij']
    rw [Matrix.det_of_upperTriangular htri]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ im)]
    have h1 : W im im = Polynomial.X ^ (2 * (m - 1)) := by simp [W, w, im]
    have h2 : ∏ i ∈ Finset.univ.erase im, W i i = 1 := by
      apply Finset.prod_eq_one
      intro i hi; simp [W, (Finset.mem_erase.mp hi).1]
    rw [h1, h2, mul_one]
  have hMW : ∀ i j : Fin m, (M * W) i j =
      if j = im then (if i = im then compDpol c else 0)
      else M i j := by
    intro i j
    by_cases hj : j = im
    · subst hj
      have hcol : (M * W) i im = (M.mulVec w) i := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro x _; simp [W]
      rw [hcol, hMw, if_pos rfl]
    · rw [if_neg hj, Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [W, hj]
      · intro x _ hxj; simp [W, hj, hxj]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hMWdet : (M * W).det = Polynomial.X ^ (2 * (m - 1)) * compDpol c := by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simp only [map_one, Units.val_one, one_smul, Equiv.Perm.coe_one, id_eq]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ im)]
      rw [hMW im im, if_pos rfl, if_pos rfl]
      have hprod : ∏ i ∈ Finset.univ.erase im, (M * W) i i = Polynomial.X ^ (2 * (m - 1)) := by
        have heq : ∀ i ∈ Finset.univ.erase im, (M * W) i i = Polynomial.X ^ 2 := by
          intro i hi
          have hne : i ≠ im := (Finset.mem_erase.mp hi).1
          rw [hMW i i, if_neg hne]
          have hilt : i.val + 1 < m := by
            have := i.isLt; have : i.val ≠ m - 1 := fun h => hne (Fin.ext h); omega
          have hne1 : i.val + 1 ≠ i.val := by omega
          simp [M, sqCharMat, compMat, hilt, hne1]
        rw [Finset.prod_congr rfl heq, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ im), Finset.card_univ, Fintype.card_fin,
          ← pow_mul]
      rw [hprod, mul_comm]
    · intro σ _ hσ
      by_cases hσim : σ im = im
      · -- Since σ ≠ 1 and σ im = im, there is j ≠ im with (σ j).val > j.val
        have hgt : ∃ j : Fin m, j ≠ im ∧ j.val < (σ j).val := by
          by_contra hall
          push_neg at hall
          have hle : ∀ j : Fin m, (σ j).val ≤ j.val := by
            intro j
            by_cases hj : j = im
            · subst hj; rw [hσim]
            · exact hall j hj
          have hsum : ∑ j : Fin m, (σ j).val = ∑ j : Fin m, j.val :=
            Equiv.sum_comp σ (fun j : Fin m => j.val)
          have heq_all : ∀ j ∈ (Finset.univ : Finset (Fin m)), (σ j).val = j.val :=
            (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum
          apply hσ
          ext j
          exact heq_all j (Finset.mem_univ j)
        rcases hgt with ⟨j, hjne, hlt⟩
        have hσne : σ j ≠ im := fun h => hjne (σ.injective (h.trans hσim.symm))
        have hzero : (M * W) (σ j) j = 0 := by
          rw [hMW (σ j) j, if_neg hjne]
          have hilt : (σ j).val + 1 < m := by
            have := (σ j).isLt; have : (σ j).val ≠ m - 1 := fun h => hσne (Fin.ext h); omega
          have hne1 : σ j ≠ j := ne_of_gt hlt
          have hne2 : (σ j).val + 1 ≠ j.val := by omega
          simp [M, sqCharMat, compMat, hilt, hne1, hne2]
        have hp0 : ∏ i : Fin m, (M * W) (σ i) i = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hzero
        rw [hp0, smul_zero]
      · have hzero : (M * W) (σ im) im = 0 := by rw [hMW (σ im) im, if_pos rfl, if_neg hσim]
        have hp0 : ∏ i : Fin m, (M * W) (σ i) i = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ im) hzero
        rw [hp0, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ 1) hmem
  have hdet : M.det = compDpol c := by
    rw [Matrix.det_mul, hWdet] at hMWdet
    apply mul_right_cancel₀ (pow_ne_zero (2 * (m - 1)) Polynomial.X_ne_zero)
    linear_combination hMWdet
  refine ⟨hdet, ?_⟩
  have hadj := congrArg M.adjugate.mulVec hMw
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, hdet] at hadj
  have h0 := congrFun hadj ⟨0, hm⟩
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h0
  rw [Finset.sum_eq_single im] at h0
  · simp only [ite_true] at h0
    apply mul_left_cancel₀ (compDpol_monic c).ne_zero
    rw [mul_comm (compDpol c) (M.adjugate ⟨0, hm⟩ im), ← h0]
    simp [w]
  · intro x _ hx; simp [hx]
  · intro hmem; exact absurd (Finset.mem_univ im) hmem

/-- Coprimality of compDpol c with X^2 - C over Q[X] when C is large enough. -/
lemma compDpol_isCoprime_X_sq_sub {m g : ℕ} (c : Fin m → ℤ) (C : ℤ)
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ g) (hC : 4 * (g : ℤ) + 8 ≤ C) :
    IsCoprime ((compDpol c).map (Int.castRingHom ℚ))
      (Polynomial.X ^ 2 - Polynomial.C (C : ℚ)) := by
  let f : Polynomial ℚ :=
    Polynomial.X ^ m - ∑ j : Fin m, Polynomial.C ((4 : ℚ) ^ (m - j.val) * (c j : ℚ)) * Polynomial.X ^ j.val
  have hcomp : (compDpol c).map (Int.castRingHom ℚ) = f.comp (Polynomial.X ^ 2) := by
    simp only [compDpol, f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sum_comp, Polynomial.mul_comp,
      Polynomial.C_comp, ← pow_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm 2 j.val]
  -- f(X^2) - f(C) is divisible by X^2 - C
  have hdiv : (Polynomial.X ^ 2 - Polynomial.C (C : ℚ)) ∣
      (f.comp (Polynomial.X ^ 2) - Polynomial.C (f.eval (C : ℚ))) := by
    have h1 := Polynomial.dvd_iff_isRoot.mpr (show (f - Polynomial.C (f.eval (C : ℚ))).IsRoot (C : ℚ) by
      simp [Polynomial.IsRoot])
    rcases h1 with ⟨q, hq⟩
    refine ⟨q.comp (Polynomial.X ^ 2), ?_⟩
    have hq2 := congrArg (fun p : Polynomial ℚ => p.comp (Polynomial.X ^ 2)) hq
    simpa [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp] using hq2
  -- Show f.eval C > 0
  have hpos : (0 : ℚ) < f.eval (C : ℚ) := by
    have hC4 : (4 : ℚ) < C := by exact_mod_cast (show (4 : ℤ) < C by omega)
    have hCpos : (0 : ℚ) < C := by linarith
    have hsum : ∑ j : Fin m, (4 : ℚ) ^ (m - j.val) * (c j : ℚ) * (C : ℚ) ^ j.val ≤
        (g : ℚ) * ∑ j ∈ Finset.range m, (4 : ℚ) ^ (m - j) * (C : ℚ) ^ j := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_le_sum
      intro j _
      have hcj : (c j : ℚ) ≤ g := by exact_mod_cast (hc j).2
      have hnn : (0 : ℚ) ≤ (4 : ℚ) ^ (m - j.val) * (C : ℚ) ^ j.val := by positivity
      nlinarith
    have hgeom : (C - 4 : ℚ) * ∑ j ∈ Finset.range m, (4 : ℚ) ^ (m - j) * (C : ℚ) ^ j ≤
        4 * (C : ℚ) ^ m := by
      have hid : ∀ n : ℕ, (C - 4 : ℚ) * ∑ j ∈ Finset.range n, (4 : ℚ) ^ (n - j) * (C : ℚ) ^ j =
          4 * ((C : ℚ) ^ n - (4 : ℚ) ^ n) := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have hshift : ∑ j ∈ Finset.range k, (4 : ℚ) ^ (k + 1 - j) * (C : ℚ) ^ j =
              4 * ∑ j ∈ Finset.range k, (4 : ℚ) ^ (k - j) * (C : ℚ) ^ j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            have hjk : j < k := Finset.mem_range.mp hj
            have hexp : k + 1 - j = (k - j) + 1 := by omega
            rw [hexp, pow_succ]; ring
          rw [mul_add, hshift, show (C - 4 : ℚ) * (4 * ∑ j ∈ Finset.range k, (4 : ℚ) ^ (k - j) * (C : ℚ) ^ j) =
            4 * ((C - 4 : ℚ) * ∑ j ∈ Finset.range k, (4 : ℚ) ^ (k - j) * (C : ℚ) ^ j) by ring, ih]
          simp only [Nat.add_sub_cancel_left, pow_one, pow_succ]
          ring
      rw [hid m]
      have h4pos : (0 : ℚ) ≤ (4 : ℚ) ^ m := by positivity
      linarith
    have hval : f.eval (C : ℚ) =
        (C : ℚ) ^ m - ∑ j : Fin m, (4 : ℚ) ^ (m - j.val) * (c j : ℚ) * (C : ℚ) ^ j.val := by
      simp [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hval]
    have h4g : 4 * (g : ℚ) < (C - 4 : ℚ) := by exact_mod_cast (show 4 * (g : ℤ) < C - 4 by omega)
    have hC4pos : (0 : ℚ) < C - 4 := by linarith
    have hCmpos : (0 : ℚ) < (C : ℚ) ^ m := pow_pos hCpos m
    have hsum_le : (C - 4 : ℚ) * ∑ j : Fin m, (4 : ℚ) ^ (m - j.val) * (c j : ℚ) * (C : ℚ) ^ j.val ≤
        4 * (g : ℚ) * (C : ℚ) ^ m := by
      calc (C - 4 : ℚ) * ∑ j : Fin m, (4 : ℚ) ^ (m - j.val) * (c j : ℚ) * (C : ℚ) ^ j.val
          ≤ (C - 4 : ℚ) * ((g : ℚ) * ∑ j ∈ Finset.range m, (4 : ℚ) ^ (m - j) * (C : ℚ) ^ j) := by
            gcongr
        _ = (g : ℚ) * ((C - 4 : ℚ) * ∑ j ∈ Finset.range m, (4 : ℚ) ^ (m - j) * (C : ℚ) ^ j) := by ring
        _ ≤ (g : ℚ) * (4 * (C : ℚ) ^ m) := by gcongr
        _ = 4 * (g : ℚ) * (C : ℚ) ^ m := by ring
    nlinarith
  rcases hdiv with ⟨q, hq⟩
  rw [hcomp]
  refine ⟨Polynomial.C (f.eval (C : ℚ))⁻¹, -(Polynomial.C (f.eval (C : ℚ))⁻¹ * q), ?_⟩
  have hinv : Polynomial.C (f.eval (C : ℚ))⁻¹ * Polynomial.C (f.eval (C : ℚ)) = 1 := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hpos.ne', map_one]
  linear_combination Polynomial.C (f.eval (C : ℚ))⁻¹ * hq + hinv

theorem main : OMA.R_mo_347272_R1_H1_R1_H2_R2.H1 := by
  filter_upwards [eventually_ge_atTop 10000] with r hr
  let m : ℕ := r / 50
  let g : ℕ := r / 200
  have hm : 200 ≤ m := by dsimp only [m]; omega
  have hg : 50 ≤ g := by dsimp only [g]; omega
  have hmpos : 0 < m := by omega
  obtain ⟨p, hp, hgp, hp2g⟩ := Nat.exists_prime_lt_and_le_two_mul g (by omega)
  let K : ℕ := g ^ m
  have hKpos : 0 < K := pow_pos (by omega) m
  let eK : Fin K ≃ (Fin m → Fin g) :=
    (Fintype.equivFinOfCardEq (by simp [K])).symm
  let cfun : Fin K → Fin m → ℤ := fun α j => ((eK α j).val + 1 : ℤ)
  let kcol : ℕ := m - 1 + g
  let Na : ℕ := kcol * 4
  have hmNa : m ≤ Na := by dsimp only [Na, kcol]; omega
  let e4 : Fin kcol × Fin 4 ≃ Fin Na := finProdFinEquiv
  let buildA : Fin K → Matrix (Fin m) (Fin kcol) ℤ := fun _ =>
    Matrix.of fun i u =>
      if i.val + 1 < m then (if u.val = i.val then 1 else 0)
      else if m - 1 ≤ u.val then 1 else 0
  let buildB : Fin K → Matrix (Fin kcol) (Fin m) ℤ := fun α =>
    Matrix.of fun u j =>
      if u.val < m - 1 then (if u.val + 1 = j.val then 1 else 0)
      else if u.val - (m - 1) < (eK α j).val + 1 then 1 else 0
  have hAB : ∀ α, buildA α * buildB α = compMat (cfun α) := by
    intro α
    ext i j
    rw [Matrix.mul_apply]
    simp only [compMat, Matrix.of_apply]
    by_cases hilt : i.val + 1 < m
    · rw [if_pos hilt]
      let ui : Fin kcol := ⟨i.val, by dsimp only [kcol]; omega⟩
      rw [Finset.sum_eq_single ui]
      · simp [buildA, buildB, ui, hilt, show i.val < m - 1 by omega]
      · intro u _ hui
        have hne : u.val ≠ i.val := fun h => hui (Fin.ext h)
        simp [buildA, hilt, hne]
      · intro hmem; exact absurd (Finset.mem_univ ui) hmem
    · rw [if_neg hilt]
      have hcard : ∑ u : Fin kcol, buildA α i u * buildB α u j =
          ((Finset.univ.filter (fun u : Fin kcol =>
            m - 1 ≤ u.val ∧ u.val - (m - 1) < (eK α j).val + 1)).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro u _
        simp only [buildA, buildB, Matrix.of_apply, hilt, ite_false]
        by_cases hu : m - 1 ≤ u.val
        · have hnot : ¬ (u.val < m - 1) := by omega
          rw [if_pos hu, if_neg hnot, one_mul]
          simp only [hu, true_and]
          split_ifs <;> simp
        · rw [if_neg hu, zero_mul]
          simp [hu]
      rw [hcard]
      have hbij : (Finset.univ.filter (fun u : Fin kcol =>
          m - 1 ≤ u.val ∧ u.val - (m - 1) < (eK α j).val + 1)).card = (eK α j).val + 1 := by
        trans (Finset.range ((eK α j).val + 1)).card
        · refine Finset.card_bij (fun (u : Fin kcol) _ => u.val - (m - 1)) ?_ ?_ ?_
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact Finset.mem_range.mpr hu.2
          · intro u1 hu1 u2 hu2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
            exact Fin.ext (by omega)
          · intro t ht
            have htlt : t < (eK α j).val + 1 := Finset.mem_range.mp ht
            have htbound : m - 1 + t < kcol := by
              have := (eK α j).isLt; dsimp only [kcol]; omega
            refine ⟨⟨m - 1 + t, htbound⟩, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
        · exact Finset.card_range _
      rw [hbij]
      simp [cfun]
  let At : Fin K → Matrix (Fin m) (Fin Na) ℤ := fun α =>
    (inflateA (buildA α)).reindex (Equiv.refl (Fin m)) e4
  let Bt : Fin K → Matrix (Fin Na) (Fin m) ℤ := fun α =>
    (inflateB (buildB α)).reindex e4 (Equiv.refl (Fin m))
  have hAtBt : ∀ α, At α * Bt α = (4 : ℤ) • compMat (cfun α) := by
    intro α
    have hmul : At α * Bt α = inflateA (buildA α) * inflateB (buildB α) := by
      ext i j
      simp only [At, Bt, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.coe_refl, id_eq]
      exact e4.symm.sum_comp (fun x => inflateA (buildA α) i x * inflateB (buildB α) x j)
    rw [hmul, inflateA_mul_inflateB, hAB α]
    · intro i u; simp only [buildA, Matrix.of_apply]; split_ifs <;> simp
    · intro u j; simp only [buildB, Matrix.of_apply]; split_ifs <;> simp
  let S : Fin K → Matrix (Fin m ⊕ Fin Na) (Fin m ⊕ Fin Na) ℤ := fun α => bipMat (At α) (Bt α)
  have hSvals : ∀ α i j, S α i j = -1 ∨ S α i j = 0 ∨ S α i j = 1 := by
    intro α i j
    rcases i with i | i <;> rcases j with j | j
    · simp [S, bipMat]
    · rcases inflateAVal_pm1 (buildA α i (e4.symm j).1) (e4.symm j).2 with h | h <;>
        simp [S, bipMat, At, inflateA, h]
    · rcases inflateBVal_pm1 (buildB α (e4.symm i).1 j) (e4.symm i).2 with h | h <;>
        simp [S, bipMat, Bt, inflateB, h]
    · simp [S, bipMat]
  have habsS : ∀ α, absPart (S α) =
      bipMat (Matrix.of fun (_ : Fin m) (_ : Fin Na) => (1 : ℤ))
             (Matrix.of fun (_ : Fin Na) (_ : Fin m) => (1 : ℤ)) := by
    intro α
    ext (i | i) (j | j)
    · simp [absPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H1.posPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H1.negPart, S, bipMat]
    · have hval := inflateAVal_pm1 (buildA α i (e4.symm j).1) (e4.symm j).2
      rcases hval with h | h <;>
        simp [absPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H1.posPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H1.negPart,
          S, bipMat, At, inflateA, h]
    · have hval := inflateBVal_pm1 (buildB α (e4.symm i).1 j) (e4.symm i).2
      rcases hval with h | h <;>
        simp [absPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H1.posPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H1.negPart,
          S, bipMat, Bt, inflateB, h]
    · simp [absPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H1.posPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H1.negPart, S, bipMat]
  have habsChar : ∀ α, (absPart (S α)).charpoly =
      Polynomial.X ^ (Na + m - 2) * (Polynomial.X ^ 2 - Polynomial.C ((m : ℤ) * (Na : ℤ))) := by
    intro α
    rw [habsS α, bipMat_charpoly hmNa]
    have hJJ : Matrix.of (fun (_ : Fin m) (_ : Fin Na) => (1 : ℤ)) *
        Matrix.of (fun (_ : Fin Na) (_ : Fin m) => (1 : ℤ)) =
        Matrix.of (fun (_ _ : Fin m) => (Na : ℤ)) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hJJ, sqCharMat_allOnes_det hmpos, ← mul_assoc, ← pow_add]
    congr 2; omega
  let r1 : ℕ := (m + Na) + (m + Na)
  have hr1 : r1 ≤ r / 3 := by dsimp only [r1, Na, kcol, m, g]; omega
  let eR1 : (Fin m ⊕ Fin Na) ⊕ (Fin m ⊕ Fin Na) ≃ Fin r1 :=
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
  let M : Fin K → Matrix (Fin r1) (Fin r1) ℤ := fun α => (twoLift (S α)).reindex eR1 eR1
  let a : Fin r1 := eR1 (Sum.inl (Sum.inl ⟨0, hmpos⟩))
  let b : Fin r1 := eR1 (Sum.inl (Sum.inl ⟨m - 1, by omega⟩))
  let Dpol : Fin K → Polynomial ℤ := fun α => compDpol (cfun α)
  let M0 : Fin K → Polynomial ℤ := fun α =>
    Polynomial.X ^ (2 * Na - 2) * (Polynomial.X ^ 2 - Polynomial.C ((m : ℤ) * (Na : ℤ)))
  have hMchar : ∀ α, (M α).charpoly = M0 α * Dpol α := by
    intro α
    dsimp only [M, M0, Dpol]
    rw [Matrix.charpoly_reindex, twoLift_charpoly (S α) (hSvals α), habsChar α,
      bipMat_charpoly hmNa, hAtBt α, (sqCharMat_compMat_det_adj hmpos (cfun α)).1]
    have hexp : Na + m - 2 + (Na - m) = 2 * Na - 2 := by omega
    calc Polynomial.X ^ (Na + m - 2) * (Polynomial.X ^ 2 - Polynomial.C ((m : ℤ) * (Na : ℤ))) *
            (Polynomial.X ^ (Na - m) * compDpol (cfun α))
        = Polynomial.X ^ (Na + m - 2 + (Na - m)) *
            (Polynomial.X ^ 2 - Polynomial.C ((m : ℤ) * (Na : ℤ))) * compDpol (cfun α) := by
          rw [pow_add]; ring
      _ = Polynomial.X ^ (2 * Na - 2) *
            (Polynomial.X ^ 2 - Polynomial.C ((m : ℤ) * (Na : ℤ))) * compDpol (cfun α) := by
          rw [hexp]
  have hDeval0 : ∀ α, (Dpol α).eval 0 ≠ 0 := by
    intro α
    have h0 := compDpol_coeff_even (cfun α) ⟨0, hmpos⟩
    simp only [mul_zero, Nat.sub_zero] at h0
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    change (compDpol (cfun α)).coeff 0 ≠ 0
    rw [h0]
    have hcpos : (1 : ℤ) ≤ cfun α ⟨0, hmpos⟩ := by simp [cfun]
    have h4pos : (0 : ℤ) < 4 ^ m := by positivity
    nlinarith
  have hXcopD : ∀ α, IsCoprime (Polynomial.X : Polynomial ℚ) ((Dpol α).map (Int.castRingHom ℚ)) := by
    intro α
    let q := (Dpol α).map (Int.castRingHom ℚ)
    have h0 : q.coeff 0 ≠ 0 := by
      dsimp only [q]
      rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero]
      exact Int.cast_ne_zero.mpr (hDeval0 α)
    refine ⟨-(Polynomial.C (q.coeff 0)⁻¹ * q.divX), Polynomial.C (q.coeff 0)⁻¹, ?_⟩
    have hdiv := Polynomial.X_mul_divX_add q
    have hinv : Polynomial.C (q.coeff 0)⁻¹ * Polynomial.C (q.coeff 0) = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ h0, map_one]
    linear_combination -Polynomial.C (q.coeff 0)⁻¹ * hdiv + hinv
  have hDcopC : ∀ α (C : ℤ), (r : ℤ) ≤ C →
      IsCoprime ((Dpol α).map (Int.castRingHom ℚ))
        (Polynomial.X ^ 2 - Polynomial.C (C : ℚ)) := by
    intro α C hCr
    apply compDpol_isCoprime_X_sq_sub (g := g)
    · intro j
      have hj := (eK α j).isLt
      simp only [cfun]; omega
    · dsimp only [g]; omega
  have hM0cop : ∀ α, IsCoprime ((M0 α).map (Int.castRingHom ℚ))
      ((Dpol α).map (Int.castRingHom ℚ)) := by
    intro α
    have hmap : (M0 α).map (Int.castRingHom ℚ) =
        Polynomial.X ^ (2 * Na - 2) * (Polynomial.X ^ 2 - Polynomial.C ((((m : ℤ) * (Na : ℤ)) : ℤ) : ℚ)) := by
      simp [M0, Int.cast_mul]
    rw [hmap]
    have hmNa_ge : (r : ℤ) ≤ (m : ℤ) * (Na : ℤ) := by
      have h1 : (200 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have h2 : (r / 20 : ℤ) ≤ (Na : ℤ) := by dsimp only [Na, kcol, m, g]; omega
      have h3 : (r : ℤ) ≤ 20 * (r / 20 : ℤ) + 20 := by omega
      nlinarith
    exact IsCoprime.mul_left (hXcopD α).pow_left (hDcopC α _ hmNa_ge).symm
  have hR1cop : ∀ α, IsCoprime (((M α).charmatrix.adjugate a b).map (Int.castRingHom ℚ))
      ((Dpol α).map (Int.castRingHom ℚ)) := by
    intro α
    have hre : (M α).charmatrix.adjugate a b =
        (twoLift (S α)).charmatrix.adjugate (Sum.inl (Sum.inl ⟨0, hmpos⟩))
          (Sum.inl (Sum.inl ⟨m - 1, by omega⟩)) := by
      dsimp only [M, a, b]
      have hch : ((twoLift (S α)).reindex eR1 eR1).charmatrix =
          (twoLift (S α)).charmatrix.reindex eR1 eR1 := by
        ext x y; by_cases hxy : x = y <;> simp [Matrix.charmatrix_apply, Matrix.reindex_apply, hxy]
      rw [hch, Matrix.adjugate_reindex]
      simp [Matrix.reindex_apply]
    have h2adj := twoLift_adjugate (S α) (hSvals α) (Sum.inl ⟨0, hmpos⟩) (Sum.inl ⟨m - 1, by omega⟩)
    rw [← hre, bipMat_charpoly hmNa, hAtBt α, (sqCharMat_compMat_det_adj hmpos (cfun α)).1,
      bipMat_adjugate hmNa, hAtBt α, (sqCharMat_compMat_det_adj hmpos (cfun α)).2,
      habsChar α] at h2adj
    have hmap2 := congrArg (Polynomial.map (Int.castRingHom ℚ)) h2adj
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_ofNat, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_sub, Int.coe_castRingHom] at hmap2
    -- hmap2: 2 * adj_Q = (X^(Na-m) * D_Q) * adj_abs_Q + (X^(Na+m-2) * (X^2 - m*Na)) * (X^(Na-m+1) * 4^(m-1))
    -- So 2 * adj_Q = term_coprime + mult * D_Q!
    have hcop2 : IsCoprime (Polynomial.C (2 : ℚ) * ((M α).charmatrix.adjugate a b).map (Int.castRingHom ℚ))
        ((Dpol α).map (Int.castRingHom ℚ)) := by
      have heq : Polynomial.C (2 : ℚ) * ((M α).charmatrix.adjugate a b).map (Int.castRingHom ℚ) =
          ((Polynomial.X ^ (Na + m - 2) *
            (Polynomial.X ^ 2 - Polynomial.C ((((m : ℤ) * (Na : ℤ)) : ℤ) : ℚ))) *
            (Polynomial.X ^ (Na - m + 1) * Polynomial.C (((4 : ℤ) ^ (m - 1) : ℤ) : ℚ))) +
          (Polynomial.X ^ (Na - m) * ((absPart (S α)).charmatrix.adjugate
            (Sum.inl ⟨0, hmpos⟩) (Sum.inl ⟨m - 1, by omega⟩)).map (Int.castRingHom ℚ)) *
            (Dpol α).map (Int.castRingHom ℚ) := by
        dsimp only [Dpol]
        rw [Polynomial.C_ofNat]
        linear_combination hmap2
      rw [heq]
      have hmNa_ge : (r : ℤ) ≤ (m : ℤ) * (Na : ℤ) := by
        have h1 : (200 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
        have h2 : (r / 20 : ℤ) ≤ (Na : ℤ) := by dsimp only [Na, kcol, m, g]; omega
        have h3 : (r : ℤ) ≤ 20 * (r / 20 : ℤ) + 20 := by omega
        nlinarith
      have h4u : IsCoprime (Polynomial.C (((4 : ℤ) ^ (m - 1) : ℤ) : ℚ))
          ((Dpol α).map (Int.castRingHom ℚ)) := by
        have hne : ((((4 : ℤ) ^ (m - 1) : ℤ) : ℚ)) ≠ 0 := by positivity
        exact ⟨Polynomial.C ((((4 : ℤ) ^ (m - 1) : ℤ) : ℚ))⁻¹, 0, by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hne, map_one, zero_mul, add_zero]⟩
      have hfirst : IsCoprime
          ((Polynomial.X ^ (Na + m - 2) *
            (Polynomial.X ^ 2 - Polynomial.C ((((m : ℤ) * (Na : ℤ)) : ℤ) : ℚ))) *
            (Polynomial.X ^ (Na - m + 1) * Polynomial.C (((4 : ℤ) ^ (m - 1) : ℤ) : ℚ)))
          ((Dpol α).map (Int.castRingHom ℚ)) :=
        ((hXcopD α).pow_left.mul_left (hDcopC α _ hmNa_ge).symm).mul_left
          ((hXcopD α).pow_left.mul_left h4u)
      rcases hfirst with ⟨u, v, huv⟩
      exact ⟨u, v - u * (Polynomial.X ^ (Na - m) * ((absPart (S α)).charmatrix.adjugate
        (Sum.inl ⟨0, hmpos⟩) (Sum.inl ⟨m - 1, by omega⟩)).map (Int.castRingHom ℚ)),
        by linear_combination huv⟩
    exact hcop2.of_mul_left_right
  refine ⟨r1, p, K, M, a, b, Dpol, M0, hr1, hp, by omega, by omega, le_refl _, hKpos,
    ?_, hMchar, fun α => compDpol_monic (cfun α), ?_, ?_, ?_, hDeval0, hDcopC, hM0cop, hR1cop,
    ?_, ?_, ?_⟩
  · intro α i j
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact twoLift_bits (S α) _ _
  · intro α
    dsimp only [M0]
    exact (Polynomial.monic_X_pow _).mul (Polynomial.monic_X_pow_sub_C _ (by norm_num))
  · intro α
    exact le_trans (compDpol_natDegree_le (cfun α)) (by dsimp only [r1]; omega)
  · intro α
    dsimp only [M0]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.X ^ 2 - Polynomial.C ((m : ℤ) * (Na : ℤ))).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · simp
      · rw [Polynomial.natDegree_C]; exact Nat.zero_le 2
    dsimp only [r1]; omega
  · intro α d
    calc |(Dpol α).coeff d| ≤ 4 ^ m * (g : ℤ) + 1 := by
          apply compDpol_coeff_bound
          intro j; have := (eK α j).isLt; simp only [cfun]; rw [abs_of_nonneg (by omega)]; omega
      _ ≤ (4 * (r : ℤ) + 4) ^ (2 * r) := by
          have h1 : (4 : ℤ) ^ m ≤ (4 * (r : ℤ) + 4) ^ m := pow_le_pow_left₀ (by norm_num) (by omega) m
          have h2 : (g : ℤ) + 1 ≤ 4 * (r : ℤ) + 4 := by dsimp only [g]; omega
          have h3 : (4 : ℤ) ^ m * (g : ℤ) + 1 ≤ (4 * (r : ℤ) + 4) ^ (m + 1) := by
            rw [pow_succ]
            have h4m : (1 : ℤ) ≤ (4 * (r : ℤ) + 4) ^ m := one_le_pow₀ (by omega)
            nlinarith
          exact le_trans h3 (pow_le_pow_right₀ (by omega) (by dsimp only [m]; omega))
  · intro α d
    dsimp only [M0]
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with h1 h2
      · omega
      · simp only [sub_zero, abs_one]; exact one_le_pow₀ (by omega)
      · simp only [zero_sub, abs_neg]
        have hmn : |(m : ℤ) * (Na : ℤ)| = (m : ℤ) * (Na : ℤ) := abs_of_nonneg (by positivity)
        rw [hmn]
        have h1 : (m : ℤ) * (Na : ℤ) ≤ (4 * (r : ℤ) + 4) ^ 2 := by
          have hm1 : (m : ℤ) ≤ 4 * (r : ℤ) + 4 := by dsimp only [m]; omega
          have hNa1 : (Na : ℤ) ≤ 4 * (r : ℤ) + 4 := by dsimp only [Na, kcol, m, g]; omega
          nlinarith
        exact le_trans h1 (pow_le_pow_right₀ (by omega) (by omega))
      · simp only [sub_self, abs_zero]; positivity
    · positivity
  · -- Injectivity mod p
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    intro α1 α2 heq
    apply eK.injective
    funext j
    have hcoeff := congrArg (fun q : Polynomial (ZMod p) => q.coeff (2 * j.val)) heq
    simp only [Dpol, Polynomial.coeff_map, compDpol_coeff_even, map_neg, map_mul, map_pow,
      map_ofNat] at hcoeff
    have h4ne : (4 : ZMod p) ≠ 0 := by
      intro h4
      have hdiv : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h4)
      have hle := Nat.le_of_dvd (by norm_num) hdiv
      omega
    have h4pne : (4 : ZMod p) ^ (m - j.val) ≠ 0 := pow_ne_zero _ h4ne
    have hc_eq : ((cfun α1 j : ℤ) : ZMod p) = ((cfun α2 j : ℤ) : ZMod p) :=
      mul_left_cancel₀ h4pne (neg_inj.mp hcoeff)
    have hnat_eq : (((eK α1 j).val + 1 : ℕ) : ZMod p) = (((eK α2 j).val + 1 : ℕ) : ZMod p) := by
      simpa [cfun] using hc_eq
    have hmod : ((eK α1 j).val + 1) % p = ((eK α2 j).val + 1) % p := by
      have := (ZMod.natCast_eq_natCast_iff _ _ p).mp hnat_eq
      exact this
    have hlt1 : (eK α1 j).val + 1 < p := by have := (eK α1 j).isLt; omega
    have hlt2 : (eK α2 j).val + 1 < p := by have := (eK α2 j).isLt; omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact Fin.ext (by omega)

end OMA.P_mo_347272_R1_H1_R1_H2_R2_H1

theorem OMA.solution : OMA.R_mo_347272_R1_H1_R1_H2_R2.H1 :=
  OMA.P_mo_347272_R1_H1_R1_H2_R2_H1.main
