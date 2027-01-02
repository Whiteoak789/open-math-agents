import OMAReductions.R_mo_347272_R1_H1_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_347272_R1_H1_R1_H2_R2_H2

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



private lemma reindex_mul_self {α β γ α' β' γ' : Type}
    [Fintype β] [Fintype β'] [DecidableEq β] [DecidableEq β']
    (e1 : α ≃ α') (e2 : β ≃ β') (e3 : γ ≃ γ')
    (A : Matrix α β ℤ) (B : Matrix β γ ℤ) :
    A.reindex e1 e2 * B.reindex e2 e3 = (A * B).reindex e1 e3 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e2.symm.sum_comp (fun x => A (e1.symm i) x * B x (e3.symm j))

private lemma reindex_smul_one {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (c : ℤ) :
    (c • (1 : Matrix α α ℤ)).reindex e e = c • (1 : Matrix β β ℤ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.one_apply, ite_true, smul_eq_mul, mul_one]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq, hij, ite_false, smul_eq_mul, mul_zero]

/-- Walsh-Hadamard matrix of size 2^s x 2^s with entries in {-1, 1} and H * H^T = 2^s * I. -/
def hadamard : (s : ℕ) → Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℤ
  | 0 => 1
  | s + 1 =>
    let H := hadamard s
    let e : Fin (2 ^ s) ⊕ Fin (2 ^ s) ≃ Fin (2 ^ (s + 1)) :=
      finSumFinEquiv.trans (finCongr (by ring))
    (Matrix.fromBlocks H H H (-H)).reindex e e

lemma hadamard_vals : ∀ (s : ℕ) (i j : Fin (2 ^ s)),
    hadamard s i j = -1 ∨ hadamard s i j = 0 ∨ hadamard s i j = 1
  | 0, i, j => by
    simp only [hadamard, Matrix.one_apply]
    split_ifs <;> simp
  | s + 1, i, j => by
    let e : Fin (2 ^ s) ⊕ Fin (2 ^ s) ≃ Fin (2 ^ (s + 1)) :=
      finSumFinEquiv.trans (finCongr (by ring))
    simp only [hadamard, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases e.symm i with i | i <;> rcases e.symm j with j | j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply]
    · exact hadamard_vals s i j
    · exact hadamard_vals s i j
    · exact hadamard_vals s i j
    · rcases hadamard_vals s i j with h | h | h <;> simp [h]

lemma hadamard_mul_transpose : ∀ (s : ℕ),
    hadamard s * (hadamard s)ᵀ = ((2 ^ s : ℕ) : ℤ) • (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℤ)
  | 0 => by simp [hadamard]
  | s + 1 => by
    let H := hadamard s
    let e : Fin (2 ^ s) ⊕ Fin (2 ^ s) ≃ Fin (2 ^ (s + 1)) :=
      finSumFinEquiv.trans (finCongr (by ring))
    have ih' : H * Hᵀ = ((2 ^ s : ℕ) : ℤ) • (1 : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℤ) :=
      hadamard_mul_transpose s
    have hblk : Matrix.fromBlocks H H H (-H) * (Matrix.fromBlocks H H H (-H))ᵀ =
        (((2 ^ (s + 1) : ℕ) : ℤ)) • (1 : Matrix (Fin (2 ^ s) ⊕ Fin (2 ^ s)) (Fin (2 ^ s) ⊕ Fin (2 ^ s)) ℤ) := by
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_neg_cancel, ih']
      ext (i | i) (j | j) <;>
        (simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq,
          Sum.inl_ne_inr, Sum.inr_ne_inl, ite_false, smul_eq_mul, pow_succ, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]; (try split_ifs) <;> ring)
    change (Matrix.fromBlocks H H H (-H)).reindex e e * ((Matrix.fromBlocks H H H (-H)).reindex e e)ᵀ = _
    rw [Matrix.transpose_reindex, reindex_mul_self, hblk, reindex_smul_one]

/-- Weight matrix W_{s, h} of size 4^s x 4^s with entries in {-1, 0, 1} and W * W^T = h * I (for h < 2^s). -/
def weightMat : (s : ℕ) → ℕ → Matrix (Fin (4 ^ s)) (Fin (4 ^ s)) ℤ
  | 0, _ => 0
  | s + 1, h =>
    let W := weightMat s (h / 2)
    let e1 : Fin (4 ^ s) ⊕ Fin (4 ^ s) ≃ Fin (2 * 4 ^ s) :=
      finSumFinEquiv.trans (finCongr (by ring))
    let W2 : Matrix (Fin (2 * 4 ^ s)) (Fin (2 * 4 ^ s)) ℤ :=
      (Matrix.fromBlocks W W W (-W)).reindex e1 e1
    let e2 : Fin (2 * 4 ^ s) ⊕ Fin (2 * 4 ^ s) ≃ Fin (4 ^ (s + 1)) :=
      finSumFinEquiv.trans (finCongr (by ring))
    if h % 2 = 0 then
      (Matrix.fromBlocks W2 0 0 W2).reindex e2 e2
    else
      (Matrix.fromBlocks 1 W2 (-W2ᵀ) 1).reindex e2 e2

lemma weightMat_vals : ∀ (s h : ℕ) (i j : Fin (4 ^ s)),
    weightMat s h i j = -1 ∨ weightMat s h i j = 0 ∨ weightMat s h i j = 1
  | 0, _, _, _ => by simp [weightMat]
  | s + 1, h, i, j => by
    let W := weightMat s (h / 2)
    let e1 : Fin (4 ^ s) ⊕ Fin (4 ^ s) ≃ Fin (2 * 4 ^ s) :=
      finSumFinEquiv.trans (finCongr (by ring))
    let W2 : Matrix (Fin (2 * 4 ^ s)) (Fin (2 * 4 ^ s)) ℤ :=
      (Matrix.fromBlocks W W W (-W)).reindex e1 e1
    have hW2 : ∀ u v, W2 u v = -1 ∨ W2 u v = 0 ∨ W2 u v = 1 := by
      intro u v
      simp only [W2, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases e1.symm u with u | u <;> rcases e1.symm v with v | v <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply]
      · exact weightMat_vals s (h / 2) u v
      · exact weightMat_vals s (h / 2) u v
      · exact weightMat_vals s (h / 2) u v
      · dsimp only [W]; rcases weightMat_vals s (h / 2) u v with hh | hh | hh <;> rw [hh] <;> norm_num
    let e2 : Fin (2 * 4 ^ s) ⊕ Fin (2 * 4 ^ s) ≃ Fin (4 ^ (s + 1)) :=
      finSumFinEquiv.trans (finCongr (by ring))
    unfold weightMat
    split_ifs
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases e2.symm i with i | i <;> rcases e2.symm j with j | j <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      · exact hW2 i j
      · simp
      · simp
      · exact hW2 i j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases e2.symm i with i | i <;> rcases e2.symm j with j | j <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          Matrix.neg_apply, Matrix.transpose_apply]
      · split_ifs <;> simp
      · exact hW2 i j
      · have h := hW2 j i; dsimp only [W2, Matrix.reindex_apply] at h
        rcases h with hh | hh | hh <;> rw [hh] <;> norm_num
      · split_ifs <;> simp

lemma weightMat_mul_both : ∀ (s h : ℕ), h < 2 ^ s →
    weightMat s h * (weightMat s h)ᵀ = (h : ℤ) • (1 : Matrix (Fin (4 ^ s)) (Fin (4 ^ s)) ℤ) ∧
    (weightMat s h)ᵀ * weightMat s h = (h : ℤ) • (1 : Matrix (Fin (4 ^ s)) (Fin (4 ^ s)) ℤ)
  | 0, h, hh => by
    have h0 : h = 0 := by simp at hh; omega
    subst h0; simp [weightMat]
  | s + 1, h, hh => by
    have hq : h / 2 < 2 ^ s := by rw [pow_succ] at hh; omega
    obtain ⟨ih1, ih2⟩ := weightMat_mul_both s (h / 2) hq
    let W := weightMat s (h / 2)
    have ih1' : W * Wᵀ = ((h / 2 : ℕ) : ℤ) • (1 : Matrix (Fin (4 ^ s)) (Fin (4 ^ s)) ℤ) := ih1
    have ih2' : Wᵀ * W = ((h / 2 : ℕ) : ℤ) • (1 : Matrix (Fin (4 ^ s)) (Fin (4 ^ s)) ℤ) := ih2
    let e1 : Fin (4 ^ s) ⊕ Fin (4 ^ s) ≃ Fin (2 * 4 ^ s) :=
      finSumFinEquiv.trans (finCongr (by ring))
    let W2 : Matrix (Fin (2 * 4 ^ s)) (Fin (2 * 4 ^ s)) ℤ :=
      (Matrix.fromBlocks W W W (-W)).reindex e1 e1
    have hW2 : W2 * W2ᵀ = ((2 * (h / 2) : ℕ) : ℤ) • (1 : Matrix (Fin (2 * 4 ^ s)) (Fin (2 * 4 ^ s)) ℤ) := by
      have hblk : Matrix.fromBlocks W W W (-W) * (Matrix.fromBlocks W W W (-W))ᵀ =
          ((2 * (h / 2) : ℕ) : ℤ) • (1 : Matrix (Fin (4 ^ s) ⊕ Fin (4 ^ s)) (Fin (4 ^ s) ⊕ Fin (4 ^ s)) ℤ) := by
        rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_neg_cancel, ih1']
        ext (i | i) (j | j) <;>
          (simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq,
            Sum.inl_ne_inr, Sum.inr_ne_inl, ite_false, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat];
           (try split_ifs) <;> ring)
      dsimp only [W2]
      rw [Matrix.transpose_reindex, reindex_mul_self, hblk, reindex_smul_one]
    have hW2t : W2ᵀ * W2 = ((2 * (h / 2) : ℕ) : ℤ) • (1 : Matrix (Fin (2 * 4 ^ s)) (Fin (2 * 4 ^ s)) ℤ) := by
      have hblk : (Matrix.fromBlocks W W W (-W))ᵀ * Matrix.fromBlocks W W W (-W) =
          ((2 * (h / 2) : ℕ) : ℤ) • (1 : Matrix (Fin (4 ^ s) ⊕ Fin (4 ^ s)) (Fin (4 ^ s) ⊕ Fin (4 ^ s)) ℤ) := by
        rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_neg_cancel, ih2']
        ext (i | i) (j | j) <;>
          (simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq,
            Sum.inl_ne_inr, Sum.inr_ne_inl, ite_false, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat];
           (try split_ifs) <;> ring)
      dsimp only [W2]
      rw [Matrix.transpose_reindex, reindex_mul_self, hblk, reindex_smul_one]
    let e2 : Fin (2 * 4 ^ s) ⊕ Fin (2 * 4 ^ s) ≃ Fin (4 ^ (s + 1)) :=
      finSumFinEquiv.trans (finCongr (by ring))
    unfold weightMat
    split_ifs with hmod
    · have heq : (2 * (h / 2) : ℕ) = h := by omega
      constructor
      · have hblk : Matrix.fromBlocks W2 0 0 W2 * (Matrix.fromBlocks W2 0 0 W2)ᵀ =
            (h : ℤ) • (1 : Matrix (Fin (2 * 4 ^ s) ⊕ Fin (2 * 4 ^ s)) (Fin (2 * 4 ^ s) ⊕ Fin (2 * 4 ^ s)) ℤ) := by
          rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hW2, heq]
          ext (i | i) (j | j)
          · simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply,
              Sum.inl.injEq, smul_eq_mul]
          · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply,
              Matrix.zero_apply, Sum.inl_ne_inr, ite_false, mul_zero, smul_eq_mul]
          · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply,
              Matrix.zero_apply, Sum.inr_ne_inl, ite_false, mul_zero, smul_eq_mul]
          · simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
              Sum.inr.injEq, smul_eq_mul]
        rw [Matrix.transpose_reindex, reindex_mul_self, hblk, reindex_smul_one]
      · have hblk : (Matrix.fromBlocks W2 0 0 W2)ᵀ * Matrix.fromBlocks W2 0 0 W2 =
            (h : ℤ) • (1 : Matrix (Fin (2 * 4 ^ s) ⊕ Fin (2 * 4 ^ s)) (Fin (2 * 4 ^ s) ⊕ Fin (2 * 4 ^ s)) ℤ) := by
          rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hW2t, heq]
          ext (i | i) (j | j)
          · simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply,
              Sum.inl.injEq, smul_eq_mul]
          · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply,
              Matrix.zero_apply, Sum.inl_ne_inr, ite_false, mul_zero, smul_eq_mul]
          · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply,
              Matrix.zero_apply, Sum.inr_ne_inl, ite_false, mul_zero, smul_eq_mul]
          · simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
              Sum.inr.injEq, smul_eq_mul]
        rw [Matrix.transpose_reindex, reindex_mul_self, hblk, reindex_smul_one]
    · have heq : (2 * (h / 2) + 1 : ℕ) = h := by omega
      have heqZ : ((2 * (h / 2) : ℕ) : ℤ) + 1 = (h : ℤ) := by exact_mod_cast heq
      constructor
      · have hblk : Matrix.fromBlocks 1 W2 (-W2ᵀ) 1 * (Matrix.fromBlocks 1 W2 (-W2ᵀ) 1)ᵀ =
            (h : ℤ) • (1 : Matrix (Fin (2 * 4 ^ s) ⊕ Fin (2 * 4 ^ s)) (Fin (2 * 4 ^ s) ⊕ Fin (2 * 4 ^ s)) ℤ) := by
          rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg,
            Matrix.transpose_transpose, Matrix.fromBlocks_multiply]
          simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
            add_neg_cancel, neg_add_cancel, hW2, hW2t]
          ext (i | i) (j | j)
          · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply,
              Matrix.one_apply, Sum.inl.injEq, smul_eq_mul]; split_ifs <;> omega
          · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply,
              Matrix.zero_apply, Sum.inl_ne_inr, ite_false, mul_zero, smul_eq_mul]
          · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply,
              Matrix.zero_apply, Sum.inr_ne_inl, ite_false, mul_zero, smul_eq_mul]
          · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
              Matrix.one_apply, Sum.inr.injEq, smul_eq_mul]; split_ifs <;> omega
        rw [Matrix.transpose_reindex, reindex_mul_self, hblk, reindex_smul_one]
      · have hblk : (Matrix.fromBlocks 1 W2 (-W2ᵀ) 1)ᵀ * Matrix.fromBlocks 1 W2 (-W2ᵀ) 1 =
            (h : ℤ) • (1 : Matrix (Fin (2 * 4 ^ s) ⊕ Fin (2 * 4 ^ s)) (Fin (2 * 4 ^ s) ⊕ Fin (2 * 4 ^ s)) ℤ) := by
          rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg,
            Matrix.transpose_transpose, Matrix.fromBlocks_multiply]
          simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
            add_neg_cancel, neg_add_cancel, hW2, hW2t]
          ext (i | i) (j | j)
          · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply,
              Matrix.one_apply, Sum.inl.injEq, smul_eq_mul]; split_ifs <;> omega
          · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply,
              Matrix.zero_apply, Sum.inl_ne_inr, ite_false, mul_zero, smul_eq_mul]
          · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply,
              Matrix.zero_apply, Sum.inr_ne_inl, ite_false, mul_zero, smul_eq_mul]
          · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
              Matrix.one_apply, Sum.inr.injEq, smul_eq_mul]; split_ifs <;> omega
        rw [Matrix.transpose_reindex, reindex_mul_self, hblk, reindex_smul_one]

lemma weightMat_mul_transpose (s h : ℕ) (hh : h < 2 ^ s) :
    weightMat s h * (weightMat s h)ᵀ = (h : ℤ) • (1 : Matrix (Fin (4 ^ s)) (Fin (4 ^ s)) ℤ) :=
  (weightMat_mul_both s h hh).1

/-- Horner matrix on Fin (L + 1) x Fin 2 with transitions [[g, d i], [0, 1]]. -/
def hornerMat {L : ℕ} (g : ℤ) (d : Fin L → ℤ) :
    Matrix (Fin (L + 1) × Fin 2) (Fin (L + 1) × Fin 2) ℤ :=
  Matrix.of fun a b =>
    if h : a.1.val + 1 = b.1.val then
      if a.2 = 0 ∧ b.2 = 0 then g
      else if a.2 = 0 ∧ b.2 = 1 then d ⟨a.1.val, by omega⟩
      else if a.2 = 1 ∧ b.2 = 1 then 1
      else 0
    else 0

lemma hornerMat_pow {L : ℕ} (g : ℤ) (d : Fin L → ℤ) :
    ∀ (t : ℕ) (a b : Fin (L + 1) × Fin 2),
      (hornerMat g d ^ t) a b =
        if h : a.1.val + t = b.1.val then
          if a.2 = 0 ∧ b.2 = 0 then g ^ t
          else if a.2 = 0 ∧ b.2 = 1 then
            ∑ j ∈ Finset.range t,
              (if hj : a.1.val + j < L then d ⟨a.1.val + j, hj⟩ * g ^ j else 0)
          else if a.2 = 1 ∧ b.2 = 1 then 1
          else 0
        else 0 := by
  intro t
  induction t with
  | zero =>
    intro a b
    simp only [pow_zero, Matrix.one_apply, add_zero, Finset.range_zero, Finset.sum_empty]
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    fin_cases a2 <;> fin_cases b2 <;> by_cases h1 : a1.val = b1.val <;> simp [h1, Fin.ext_iff]
  | succ t ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    by_cases hstep : a.1.val + (t + 1) = b.1.val
    · rw [dif_pos hstep]
      have hmid_lt : a.1.val + t < L + 1 := by omega
      let mid : Fin (L + 1) := ⟨a.1.val + t, hmid_lt⟩
      have hsum : ∑ x : Fin (L + 1) × Fin 2, (hornerMat g d ^ t) a x * hornerMat g d x b =
          (hornerMat g d ^ t) a (mid, 0) * hornerMat g d (mid, 0) b +
          (hornerMat g d ^ t) a (mid, 1) * hornerMat g d (mid, 1) b := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single mid]
        · rw [Fin.sum_univ_two]
        · intro x _ hx
          rw [Fin.sum_univ_two]
          have hne : a.1.val + t ≠ x.val := fun h => hx (Fin.ext h.symm)
          rw [ih a (x, 0), ih a (x, 1), dif_neg hne, dif_neg hne]
          simp
        · intro hmem; exact absurd (Finset.mem_univ mid) hmem
      rw [hsum, ih a (mid, 0), ih a (mid, 1), dif_pos rfl, dif_pos rfl]
      have hm1 : mid.val + 1 = b.1.val := by dsimp only [mid]; omega
      have hmlt : mid.val < L := by omega
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      fin_cases a2 <;> fin_cases b2
      · simp [hornerMat, hm1, pow_succ]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, and_true, and_false, ite_true, ite_false,
          hornerMat, Matrix.of_apply, hm1, dif_pos, mul_one, Finset.sum_range_succ]
        have hlt_t : a1.val + t < L := by omega
        rw [dif_pos hlt_t]
        have hmid_eq : (⟨mid.val, hmlt⟩ : Fin L) = ⟨a1.val + t, hlt_t⟩ := rfl
        rw [hmid_eq]
        ring
      · simp [hornerMat, hm1]
      · simp [hornerMat, hm1]
    · rw [dif_neg hstep]
      apply Finset.sum_eq_zero
      intro x _
      rw [ih a x]
      by_cases h1 : a.1.val + t = x.1.val
      · rw [dif_pos h1]
        simp only [hornerMat, Matrix.of_apply]
        have hne : x.1.val + 1 ≠ b.1.val := by omega
        rw [dif_neg hne, mul_zero]
      · rw [dif_neg h1, zero_mul]

lemma hornerMat_nilpotent {L : ℕ} (g : ℤ) (d : Fin L → ℤ) :
    hornerMat g d ^ (L + 1) = 0 := by
  ext a b
  rw [hornerMat_pow]
  have hne : a.1.val + (L + 1) ≠ b.1.val := by omega
  rw [dif_neg hne]
  rfl

/-- Base-g uniqueness for digits in Fin g. -/
lemma base_g_injective {L g : ℕ} (hg : 2 ≤ g) :
    Function.Injective (fun d : Fin L → Fin g =>
      ∑ j : Fin L, ((d j).val : ℤ) * (g : ℤ) ^ j.val) := by
  induction L with
  | zero =>
    intro d1 d2 _; ext j; exact Fin.elim0 j
  | succ L ih =>
    intro d1 d2 heq
    have hsplit : ∀ d : Fin (L + 1) → Fin g,
        ∑ j : Fin (L + 1), ((d j).val : ℤ) * (g : ℤ) ^ j.val =
          ((d 0).val : ℤ) + (g : ℤ) * ∑ j : Fin L, ((d j.succ).val : ℤ) * (g : ℤ) ^ j.val := by
      intro d
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1
      apply Finset.sum_congr rfl
      intro j _; ring
    dsimp only at heq
    rw [hsplit d1, hsplit d2] at heq
    have hmod : ((d1 0).val : ℤ) % (g : ℤ) = ((d2 0).val : ℤ) % (g : ℤ) := by
      have h1 := congrArg (fun x : ℤ => x % (g : ℤ)) heq
      simpa [Int.add_mul_emod_self_left] using h1
    have h0 : d1 0 = d2 0 := by
      have hlt1 : ((d1 0).val : ℤ) < g := by exact_mod_cast (d1 0).isLt
      have hlt2 : ((d2 0).val : ℤ) < g := by exact_mod_cast (d2 0).isLt
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt1,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt2] at hmod
      exact Fin.ext (by exact_mod_cast hmod)
    rw [h0] at heq
    have htail : ∑ j : Fin L, ((d1 j.succ).val : ℤ) * (g : ℤ) ^ j.val =
        ∑ j : Fin L, ((d2 j.succ).val : ℤ) * (g : ℤ) ^ j.val := by
      have hgnz : (g : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hgnz (by linear_combination heq)
    have hsucc := ih htail
    ext j
    cases j using Fin.cases with
    | zero => exact congrArg Fin.val h0
    | succ j => exact congrArg (fun f => (f j).val) hsucc

/-- Elementary lower bound: (g / 2)^(g / 2) <= g!. -/
lemma factorial_lower (g : ℕ) : (g / 2) ^ (g / 2) ≤ Nat.factorial g := by
  have h1 : ∀ k : ℕ, k ≤ g → (g - k) ^ k ≤ ∏ i ∈ Finset.range k, (g - i) := by
    intro k hk
    calc (g - k) ^ k = ∏ _i ∈ Finset.range k, (g - k) := by simp
      _ ≤ ∏ i ∈ Finset.range k, (g - i) := by
          apply Finset.prod_le_prod'
          intro i hi
          have := Finset.mem_range.mp hi
          omega
  have h2 : ∀ k : ℕ, k ≤ g → (∏ i ∈ Finset.range k, (g - i)) * Nat.factorial (g - k) = Nat.factorial g := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, mul_assoc]
      have hstep : (g - k) * Nat.factorial (g - (k + 1)) = Nat.factorial (g - k) := by
        have hpos : g - k = (g - (k + 1)) + 1 := by omega
        rw [hpos, Nat.factorial_succ]
      rw [hstep, ih (by omega)]
  have hle : g / 2 ≤ g - g / 2 := by omega
  have hfac := h2 (g / 2) (by omega)
  have hpow := le_trans (Nat.pow_le_pow_left hle (g / 2)) (h1 (g / 2) (by omega))
  have hpos : 1 ≤ Nat.factorial (g - g / 2) := Nat.factorial_pos _
  nlinarith

/-- Determinant of X^2 * I - N * J_{m,m} is X^(2*(m-1)) * (X^2 - m*N). -/
lemma sqCharMat_allOnes_det' {m N : ℕ} (hm : 0 < m) :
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
    rw [Matrix.det_of_lowerTriangular U htri]; simp [U]
  have hLdet : L.det = 1 := by
    have htri : Matrix.BlockTriangular L OrderDual.toDual := by
      intro i j hij
      have hlt : i.val < j.val := hij
      simp only [L, Matrix.of_apply]
      have hne : i ≠ j := ne_of_lt hlt
      have hj0 : j ≠ i0 := by intro h; rw [h] at hlt; exact Nat.not_lt_zero _ hlt
      simp [hne, hj0]
    rw [Matrix.det_of_lowerTriangular L htri]; simp [L]
  have hAU : ∀ i j : Fin m, (A * U) i j =
      if j = i0 then Polynomial.X ^ 2 - Polynomial.C ((m : ℤ) * (N : ℤ)) else A i j := by
    intro i j; rw [Matrix.mul_apply]
    by_cases hj : j = i0
    · subst hj
      have hU1 : ∀ x : Fin m, U x i0 = 1 := fun x => by simp only [U, Matrix.of_apply]; split_ifs <;> rfl
      simp only [hU1, mul_one, ite_true]
      have hsum : ∑ x : Fin m, A i x = Polynomial.X ^ 2 - ∑ _x : Fin m, Polynomial.C (N : ℤ) := by
        have : ∀ x : Fin m, A i x = (if i = x then Polynomial.X ^ 2 else 0) - Polynomial.C (N : ℤ) := by
          intro x; simp [A, sqCharMat, Matrix.scalar_apply, Matrix.diagonal_apply]
        simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hsum]; simp [Finset.sum_const, nsmul_eq_mul]
    · rw [Finset.sum_eq_single j]
      · simp [U, hj]
      · intro x _ hxj; simp [U, hxj, hj]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hLAU : ∀ i j : Fin m, (L * (A * U)) i j =
      if i = i0 then (if j = i0 then Polynomial.X ^ 2 - Polynomial.C ((m : ℤ) * (N : ℤ)) else -Polynomial.C (N : ℤ))
      else if i = j then Polynomial.X ^ 2 else 0 := by
    intro i j; rw [Matrix.mul_apply]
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
        apply Finset.sum_eq_zero; intro x hx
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
    have hi0 : i ≠ i0 := by intro h; rw [h] at hji; exact Nat.not_lt_zero _ hji
    rw [hLAU i j, if_neg hi0, if_neg (ne_of_gt hji)]
  have hdet := Matrix.det_of_upperTriangular htri
  rw [Matrix.det_mul, Matrix.det_mul, hLdet, hUdet, one_mul, mul_one] at hdet
  rw [hdet, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
    hLAU i0 i0, if_pos rfl, if_pos rfl]
  have hprod : ∏ i ∈ Finset.univ.erase i0, (L * (A * U)) i i = Polynomial.X ^ (2 * (m - 1)) := by
    have heq : ∀ i ∈ Finset.univ.erase i0, (L * (A * U)) i i = Polynomial.X ^ 2 := by
      intro i hi; rw [hLAU i i, if_neg (Finset.mem_erase.mp hi).1, if_pos rfl]
    rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [hprod, mul_comm]

private lemma horner_jpol_coeff_bound {r L s3 : ℕ} {c2 : ℤ}
    (hLr : L + 2 ≤ 2 * r) (hc2_nn : 0 ≤ c2) (hc2_le : c2 ≤ (4 * (r : ℤ) + 4) ^ 2) (d : ℕ) :
    |(Polynomial.C ((4 : ℤ) ^ L) *
      (Polynomial.X ^ s3 * (Polynomial.X ^ 2 - Polynomial.C c2))).coeff d| ≤
      (4 * (r : ℤ) + 4) ^ (2 * r) := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', abs_mul]
  have h4 : |(4 : ℤ) ^ L| = (4 : ℤ) ^ L := abs_of_nonneg (by positivity)
  rw [h4]
  split_ifs
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs with h1 h2
    · omega
    · simp only [sub_zero, abs_one, mul_one]
      exact le_trans (pow_le_pow_left₀ (by norm_num) (by omega) L)
        (pow_le_pow_right₀ (by omega) (by omega))
    · simp only [zero_sub, abs_neg]
      rw [abs_of_nonneg hc2_nn]
      have h1 : (4 : ℤ) ^ L ≤ (4 * (r : ℤ) + 4) ^ L := pow_le_pow_left₀ (by norm_num) (by omega) L
      calc (4 : ℤ) ^ L * c2 ≤ (4 * (r : ℤ) + 4) ^ L * (4 * (r : ℤ) + 4) ^ 2 :=
          mul_le_mul h1 hc2_le hc2_nn (by positivity)
        _ = (4 * (r : ℤ) + 4) ^ (L + 2) := by rw [← pow_add]
        _ ≤ (4 * (r : ℤ) + 4) ^ (2 * r) := pow_le_pow_right₀ (by omega) hLr
    · simp only [sub_self, abs_zero, mul_zero]; positivity
  · simp only [abs_zero, mul_zero]; positivity

private lemma horner_zval_bound {r L g : ℕ} (hLr : L ≤ r) (hglt : (g : ℤ) ≤ 4 * (r : ℤ) + 4)
    (df : Fin L → Fin g) :
    |∑ j : Fin L, ((df j).val : ℤ) * (g : ℤ) ^ j.val| ≤ (4 * (r : ℤ) + 4) ^ r := by
  have hnonneg : 0 ≤ ∑ j : Fin L, ((df j).val : ℤ) * (g : ℤ) ^ j.val :=
    Finset.sum_nonneg (fun j _ => by positivity)
  rw [abs_of_nonneg hnonneg]
  have hlt : ∑ j : Fin L, ((df j).val : ℤ) * (g : ℤ) ^ j.val < (g : ℤ) ^ L := by
    have hsum : ∑ j : Fin L, ((df j).val : ℤ) * (g : ℤ) ^ j.val ≤
        ∑ j ∈ Finset.range L, ((g : ℤ) - 1) * (g : ℤ) ^ j := by
      calc ∑ j : Fin L, ((df j).val : ℤ) * (g : ℤ) ^ j.val
          ≤ ∑ j : Fin L, ((g : ℤ) - 1) * (g : ℤ) ^ j.val := by
            apply Finset.sum_le_sum
            intro j _
            have hdj : ((df j).val : ℤ) ≤ (g : ℤ) - 1 := by have := (df j).isLt; omega
            exact mul_le_mul_of_nonneg_right hdj (by positivity)
        _ = ∑ j ∈ Finset.range L, ((g : ℤ) - 1) * (g : ℤ) ^ j :=
            Fin.sum_univ_eq_sum_range (fun j : ℕ => ((g : ℤ) - 1) * (g : ℤ) ^ j) L
    have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((g : ℤ) - 1) * (g : ℤ) ^ j = (g : ℤ) ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have htelL := htel L
    linarith
  calc ∑ j : Fin L, ((df j).val : ℤ) * (g : ℤ) ^ j.val
      ≤ (g : ℤ) ^ L := le_of_lt hlt
    _ ≤ (4 * (r : ℤ) + 4) ^ L := pow_le_pow_left₀ (by positivity) hglt L
    _ ≤ (4 * (r : ℤ) + 4) ^ r := pow_le_pow_right₀ (by omega) hLr

private lemma horner_sqCharMat_adj {L : ℕ} (g : ℤ) (d : Fin L → ℤ) :
    let m1 : ℕ := (L + 1) * 2
    let eM1 : Fin (L + 1) × Fin 2 ≃ Fin m1 := finProdFinEquiv
    let Cz : Matrix (Fin m1) (Fin m1) ℤ := (hornerMat g d).reindex eM1 eM1
    let a0 : Fin m1 := eM1 (⟨0, Nat.zero_lt_succ L⟩, 0)
    let b0 : Fin m1 := eM1 (⟨L, Nat.lt_succ_self L⟩, 1)
    let zval0 : ℤ := ∑ j : Fin L, d j * g ^ j.val
    (sqCharMat ((4 : ℤ) • Cz)).det = Polynomial.X ^ (2 * m1) ∧
    (sqCharMat ((4 : ℤ) • Cz)).adjugate a0 b0 =
      Polynomial.C ((4 : ℤ) ^ L * zval0) * Polynomial.X ^ (2 * m1 - 2 * L - 2) := by
  intro m1 eM1 Cz a0 b0 zval0
  have hpow : ∀ t, ((hornerMat g d).reindex eM1 eM1) ^ t = (hornerMat g d ^ t).reindex eM1 eM1 := by
    intro t; induction t with
    | zero => ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, Matrix.reindex_apply, hij]
    | succ t ih => rw [pow_succ, pow_succ, ih, reindex_mul_self]
  have hCz_nilp : Cz ^ (L + 1) = 0 := by
    dsimp only [Cz]; rw [hpow, hornerMat_nilpotent]; ext i j; simp [Matrix.reindex_apply]
  have hsqDet : (sqCharMat ((4 : ℤ) • Cz)).det = Polynomial.X ^ (2 * m1) := by
    let M := sqCharMat ((4 : ℤ) • Cz)
    have htri : Matrix.BlockTriangular M id := by
      intro i j hij
      have hji : j.val < i.val := hij
      have hne : i ≠ j := ne_of_gt hij
      simp only [M, sqCharMat, Cz, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
        Matrix.submatrix_apply, hornerMat, Matrix.of_apply, if_neg hne, zero_sub]
      have hdiv : (eM1.symm j).1.val ≤ (eM1.symm i).1.val := by
        simp only [eM1, finProdFinEquiv_symm_apply]
        exact Nat.div_le_div_right (le_of_lt hji)
      have hne1 : (eM1.symm i).1.val + 1 ≠ (eM1.symm j).1.val := by omega
      simp [hne1]
    rw [Matrix.det_of_upperTriangular htri]
    have hdiag : ∀ i : Fin m1, M i i = Polynomial.X ^ 2 := by
      intro i
      simp only [M, sqCharMat, Cz, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
        Matrix.submatrix_apply, hornerMat, Matrix.of_apply, ite_true]
      have hne1 : (eM1.symm i).1.val + 1 ≠ (eM1.symm i).1.val := by omega
      simp [hne1]
    simp [hdiag, ← pow_mul, mul_comm]
  refine ⟨hsqDet, ?_⟩
  let C4 : Matrix (Fin m1) (Fin m1) ℤ := (4 : ℤ) • Cz
  have hC4nilp : C4 ^ (L + 1) = 0 := by
    dsimp only [C4]; rw [_root_.smul_pow, hCz_nilp, smul_zero]
  let Q : Matrix (Fin m1) (Fin m1) (Polynomial ℤ) :=
    ∑ j ∈ Finset.range (L + 1),
      ((Polynomial.X : Polynomial ℤ) ^ (2 * m1 - 2 * j - 2)) • (C4 ^ j).map Polynomial.C
  have hMQ : sqCharMat C4 * Q = ((Polynomial.X : Polynomial ℤ) ^ (2 * m1)) • 1 := by
    have hsplit : sqCharMat C4 = ((Polynomial.X : Polynomial ℤ) ^ 2) • 1 - C4.map Polynomial.C := by
      apply Matrix.ext; intro i j
      by_cases hij : i = j <;> simp [sqCharMat, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, hij]
    rw [hsplit, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    simp only [Q, Finset.smul_sum, Matrix.mul_sum, Matrix.mul_smul, smul_smul,
      ← Matrix.map_mul, ← pow_succ']
    have h1 : ∑ j ∈ Finset.range (L + 1),
        ((Polynomial.X : Polynomial ℤ) ^ 2 * Polynomial.X ^ (2 * m1 - 2 * j - 2)) • (C4 ^ j).map Polynomial.C =
        ((Polynomial.X : Polynomial ℤ) ^ (2 * m1)) • 1 +
        ∑ j ∈ Finset.range L,
          ((Polynomial.X : Polynomial ℤ) ^ (2 * m1 - 2 * j - 2)) • (C4 ^ (j + 1)).map Polynomial.C := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Matrix.map_one _ (map_zero Polynomial.C) (map_one Polynomial.C),
        mul_zero, Nat.sub_zero, ← pow_add]
      have hexp0 : 2 + (2 * m1 - 2) = 2 * m1 := by dsimp only [m1]; omega
      rw [hexp0, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < L := Finset.mem_range.mp hj
      congr 1; congr 1; dsimp only [m1]; omega
    have h2 : ∑ j ∈ Finset.range (L + 1),
        ((Polynomial.X : Polynomial ℤ) ^ (2 * m1 - 2 * j - 2)) • (C4 ^ (j + 1)).map Polynomial.C =
        ∑ j ∈ Finset.range L,
          ((Polynomial.X : Polynomial ℤ) ^ (2 * m1 - 2 * j - 2)) • (C4 ^ (j + 1)).map Polynomial.C := by
      rw [Finset.sum_range_succ]; simp [hC4nilp]
    rw [h1, h2, add_sub_cancel_right]
  have hmul : (sqCharMat C4).det • Q = ((Polynomial.X : Polynomial ℤ) ^ (2 * m1)) • (sqCharMat C4).adjugate := by
    calc (sqCharMat C4).det • Q = ((sqCharMat C4).adjugate * sqCharMat C4) * Q := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = (sqCharMat C4).adjugate * (sqCharMat C4 * Q) := Matrix.mul_assoc _ _ _
      _ = ((Polynomial.X : Polynomial ℤ) ^ (2 * m1)) • (sqCharMat C4).adjugate := by
          rw [hMQ, Matrix.mul_smul, Matrix.mul_one]
  rw [hsqDet] at hmul
  have hQeq : Q a0 b0 = (sqCharMat C4).adjugate a0 b0 := by
    have hab := congrArg (fun M => M a0 b0) hmul
    simp only [Matrix.smul_apply, smul_eq_mul] at hab
    exact mul_left_cancel₀ (pow_ne_zero (2 * m1) Polynomial.X_ne_zero) hab
  rw [← hQeq]
  simp only [Q, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [Finset.sum_eq_single L]
  · have hpowL : (C4 ^ L) a0 b0 = (4 : ℤ) ^ L * zval0 := by
      dsimp only [C4, Cz, a0, b0]
      rw [_root_.smul_pow, hpow, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hornerMat_pow]
      simp only [zero_add, dif_pos rfl, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, and_false,
        and_true, ite_true, ite_false]
      congr 1
      dsimp only [zval0]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [dif_pos j.isLt]
    rw [hpowL, mul_comm]
  · intro j hj hjL
    have hjlt : j < L := by have := Finset.mem_range.mp hj; omega
    have hpowj : (C4 ^ j) a0 b0 = 0 := by
      dsimp only [C4, Cz, a0, b0]
      rw [_root_.smul_pow, hpow, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hornerMat_pow]
      have hne : 0 + j ≠ L := by omega
      rw [dif_neg hne, mul_zero]
    rw [hpowj, map_zero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self L)) hmem

theorem main : OMA.R_mo_347272_R1_H1_R1_H2_R2.H2 := by
  -- Choose r large enough that s = Nat.log 2 (r / 200) / 4 >= 17 (so g = 2^s >= 2^17, g/2 >= 65536)
  filter_upwards [eventually_ge_atTop (200 * 2 ^ 68)] with r hr
  let s : ℕ := Nat.log 2 (r / 200) / 4
  have hs4 : 17 ≤ s := by
    dsimp only [s]
    have hlog : 68 ≤ Nat.log 2 (r / 200) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  let g : ℕ := 2 ^ s
  have hg32 : 131072 ≤ g := by
    dsimp only [g]
    calc 131072 = 2 ^ 17 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs4
  have hg4_le : g ^ 4 ≤ r / 200 := by
    dsimp only [g]
    rw [← pow_mul]
    exact Nat.pow_log_le_self 2 (by omega) |>.trans' (Nat.pow_le_pow_right (by norm_num) (by dsimp only [s]; omega))
  have hr_lt_2g4 : r / 200 < (2 * g) ^ 4 := by
    have hlt : r / 200 < 2 ^ (Nat.log 2 (r / 200) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hexp : Nat.log 2 (r / 200) + 1 ≤ 4 * (s + 1) := by dsimp only [s]; omega
    calc r / 200 < 2 ^ (Nat.log 2 (r / 200) + 1) := hlt
      _ ≤ 2 ^ (4 * (s + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = (2 * g) ^ 4 := by dsimp only [g]; rw [pow_succ', mul_pow, ← pow_mul]; ring
  let d0 : ℕ := 4 ^ s
  have hd0_eq : d0 = g ^ 2 := by dsimp only [d0, g]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  let q : ℕ := d0 * g
  have hq_pos : 0 < q := by dsimp only [q, d0]; positivity
  have hq_le : q ≤ r / 400 := by
    have h1 : q * g = g ^ 4 := by dsimp only [q]; rw [hd0_eq]; ring
    have h2 : q * 131072 ≤ g ^ 4 := by rw [← h1]; exact Nat.mul_le_mul_left q hg32
    omega
  let B : ℕ := (r / 200) / q
  have hB_pos : 1 ≤ B := by
    dsimp only [B]
    exact Nat.div_pos (by omega) hq_pos
  let L : ℕ := B * q
  have hL_le : L ≤ r / 200 := Nat.div_mul_le_self (r / 200) q
  have hL_ge : r / 400 ≤ L := by
    have hdiv := Nat.div_add_mod (r / 200) q
    rw [mul_comm] at hdiv
    have hmod : (r / 200) % q < q := Nat.mod_lt _ hq_pos
    have hLq : L = (r / 200) / q * q := rfl
    omega
  -- Index type of words: Fin B -> Fin d0 -> Equiv.Perm (Fin g)
  let WType := Fin B → Fin d0 → Equiv.Perm (Fin g)
  let Kz : ℕ := (Nat.factorial g) ^ (B * d0)
  have hKz_card : Fintype.card WType = Kz := by
    simp [WType, Kz, Fintype.card_perm, ← pow_mul, mul_comm]
  have hKz_pos : 0 < Kz := pow_pos (Nat.factorial_pos g) _
  let eW : Fin Kz ≃ WType := (Fintype.equivFinOfCardEq hKz_card).symm
  -- Bijection Fin L ≃ Fin B × Fin d0 × Fin g
  let eL : Fin B × Fin d0 × Fin g ≃ Fin L :=
    (Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin g))).trans
        (finProdFinEquiv.trans (finCongr (by dsimp only [L, q]; ring))))
  let eL1 : (Fin B × Fin d0) × Fin g ≃ Fin L :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin g))).trans
      (finProdFinEquiv.trans (finCongr (by dsimp only [L, q]; ring)))
  let eL2 : Fin B × Fin g × Fin d0 ≃ Fin L :=
    (Equiv.prodCongr (Equiv.refl (Fin B)) (Equiv.prodComm (Fin g) (Fin d0))).trans eL
  -- Digit sequence from a word
  let dfun : WType → Fin L → Fin g := fun σ i =>
    let p := eL.symm i
    σ p.1 p.2.1 p.2.2
  let dInt : WType → Fin L → ℤ := fun σ i => ((dfun σ i).val : ℤ)
  -- Build A_z and B_z
  let m1 : ℕ := (L + 1) * 2
  let kcol : ℕ := L + L + L
  let N2 : ℕ := kcol * 4
  have hm1_pos : 0 < m1 := by dsimp only [m1]; omega
  have hm1_le_N2 : m1 ≤ N2 := by dsimp only [m1, N2, kcol]; omega
  let eM1 : Fin (L + 1) × Fin 2 ≃ Fin m1 := finProdFinEquiv
  let eCol : (Fin L ⊕ Fin L) ⊕ Fin L ≃ Fin kcol :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin L))).trans finSumFinEquiv
  let eN2 : Fin kcol × Fin 4 ≃ Fin N2 := finProdFinEquiv
  let buildA0 : WType → Matrix (Fin (L + 1) × Fin 2) ((Fin L ⊕ Fin L) ⊕ Fin L) ℤ := fun σ =>
    Matrix.of fun ridx cidx =>
      if hrL : ridx.1.val < L then
        let i : Fin L := ⟨ridx.1.val, hrL⟩
        match cidx with
        | Sum.inl (Sum.inl c1) =>
          if ridx.2 = 0 then
            let p1 := eL1.symm i
            let p2 := eL1.symm c1
            if p1.1 = p2.1 then hadamard s p1.2 p2.2 else 0
          else 0
        | Sum.inl (Sum.inr c2) =>
          if ridx.2 = 0 then
            let pi := eL.symm i
            let pc := eL2.symm c2
            if pi.1 = pc.1 ∧ σ pi.1 pi.2.1 pi.2.2 = pc.2.1 then
              weightMat s pc.2.1.val pi.2.1 pc.2.2
            else 0
          else 0
        | Sum.inr c3 =>
          if ridx.2 = 1 ∧ i = c3 then 1 else 0
      else 0
  let buildB0 : WType → Matrix ((Fin L ⊕ Fin L) ⊕ Fin L) (Fin (L + 1) × Fin 2) ℤ := fun σ =>
    Matrix.of fun cidx ridx =>
      if hr0 : 0 < ridx.1.val then
        let j : Fin L := ⟨ridx.1.val - 1, by omega⟩
        match cidx with
        | Sum.inl (Sum.inl c1) =>
          if ridx.2 = 0 then
            let p1 := eL1.symm j
            let p2 := eL1.symm c1
            if p1.1 = p2.1 then hadamard s p1.2 p2.2 else 0
          else 0
        | Sum.inl (Sum.inr c2) =>
          if ridx.2 = 1 then
            let pj := eL.symm j
            let pc := eL2.symm c2
            if pj.1 = pc.1 ∧ σ pj.1 pj.2.1 pj.2.2 = pc.2.1 then
              weightMat s pc.2.1.val pj.2.1 pc.2.2
            else 0
          else 0
        | Sum.inr c3 =>
          if ridx.2 = 1 ∧ j = c3 then 1 else 0
      else 0
  have hAB0 : ∀ σ, buildA0 σ * buildB0 σ = hornerMat (g : ℤ) (dInt σ) := by
    intro σ
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hornerMat, Matrix.of_apply]
    by_cases haL : a.1.val < L
    · by_cases hb0 : 0 < b.1.val
      · let i : Fin L := ⟨a.1.val, haL⟩
        let j : Fin L := ⟨b.1.val - 1, by omega⟩
        have hstep : a.1.val + 1 = b.1.val ↔ i = j := by
          simp only [i, j, Fin.ext_iff]; omega
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        dsimp only at haL hb0 hstep
        fin_cases a2 <;> fin_cases b2 <;> simp only [Fin.zero_eta, Fin.mk_one]
        · -- (0, 0): only Block 1 contributes
          have h2 : ∑ c : Fin L, buildA0 σ (a1, 0) (Sum.inl (Sum.inr c)) *
              buildB0 σ (Sum.inl (Sum.inr c)) (b1, 0) = 0 := by
            apply Finset.sum_eq_zero; intro c _; simp [buildB0, hb0]
          have h3 : ∑ c : Fin L, buildA0 σ (a1, 0) (Sum.inr c) *
              buildB0 σ (Sum.inr c) (b1, 0) = 0 := by
            apply Finset.sum_eq_zero; intro c _; simp [buildA0, haL]
          rw [h2, h3, add_zero, add_zero]
          have h1 : ∑ c : Fin L, buildA0 σ (a1, 0) (Sum.inl (Sum.inl c)) *
              buildB0 σ (Sum.inl (Sum.inl c)) (b1, 0) =
              if i = j then (g : ℤ) else 0 := by
            rw [← eL1.sum_comp]
            rw [Fintype.sum_prod_type]
            have hterm : ∀ (u : Fin B × Fin d0) (q' : Fin g),
                buildA0 σ (a1, 0) (Sum.inl (Sum.inl (eL1 (u, q')))) *
                buildB0 σ (Sum.inl (Sum.inl (eL1 (u, q')))) (b1, 0) =
                if (eL1.symm i).1 = u ∧ (eL1.symm j).1 = u then
                  hadamard s (eL1.symm i).2 q' * hadamard s (eL1.symm j).2 q'
                else 0 := by
              intro u q'
              simp only [buildA0, buildB0, i, j, Matrix.of_apply, haL, hb0, dif_pos, ite_true,
                Equiv.symm_apply_apply]
              split_ifs <;> simp_all
            simp_rw [hterm]
            rw [Finset.sum_eq_single (eL1.symm i).1]
            · by_cases hu : (eL1.symm i).1 = (eL1.symm j).1
              · have hcond : ∀ q' : Fin g, ((eL1.symm i).1 = (eL1.symm i).1 ∧
                    (eL1.symm j).1 = (eL1.symm i).1) := fun _ => ⟨rfl, hu.symm⟩
                have hsum_eq : ∑ q' : Fin g, (if (eL1.symm i).1 = (eL1.symm i).1 ∧
                      (eL1.symm j).1 = (eL1.symm i).1 then
                      hadamard s (eL1.symm i).2 q' * hadamard s (eL1.symm j).2 q' else 0) =
                    ∑ q' : Fin g, hadamard s (eL1.symm i).2 q' * hadamard s (eL1.symm j).2 q' := by
                  apply Finset.sum_congr rfl; intro q' _; rw [if_pos (hcond q')]
                rw [hsum_eq]
                have hhm := congrFun (congrFun (hadamard_mul_transpose s) (eL1.symm i).2) (eL1.symm j).2
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
                  Matrix.one_apply, smul_eq_mul] at hhm
                rw [hhm]
                have hij : i = j ↔ (eL1.symm i).2 = (eL1.symm j).2 := by
                  constructor
                  · intro h; rw [h]
                  · intro h; apply eL1.symm.injective; exact Prod.ext hu h
                by_cases hij' : i = j
                · rw [if_pos hij', if_pos (hij.mp hij')]; simp [g]
                · rw [if_neg hij', if_neg (mt hij.mpr hij')]; simp
              · have hne : i ≠ j := fun h => hu (by rw [h])
                rw [if_neg hne]
                apply Finset.sum_eq_zero; intro q' _
                rw [if_neg (fun h => hu h.2.symm)]
            · intro u _ hu
              apply Finset.sum_eq_zero; intro q' _
              rw [if_neg (fun h => hu h.1.symm)]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [h1]
          by_cases h1' : a1.val + 1 = b1.val
          · rw [dif_pos h1', if_pos (hstep.mp h1')]; simp
          · rw [dif_neg h1', if_neg (fun h => h1' (hstep.mpr h))]
        · -- (0, 1): only Block 2 contributes
          have h1 : ∑ c : Fin L, buildA0 σ (a1, 0) (Sum.inl (Sum.inl c)) *
              buildB0 σ (Sum.inl (Sum.inl c)) (b1, 1) = 0 := by
            apply Finset.sum_eq_zero; intro c _; simp [buildB0, hb0]
          have h3 : ∑ c : Fin L, buildA0 σ (a1, 0) (Sum.inr c) *
              buildB0 σ (Sum.inr c) (b1, 1) = 0 := by
            apply Finset.sum_eq_zero; intro c _; simp [buildA0, haL]
          rw [h1, h3, zero_add, add_zero]
          have h2 : ∑ c : Fin L, buildA0 σ (a1, 0) (Sum.inl (Sum.inr c)) *
              buildB0 σ (Sum.inl (Sum.inr c)) (b1, 1) =
              if i = j then dInt σ i else 0 := by
            rw [← eL2.sum_comp, Fintype.sum_prod_type]
            have hterm : ∀ (blk : Fin B) (hc : Fin g × Fin d0),
                buildA0 σ (a1, 0) (Sum.inl (Sum.inr (eL2 (blk, hc)))) *
                buildB0 σ (Sum.inl (Sum.inr (eL2 (blk, hc)))) (b1, 1) =
                if ((eL.symm i).1 = blk ∧ dfun σ i = hc.1) ∧
                   ((eL.symm j).1 = blk ∧ dfun σ j = hc.1) then
                  weightMat s hc.1.val (eL.symm i).2.1 hc.2 *
                  weightMat s hc.1.val (eL.symm j).2.1 hc.2
                else 0 := by
              intro blk hc
              simp only [buildA0, buildB0, dfun, i, j, Matrix.of_apply, haL, hb0, dif_pos, ite_true,
                Equiv.symm_apply_apply]
              by_cases h1 : (eL.symm ⟨a1.val, haL⟩).1 = blk ∧
                  σ (eL.symm ⟨a1.val, haL⟩).1 (eL.symm ⟨a1.val, haL⟩).2.1 (eL.symm ⟨a1.val, haL⟩).2.2 = hc.1
              · by_cases h2 : (eL.symm ⟨b1.val - 1, by omega⟩).1 = blk ∧
                    σ (eL.symm ⟨b1.val - 1, by omega⟩).1 (eL.symm ⟨b1.val - 1, by omega⟩).2.1
                      (eL.symm ⟨b1.val - 1, by omega⟩).2.2 = hc.1
                · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
                · rw [if_pos h1, if_neg h2, mul_zero, if_neg (fun h => h2 h.2)]
              · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
            simp_rw [Fintype.sum_prod_type, hterm]
            rw [Finset.sum_eq_single (eL.symm i).1]
            · rw [Finset.sum_eq_single (dfun σ i)]
              · by_cases hcond : (eL.symm j).1 = (eL.symm i).1 ∧ dfun σ j = dfun σ i
                · have hsum_eq : ∑ c : Fin d0,
                      (if ((eL.symm i).1 = (eL.symm i).1 ∧ dfun σ i = dfun σ i) ∧
                          ((eL.symm j).1 = (eL.symm i).1 ∧ dfun σ j = dfun σ i) then
                        weightMat s (dfun σ i).val (eL.symm i).2.1 c *
                        weightMat s (dfun σ i).val (eL.symm j).2.1 c else 0) =
                      ∑ c : Fin d0, weightMat s (dfun σ i).val (eL.symm i).2.1 c *
                        weightMat s (dfun σ i).val (eL.symm j).2.1 c := by
                    apply Finset.sum_congr rfl; intro c _
                    rw [if_pos ⟨⟨rfl, rfl⟩, hcond⟩]
                  rw [hsum_eq]
                  have hwm := congrFun (congrFun (weightMat_mul_transpose s (dfun σ i).val (dfun σ i).isLt)
                    (eL.symm i).2.1) (eL.symm j).2.1
                  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
                    Matrix.one_apply, smul_eq_mul] at hwm
                  rw [hwm]
                  have hij : i = j ↔ (eL.symm i).2.1 = (eL.symm j).2.1 := by
                    constructor
                    · intro h; rw [h]
                    · intro hsub
                      apply eL.symm.injective
                      refine Prod.ext hcond.1.symm (Prod.ext hsub ?_)
                      have hperm : σ (eL.symm i).1 (eL.symm i).2.1 (eL.symm i).2.2 =
                          σ (eL.symm i).1 (eL.symm i).2.1 (eL.symm j).2.2 := by
                        have hdi : dfun σ i = σ (eL.symm i).1 (eL.symm i).2.1 (eL.symm i).2.2 := rfl
                        have hdj : dfun σ j = σ (eL.symm j).1 (eL.symm j).2.1 (eL.symm j).2.2 := rfl
                        rw [← hdi, ← hcond.2, hdj, hcond.1, ← hsub]
                      exact (σ (eL.symm i).1 (eL.symm i).2.1).injective hperm
                  by_cases hij' : i = j
                  · rw [if_pos hij', if_pos (hij.mp hij')]; simp [dInt]
                  · rw [if_neg hij', if_neg (mt hij.mpr hij')]; simp
                · have hne : i ≠ j := fun h => hcond (by rw [h]; exact ⟨rfl, rfl⟩)
                  rw [if_neg hne]
                  apply Finset.sum_eq_zero; intro c _
                  rw [if_neg (fun h => hcond h.2)]
              · intro h' _ hh'
                apply Finset.sum_eq_zero; intro c _
                rw [if_neg (fun h => hh' h.1.2.symm)]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · intro blk _ hblk
              apply Finset.sum_eq_zero; intro h' _
              apply Finset.sum_eq_zero; intro c _
              rw [if_neg (fun h => hblk h.1.1.symm)]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [h2]
          by_cases h1' : a1.val + 1 = b1.val
          · rw [dif_pos h1', if_pos (hstep.mp h1')]; simp [i]
          · rw [dif_neg h1', if_neg (fun h => h1' (hstep.mpr h))]
        · -- (1, 0): all 0
          have h1 : ∑ c : Fin L, buildA0 σ (a1, 1) (Sum.inl (Sum.inl c)) *
              buildB0 σ (Sum.inl (Sum.inl c)) (b1, 0) = 0 := by
            apply Finset.sum_eq_zero; intro c _; simp [buildA0, haL]
          have h2 : ∑ c : Fin L, buildA0 σ (a1, 1) (Sum.inl (Sum.inr c)) *
              buildB0 σ (Sum.inl (Sum.inr c)) (b1, 0) = 0 := by
            apply Finset.sum_eq_zero; intro c _; simp [buildA0, haL]
          have h3 : ∑ c : Fin L, buildA0 σ (a1, 1) (Sum.inr c) *
              buildB0 σ (Sum.inr c) (b1, 0) = 0 := by
            apply Finset.sum_eq_zero; intro c _; simp [buildB0, hb0]
          rw [h1, h2, h3, zero_add, add_zero]
          by_cases h1' : a1.val + 1 = b1.val
          · rw [dif_pos h1']; simp [show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]
          · rw [dif_neg h1']
        · -- (1, 1): only Block 3 contributes
          have h1 : ∑ c : Fin L, buildA0 σ (a1, 1) (Sum.inl (Sum.inl c)) *
              buildB0 σ (Sum.inl (Sum.inl c)) (b1, 1) = 0 := by
            apply Finset.sum_eq_zero; intro c _; simp [buildA0, haL]
          have h2 : ∑ c : Fin L, buildA0 σ (a1, 1) (Sum.inl (Sum.inr c)) *
              buildB0 σ (Sum.inl (Sum.inr c)) (b1, 1) = 0 := by
            apply Finset.sum_eq_zero; intro c _; simp [buildA0, haL]
          rw [h1, h2, zero_add, zero_add]
          rw [Finset.sum_eq_single i]
          · simp only [buildA0, buildB0, i, j, Matrix.of_apply, haL, hb0, dif_pos, ite_true,
              true_and, one_mul]
            by_cases h1' : a1.val + 1 = b1.val
            · have hij : (⟨b1.val - 1, by omega⟩ : Fin L) = ⟨a1.val, haL⟩ := Fin.ext (by dsimp only; omega)
              rw [dif_pos h1', if_pos hij]; simp
            · have hij : (⟨b1.val - 1, by omega⟩ : Fin L) ≠ ⟨a1.val, haL⟩ := by
                intro h; apply h1'; have := congrArg Fin.val h; dsimp only at this; omega
              rw [dif_neg h1', if_neg hij]
          · intro c _ hc; simp [buildA0, haL, i, hc.symm]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
      · have hne : a.1.val + 1 ≠ b.1.val := by omega
        rw [dif_neg hne]
        have hzero : ∀ c, buildB0 σ c b = 0 := fun c => by
          simp only [buildB0, Matrix.of_apply, dif_neg hb0]
        simp [hzero]
    · have hne : a.1.val + 1 ≠ b.1.val := by omega
      rw [dif_neg hne]
      have hzero : ∀ c, buildA0 σ a c = 0 := fun c => by
        simp only [buildA0, Matrix.of_apply, dif_neg haL]
      simp [hzero]
  -- Reindex buildA0, buildB0 to Fin m1 and Fin kcol, then inflate and twoLift
  let buildA : WType → Matrix (Fin m1) (Fin kcol) ℤ := fun σ => (buildA0 σ).reindex eM1 eCol
  let buildB : WType → Matrix (Fin kcol) (Fin m1) ℤ := fun σ => (buildB0 σ).reindex eCol eM1
  have hbuildA_vals : ∀ σ i j, buildA σ i j = -1 ∨ buildA σ i j = 0 ∨ buildA σ i j = 1 := by
    intro σ i j
    simp only [buildA, buildA0, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    by_cases hrL : (eM1.symm i).1.val < L
    · rw [dif_pos hrL]
      rcases eCol.symm j with (c1 | c2) | c3
      · dsimp only
        by_cases h0 : (eM1.symm i).2 = 0
        · rw [if_pos h0]; split_ifs; exact hadamard_vals s _ _; exact Or.inr (Or.inl rfl)
        · rw [if_neg h0]; exact Or.inr (Or.inl rfl)
      · dsimp only
        by_cases h0 : (eM1.symm i).2 = 0
        · rw [if_pos h0]; split_ifs; exact weightMat_vals s _ _ _; exact Or.inr (Or.inl rfl)
        · rw [if_neg h0]; exact Or.inr (Or.inl rfl)
      · dsimp only; split_ifs <;> simp
    · rw [dif_neg hrL]; exact Or.inr (Or.inl rfl)
  have hbuildB_vals : ∀ σ i j, buildB σ i j = -1 ∨ buildB σ i j = 0 ∨ buildB σ i j = 1 := by
    intro σ i j
    simp only [buildB, buildB0, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    by_cases hr0 : 0 < (eM1.symm j).1.val
    · rw [dif_pos hr0]
      rcases eCol.symm i with (c1 | c2) | c3
      · dsimp only
        by_cases h0 : (eM1.symm j).2 = 0
        · rw [if_pos h0]; split_ifs; exact hadamard_vals s _ _; exact Or.inr (Or.inl rfl)
        · rw [if_neg h0]; exact Or.inr (Or.inl rfl)
      · dsimp only
        by_cases h1 : (eM1.symm j).2 = 1
        · rw [if_pos h1]; split_ifs; exact weightMat_vals s _ _ _; exact Or.inr (Or.inl rfl)
        · rw [if_neg h1]; exact Or.inr (Or.inl rfl)
      · dsimp only; split_ifs <;> simp
    · rw [dif_neg hr0]; exact Or.inr (Or.inl rfl)
  let At : WType → Matrix (Fin m1) (Fin N2) ℤ := fun σ =>
    (inflateA (buildA σ)).reindex (Equiv.refl (Fin m1)) eN2
  let Bt : WType → Matrix (Fin N2) (Fin m1) ℤ := fun σ =>
    (inflateB (buildB σ)).reindex eN2 (Equiv.refl (Fin m1))
  let Cz : WType → Matrix (Fin m1) (Fin m1) ℤ := fun σ =>
    (hornerMat (g : ℤ) (dInt σ)).reindex eM1 eM1
  have hAtBt : ∀ σ, At σ * Bt σ = (4 : ℤ) • Cz σ := by
    intro σ
    have hmul1 : At σ * Bt σ = inflateA (buildA σ) * inflateB (buildB σ) := by
      ext i j
      simp only [At, Bt, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.coe_refl, id_eq]
      exact eN2.symm.sum_comp (fun x => inflateA (buildA σ) i x * inflateB (buildB σ) x j)
    rw [hmul1, inflateA_mul_inflateB _ _ (hbuildA_vals σ) (hbuildB_vals σ)]
    congr 1
    dsimp only [buildA, buildB, Cz]
    rw [reindex_mul_self, hAB0 σ]
  -- Nilpotency and sqCharMat det & adjugate of 4 • Cz σ
  let a0 : Fin m1 := eM1 (⟨0, Nat.zero_lt_succ L⟩, 0)
  let b0 : Fin m1 := eM1 (⟨L, Nat.lt_succ_self L⟩, 1)
  let zval0 : WType → ℤ := fun σ => ∑ j : Fin L, dInt σ j * (g : ℤ) ^ j.val
  have hsqDet : ∀ σ, (sqCharMat ((4 : ℤ) • Cz σ)).det = Polynomial.X ^ (2 * m1) :=
    fun σ => (horner_sqCharMat_adj (g : ℤ) (dInt σ)).1
  have hsqAdj : ∀ σ, (sqCharMat ((4 : ℤ) • Cz σ)).adjugate a0 b0 =
      Polynomial.C ((4 : ℤ) ^ L * zval0 σ) * Polynomial.X ^ (2 * m1 - 2 * L - 2) :=
    fun σ => (horner_sqCharMat_adj (g : ℤ) (dInt σ)).2
  -- Assemble S_z and M_z = twoLift S_z
  let Sz : WType → Matrix (Fin m1 ⊕ Fin N2) (Fin m1 ⊕ Fin N2) ℤ := fun σ => bipMat (At σ) (Bt σ)
  have hSz_vals : ∀ σ i j, Sz σ i j = -1 ∨ Sz σ i j = 0 ∨ Sz σ i j = 1 := by
    intro σ i j
    rcases i with i | i <;> rcases j with j | j
    · simp [Sz, bipMat]
    · rcases inflateAVal_pm1 (buildA σ i (eN2.symm j).1) (eN2.symm j).2 with h | h <;>
        simp [Sz, bipMat, At, inflateA, h]
    · rcases inflateBVal_pm1 (buildB σ (eN2.symm i).1 j) (eN2.symm i).2 with h | h <;>
        simp [Sz, bipMat, Bt, inflateB, h]
    · simp [Sz, bipMat]
  let absConst : Matrix (Fin m1 ⊕ Fin N2) (Fin m1 ⊕ Fin N2) ℤ :=
    bipMat (Matrix.of fun (_ : Fin m1) (_ : Fin N2) => (1 : ℤ))
           (Matrix.of fun (_ : Fin N2) (_ : Fin m1) => (1 : ℤ))
  have habsSz : ∀ σ, absPart (Sz σ) = absConst := by
    intro σ
    ext (i | i) (j | j)
    · simp [absPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H2.posPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H2.negPart, Sz, absConst, bipMat]
    · have hval := inflateAVal_pm1 (buildA σ i (eN2.symm j).1) (eN2.symm j).2
      rcases hval with h | h <;>
        simp [absPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H2.posPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H2.negPart,
          Sz, absConst, bipMat, At, inflateA, h]
    · have hval := inflateBVal_pm1 (buildB σ (eN2.symm i).1 j) (eN2.symm i).2
      rcases hval with h | h <;>
        simp [absPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H2.posPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H2.negPart,
          Sz, absConst, bipMat, Bt, inflateB, h]
    · simp [absPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H2.posPart, OMA.P_mo_347272_R1_H1_R1_H2_R2_H2.negPart, Sz, absConst, bipMat]
  have habsChar : absConst.charpoly =
      Polynomial.X ^ (N2 + m1 - 2) * (Polynomial.X ^ 2 - Polynomial.C ((m1 : ℤ) * (N2 : ℤ))) := by
    dsimp only [absConst]
    rw [bipMat_charpoly hm1_le_N2]
    have hJJ : Matrix.of (fun (_ : Fin m1) (_ : Fin N2) => (1 : ℤ)) *
        Matrix.of (fun (_ : Fin N2) (_ : Fin m1) => (1 : ℤ)) =
        Matrix.of (fun (_ _ : Fin m1) => (N2 : ℤ)) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hJJ, sqCharMat_allOnes_det' hm1_pos, ← mul_assoc, ← pow_add]
    congr 2; omega
  let r2 : ℕ := (m1 + N2) + (m1 + N2)
  have hr2 : r2 ≤ r / 3 := by dsimp only [r2, m1, N2, kcol]; omega
  let eR2 : (Fin m1 ⊕ Fin N2) ⊕ (Fin m1 ⊕ Fin N2) ≃ Fin r2 :=
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
  let M : Fin Kz → Matrix (Fin r2) (Fin r2) ℤ := fun iz => (twoLift (Sz (eW iz))).reindex eR2 eR2
  let a : Fin r2 := eR2 (Sum.inl (Sum.inl a0))
  let b : Fin r2 := eR2 (Sum.inl (Sum.inl b0))
  let s2 : ℕ := 2 * N2 + 2 * m1 - 2
  let s3 : ℕ := 2 * N2 + 2 * m1 - 2 * L - 3
  let c2 : ℤ := (m1 : ℤ) * (N2 : ℤ)
  let Pstar : Polynomial ℤ :=
    Polynomial.X ^ (N2 + m1) * absConst.charmatrix.adjugate (Sum.inl a0) (Sum.inl b0)
  let Jpol : Polynomial ℤ :=
    Polynomial.C ((4 : ℤ) ^ L) *
      (Polynomial.X ^ s3 * (Polynomial.X ^ 2 - Polynomial.C c2))
  let zval : Fin Kz → ℤ := fun iz => zval0 (eW iz)
  -- Lower bound Kz >= r ^ (r / 4000)
  have hKz_bound : r ^ (r / 4000) ≤ Kz := by
    have hfac := factorial_lower g
    have h1 : (g / 2) ^ ((g / 2) * (B * d0)) ≤ Kz := by
      dsimp only [Kz]
      rw [pow_mul]
      exact Nat.pow_le_pow_left hfac _
    have hr_le_g5 : r ≤ (g / 2) ^ 5 := by
      have hge : 65536 ≤ g / 2 := by omega
      have h2g : 2 * g = 4 * (g / 2) := by
        have heven : 2 ∣ g := by dsimp only [g]; exact dvd_pow_self 2 (by omega)
        omega
      have hr1 : r < 200 * (2 * g) ^ 4 + 200 := by omega
      have hpow4 : (2 * g) ^ 4 = 256 * (g / 2) ^ 4 := by rw [h2g]; ring
      have hpow5 : (g / 2) ^ 5 = (g / 2) * (g / 2) ^ 4 := by ring
      have hmul : 65536 * (g / 2) ^ 4 ≤ (g / 2) * (g / 2) ^ 4 :=
        Nat.mul_le_mul_right _ hge
      have h4pos : 1 ≤ (g / 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      rw [hpow4] at hr1
      rw [hpow5]
      omega
    have hexp : 5 * (r / 4000) ≤ (g / 2) * (B * d0) := by
      have hL_eq : L = B * d0 * g := by dsimp only [L, q]; ring
      have h2L : L = 2 * ((g / 2) * (B * d0)) := by
        have heven : 2 ∣ g := by dsimp only [g]; exact dvd_pow_self 2 (by omega)
        have hg2 : g = 2 * (g / 2) := (Nat.mul_div_cancel' heven).symm
        calc L = B * d0 * g := hL_eq
          _ = B * d0 * (2 * (g / 2)) := congrArg (fun t => B * d0 * t) hg2
          _ = 2 * ((g / 2) * (B * d0)) := by ring
      have h10 : 10 * (r / 4000) ≤ L := by have := hL_ge; omega
      omega
    calc r ^ (r / 4000) ≤ ((g / 2) ^ 5) ^ (r / 4000) := Nat.pow_le_pow_left hr_le_g5 _
      _ = (g / 2) ^ (5 * (r / 4000)) := by rw [← pow_mul]
      _ ≤ (g / 2) ^ ((g / 2) * (B * d0)) := Nat.pow_le_pow_right (by omega) hexp
      _ ≤ Kz := h1
  refine ⟨r2, Kz, s2, s3, c2, M, a, b, Pstar, Jpol, zval, hr2, hKz_bound, hKz_pos,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- r <= c2 = m1 * N2
    dsimp only [c2, m1, N2, kcol]
    have h1 : (2 * (r / 400 + 1) : ℤ) ≤ ((L + 1) * 2 : ℕ) := by exact_mod_cast (show 2 * (r / 400 + 1) ≤ (L + 1) * 2 by omega)
    have h2 : (12 * (r / 400) : ℤ) ≤ ((L + L + L) * 4 : ℕ) := by exact_mod_cast (show 12 * (r / 400) ≤ (L + L + L) * 4 by omega)
    have h3 : (1000 : ℤ) ≤ (2 * (r / 400 + 1) : ℤ) := by omega
    have h4 : (r : ℤ) ≤ 1000 * (12 * (r / 400) : ℤ) := by omega
    have h5 : (1000 : ℤ) * (12 * (r / 400) : ℤ) ≤ (2 * (r / 400 + 1) : ℤ) * (12 * (r / 400) : ℤ) :=
      mul_le_mul_of_nonneg_right h3 (by omega)
    have h6 : (2 * (r / 400 + 1) : ℤ) * (12 * (r / 400) : ℤ) ≤ (((L + 1) * 2 : ℕ) : ℤ) * (((L + L + L) * 4 : ℕ) : ℤ) :=
      mul_le_mul h1 h2 (by omega) (by omega)
    omega
  · -- c2 <= (4r + 4)^2
    dsimp only [c2, m1, N2, kcol]
    have h1 : (((L + 1) * 2 : ℕ) : ℤ) ≤ 4 * (r : ℤ) + 4 := by omega
    have h2 : (((L + L + L) * 4 : ℕ) : ℤ) ≤ 4 * (r : ℤ) + 4 := by omega
    have h3 : (((L + 1) * 2 : ℕ) : ℤ) * (((L + L + L) * 4 : ℕ) : ℤ) ≤ (4 * (r : ℤ) + 4) * (4 * (r : ℤ) + 4) :=
      mul_le_mul h1 h2 (by omega) (by omega)
    rw [sq]; exact h3
  · dsimp only [s2, r2]; omega
  · dsimp only [s3, r2, m1, N2, kcol]; omega
  · intro iz i j
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact twoLift_bits (Sz (eW iz)) _ _
  · -- charpoly
    intro iz
    dsimp only [M, s2, c2]
    rw [Matrix.charpoly_reindex, twoLift_charpoly (Sz (eW iz)) (hSz_vals (eW iz)),
      habsSz (eW iz), habsChar, bipMat_charpoly hm1_le_N2, hAtBt (eW iz), hsqDet (eW iz)]
    have hexp : N2 + m1 - 2 + (N2 - m1 + 2 * m1) = 2 * N2 + 2 * m1 - 2 := by omega
    calc Polynomial.X ^ (N2 + m1 - 2) * (Polynomial.X ^ 2 - Polynomial.C ((m1 : ℤ) * (N2 : ℤ))) *
            (Polynomial.X ^ (N2 - m1) * Polynomial.X ^ (2 * m1))
        = Polynomial.X ^ (N2 + m1 - 2 + (N2 - m1 + 2 * m1)) *
            (Polynomial.X ^ 2 - Polynomial.C ((m1 : ℤ) * (N2 : ℤ))) := by
          simp only [pow_add]; ring
      _ = Polynomial.X ^ (2 * N2 + 2 * m1 - 2) *
            (Polynomial.X ^ 2 - Polynomial.C ((m1 : ℤ) * (N2 : ℤ))) := by rw [hexp]
  · -- 2 * adjugate = Pstar + z * Jpol
    intro iz
    have hre : (M iz).charmatrix.adjugate a b =
        (twoLift (Sz (eW iz))).charmatrix.adjugate (Sum.inl (Sum.inl a0)) (Sum.inl (Sum.inl b0)) := by
      dsimp only [M, a, b]
      have hch : ((twoLift (Sz (eW iz))).reindex eR2 eR2).charmatrix =
          (twoLift (Sz (eW iz))).charmatrix.reindex eR2 eR2 := by
        ext x y; by_cases hxy : x = y <;> simp [Matrix.charmatrix_apply, Matrix.reindex_apply, hxy]
      rw [hch, Matrix.adjugate_reindex]
      simp [Matrix.reindex_apply]
    rw [hre, twoLift_adjugate (Sz (eW iz)) (hSz_vals (eW iz)) (Sum.inl a0) (Sum.inl b0),
      habsSz (eW iz), habsChar, bipMat_charpoly hm1_le_N2 (At (eW iz)) (Bt (eW iz)),
      bipMat_adjugate hm1_le_N2 (At (eW iz)) (Bt (eW iz)),
      hAtBt (eW iz), hsqDet (eW iz), hsqAdj (eW iz)]
    dsimp only [Pstar, Jpol, s3, c2, zval]
    have he1 : N2 - m1 + 2 * m1 = N2 + m1 := by omega
    have he2 : N2 + m1 - 2 + (N2 - m1 + 1 + (2 * m1 - 2 * L - 2)) =
        2 * N2 + 2 * m1 - 2 * L - 3 := by dsimp only [m1]; omega
    rw [← pow_add, he1]
    have hrhs : Polynomial.X ^ (N2 + m1 - 2) * (Polynomial.X ^ 2 - Polynomial.C ((m1 : ℤ) * (N2 : ℤ))) *
            (Polynomial.X ^ (N2 - m1 + 1) *
              (Polynomial.C ((4 : ℤ) ^ L * zval0 (eW iz)) * Polynomial.X ^ (2 * m1 - 2 * L - 2))) =
        Polynomial.C (zval0 (eW iz)) * (Polynomial.C ((4 : ℤ) ^ L) *
            (Polynomial.X ^ (2 * N2 + 2 * m1 - 2 * L - 3) *
              (Polynomial.X ^ 2 - Polynomial.C ((m1 : ℤ) * (N2 : ℤ))))) := by
      calc Polynomial.X ^ (N2 + m1 - 2) * (Polynomial.X ^ 2 - Polynomial.C ((m1 : ℤ) * (N2 : ℤ))) *
              (Polynomial.X ^ (N2 - m1 + 1) *
                (Polynomial.C ((4 : ℤ) ^ L * zval0 (eW iz)) * Polynomial.X ^ (2 * m1 - 2 * L - 2)))
          = Polynomial.C (zval0 (eW iz)) * (Polynomial.C ((4 : ℤ) ^ L) *
              (Polynomial.X ^ (N2 + m1 - 2 + (N2 - m1 + 1 + (2 * m1 - 2 * L - 2))) *
                (Polynomial.X ^ 2 - Polynomial.C ((m1 : ℤ) * (N2 : ℤ))))) := by
            simp only [map_mul, pow_add]; ring
        _ = Polynomial.C (zval0 (eW iz)) * (Polynomial.C ((4 : ℤ) ^ L) *
              (Polynomial.X ^ (2 * N2 + 2 * m1 - 2 * L - 3) *
                (Polynomial.X ^ 2 - Polynomial.C ((m1 : ℤ) * (N2 : ℤ))))) := by rw [he2]
    rw [hrhs]
  · -- Jpol ≠ 0
    dsimp only [Jpol]
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr (by positivity))
      (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero)
  · -- Pstar.natDegree <= 2 * r
    dsimp only [Pstar]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X_pow]
    -- absConst has size m1 + N2
    have hadj_deg : (absConst.charmatrix.adjugate (Sum.inl a0) (Sum.inl b0)).natDegree ≤ m1 + N2 := by
      have hre : absConst.charmatrix.adjugate (Sum.inl a0) (Sum.inl b0) =
          (absConst.reindex finSumFinEquiv finSumFinEquiv).charmatrix.adjugate
            (finSumFinEquiv (Sum.inl a0)) (finSumFinEquiv (Sum.inl b0)) := by
        have hch : (absConst.reindex finSumFinEquiv finSumFinEquiv).charmatrix =
            absConst.charmatrix.reindex finSumFinEquiv finSumFinEquiv := by
          ext x y; by_cases hxy : x = y <;> simp [Matrix.charmatrix_apply, Matrix.reindex_apply, hxy]
        rw [hch, Matrix.adjugate_reindex]; simp [Matrix.reindex_apply]
      rw [hre]
      exact charmatrix_adjugate_natDegree_le _ _ _
    dsimp only [r2] at hr2
    omega
  · -- Jpol.natDegree <= 2 * r
    dsimp only [Jpol]
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.X ^ 2 - Polynomial.C c2 : Polynomial ℤ).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    dsimp only [s3, m1, N2, kcol]; omega
  · -- Pstar coeff bound
    intro d
    dsimp only [Pstar]
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs
    · have hre : absConst.charmatrix.adjugate (Sum.inl a0) (Sum.inl b0) =
          (absConst.reindex finSumFinEquiv finSumFinEquiv).charmatrix.adjugate
            (finSumFinEquiv (Sum.inl a0)) (finSumFinEquiv (Sum.inl b0)) := by
        have hch : (absConst.reindex finSumFinEquiv finSumFinEquiv).charmatrix =
            absConst.charmatrix.reindex finSumFinEquiv finSumFinEquiv := by
          ext x y; by_cases hxy : x = y <;> simp [Matrix.charmatrix_apply, Matrix.reindex_apply, hxy]
        rw [hch, Matrix.adjugate_reindex]; simp [Matrix.reindex_apply]
      rw [hre]
      have hbits : ∀ i j, (absConst.reindex finSumFinEquiv finSumFinEquiv) i j = 0 ∨
          (absConst.reindex finSumFinEquiv finSumFinEquiv) i j = 1 := by
        intro i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, absConst, bipMat]
        rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
      calc |((absConst.reindex finSumFinEquiv finSumFinEquiv).charmatrix.adjugate
              (finSumFinEquiv (Sum.inl a0)) (finSumFinEquiv (Sum.inl b0))).coeff (d - (N2 + m1))|
          ≤ (2 * ((m1 + N2 : ℕ) : ℤ) + 2) ^ (m1 + N2) :=
            charmatrix_adjugate_zeroOne_coeff_bound _ hbits _ _ _
        _ ≤ (4 * (r : ℤ) + 4) ^ (2 * r) := by
            have h1 : 2 * ((m1 + N2 : ℕ) : ℤ) + 2 ≤ 4 * (r : ℤ) + 4 := by dsimp only [r2] at hr2; omega
            calc (2 * ((m1 + N2 : ℕ) : ℤ) + 2) ^ (m1 + N2)
                ≤ (4 * (r : ℤ) + 4) ^ (m1 + N2) := pow_le_pow_left₀ (by positivity) h1 _
              _ ≤ (4 * (r : ℤ) + 4) ^ (2 * r) := pow_le_pow_right₀ (by omega) (by dsimp only [r2] at hr2; omega)
    · positivity
  · -- Jpol coeff bound
    intro d
    have hc2_le : c2 ≤ (4 * (r : ℤ) + 4) ^ 2 := by
      dsimp only [c2, m1, N2, kcol]
      have ha : (((L + 1) * 2 : ℕ) : ℤ) ≤ 4 * (r : ℤ) + 4 := by omega
      have hb : (((L + L + L) * 4 : ℕ) : ℤ) ≤ 4 * (r : ℤ) + 4 := by omega
      rw [sq]; exact mul_le_mul ha hb (by omega) (by omega)
    exact horner_jpol_coeff_bound (by omega) (by dsimp only [c2]; positivity) hc2_le d
  · -- Injectivity of zval
    intro i1 i2 heq
    apply eW.injective
    have hd_eq : dfun (eW i1) = dfun (eW i2) := base_g_injective (by omega) heq
    funext blk sub
    apply Equiv.ext
    intro pos
    have hval := congrFun hd_eq (eL (blk, sub, pos))
    simpa [dfun] using hval
  · -- |zval iz| <= (4r + 4)^r
    intro iz
    have hglt : (g : ℤ) ≤ 4 * (r : ℤ) + 4 := by
      have : g ≤ r / 200 := le_trans (le_self_pow₀ (by omega) (by norm_num)) hg4_le
      omega
    exact horner_zval_bound (by omega) hglt (dfun (eW iz))

end OMA.P_mo_347272_R1_H1_R1_H2_R2_H2

theorem OMA.solution : OMA.R_mo_347272_R1_H1_R1_H2_R2.H2 :=
  OMA.P_mo_347272_R1_H1_R1_H2_R2_H2.main
