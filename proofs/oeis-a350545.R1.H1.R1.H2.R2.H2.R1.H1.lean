import OMAReductions.R_oeis_a350545_R1_H1_R1_H2_R2_H2_R1

-- Credit: @JJYYY-JJY
-- Source: https://oeis.org/A350545 (Giorgos Kalogeropoulos).
-- Witnesses: https://oeis.org/A013646/b013646.txt (Patrick McKinley, T. D. Noe).
-- The kernel checks each witness from the recurrence; no minimality of the
-- tabulated radicands is assumed or needed.

open OMA.S_oeis_a350545

-- Starting at (m,d), success means that the FIRST subsequent denominator
-- equal to 1 occurs after exactly the given number of steps.
private def returnsAt (k r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | l+1, m, d =>
    let u := d * ((r + m) / d) - m
    let v := (k - u*u) / d
    if v == 1 then l == 0 else returnsAt k r l u v

private lemma returnsAt_spec (k t l : ℕ)
    (h : returnsAt k k.sqrt l (cfState k t).1 (cfState k t).2 = true) :
    t < t+l ∧ (cfState k (t+l)).2 = 1 ∧
      ∀ j : ℕ, t < j → j < t+l → (cfState k j).2 ≠ 1 := by
  induction l generalizing t with
  | zero => simp [returnsAt] at h
  | succ l ih =>
    rw [returnsAt] at h
    change (if (cfState k (t+1)).2 == 1 then l == 0 else
      returnsAt k k.sqrt l (cfState k (t+1)).1 (cfState k (t+1)).2) = true at h
    split at h
    next he =>
      have hd := eq_of_beq he
      have hl := eq_of_beq h
      subst l
      exact ⟨by omega, hd, fun j hj hj' ↦ by omega⟩
    next he =>
      have hd : (cfState k (t+1)).2 ≠ 1 := by simpa using he
      obtain ⟨_, endpt, avoid⟩ := ih (t+1) h
      rw [show t + l.succ = t + 1 + l by omega]
      refine ⟨by omega, endpt, fun j lo hi ↦ ?_⟩
      by_cases hj : j = t + 1
      · exact hj.symm ▸ hd
      · exact avoid j (by omega) hi

private lemma exact_period (k p : ℕ) (h : returnsAt k k.sqrt p 0 1 = true) : period k = p := by
  have spec := returnsAt_spec k 0 p h
  simp only [Nat.zero_add] at spec
  let S := {i : ℕ | 0 < i ∧ (cfState k i).2 = 1}
  have mem : p ∈ S := ⟨spec.1, spec.2.1⟩
  have hit : sInf S ∈ S := Nat.sInf_mem ⟨_, mem⟩
  exact le_antisymm (Nat.sInf_le mem) (le_of_not_gt fun lt ↦ spec.2.2 _ hit.1 lt hit.2)

-- A slot below p gives a proper factor instead of a radicand. This also
-- certifies that the table does not skip any prime. Cap the Fibonacci
-- computation at indices 15 and 31, using monotonicity for larger p.
private def slot (p k : ℕ) : Bool :=
  if k < p then decide (1 < k ∧ p % k = 0) else
    decide (k.sqrt * k.sqrt ≠ k ∧ k < (if p < 33 then 1220 else 2692538)) &&
      returnsAt k k.sqrt p 0 1

private def checkRows : ℕ → List ℕ → Bool
  | _, [] => true
  | p, k :: ks => slot p k && checkRows (p+1) ks

private def Covers (a b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → a ≤ p → p < b →
    ∃ k : ℕ, ¬ IsSquare k ∧ period k = p ∧ k < 2 * Nat.fib (p - 2)

private lemma checked (a : ℕ) (ks : List ℕ) (lo : 17 ≤ a) (ok : checkRows a ks = true) :
    Covers a (a + ks.length) := by
  intro p hp h₁ h₂
  induction ks generalizing a with
  | nil => simp at h₂; omega
  | cons k ks ih =>
    rw [checkRows, Bool.and_eq_true] at ok
    rw [List.length_cons] at h₂
    by_cases pa : p = a
    · subst a
      have s := ok.1
      unfold slot at s
      split at s
      next lt =>
        obtain ⟨nonunit, divides⟩ := of_decide_eq_true s
        exact False.elim (Nat.not_prime_of_dvd_of_ne (Nat.dvd_of_mod_eq_zero divides)
          (by omega) lt.ne hp)
      next =>
        rw [Bool.and_eq_true] at s
        obtain ⟨bound, hit⟩ := s
        obtain ⟨ns, small⟩ := of_decide_eq_true bound
        refine ⟨k, ?_, exact_period k p hit, ?_⟩
        · rintro ⟨i, hi⟩
          exact ns ((Nat.exists_mul_self _).mp ⟨i, hi.symm⟩)
        · split at small
          · have h := Nat.fib_mono (show 15 ≤ p - 2 by omega)
            rw [show Nat.fib 15 = 610 by decide +kernel] at h
            omega
          · have h := Nat.fib_mono (show 31 ≤ p - 2 by omega)
            rw [show Nat.fib 31 = 1346269 by decide +kernel] at h
            omega
    · exact ih (a+1) (by omega) ok.2 (by omega) (by omega)

private lemma combine {a b c : ℕ} (l : Covers a b) (r : Covers b c) : Covers a c := by
  intro p hp lo hi
  rcases lt_or_ge p b with h | h
  · exact l p hp lo h
  · exact r p hp h hi

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block17 : Covers 17 117 :=
  checked 17
    [157, 2, 337, 2, 3, 2, 586, 2, 5, 2, 3, 2, 821, 2, 601, 2, 3, 2, 5, 2, 421, 2, 3, 2,
     1117, 2, 1153, 2, 3, 2, 1069, 2, 7, 2, 3, 2, 1669, 2, 5, 2, 3, 2, 2137, 2, 2053, 2,
     3, 2, 5, 2, 1381, 2, 3, 2, 3733, 2, 3541, 2, 3, 2, 7, 2, 1621, 2, 3, 2, 4657, 2, 5,
     2, 3, 2, 2389, 2, 7, 2, 3, 2, 5, 2, 4561, 2, 3, 2, 6577, 2, 3061, 2, 3, 2, 4261, 2,
     5209, 2, 3, 2, 6121, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block117 : Covers 117 217 :=
  checked 117
    [3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 6781, 2, 3, 2, 8317, 2, 7, 2, 3, 2, 7621, 2, 6661, 2,
     3, 2, 11, 2, 5, 2, 3, 2, 6301, 2, 7561, 2, 3, 2, 5, 2, 7549, 2, 3, 2, 7, 2, 15817,
     2, 3, 2, 9241, 2, 13, 2, 3, 2, 9349, 2, 5, 2, 3, 2, 12853, 2, 8269, 2, 3, 2, 5, 2,
     11, 2, 3, 2, 11701, 2, 16729, 2, 3, 2, 14449, 2, 23017, 2, 3, 2, 7, 2, 5, 2, 3, 2,
     11, 2, 31573, 2, 3, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block217 : Covers 217 317 :=
  checked 217
    [7, 2, 3, 2, 13, 2, 16249, 2, 3, 2, 17509, 2, 15541, 2, 3, 2, 17029, 2, 5, 2, 3, 2,
     12541, 2, 20773, 2, 3, 2, 5, 2, 13, 2, 3, 2, 14221, 2, 11, 2, 3, 2, 13381, 2, 7, 2,
     3, 2, 22369, 2, 5, 2, 3, 2, 29389, 2, 18181, 2, 3, 2, 5, 2, 25321, 2, 3, 2, 17341,
     2, 46261, 2, 3, 2, 7, 2, 17, 2, 3, 2, 26881, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2,
     31189, 2, 3, 2, 34729, 2, 30241, 2, 3, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block317 : Covers 317 417 :=
  checked 317
    [33181, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 45289, 2, 3, 2, 5, 2, 32029, 2, 3,
     2, 11, 2, 7, 2, 3, 2, 38329, 2, 37321, 2, 3, 2, 56929, 2, 5, 2, 3, 2, 30781, 2, 19,
     2, 3, 2, 5, 2, 82561, 2, 3, 2, 7, 2, 65437, 2, 3, 2, 13, 2, 46141, 2, 3, 2, 53197,
     2, 5, 2, 3, 2, 32341, 2, 17, 2, 3, 2, 5, 2, 47161, 2, 3, 2, 75553, 2, 13, 2, 3, 2,
     11, 2, 56701, 2, 3, 2, 7, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block417 : Covers 417 517 :=
  checked 417
    [3, 2, 48409, 2, 58549, 2, 3, 2, 5, 2, 7, 2, 3, 2, 48889, 2, 54421, 2, 3, 2, 19, 2,
     65881, 2, 3, 2, 58129, 2, 5, 2, 3, 2, 39901, 2, 11, 2, 3, 2, 5, 2, 45061, 2, 3, 2,
     73693, 2, 62989, 2, 3, 2, 82609, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 113017, 2, 13, 2,
     3, 2, 5, 2, 74941, 2, 3, 2, 61681, 2, 17, 2, 3, 2, 7, 2, 76801, 2, 3, 2, 122401, 2,
     5, 2, 3, 2, 65629, 2, 7, 2, 3, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block517 : Covers 517 617 :=
  checked 517
    [11, 2, 3, 2, 89209, 2, 102397, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2,
     70849, 2, 3, 2, 5, 2, 77029, 2, 3, 2, 19, 2, 7, 2, 3, 2, 85201, 2, 13, 2, 3, 2,
     82009, 2, 5, 2, 3, 2, 63781, 2, 83449, 2, 3, 2, 5, 2, 83269, 2, 3, 2, 7, 2, 11, 2,
     3, 2, 151057, 2, 19, 2, 3, 2, 144889, 2, 5, 2, 3, 2, 97441, 2, 114769, 2, 3, 2, 5,
     2, 101161, 2, 3, 2, 13, 2, 127849, 2, 3, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block617 : Covers 617 717 :=
  checked 617
    [95881, 2, 112069, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 107881, 2, 3, 2, 5, 2, 7, 2, 3,
     2, 97021, 2, 193873, 2, 3, 2, 102229, 2, 11, 2, 3, 2, 156109, 2, 5, 2, 3, 2, 101581,
     2, 112249, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 164893, 2, 3, 2, 89989, 2, 7, 2, 3, 2,
     158341, 2, 5, 2, 3, 2, 13, 2, 139969, 2, 3, 2, 5, 2, 17, 2, 3, 2, 115201, 2, 19, 2,
     3, 2, 7, 2, 121081, 2, 3, 2, 23, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block717 : Covers 717 817 :=
  checked 717
    [3, 2, 180289, 2, 7, 2, 3, 2, 5, 2, 129529, 2, 3, 2, 17, 2, 174169, 2, 3, 2, 11, 2,
     206209, 2, 3, 2, 135601, 2, 5, 2, 3, 2, 7, 2, 125941, 2, 3, 2, 5, 2, 130729, 2, 3,
     2, 161281, 2, 7, 2, 3, 2, 13, 2, 192529, 2, 3, 2, 207169, 2, 5, 2, 3, 2, 19, 2, 11,
     2, 3, 2, 5, 2, 148201, 2, 3, 2, 7, 2, 13, 2, 3, 2, 179281, 2, 17, 2, 3, 2, 11, 2, 5,
     2, 3, 2, 137029, 2, 133669, 2, 3, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block817 : Covers 817 917 :=
  checked 817
    [19, 2, 3, 2, 195049, 2, 145069, 2, 3, 2, 322513, 2, 166021, 2, 3, 2, 7, 2, 5, 2, 3,
     2, 200041, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 243769, 2, 3, 2, 214309, 2,
     198409, 2, 3, 2, 190369, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 194569, 2, 3, 2,
     200461, 2, 190129, 2, 3, 2, 188941, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2,
     3, 2, 5, 2, 193741, 2, 3, 2, 189949, 2, 11, 2, 3, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block917 : Covers 917 1017 :=
  checked 917
    [7, 2, 224569, 2, 3, 2, 13, 2, 5, 2, 3, 2, 238729, 2, 7, 2, 3, 2, 5, 2, 253789, 2, 3,
     2, 231529, 2, 23, 2, 3, 2, 231841, 2, 13, 2, 3, 2, 250741, 2, 5, 2, 3, 2, 7, 2, 31,
     2, 3, 2, 5, 2, 194989, 2, 3, 2, 234721, 2, 7, 2, 3, 2, 215461, 2, 11, 2, 3, 2,
     255049, 2, 5, 2, 3, 2, 23, 2, 169789, 2, 3, 2, 5, 2, 269641, 2, 3, 2, 7, 2, 17, 2,
     3, 2, 19, 2, 497473, 2, 3, 2, 229849, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block1017 : Covers 1017 1117 :=
  checked 1017
    [3, 2, 253969, 2, 264601, 2, 3, 2, 5, 2, 13, 2, 3, 2, 260569, 2, 240769, 2, 3, 2, 17,
     2, 288661, 2, 3, 2, 7, 2, 5, 2, 3, 2, 307381, 2, 246661, 2, 3, 2, 5, 2, 7, 2, 3, 2,
     217309, 2, 332749, 2, 3, 2, 11, 2, 268909, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2,
     3, 2, 5, 2, 284881, 2, 3, 2, 311749, 2, 288649, 2, 3, 2, 310129, 2, 7, 2, 3, 2,
     202981, 2, 5, 2, 3, 2, 325081, 2, 11, 2, 3, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block1117 : Covers 1117 1217 :=
  checked 1117
    [270229, 2, 3, 2, 19, 2, 308569, 2, 3, 2, 7, 2, 294781, 2, 3, 2, 11, 2, 5, 2, 3, 2,
     17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 226669, 2, 423949, 2, 3, 2, 13, 2, 19, 2, 3,
     2, 293749, 2, 5, 2, 3, 2, 7, 2, 478729, 2, 3, 2, 5, 2, 11, 2, 3, 2, 377581, 2, 7, 2,
     3, 2, 282349, 2, 29, 2, 3, 2, 319489, 2, 5, 2, 3, 2, 11, 2, 357781, 2, 3, 2, 5, 2,
     17, 2, 3, 2, 7, 2, 360649, 2, 3, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block1217 : Covers 1217 1317 :=
  checked 1217
    [389461, 2, 23, 2, 3, 2, 327889, 2, 5, 2, 3, 2, 301141, 2, 271021, 2, 3, 2, 5, 2,
     351121, 2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2, 410341, 2, 3, 2, 7, 2, 5, 2, 3, 2,
     356749, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2, 441109, 2, 440269, 2,
     3, 2, 439009, 2, 5, 2, 3, 2, 337261, 2, 442009, 2, 3, 2, 5, 2, 422041, 2, 3, 2,
     423469, 2, 419329, 2, 3, 2, 365689, 2, 7, 2, 3, 2, 13, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block1317 : Covers 1317 1417 :=
  checked 1317
    [3, 2, 392221, 2, 307189, 2, 3, 2, 5, 2, 495181, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2,
     13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 322261, 2, 29,
     2, 3, 2, 369469, 2, 37, 2, 3, 2, 352069, 2, 5, 2, 3, 2, 7, 2, 398029, 2, 3, 2, 5, 2,
     19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 434989, 2, 3, 2, 23, 2, 5, 2, 3, 2, 415801,
     2, 17, 2, 3, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block1417 : Covers 1417 1517 :=
  checked 1417
    [13, 2, 3, 2, 7, 2, 686893, 2, 3, 2, 671701, 2, 472261, 2, 3, 2, 706621, 2, 5, 2, 3,
     2, 510889, 2, 11, 2, 3, 2, 5, 2, 566701, 2, 3, 2, 403621, 2, 448561, 2, 3, 2, 31, 2,
     453709, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 695881, 2, 3, 2, 5, 2, 7, 2, 3, 2, 492409,
     2, 451621, 2, 3, 2, 445789, 2, 501601, 2, 3, 2, 457669, 2, 5, 2, 3, 2, 470149, 2,
     19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 525541, 2, 17, 2, 3, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block1517 : Covers 1517 1617 :=
  checked 1517
    [37, 2, 7, 2, 3, 2, 641089, 2, 5, 2, 3, 2, 11, 2, 663049, 2, 3, 2, 5, 2, 29, 2, 3, 2,
     23, 2, 862921, 2, 3, 2, 7, 2, 600289, 2, 3, 2, 440581, 2, 5, 2, 3, 2, 445069, 2, 7,
     2, 3, 2, 5, 2, 523021, 2, 3, 2, 549649, 2, 11, 2, 3, 2, 19, 2, 593869, 2, 3, 2,
     429181, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 564229, 2, 3, 2, 470941, 2, 7, 2, 3,
     2, 585841, 2, 509149, 2, 3, 2, 540901, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block1617 : Covers 1617 1717 :=
  checked 1617
    [3, 2, 667129, 2, 524701, 2, 3, 2, 5, 2, 583969, 2, 3, 2, 7, 2, 23, 2, 3, 2, 523741,
     2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2, 699241, 2, 3, 2, 11, 2,
     732769, 2, 3, 2, 539389, 2, 571789, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2,
     5, 2, 7, 2, 3, 2, 19, 2, 620929, 2, 3, 2, 799369, 2, 683341, 2, 3, 2, 13, 2, 5, 2,
     3, 2, 595081, 2, 29, 2, 3, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block1717 : Covers 1717 1817 :=
  checked 1717
    [17, 2, 3, 2, 455701, 2, 771961, 2, 3, 2, 11, 2, 7, 2, 3, 2, 486781, 2, 5, 2, 3, 2,
     37, 2, 678421, 2, 3, 2, 5, 2, 658309, 2, 3, 2, 17, 2, 901441, 2, 3, 2, 7, 2, 572581,
     2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 733321, 2, 3, 2, 13, 2, 612109,
     2, 3, 2, 598789, 2, 628681, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 706729, 2, 3, 2, 5, 2,
     13, 2, 3, 2, 866329, 2, 7, 2, 3, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block1817 : Covers 1817 1917 :=
  checked 1817
    [23, 2, 17, 2, 3, 2, 762721, 2, 5, 2, 3, 2, 31, 2, 909241, 2, 3, 2, 5, 2, 11, 2, 3,
     2, 7, 2, 19, 2, 3, 2, 701341, 2, 43, 2, 3, 2, 17, 2, 5, 2, 3, 2, 11, 2, 712429, 2,
     3, 2, 5, 2, 712321, 2, 3, 2, 1000609, 2, 657661, 2, 3, 2, 723661, 2, 825889, 2, 3,
     2, 7, 2, 5, 2, 3, 2, 709921, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 942061, 2, 11, 2, 3,
     2, 912409, 2, 23, 2, 3, 2, 868849, 2, 5, 2] (by decide)
    (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private lemma block1917 : Covers 1917 2018 :=
  checked 1917
    [3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2, 742681, 2, 748801, 2, 3, 2, 13, 2, 7,
     2, 3, 2, 29, 2, 5, 2, 3, 2, 723529, 2, 1198081, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2,
     13, 2, 3, 2, 7, 2, 11, 2, 3, 2, 1103461, 2, 5, 2, 3, 2, 885889, 2, 7, 2, 3, 2, 5, 2,
     791569, 2, 3, 2, 11, 2, 666901, 2, 3, 2, 876229, 2, 611389, 2, 3, 2, 730669, 2, 5,
     2, 3, 2, 7, 2, 1597033, 2, 3, 2, 5, 2, 851449] (by decide)
    (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a350545_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro p hp lo hi
  exact (combine (combine (combine (combine block17 block117) (combine block217 (combine block317
    block417))) (combine (combine block517 block617) (combine block717 (combine block817
    block917)))) (combine (combine (combine block1017 block1117) (combine block1217 (combine
    block1317 block1417))) (combine (combine block1517 block1617) (combine block1717 (combine
    block1817 block1917))))) p hp lo (by omega)
