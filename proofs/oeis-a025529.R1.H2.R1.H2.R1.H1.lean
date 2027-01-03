import OMAReductions.R_oeis_a025529_R1_H2_R1_H2_R1

-- Step oeis-a025529.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a025529.R1.H2.R1.H2.R1
-- Credit: @Cube-Oakley
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 600 → ¬ 2 ∣ n → ¬ 9 ∣ n → ¬ IsPrimePow n → ∃ p ∈ n.primeFactors, padicValRat p (harmonic (n - 1)) + (Nat.log p (n - 1) : ℤ) < 2 * (n.factorization p : ℤ)

-- Finite verification of the converse of Wolstenholme's theorem (https://oeis.org/A025529)
-- for odd composite n in (300, 600] with at least two prime factors and not divisible by 9.
-- For each such n we exhibit a prime factor p and check by kernel evaluation that the p-adic
-- valuation of the scaled harmonic sum a(n-1) is below 2 v_p(n).

namespace OMA.P_oeis_a025529_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a025529

private theorem wit (n p e : ℕ) (hn : 1 < n) (hp : p.Prime) (hd : p ^ e ∣ n)
    (hv : ¬ p ^ (2 * e) ∣ a (n - 1)) :
    ∃ p ∈ n.primeFactors, padicValRat p (harmonic (n - 1)) + (Nat.log p (n - 1) : ℤ) <
      2 * (n.factorization p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hm : n - 1 ≠ 0 := by omega
  have hapos : (0 : ℚ) < a (n - 1) := by
    rw [OMA.R_oeis_a025529_R1.scaled]
    exact mul_pos (by exact_mod_cast Nat.lcmUpto_pos _) (harmonic_pos hm)
  have ha : a (n - 1) ≠ 0 := by exact_mod_cast hapos.ne'
  have h1 : padicValNat p (a (n - 1)) < 2 * e := by
    by_contra h
    exact hv ((padicValNat_dvd_iff_le ha).mpr (by omega))
  have h2 : e ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp hd
  have he : e ≠ 0 := by omega
  have hpd : p ∣ n := (dvd_pow_self p he).trans hd
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩, ?_⟩
  rw [← OMA.R_oeis_a025529_R1.local_value _ _ hm hp]
  omega

end OMA.P_oeis_a025529_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a025529_R1_H2_R1_H2_R1_H1 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a025529_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi h2 h9 hp
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have hk1 : 150 ≤ k := by omega
  have hk2 : k ≤ 299 := by omega
  interval_cases k
  · exact wit 301 43 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 303 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 305 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 309 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (by decide) h9
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 319 11 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 321 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 323 17 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 325 5 2 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 327 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 329 7 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (by decide) h9
  · exact wit 335 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 339 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 341 11 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd ((Nat.Prime.isPrimePow (p := 7) (by norm_num)).pow (k := 3) (by norm_num)) hp
  · exact wit 345 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (by decide) h9
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 355 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 357 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd ((Nat.Prime.isPrimePow (p := 19) (by norm_num)).pow (k := 2) (by norm_num)) hp
  · exact wit 363 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 365 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (by decide) h9
  · exact wit 371 7 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 375 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 377 13 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 381 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 385 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (by decide) h9
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 391 17 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 393 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 395 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 399 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 403 13 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (by decide) h9
  · exact wit 407 11 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 411 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 413 7 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 415 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 417 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (by decide) h9
  · exact wit 425 5 2 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 427 7 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 429 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 435 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 437 19 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (by decide) h9
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 445 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 447 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 451 11 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 453 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 455 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (by decide) h9
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 465 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 469 7 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 471 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 473 11 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 475 5 2 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (by decide) h9
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 481 13 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 483 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 485 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 489 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 493 17 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (by decide) h9
  · exact wit 497 7 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 501 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 505 101 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 507 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 511 7 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (by decide) h9
  · exact wit 515 103 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 517 11 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 519 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 525 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 527 17 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd ((Nat.Prime.isPrimePow (p := 23) (by norm_num)).pow (k := 2) (by norm_num)) hp
  · exact absurd (by decide) h9
  · exact wit 533 13 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 535 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 537 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 539 7 2 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 543 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 545 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (by decide) h9
  · exact wit 551 19 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 553 7 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 555 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 559 13 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 561 3 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 565 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (by decide) h9
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 573 191 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 575 5 2 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 579 193 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 581 7 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 583 11 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (by decide) h9
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 589 19 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 591 197 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
  · exact wit 595 5 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact wit 597 199 1 (by decide) (by norm_num) (by decide) (by decide +kernel)
  · exact absurd (Nat.Prime.isPrimePow (by norm_num)) hp
