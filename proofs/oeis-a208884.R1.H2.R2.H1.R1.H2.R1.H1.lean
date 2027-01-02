import OMAReductions.R_oeis_a208884_R1_H2_R2_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb8e8cffebd21a019d67c068064d5945387ea9/reductions/oeis-a208884.R1.H2.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb8e8cffebd21a019d67c068064d5945387ea9/proofs/oeis-a208884.R1.H2.R2.H1.R1.H1.lean (via LTS Wiki)

/- Certify only odd indices, in segments ending at needed predecessors.
Dividing by the gcd with 2^32 strips a power of two in one operation.
The oddness guard certifies that the entire power was removed. A failed
guard makes the whole segment return zero, which no checkpoint accepts. -/

open OMA.S_oeis_a208884

private def State (j x : ℕ) : Prop := 1 ≤ j ∧ a (2*j-1) = x ∧ x % 2 = 1

private lemma oddQuot {y u : ℕ} (e : u = y / y.gcd 4294967296)
    (hu : u % 2 = 1) : oddPart y = u := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : y.gcd 4294967296 ∣ 2 ^ 32 := Nat.gcd_dvd_right _ _
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have he : 2 ^ k * u = y := by
    rw [e, ← hk]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rw [← he]
  unfold oddPart
  rw [padicValNat.mul (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)) (by omega : u ≠ 0),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ u), add_zero,
    Nat.mul_div_cancel_left _ (by positivity)]

private lemma advance {j x u : ℕ} (s : State j x)
    (e : u = (x + (4*j+1)) / (x + (4*j+1)).gcd 4294967296) (hu : u % 2 = 1) :
    State (j+1) u := by
  obtain ⟨hj, hx, ho⟩ := s
  have he : a ((2*j-1)+1) = x + 2*j := by
    have he' : ∀ i : ℕ, 1 ≤ i → a (i+1) = oddPart (a i + (i+1)) := by
      rintro (_ | i) h
      · omega
      · rfl
    rw [he' _ (by omega), hx, show 2*j-1+1 = 2*j by omega]
    simp [oddPart, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ x + 2*j)]
  refine ⟨by omega, ?_, hu⟩
  rw [show 2*(j+1)-1 = (2*j-1)+2 by omega]
  change oddPart (a ((2*j-1)+1) + ((2*j-1)+2)) = u
  rw [he, show x + 2*j + (2*j-1+2) = x + (4*j+1) by omega]
  exact oddQuot e hu

private def run (T : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x =>
    let y := x + (T - 4*f)
    let u := y / y.gcd 4294967296
    if u % 2 = 1 then run T f u else 0

private lemma run_sound208 {T x f : ℕ} (s : State (T-f) x) (hn : run (4*T-3) f x ≠ 0) :
    State T (run (4*T-3) f x) := by
  induction f generalizing x with
  | zero => exact s
  | succ f ih =>
    have := s.1
    rw [run] at hn ⊢
    split
    next h =>
      rw [if_pos h] at hn
      apply ih _ hn
      rw [show T - f = T-(f+1)+1 by omega]
      apply advance s _ h
      rw [show 4*T-3-4*f = 4*(T-(f+1))+1 by omega]
    next h => rw [if_neg h] at hn; contradiction

private lemma link {S x : ℕ} (T y : ℕ) (s : State S x) (hle : S ≤ T)
    (hr : run (4*T-3) (T-S) x = y) (hy : y ≠ 0) : State T y := by
  subst y
  apply run_sound208 _ hy
  rwa [Nat.sub_sub_self hle]

private def Hit (p : ℕ) : Prop :=
  ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ a (2*j-1) + 4*j + 1 = 2 ^ k * p

private lemma hit {j x : ℕ} (p k : ℕ) (s : State j x)
    (hk : 1 ≤ k) (he : x + 4*j + 1 = 2 ^ k * p) : Hit p :=
  ⟨j, k, s.1, hk, s.2.1 ▸ he⟩

private lemma s1 : State 1 1 := ⟨by decide, rfl, by decide⟩

set_option maxRecDepth 50000 in
private lemma s214 : State 214 509 :=
  link 214 509 s1 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s233 : State 233 505 :=
  link 233 505 s214 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s238 : State 238 513 :=
  link 238 513 s233 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s257 : State 257 197 :=
  link 257 197 s238 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s258 : State 258 613 :=
  link 258 613 s257 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s276 : State 276 753 :=
  link 276 753 s258 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s277 : State 277 929 :=
  link 277 929 s276 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s281 : State 281 973 :=
  link 281 973 s277 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s293 : State 293 245 :=
  link 293 245 s281 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s297 : State 297 429 :=
  link 297 429 s293 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s302 : State 302 445 :=
  link 302 445 s297 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s310 : State 310 473 :=
  link 310 473 s302 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s311 : State 311 857 :=
  link 311 857 s310 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s322 : State 322 1037 :=
  link 322 1037 s311 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s334 : State 334 557 :=
  link 334 557 s322 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s341 : State 341 1279 :=
  link 341 1279 s334 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s362 : State 362 145 :=
  link 362 145 s341 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s382 : State 382 225 :=
  link 382 225 s362 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s394 : State 394 891 :=
  link 394 891 s382 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s407 : State 407 1463 :=
  link 407 1463 s394 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s433 : State 433 855 :=
  link 433 855 s407 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s460 : State 460 683 :=
  link 460 683 s433 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s461 : State 461 631 :=
  link 461 631 s460 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s485 : State 485 233 :=
  link 485 233 s461 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s501 : State 501 133 :=
  link 501 133 s485 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s547 : State 547 1967 :=
  link 547 1967 s501 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s557 : State 557 73 :=
  link 557 73 s547 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s571 : State 571 1359 :=
  link 571 1359 s557 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s581 : State 581 1799 :=
  link 581 1799 s571 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s592 : State 592 243 :=
  link 592 243 s581 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s599 : State 599 1039 :=
  link 599 1039 s592 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s605 : State 605 1711 :=
  link 605 1711 s599 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s628 : State 628 2211 :=
  link 628 2211 s605 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s635 : State 635 2207 :=
  link 635 2207 s628 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s640 : State 640 147 :=
  link 640 147 s635 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s653 : State 653 1903 :=
  link 653 1903 s640 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s658 : State 658 1619 :=
  link 658 1619 s653 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s666 : State 666 2107 :=
  link 666 2107 s658 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s700 : State 700 555 :=
  link 700 555 s666 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s752 : State 752 1043 :=
  link 752 1043 s700 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s773 : State 773 719 :=
  link 773 719 s752 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s858 : State 858 1951 :=
  link 858 1951 s773 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s901 : State 901 2691 :=
  link 901 2691 s858 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s936 : State 936 3303 :=
  link 936 3303 s901 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s956 : State 956 2119 :=
  link 956 2119 s936 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1199 : State 1199 1691 :=
  link 1199 1691 s956 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1318 : State 1318 3215 :=
  link 1318 3215 s1199 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1557 : State 1557 1747 :=
  link 1557 1747 s1318 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1799 : State 1799 731 :=
  link 1799 731 s1557 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2071 : State 2071 7347 :=
  link 2071 7347 s1799 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2271 : State 2271 6387 :=
  link 2271 6387 s2071 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2358 : State 2358 5079 :=
  link 2358 5079 s2271 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2400 : State 2400 2031 :=
  link 2400 2031 s2358 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2469 : State 2469 4827 :=
  link 2469 4827 s2400 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2630 : State 2630 7927 :=
  link 2630 7927 s2469 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2855 : State 2855 6131 :=
  link 2855 6131 s2630 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s3185 : State 3185 6683 :=
  link 3185 6683 s2855 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s3306 : State 3306 9207 :=
  link 3306 9207 s3185 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s3713 : State 3713 1483 :=
  link 3713 1483 s3306 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s4516 : State 4516 2447 :=
  link 4516 2447 s3713 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s5087 : State 5087 9763 :=
  link 5087 9763 s4516 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s5597 : State 5597 12587 :=
  link 5597 12587 s5087 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s5601 : State 5601 3867 :=
  link 5601 3867 s5597 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s5744 : State 5744 19199 :=
  link 5744 19199 s5601 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s5863 : State 5863 12291 :=
  link 5863 12291 s5744 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s6663 : State 6663 20643 :=
  link 6663 20643 s5863 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s6724 : State 6724 10575 :=
  link 6724 10575 s6663 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s7140 : State 7140 2895 :=
  link 7140 2895 s6724 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s7528 : State 7528 14111 :=
  link 7528 14111 s7140 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s7843 : State 7843 915 :=
  link 7843 915 s7528 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s8566 : State 8566 6887 :=
  link 8566 6887 s7843 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s8567 : State 8567 643 :=
  link 8567 643 s8566 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s11105 : State 11105 17723 :=
  link 11105 17723 s8567 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s11946 : State 11946 7447 :=
  link 11946 7447 s11105 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s12311 : State 12311 48163 :=
  link 12311 48163 s11946 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s12495 : State 12495 26883 :=
  link 12495 26883 s12311 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s12574 : State 12574 20295 :=
  link 12574 20295 s12495 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s13032 : State 13032 43999 :=
  link 13032 43999 s12574 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s13990 : State 13990 15015 :=
  link 13990 15015 s13032 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s22076 : State 22076 10127 :=
  link 22076 10127 s13990 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s25833 : State 25833 16603 :=
  link 25833 16603 s22076 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s28595 : State 28595 79411 :=
  link 28595 79411 s25833 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s44595 : State 44595 68891 :=
  link 44595 68891 s28595 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s55534 : State 55534 65351 :=
  link 55534 65351 s44595 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s69504 : State 69504 174079 :=
  link 69504 174079 s55534 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s85504 : State 85504 79285 :=
  link 85504 79285 s69504 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s101504 : State 101504 394063 :=
  link 101504 394063 s85504 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s107697 : State 107697 5947 :=
  link 107697 5947 s101504 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s123697 : State 123697 222405 :=
  link 123697 222405 s107697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s139697 : State 139697 43367 :=
  link 139697 43367 s123697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s155697 : State 155697 418411 :=
  link 155697 418411 s139697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s171697 : State 171697 88019 :=
  link 171697 88019 s155697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s187697 : State 187697 637763 :=
  link 187697 637763 s171697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s203697 : State 203697 586027 :=
  link 203697 586027 s187697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s219697 : State 219697 278375 :=
  link 219697 278375 s203697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s235697 : State 235697 359055 :=
  link 235697 359055 s219697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s251697 : State 251697 778137 :=
  link 251697 778137 s235697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s267697 : State 267697 561409 :=
  link 267697 561409 s251697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s283697 : State 283697 159663 :=
  link 283697 159663 s267697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s299697 : State 299697 162281 :=
  link 299697 162281 s283697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s315697 : State 315697 32279 :=
  link 315697 32279 s299697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s331697 : State 331697 1264351 :=
  link 331697 1264351 s315697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s347697 : State 347697 172959 :=
  link 347697 172959 s331697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s363697 : State 363697 1204525 :=
  link 363697 1204525 s347697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s379697 : State 379697 1264361 :=
  link 379697 1264361 s363697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s395697 : State 395697 440691 :=
  link 395697 440691 s379697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s411697 : State 411697 1574497 :=
  link 411697 1574497 s395697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s427697 : State 427697 1106105 :=
  link 427697 1106105 s411697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s443697 : State 443697 616821 :=
  link 443697 616821 s427697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s459697 : State 459697 127899 :=
  link 459697 127899 s443697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s475697 : State 475697 253645 :=
  link 475697 253645 s459697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s491697 : State 491697 76099 :=
  link 491697 76099 s475697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s507697 : State 507697 120215 :=
  link 507697 120215 s491697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s523697 : State 523697 824115 :=
  link 523697 824115 s507697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s530449 : State 530449 1511355 :=
  link 530449 1511355 s523697 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s546449 : State 546449 978177 :=
  link 546449 978177 s530449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s562449 : State 562449 1944209 :=
  link 562449 1944209 s546449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s578449 : State 578449 2258393 :=
  link 578449 2258393 s562449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s594449 : State 594449 164249 :=
  link 594449 164249 s578449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s610449 : State 610449 1354353 :=
  link 610449 1354353 s594449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s626449 : State 626449 380993 :=
  link 626449 380993 s610449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s642449 : State 642449 2331185 :=
  link 642449 2331185 s626449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s658449 : State 658449 2363195 :=
  link 658449 2363195 s642449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s674449 : State 674449 1077561 :=
  link 674449 1077561 s658449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s690449 : State 690449 1788667 :=
  link 690449 1788667 s674449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s706449 : State 706449 2386093 :=
  link 706449 2386093 s690449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s722449 : State 722449 2675243 :=
  link 722449 2675243 s706449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s738449 : State 738449 2250645 :=
  link 738449 2250645 s722449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s754449 : State 754449 2238253 :=
  link 754449 2238253 s738449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s770449 : State 770449 1301109 :=
  link 770449 1301109 s754449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s786449 : State 786449 1974949 :=
  link 786449 1974949 s770449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s802449 : State 802449 2291749 :=
  link 802449 2291749 s786449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s818449 : State 818449 943891 :=
  link 818449 943891 s802449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s834449 : State 834449 221921 :=
  link 834449 221921 s818449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s850449 : State 850449 2183717 :=
  link 850449 2183717 s834449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s866449 : State 866449 1533195 :=
  link 866449 1533195 s850449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s882449 : State 882449 2154771 :=
  link 882449 2154771 s866449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s898449 : State 898449 1190573 :=
  link 898449 1190573 s882449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s914449 : State 914449 825733 :=
  link 914449 825733 s898449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s930449 : State 930449 321481 :=
  link 930449 321481 s914449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s946449 : State 946449 851139 :=
  link 946449 851139 s930449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s962449 : State 962449 3042997 :=
  link 962449 3042997 s946449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s978449 : State 978449 3439289 :=
  link 978449 3439289 s962449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s994449 : State 994449 3700021 :=
  link 994449 3700021 s978449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1010449 : State 1010449 2605253 :=
  link 1010449 2605253 s994449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1026449 : State 1026449 2147797 :=
  link 1026449 2147797 s1010449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1042449 : State 1042449 2137943 :=
  link 1042449 2137943 s1026449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1058449 : State 1058449 3792137 :=
  link 1058449 3792137 s1042449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1074449 : State 1074449 1000867 :=
  link 1074449 1000867 s1058449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1090449 : State 1090449 2393513 :=
  link 1090449 2393513 s1074449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1106449 : State 1106449 333161 :=
  link 1106449 333161 s1090449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1122449 : State 1122449 4283535 :=
  link 1122449 4283535 s1106449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1138449 : State 1138449 2265983 :=
  link 1138449 2265983 s1122449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1154449 : State 1154449 2450595 :=
  link 1154449 2450595 s1138449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1170449 : State 1170449 479237 :=
  link 1170449 479237 s1154449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1186449 : State 1186449 2968373 :=
  link 1186449 2968373 s1170449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1202449 : State 1202449 2808683 :=
  link 1202449 2808683 s1186449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1218449 : State 1218449 563529 :=
  link 1218449 563529 s1202449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1234449 : State 1234449 984469 :=
  link 1234449 984469 s1218449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1250449 : State 1250449 414813 :=
  link 1250449 414813 s1234449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1266449 : State 1266449 3546425 :=
  link 1266449 3546425 s1250449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1282449 : State 1282449 4836629 :=
  link 1282449 4836629 s1266449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1298449 : State 1298449 1750195 :=
  link 1298449 1750195 s1282449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1314449 : State 1314449 261941 :=
  link 1314449 261941 s1298449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1330449 : State 1330449 1331643 :=
  link 1330449 1331643 s1314449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1346449 : State 1346449 5207461 :=
  link 1346449 5207461 s1330449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1362449 : State 1362449 781461 :=
  link 1362449 781461 s1346449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1378449 : State 1378449 1416077 :=
  link 1378449 1416077 s1362449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1394449 : State 1394449 4606473 :=
  link 1394449 4606473 s1378449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1410449 : State 1410449 2534891 :=
  link 1410449 2534891 s1394449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1426449 : State 1426449 43641 :=
  link 1426449 43641 s1410449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1442449 : State 1442449 4314053 :=
  link 1442449 4314053 s1426449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1458449 : State 1458449 4004277 :=
  link 1458449 4004277 s1442449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1474449 : State 1474449 999281 :=
  link 1474449 999281 s1458449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1490449 : State 1490449 4469621 :=
  link 1490449 4469621 s1474449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1506449 : State 1506449 4606189 :=
  link 1506449 4606189 s1490449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1522449 : State 1522449 4859675 :=
  link 1522449 4859675 s1506449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1538449 : State 1538449 3322411 :=
  link 1538449 3322411 s1522449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1554449 : State 1554449 2832921 :=
  link 1554449 2832921 s1538449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1570449 : State 1570449 751733 :=
  link 1570449 751733 s1554449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1586449 : State 1586449 1894865 :=
  link 1586449 1894865 s1570449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1602449 : State 1602449 1944073 :=
  link 1602449 1944073 s1586449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1618449 : State 1618449 2882963 :=
  link 1618449 2882963 s1602449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1634449 : State 1634449 2652547 :=
  link 1634449 2652547 s1618449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1650449 : State 1650449 1905051 :=
  link 1650449 1905051 s1634449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1666449 : State 1666449 1784277 :=
  link 1666449 1784277 s1650449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1682449 : State 1682449 4774647 :=
  link 1682449 4774647 s1666449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1698449 : State 1698449 688495 :=
  link 1698449 688495 s1682449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1714449 : State 1714449 5003683 :=
  link 1714449 5003683 s1698449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1730449 : State 1730449 5947093 :=
  link 1730449 5947093 s1714449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1746449 : State 1746449 5215145 :=
  link 1746449 5215145 s1730449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1762449 : State 1762449 3404149 :=
  link 1762449 3404149 s1746449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1778449 : State 1778449 5926093 :=
  link 1778449 5926093 s1762449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1794449 : State 1794449 2518511 :=
  link 1794449 2518511 s1778449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1810449 : State 1810449 2200633 :=
  link 1810449 2200633 s1794449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1826449 : State 1826449 5686781 :=
  link 1826449 5686781 s1810449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1842449 : State 1842449 7367331 :=
  link 1842449 7367331 s1826449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1858449 : State 1858449 1802467 :=
  link 1858449 1802467 s1842449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1874449 : State 1874449 1632021 :=
  link 1874449 1632021 s1858449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1890449 : State 1890449 3780367 :=
  link 1890449 3780367 s1874449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1906449 : State 1906449 6626141 :=
  link 1906449 6626141 s1890449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1922449 : State 1922449 3967525 :=
  link 1922449 3967525 s1906449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1938449 : State 1938449 5347497 :=
  link 1938449 5347497 s1922449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1954449 : State 1954449 2546223 :=
  link 1954449 2546223 s1938449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1970449 : State 1970449 4256705 :=
  link 1970449 4256705 s1954449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s1986449 : State 1986449 5540953 :=
  link 1986449 5540953 s1970449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2002449 : State 2002449 2373369 :=
  link 2002449 2373369 s1986449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2018449 : State 2018449 4028777 :=
  link 2018449 4028777 s2002449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2034449 : State 2034449 6947225 :=
  link 2034449 6947225 s2018449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2050449 : State 2050449 3352325 :=
  link 2050449 3352325 s2034449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2066449 : State 2066449 2541461 :=
  link 2066449 2541461 s2050449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2082449 : State 2082449 3699445 :=
  link 2082449 3699445 s2066449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2098449 : State 2098449 4925373 :=
  link 2098449 4925373 s2082449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2114449 : State 2114449 7978039 :=
  link 2114449 7978039 s2098449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2130449 : State 2130449 2223295 :=
  link 2130449 2223295 s2114449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2146449 : State 2146449 5978673 :=
  link 2146449 5978673 s2130449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2162449 : State 2162449 759885 :=
  link 2162449 759885 s2146449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2178449 : State 2178449 7630815 :=
  link 2178449 7630815 s2162449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2194449 : State 2194449 3500959 :=
  link 2194449 3500959 s2178449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2210449 : State 2210449 6780327 :=
  link 2210449 6780327 s2194449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2226449 : State 2226449 4853603 :=
  link 2226449 4853603 s2210449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2242449 : State 2242449 347267 :=
  link 2242449 347267 s2226449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2258449 : State 2258449 3963609 :=
  link 2258449 3963609 s2242449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2274449 : State 2274449 7786149 :=
  link 2274449 7786149 s2258449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2290449 : State 2290449 1868207 :=
  link 2290449 1868207 s2274449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2306449 : State 2306449 3473145 :=
  link 2306449 3473145 s2290449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2322449 : State 2322449 5889045 :=
  link 2322449 5889045 s2306449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2338449 : State 2338449 8360731 :=
  link 2338449 8360731 s2322449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2354449 : State 2354449 5262841 :=
  link 2354449 5262841 s2338449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2370449 : State 2370449 4651831 :=
  link 2370449 4651831 s2354449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2386449 : State 2386449 6874715 :=
  link 2386449 6874715 s2370449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2402449 : State 2402449 9267559 :=
  link 2402449 9267559 s2386449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2418449 : State 2418449 3573111 :=
  link 2418449 3573111 s2402449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2434449 : State 2434449 5052247 :=
  link 2434449 5052247 s2418449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2450449 : State 2450449 9675981 :=
  link 2450449 9675981 s2434449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2466449 : State 2466449 4286721 :=
  link 2466449 4286721 s2450449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2482449 : State 2482449 9063015 :=
  link 2482449 9063015 s2466449 (by decide) (by decide +kernel) (by decide)
set_option maxRecDepth 50000 in
private lemma s2493826 : State 2493826 3607031 :=
  link 2493826 3607031 s2482449 (by decide) (by decide +kernel) (by decide)

private theorem options : ∀ i : Fin 603,
    let p := 604 + i.val
    p.gcd (Nat.factorial 40) = 1 →
    p ∈ ([607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201] : List ℕ) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem OMA.solution : OMA.R_oeis_a208884_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp
  let i : Fin 603 := ⟨p-604, by omega⟩
  have h := options i
  dsimp only at h
  rw [show 604+i.val = p by dsimp [i]; omega] at h
  have hg : p.Coprime (Nat.factorial 40) :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (by omega : ¬ p ≤ 40) (hp.dvd_factorial.mp hd))
  specialize h hg.gcd_eq_one
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hit 607 5 s3185 (by decide) (by decide)
  · exact hit 613 1 s257 (by decide) (by decide)
  · exact hit 617 2 s394 (by decide) (by decide)
  · exact hit 619 2 s461 (by decide) (by decide)
  · exact hit 631 2 s460 (by decide) (by decide)
  · exact hit 641 5 s4516 (by decide) (by decide)
  · exact hit 643 6 s8566 (by decide) (by decide)
  · exact hit 647 2 s433 (by decide) (by decide)
  · exact hit 653 2 s592 (by decide) (by decide)
  · exact hit 659 6 s5744 (by decide) (by decide)
  · exact hit 661 2 s341 (by decide) (by decide)
  · exact hit 673 3 s858 (by decide) (by decide)
  · exact hit 677 2 s640 (by decide) (by decide)
  · exact hit 683 1 s214 (by decide) (by decide)
  · exact hit 691 6 s7528 (by decide) (by decide)
  · exact hit 701 5 s3306 (by decide) (by decide)
  · exact hit 709 1 s293 (by decide) (by decide)
  · exact hit 719 1 s233 (by decide) (by decide)
  · exact hit 727 4 s2400 (by decide) (by decide)
  · exact hit 733 1 s238 (by decide) (by decide)
  · exact hit 739 6 s6663 (by decide) (by decide)
  · exact hit 743 3 s956 (by decide) (by decide)
  · exact hit 751 7 s13032 (by decide) (by decide)
  · exact hit 757 8 s28595 (by decide) (by decide)
  · exact hit 761 7 s12311 (by decide) (by decide)
  · exact hit 769 7 s22076 (by decide) (by decide)
  · exact hit 773 2 s407 (by decide) (by decide)
  · exact hit 787 3 s901 (by decide) (by decide)
  · exact hit 797 1 s362 (by decide) (by decide)
  · exact hit 809 1 s297 (by decide) (by decide)
  · exact hit 811 3 s1199 (by decide) (by decide)
  · exact hit 821 5 s5601 (by decide) (by decide)
  · exact hit 823 1 s258 (by decide) (by decide)
  · exact hit 827 1 s302 (by decide) (by decide)
  · exact hit 829 14 s2493826 (by decide) (by decide)
  · exact hit 839 2 s700 (by decide) (by decide)
  · exact hit 853 9 s107697 (by decide) (by decide)
  · exact hit 857 1 s310 (by decide) (by decide)
  · exact hit 859 2 s599 (by decide) (by decide)
  · exact hit 863 6 s11946 (by decide) (by decide)
  · exact hit 877 1 s382 (by decide) (by decide)
  · exact hit 881 3 s936 (by decide) (by decide)
  · exact hit 883 9 s69504 (by decide) (by decide)
  · exact hit 887 12 s530449 (by decide) (by decide)
  · exact hit 907 4 s2358 (by decide) (by decide)
  · exact hit 911 2 s571 (by decide) (by decide)
  · exact hit 919 4 s2469 (by decide) (by decide)
  · exact hit 929 1 s276 (by decide) (by decide)
  · exact hit 937 7 s25833 (by decide) (by decide)
  · exact hit 941 5 s5087 (by decide) (by decide)
  · exact hit 947 1 s334 (by decide) (by decide)
  · exact hit 953 2 s773 (by decide) (by decide)
  · exact hit 967 4 s2271 (by decide) (by decide)
  · exact hit 971 6 s11105 (by decide) (by decide)
  · exact hit 977 4 s2071 (by decide) (by decide)
  · exact hit 983 5 s7140 (by decide) (by decide)
  · exact hit 991 3 s1799 (by decide) (by decide)
  · exact hit 997 3 s1557 (by decide) (by decide)
  · exact hit 1009 5 s7843 (by decide) (by decide)
  · exact hit 1013 2 s752 (by decide) (by decide)
  · exact hit 1019 1 s277 (by decide) (by decide)
  · exact hit 1021 4 s3713 (by decide) (by decide)
  · exact hit 1031 2 s581 (by decide) (by decide)
  · exact hit 1033 2 s605 (by decide) (by decide)
  · exact hit 1039 2 s547 (by decide) (by decide)
  · exact hit 1049 1 s281 (by decide) (by decide)
  · exact hit 1051 1 s311 (by decide) (by decide)
  · exact hit 1061 3 s1318 (by decide) (by decide)
  · exact hit 1063 2 s658 (by decide) (by decide)
  · exact hit 1069 1 s501 (by decide) (by decide)
  · exact hit 1087 1 s485 (by decide) (by decide)
  · exact hit 1091 5 s8567 (by decide) (by decide)
  · exact hit 1093 5 s5597 (by decide) (by decide)
  · exact hit 1097 4 s2855 (by decide) (by decide)
  · exact hit 1103 6 s12574 (by decide) (by decide)
  · exact hit 1109 6 s13990 (by decide) (by decide)
  · exact hit 1117 5 s5863 (by decide) (by decide)
  · exact hit 1123 8 s55534 (by decide) (by decide)
  · exact hit 1129 2 s653 (by decide) (by decide)
  · exact hit 1151 1 s557 (by decide) (by decide)
  · exact hit 1153 4 s2630 (by decide) (by decide)
  · exact hit 1163 1 s322 (by decide) (by decide)
  · exact hit 1171 5 s6724 (by decide) (by decide)
  · exact hit 1181 2 s628 (by decide) (by decide)
  · exact hit 1187 2 s635 (by decide) (by decide)
  · exact hit 1193 2 s666 (by decide) (by decide)
  · exact hit 1201 6 s12495 (by decide) (by decide)
