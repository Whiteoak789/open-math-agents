import OMAReductions.R_oeis_a273929_R1_H1_R1_H2_R1

/-!
# Rational points for OEIS A273929, residue 5 modulo 8, 300 < n ≤ 600

We exhibit an exact rational point with nonzero ordinate for each of the
32 squarefree inputs. PARI/GP supplied candidate coordinates. Lean checks
each identity over ℚ. A square divisor excludes each remaining input.
The original reduction converts such points into right triangles of area n.
-/

namespace Congruent301

private def Good (n : ℕ) : Prop :=
  Squarefree n → ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

private lemma exclude (n d t : ℕ) (hd : d ≠ 1) (he : n = d * d * t) :
    Good n := by
  intro h
  exact (hd (Nat.isUnit_iff.mp (h d ⟨t,he⟩))).elim

private lemma good301 : Good 301 := by
  intro _
  refine ⟨-5103/64, 1326969/512, ?_, ?_⟩ <;> norm_num

private lemma good309 : Good 309 := by
  intro _
  refine ⟨-30127683/134689, 157603737564/49430863, ?_, ?_⟩ <;> norm_num

private lemma good317 : Good 317 := by
  intro _
  refine ⟨-283607850589557281956/8710577587017625225, 46255397525091345186771750200178/25708126615432888593541097125, ?_, ?_⟩ <;> norm_num

private lemma good325 : Good 325 := exclude 325 5 13 (by decide) rfl

private lemma good333 : Good 333 := exclude 333 3 37 (by decide) rfl

private lemma good341 : Good 341 := by
  intro _
  refine ⟨-125939/529, 45832380/12167, ?_, ?_⟩ <;> norm_num

private lemma good349 : Good 349 := by
  intro _
  refine ⟨-12934512900/55547209, 1642264504880070/413993348677, ?_, ?_⟩ <;> norm_num

private lemma good357 : Good 357 := by
  intro _
  refine ⟨-68, 2890, ?_, ?_⟩ <;> norm_num

private lemma good365 : Good 365 := by
  intro _
  refine ⟨-9001075876/221801449, 7633143736454418/3303288979957, ?_, ?_⟩ <;> norm_num

private lemma good373 : Good 373 := by
  intro _
  refine ⟨943092350702245722995837376456551379234025/268218643743370556175474368869395176964, 910696811032838378731097698122876582832891107799042901982923245/4392719209147493606743426946445054750499354843240462968312, ?_, ?_⟩ <;> norm_num

private lemma good381 : Good 381 := by
  intro _
  refine ⟨-35643/2401, 172573596/117649, ?_, ?_⟩ <;> norm_num

private lemma good389 : Good 389 := by
  intro _
  refine ⟨32695365868561837276913005605625/5237316101673450088070309764, 186588349550340191306336046833106985074125305275/379020918943309235437522419215745276478088, ?_, ?_⟩ <;> norm_num

private lemma good397 : Good 397 := by
  intro _
  refine ⟨-4280901693156/11890812025, 4116514360700911422/1296633597266125, ?_, ?_⟩ <;> norm_num

private lemma good405 : Good 405 := exclude 405 3 45 (by decide) rfl

private lemma good413 : Good 413 := by
  intro _
  refine ⟨28774234972/38601369, 4063322101659310/239830305597, ?_, ?_⟩ <;> norm_num

private lemma good421 : Good 421 := by
  intro _
  refine ⟨-36031587602493924/1074983762433025, 85633735976280444969676926/35245433494784656858625, ?_, ?_⟩ <;> norm_num

private lemma good429 : Good 429 := by
  intro _
  refine ⟨-363, 4356, ?_, ?_⟩ <;> norm_num

private lemma good437 : Good 437 := by
  intro _
  refine ⟨-948370275/4739329, 56700703454940/10317519233, ?_, ?_⟩ <;> norm_num

private lemma good445 : Good 445 := by
  intro _
  refine ⟨-400, 3900, ?_, ?_⟩ <;> norm_num

private lemma good453 : Good 453 := by
  intro _
  refine ⟨-423877620963/21694049521, 6392264237112124980/3195294859898569, ?_, ?_⟩ <;> norm_num

private lemma good461 : Good 461 := by
  intro _
  refine ⟨23383888340783838524780914561/36304957961648911912322500, 2497262066718327562426953627844797294228441/218750425934419666026895625000495875000, ?_, ?_⟩ <;> norm_num

private lemma good469 : Good 469 := by
  intro _
  refine ⟨-8485407/21904, 16868071983/3241792, ?_, ?_⟩ <;> norm_num

private lemma good477 : Good 477 := exclude 477 3 53 (by decide) rfl

private lemma good485 : Good 485 := by
  intro _
  refine ⟨-6611966596/41075281, 1528072691000058/263251475929, ?_, ?_⟩ <;> norm_num

private lemma good493 : Good 493 := by
  intro _
  refine ⟨-9162402086916/121191015625, 178712255473612500198/42189622314453125, ?_, ?_⟩ <;> norm_num

private lemma good501 : Good 501 := by
  intro _
  refine ⟨770017323/1329409, 10723023328248/1532808577, ?_, ?_⟩ <;> norm_num

private lemma good509 : Good 509 := by
  intro _
  refine ⟨-28900/169, 13773570/2197, ?_, ?_⟩ <;> norm_num

private lemma good517 : Good 517 := by
  intro _
  refine ⟨-275, 7260, ?_, ?_⟩ <;> norm_num

private lemma good525 : Good 525 := exclude 525 5 21 (by decide) rfl

private lemma good533 : Good 533 := by
  intro _
  refine ⟨-18912300484/36300625, 561639165478314/218711265625, ?_, ?_⟩ <;> norm_num

private lemma good541 : Good 541 := by
  intro _
  refine ⟨1999444003676784193816981681/2655840753566898560252100, 62174211963668915183687823046076011433921/4328157400617747215580366717342819000, ?_, ?_⟩ <;> norm_num

private lemma good549 : Good 549 := exclude 549 3 61 (by decide) rfl

private lemma good557 : Good 557 := by
  intro _
  refine ⟨-1616556585387687403684/3050191569554455225, 21015259694543353317905214264114/5327097855600446116061022125, ?_, ?_⟩ <;> norm_num

private lemma good565 : Good 565 := by
  intro _
  refine ⟨-311364/1681, 500680566/68921, ?_, ?_⟩ <;> norm_num

private lemma good573 : Good 573 := by
  intro _
  refine ⟨366423223197954387/119937739688881, 217870474586073693355661040/1313511229416406359529, ?_, ?_⟩ <;> norm_num

private lemma good581 : Good 581 := by
  intro _
  refine ⟨2148412/3249, 1503644086/185193, ?_, ?_⟩ <;> norm_num

private lemma good589 : Good 589 := by
  intro _
  refine ⟨419174371/380689, 7251000889440/234885113, ?_, ?_⟩ <;> norm_num

private lemma good597 : Good 597 := by
  intro _
  refine ⟨-22758011301685168227/166223268360404641, 460788216950496145141104268140/67770037513863302549943439, ?_, ?_⟩ <;> norm_num

private lemma allCases (i : ℕ) (hi : i ≤ 37) : Good (301 + 8 * i) := by
  interval_cases i
  · exact good301
  · exact good309
  · exact good317
  · exact good325
  · exact good333
  · exact good341
  · exact good349
  · exact good357
  · exact good365
  · exact good373
  · exact good381
  · exact good389
  · exact good397
  · exact good405
  · exact good413
  · exact good421
  · exact good429
  · exact good437
  · exact good445
  · exact good453
  · exact good461
  · exact good469
  · exact good477
  · exact good485
  · exact good493
  · exact good501
  · exact good509
  · exact good517
  · exact good525
  · exact good533
  · exact good541
  · exact good549
  · exact good557
  · exact good565
  · exact good573
  · exact good581
  · exact good589
  · exact good597

theorem result : OMA.R_oeis_a273929_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi hsq hmod
  have e : 301 + 8 * ((n - 301) / 8) = n := by omega
  have h := allCases ((n - 301) / 8) (by omega)
  rw [e] at h
  exact h hsq

end Congruent301

theorem OMA.solution : OMA.R_oeis_a273929_R1_H1_R1_H2_R1.H1 :=
  Congruent301.result
