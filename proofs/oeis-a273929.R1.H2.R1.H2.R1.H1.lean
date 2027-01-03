import OMAReductions.R_oeis_a273929_R1_H2_R1_H2_R1

/-!
# Rational points for OEIS A273929, residue 6 modulo 8, 300 < n ≤ 600

We exhibit an exact rational point with nonzero ordinate for each of the
32 squarefree inputs. PARI/GP supplied candidate coordinates. Lean checks
each identity over ℚ. A square divisor excludes each remaining input.
The original reduction converts such points into right triangles of area n.
-/

namespace Congruent302

private def Good (n : ℕ) : Prop :=
  Squarefree n → ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

private lemma exclude (n d t : ℕ) (hd : d ≠ 1) (he : n = d * d * t) :
    Good n := by
  intro h
  exact (hd (Nat.isUnit_iff.mp (h d ⟨t,he⟩))).elim

private lemma good302 : Good 302 := by
  intro _
  refine ⟨36848139591631152402/2471635215784849, 223632142589436918461192727120/122878686850665939208007, ?_, ?_⟩ <;> norm_num

private lemma good310 : Good 310 := by
  intro _
  refine ⟨490, 8400, ?_, ?_⟩ <;> norm_num

private lemma good318 : Good 318 := by
  intro _
  refine ⟨-5046/25, 436392/125, ?_, ?_⟩ <;> norm_num

private lemma good326 : Good 326 := by
  intro _
  refine ⟨-4531329602/13905441, 8703313028648/51853389489, ?_, ?_⟩ <;> norm_num

private lemma good334 : Good 334 := by
  intro _
  refine ⟨8804978801042/12857972449, 22808698593319082256/1458004069909457, ?_, ?_⟩ <;> norm_num

private lemma good342 : Good 342 := exclude 342 3 38 (by decide) rfl

private lemma good350 : Good 350 := exclude 350 5 14 (by decide) rfl

private lemma good358 : Good 358 := by
  intro _
  refine ⟨-1073011243666562/7687759927761, 83020045410541539175400/21315705884264297241, ?_, ?_⟩ <;> norm_num

private lemma good366 : Good 366 := by
  intro _
  refine ⟨-363, 891, ?_, ?_⟩ <;> norm_num

private lemma good374 : Good 374 := by
  intro _
  refine ⟨-3362/9, 9512/27, ?_, ?_⟩ <;> norm_num

private lemma good382 : Good 382 := by
  intro _
  refine ⟨82353864482/133240849, 18579303481540320/1537999120007, ?_, ?_⟩ <;> norm_num

private lemma good390 : Good 390 := by
  intro _
  refine ⟨-90, 3600, ?_, ?_⟩ <;> norm_num

private lemma good398 : Good 398 := by
  intro _
  refine ⟨3022509415122/1051769761, 5204103430768054800/34109945118991, ?_, ?_⟩ <;> norm_num

private lemma good406 : Good 406 := by
  intro _
  refine ⟨-63/64, 206241/512, ?_, ?_⟩ <;> norm_num

private lemma good414 : Good 414 := exclude 414 3 46 (by decide) rfl

private lemma good422 : Good 422 := by
  intro _
  refine ⟨-1182722/3249, 754265960/185193, ?_, ?_⟩ <;> norm_num

private lemma good430 : Good 430 := by
  intro _
  refine ⟨-10406/1369, 60040728/50653, ?_, ?_⟩ <;> norm_num

private lemma good438 : Good 438 := by
  intro _
  refine ⟨-150, 5040, ?_, ?_⟩ <;> norm_num

private lemma good446 : Good 446 := by
  intro _
  refine ⟨6426598162937922/11024531543041, 331744718631987695192256/36604983597521436161, ?_, ?_⟩ <;> norm_num

private lemma good454 : Good 454 := by
  intro _
  refine ⟨-291678416642/8192603169, 2002582460939288248/741537090635697, ?_, ?_⟩ <;> norm_num

private lemma good462 : Good 462 := by
  intro _
  refine ⟨-363, 5445, ?_, ?_⟩ <;> norm_num

private lemma good470 : Good 470 := by
  intro _
  refine ⟨-20, 2100, ?_, ?_⟩ <;> norm_num

private lemma good478 : Good 478 := by
  intro _
  refine ⟨-54631024074501038003570250242/117559285868713356319187761, 3075541090043217275984567960944998990732000/1274633735923840162184262146427978387241, ?_, ?_⟩ <;> norm_num

private lemma good486 : Good 486 := exclude 486 3 54 (by decide) rfl

private lemma good494 : Good 494 := by
  intro _
  refine ⟨-37908/121, 8998236/1331, ?_, ?_⟩ <;> norm_num

private lemma good502 : Good 502 := by
  intro _
  refine ⟨-627991200492482/1514383743609, 10736648335321889254280/1863605178036466227, ?_, ?_⟩ <;> norm_num

private lemma good510 : Good 510 := by
  intro _
  refine ⟨960, 25200, ?_, ?_⟩ <;> norm_num

private lemma good518 : Good 518 := by
  intro _
  refine ⟨-5887/16, 447615/64, ?_, ?_⟩ <;> norm_num

private lemma good526 : Good 526 := by
  intro _
  refine ⟨57009842/108241, 22083727056/35611289, ?_, ?_⟩ <;> norm_num

private lemma good534 : Good 534 := by
  intro _
  refine ⟨-4418/361, 12809944/6859, ?_, ?_⟩ <;> norm_num

private lemma good542 : Good 542 := by
  intro _
  refine ⟨-55364609395103326959162242498/175908044116136761589887281, 18263776776625634893010118869221645845715360/2333074192466635925420110874781495393321, ?_, ?_⟩ <;> norm_num

private lemma good550 : Good 550 := exclude 550 5 22 (by decide) rfl

private lemma good558 : Good 558 := exclude 558 3 62 (by decide) rfl

private lemma good566 : Good 566 := by
  intro _
  refine ⟨-38406635002562/69684912441, 55629248746235772952/18395353501262739, ?_, ?_⟩ <;> norm_num

private lemma good574 : Good 574 := by
  intro _
  refine ⟨578, 1632, ?_, ?_⟩ <;> norm_num

private lemma good582 : Good 582 := by
  intro _
  refine ⟨-507, 6435, ?_, ?_⟩ <;> norm_num

private lemma good590 : Good 590 := by
  intro _
  refine ⟨-123210/361, 60983400/6859, ?_, ?_⟩ <;> norm_num

private lemma good598 : Good 598 := by
  intro _
  refine ⟨37128650/16129, 218470072080/2048383, ?_, ?_⟩ <;> norm_num

private lemma allCases (i : ℕ) (hi : i ≤ 37) : Good (302 + 8 * i) := by
  interval_cases i
  · exact good302
  · exact good310
  · exact good318
  · exact good326
  · exact good334
  · exact good342
  · exact good350
  · exact good358
  · exact good366
  · exact good374
  · exact good382
  · exact good390
  · exact good398
  · exact good406
  · exact good414
  · exact good422
  · exact good430
  · exact good438
  · exact good446
  · exact good454
  · exact good462
  · exact good470
  · exact good478
  · exact good486
  · exact good494
  · exact good502
  · exact good510
  · exact good518
  · exact good526
  · exact good534
  · exact good542
  · exact good550
  · exact good558
  · exact good566
  · exact good574
  · exact good582
  · exact good590
  · exact good598

theorem result : OMA.R_oeis_a273929_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hsq hmod
  have e : 302 + 8 * ((n - 302) / 8) = n := by omega
  have h := allCases ((n - 302) / 8) (by omega)
  rw [e] at h
  exact h hsq

end Congruent302

theorem OMA.solution : OMA.R_oeis_a273929_R1_H2_R1_H2_R1.H1 :=
  Congruent302.result
