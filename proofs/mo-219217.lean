import OMAStatements.S_mo_219217

open WeierstrassCurve Affine OMA.S_mo_219217
open scoped Classical

private def modZ : WeierstrassCurve ℤ := ⟨0, 0, 0, -2, 0⟩
private abbrev modF (F : Type*) [Field F] := modZ.map (Int.castRingHom F)
private def pC : Fin 3 → ℤ := ![18, -21, 8]
private noncomputable def mPt (F : Type*) [Field F] : (modF F).toAffine.Point :=
  Projective.Point.toAffine (modF F).toProjective fun i => (pC i : F)

private lemma mDisc (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) : (modF F).Δ ≠ 0 := by
  rw [show (modF F).Δ = (2 : F) ^ 9 by simp [modF, modZ, Δ, b₂, b₄, b₆, b₈, WeierstrassCurve.map]; ring]; exact pow_ne_zero _ h2

private lemma mNS (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) {x y : F} (h : y ^ 2 = x ^ 3 - 2 * x) : (modF F).toAffine.Nonsingular x y :=
  ((modF F).toAffine.equation_iff_nonsingular_of_Δ_ne_zero (mDisc F h2)).1 <|
    by simpa [equation_iff, modF, modZ, WeierstrassCurve.map, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using h

private lemma yNe (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) {x y : F} (hy : y ≠ 0) : y ≠ (modF F).toAffine.negY x y := fun e => by
  have h : y + y ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hy
  have h' : y = -y := by simpa [negY, modF, modZ, WeierstrassCurve.map] using e
  exact h (by linear_combination h')

private lemma dblC {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0) {x y : F} (hy : y ≠ 0) :
    let W := (modF F).toAffine; let l := W.slope x x y y
    W.addX x x l = ((3 * x ^ 2 - 2) / (2 * y)) ^ 2 - 2 * x ∧ W.addY x x y l = ((3 * x ^ 2 - 2) / (2 * y)) * (x - W.addX x x l) - y := by
  dsimp; rw [slope_of_Y_ne rfl (yNe F h2 hy)]
  simp [addX, addY, negAddY, negY, modF, modZ, WeierstrassCurve.map, sub_neg_eq_add, ← two_mul]; constructor <;> ring

private lemma pNS (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) : (modF F).toProjective.Nonsingular fun i => (pC i : F) := by
  have h8 : (8 : F) ≠ 0 := by have : (2 : F) ^ 3 ≠ 0 := pow_ne_zero _ h2; norm_num at this ⊢; exact this
  refine (Projective.nonsingular_of_Z_ne_zero (by simpa [pC] using h8)).2 (mNS F h2 ?_)
  norm_num [pC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; field_simp; ring

private lemma mCoords (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) : ∃ h, mPt F = Point.some ((18 : F) / 8) ((-21 : F) / 8) h := by
  have h8 : (8 : F) ≠ 0 := by have : (2 : F) ^ 3 ≠ 0 := pow_ne_zero _ h2; norm_num at this ⊢; exact this
  rw [mPt, Projective.Point.toAffine_of_Z_ne_zero (pNS F h2) (by simpa [pC] using h8)]
  simp only [pC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_ofNat, Int.cast_neg]
  exact ⟨mNS F h2 (by field_simp; ring), trivial⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219217.main) := by
  intro h
  have v2 : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < (2 : ℕ))
  have vOdd (n : ℕ) (hn : ¬2 ∣ n) : padicValRat 2 (n : ℚ) = 0 := by rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn]; rfl
  have vSub {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hlt : padicValRat 2 a < padicValRat 2 b) : padicValRat 2 (a - b) = padicValRat 2 a := by
    have hab : a - b ≠ 0 := fun e => hlt.ne (congrArg (padicValRat 2) (sub_eq_zero.1 e))
    rw [sub_eq_add_neg] at hab ⊢
    exact padicValRat.add_eq_of_lt hab ha (neg_ne_zero.2 hb) (by simpa only [padicValRat.neg] using hlt)
  let pv : (modF ℚ).toAffine.Point → ℤ | .zero => 0 | .some x _ _ => padicValRat 2 x
  have hinf : addOrderOf (mPt ℚ) = 0 := addOrderOf_eq_zero_iff.2 fun hfin => by
    let P := mPt ℚ; let f (n : ℕ) : (modF ℚ).toAffine.Point := (2 ^ n : ℕ) • P
    have hf n : f (n + 1) = f n + f n := by simp [f, pow_succ', mul_nsmul, two_nsmul]
    have hstep (Q : (modF ℚ).toAffine.Point) (hQ : pv Q < 0) : pv (Q + Q) = pv Q - 2 := by
      cases Q with
      | zero => simp [pv] at hQ
      | some x y hp =>
        have heq : y ^ 2 = x ^ 3 - 2 * x := by simpa [equation_iff, modF, modZ, WeierstrassCurve.map, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hp.1
        have hx : x ≠ 0 := fun e => by simp [e, pv] at hQ
        have hv2x : padicValRat 2 (2 * x) = 1 + padicValRat 2 x := by rw [padicValRat.mul (by norm_num) hx, v2]
        have hvx3 : padicValRat 2 (x ^ 3) = 3 * padicValRat 2 x := by rw [padicValRat.pow]; norm_num
        have hvy2 : padicValRat 2 (y ^ 2) = 3 * padicValRat 2 x := by
          rw [heq, vSub (pow_ne_zero _ hx) (mul_ne_zero (by norm_num) hx) (by rw [hvx3, hv2x]; exact_mod_cast (by change padicValRat 2 x < 0 at hQ; omega)), hvx3]
        have hy : y ≠ 0 := fun e => by simp [e] at hvy2; change padicValRat 2 x < 0 at hQ; omega
        have hvy : 2 * padicValRat 2 y = 3 * padicValRat 2 x := by simpa only [padicValRat.pow, Nat.cast_ofNat] using hvy2
        have hv3x2 : padicValRat 2 (3 * x ^ 2) = 2 * padicValRat 2 x := by
          rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hx), padicValRat.pow, show padicValRat 2 3 = 0 from vOdd 3 (by decide)]; norm_num
        have hvN : padicValRat 2 (3 * x ^ 2 - 2) = 2 * padicValRat 2 x := by
          rw [vSub (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) (by norm_num) (by rw [hv3x2, v2]; change padicValRat 2 x < 0 at hQ; omega), hv3x2]
        have hN : 3 * x ^ 2 - 2 ≠ 0 := fun e => by simp [e] at hvN; change padicValRat 2 x < 0 at hQ; omega
        have hD : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy
        have hss : padicValRat 2 (((3 * x ^ 2 - 2) / (2 * y)) ^ 2) = padicValRat 2 x - 2 := by
          rw [padicValRat.pow, padicValRat.div hN hD, hvN, padicValRat.mul (by norm_num) hy, v2]; push_cast; omega
        rw [Point.add_self_of_Y_ne (yNe ℚ (by norm_num) hy)]
        change padicValRat 2 ((modF ℚ).toAffine.addX x x ((modF ℚ).toAffine.slope x x y y)) = padicValRat 2 x - 2
        rw [(dblC (F := ℚ) (x := x) (by norm_num) hy).1, vSub (pow_ne_zero _ (div_ne_zero hN hD)) (mul_ne_zero (by norm_num) hx) (by rw [hss, hv2x]; omega), hss]
    have hneg n : pv (f n) < 0 := by
      induction n with
      | zero =>
        obtain ⟨_, hp⟩ := mCoords ℚ (by norm_num); simp only [f, pow_zero, one_nsmul, P, hp]
        change padicValRat 2 ((18 : ℚ) / 8) < 0
        rw [show (18 : ℚ) / 8 = 9 / 2 ^ 2 by norm_num, padicValRat.div (by norm_num) (by norm_num),
          show padicValRat 2 9 = 0 from vOdd 9 (by decide), padicValRat.pow, v2]; norm_num
      | succ n ih => rw [hf, hstep _ ih]; omega
    have hstrict : StrictAnti fun n => pv (f n) := strictAnti_nat_of_succ_lt fun n => by rw [hf, hstep _ (hneg n)]; omega
    have hinj : Function.Injective f := fun _ _ eq => hstrict.injective (congrArg pv eq)
    haveI : Finite (AddSubgroup.zmultiples P) := hfin.finite_zmultiples.to_subtype
    haveI : Finite ℕ := Finite.of_injective (fun n => (⟨f n, AddSubgroup.mem_zmultiples_iff.2 ⟨(2 ^ n : ℕ), by simp [f]; rfl⟩⟩ : AddSubgroup.zmultiples P))
      fun _ _ eq => hinj (congrArg Subtype.val eq)
    exact not_finite ℕ
  obtain ⟨N, hN⟩ := h modZ (mDisc ℚ (by norm_num)) (mPt ℚ) hinf
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2 + 1)
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 2 p).1 e)
  have hmax : MaximalCyclicGenerator (mPt (ZMod p)) := (hN p (by omega) (mDisc (ZMod p) h2)).2 pC ⟨pNS ℚ (by norm_num), rfl, pNS (ZMod p) h2⟩
  let W := (modF (ZMod p)).toAffine
  let Q : W.Point := .some 2 2 (mNS (ZMod p) h2 (by ring))
  let T : W.Point := .some 0 0 (mNS (ZMod p) h2 (by ring))
  have hT : (2 : ℤ) • T = 0 := by rw [two_zsmul]; exact Point.add_self_of_Y_eq (by simp [W, negY, modZ, WeierstrassCurve.map])
  have hq : (2 : ℤ) • Q = mPt (ZMod p) := by
    obtain ⟨_, hmodel⟩ := mCoords (ZMod p) h2; rw [two_zsmul, hmodel]
    change (Point.some 2 2 _ : W.Point) + Point.some 2 2 _ = _; rw [Point.add_self_of_Y_ne (yNe (ZMod p) h2 h2)]
    obtain ⟨hx, hy⟩ := dblC h2 (x := (2 : ZMod p)) h2
    have h4 : (4 : ZMod p) ≠ 0 := by have := pow_ne_zero 2 h2; norm_num at this ⊢; exact this
    have h8 : (8 : ZMod p) ≠ 0 := by have := pow_ne_zero 3 h2; norm_num at this ⊢; exact this
    have hx' : W.addX 2 2 (W.slope 2 2 2 2) = (18 : ZMod p) / 8 := by dsimp only [W]; rw [hx]; field_simp [h2, h4, h8]; ring
    have hy' : W.addY 2 2 2 (W.slope 2 2 2 2) = (-21 : ZMod p) / 8 := by dsimp only [W] at hx' ⊢; rw [hy, hx']; field_simp [h2, h4, h8]; ring
    congr 1
  rw [← hq] at hmax
  by_cases hqm : Q ∈ AddSubgroup.zmultiples ((2 : ℤ) • Q)
  · have ht' : T ∉ AddSubgroup.zmultiples ((2 : ℤ) • Q) := fun htP => by
      obtain ⟨a, hqa⟩ := AddSubgroup.mem_zmultiples_iff.1 hqm
      obtain ⟨b, htb⟩ := AddSubgroup.mem_zmultiples_iff.1 htP
      have hqq : (2 : ℤ) • Q = a • ((2 : ℤ) • ((2 : ℤ) • Q)) := by rw [smul_comm a (2 : ℤ), hqa]
      have hkill : T = a • ((2 : ℤ) • T) := by
        calc T = b • ((2 : ℤ) • Q) := htb.symm
          _ = b • (a • ((2 : ℤ) • ((2 : ℤ) • Q))) := congrArg (b • ·) hqq
          _ = a • ((2 : ℤ) • (b • ((2 : ℤ) • Q))) := by rw [smul_comm b a, smul_comm b (2 : ℤ)]
          _ = a • ((2 : ℤ) • T) := by rw [htb]
      have ht : T ≠ 0 := Point.some_ne_zero _
      rw [hT, zsmul_zero] at hkill; exact ht hkill
    have hqt := hmax (Q + T) (AddSubgroup.zmultiples_le.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨2, by simp [smul_add, hT]⟩)) (AddSubgroup.mem_zmultiples _)
    exact ht' (by simpa using (AddSubgroup.zmultiples ((2 : ℤ) • Q)).sub_mem hqt hqm)
  · exact hqm (hmax Q (AddSubgroup.zmultiples_le.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨2, rfl⟩)) (AddSubgroup.mem_zmultiples Q))
