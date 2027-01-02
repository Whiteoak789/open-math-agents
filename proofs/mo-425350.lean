import OMAStatements.S_mo_425350

namespace OMA.P_mo_425350
open OMA.S_mo_425350 Polynomial IsDedekindDomain

lemma degq : removed.natDegree = 2 := by
  unfold removed
  compute_degree!

lemma irq : Irreducible removed :=
  irreducible_of_degree_le_three_of_not_isRoot (by rw [degq]; decide) fun x => by
    simp [removed]; revert x; decide

lemma monq : removed.Monic := by
  unfold removed
  monicity!

noncomputable def primeQ : HeightOneSpectrum Base[X] :=
  ⟨Ideal.span {removed}, (Ideal.span_singleton_prime irq.ne_zero).2 irq.prime, by simp [irq.ne_zero]⟩

noncomputable def valQ := primeQ.valuation Functions
noncomputable def n (a : Functionsˣ) : ℤ := (primeQ.valuationOfNeZero a).toAdd

lemma vn (a : Functionsˣ) : valQ a = WithZero.exp (n a) := (primeQ.valuationOfNeZero_eq a).symm

lemma nzero (a : Functionsˣ) : n a = 0 ↔ valQ a = 1 := by
  rw [vn, ← WithZero.exp_zero, WithZero.exp_inj]

noncomputable def A := valQ.valuationSubring

noncomputable def det (a b : Functionsˣ) : A.unitGroup :=
  ⟨a ^ n b / b ^ n a, (valQ.mem_unitGroup_iff _ _).2 (by
    simp [vn, ← WithZero.exp_zsmul, mul_comm])⟩

lemma det_left (a b c : Functionsˣ) : det (a*b) c = det a c * det b c :=
  Subtype.ext <| by simp [det, n, mul_zpow, zpow_add, div_mul_div_comm]

lemma det_swap (a b : Functionsˣ) : det a b = (det b a)⁻¹ := Subtype.ext (inv_div _ _).symm

lemma det_right (a b c : Functionsˣ) : det a (b*c) = det a b * det a c := by
  rw [det_swap, det_left, mul_inv, ← det_swap, ← det_swap]

lemma resone (x : A.unitGroup) : A.unitGroupToResidueFieldUnits x = 1 ↔
    valQ ((x : Functionsˣ) - 1 : Functions) < 1 := by
  rw [← MonoidHom.mem_ker, A.ker_unitGroupToResidueFieldUnits]
  exact (Valuation.isEquiv_valuation_valuationSubring valQ).lt_one_iff_lt_one.symm

lemma det_key (a b : Functionsˣ) (h : (a : Functions) + b = 1) (ha : valQ a < 1) :
    A.unitGroupToResidueFieldUnits (det a b) = 1 := by
  have hb : (b : Functions) = 1 - a := by linear_combination h
  have hB : valQ b = 1 := by rw [hb, valQ.map_sub_eq_of_lt_left (by simpa using ha), map_one]
  let u : A.unitGroup := ⟨b, (valQ.mem_unitGroup_iff _ _).2 hB⟩
  have hu : A.unitGroupToResidueFieldUnits u = 1 := (resone _).2 (by simpa [u, hb] using ha)
  have hd : det a b = u ^ (-n a) := Subtype.ext (by simp [det, u, (nzero b).2 hB])
  rw [hd, map_zpow, hu, one_zpow]

lemma det_stein (a b : Functionsˣ) (h : (a : Functions) + b = 1) :
    A.unitGroupToResidueFieldUnits (det a b) = 1 := by
  rcases lt_or_ge (valQ a) 1 with ha|ha
  · exact det_key a b h ha
  rcases lt_or_ge (valQ b) 1 with hb|hb
  · rw [det_swap, map_inv, det_key b a (by rwa [add_comm]) hb, inv_one]
  rcases ha.lt_or_eq with ha|ha
  · rw [show det a b = (det a⁻¹ (b/a))⁻¹ from Subtype.ext (by simp [det, n, div_zpow, zpow_sub, inv_mul_eq_div]),
      map_inv, inv_eq_one]
    refine det_key _ _ ?_ (by simpa using inv_lt_one_of_one_lt₀ ha)
    simp [field]
    linear_combination h + (1 - (a : Functions)) * CharTwo.two_eq_zero (R := Functions)
  · have hB : valQ b = 1 := hb.antisymm' (by
      rw [show (b : Functions) = 1 - a by linear_combination h]
      exact valQ.map_sub_le (map_one _).le ha.ge)
    rw [show det a b = 1 from Subtype.ext (by simp [det, (nzero a).2 ha.symm, (nzero b).2 hB]), map_one]

noncomputable def detect : K2 Functions 0 →+ Additive (IsLocalRing.ResidueField A)ˣ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun ab =>
    Additive.ofMul (A.unitGroupToResidueFieldUnits (det ab.1 ab.2))) <| (AddSubgroup.closure_le _).2 fun x hx => by
  cases (show K2Gen Functions 0 x from hx) with
  | mul_left a b c => simp [det_left, sub_sub]
  | mul_right a b c => simp [det_right, sub_sub]
  | tors a b => simp
  | steinberg a b h => simp [det_stein a b h]

lemma detect_sym (a b : Functionsˣ) : detect (sym Functions 0 a b) =
    .ofMul (A.unitGroupToResidueFieldUnits (det a b)) := FreeAbelianGroup.lift_apply_of _ _

end OMA.P_mo_425350

open OMA.P_mo_425350 OMA.S_mo_425350 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_425350.main := by
  let f := polyUnit removed irq.ne_zero
  let t := polyUnit (X+1) (monic_X_add_C 1).ne_zero
  let w := polyUnit X X_ne_zero
  have hS : sym Functions 0 f t + sym Functions 0 f w = 0 := by
    have h1 : sym Functions 0 f (t*w) = 0 := (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (.steinberg _ _ (by
      have E : removed + (X+1) * X = 1 := by
        unfold removed; ring_nf; simp [CharTwo.two_eq_zero]
      simpa [f, t, w, polyUnit] using congrArg (algebraMap Base[X] Functions) E)))
    have h2 : sym Functions 0 f (t*w) - sym Functions 0 f t - sym Functions 0 f w = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (.mul_right f t w))
    rwa [h1, zero_sub, ← neg_add', neg_eq_zero] at h2
  refine ⟨irq, sym Functions 0 f t, fun P hm hi hne => ?_, fun H => ?_⟩
  · have M : ∀ g hg, ¬ P ∣ g → sym Functions 0 f (polyUnit g hg) ∈ localSymbols P := fun g hg h => by
      have L : ∀ g hg, ¬ P ∣ g → LocalUnit P (polyUnit g hg) := fun g _ h =>
        ⟨g, 1, h, hi.not_dvd_one, by simp [polyUnit]⟩
      exact AddSubgroup.subset_closure ⟨_, _, L _ _ fun D => hne (eq_of_monic_of_associated hm monq (hi.associated_of_dvd irq D)), L g hg h, rfl⟩
    by_cases hP : P ∣ X+1
    · exact eq_neg_of_add_eq_zero_left hS ▸ neg_mem (M _ _ fun H => hi.not_dvd_one (by simpa using dvd_sub hP H))
    · exact M _ _ hP
  · have V : ∀ p : Base[X], p ≠ 0 → p.natDegree < 2 → valQ (algebraMap Base[X] Functions p) = 1 := fun p hp h =>
      (primeQ.valuation_of_algebraMap p).trans <| primeQ.intValuation_eq_one_iff.2 fun H =>
        not_dvd_of_natDegree_lt hp (degq.symm ▸ h) (Ideal.mem_span_singleton.1 H)
    have hf : n f = -1 := WithZero.exp_inj.1 <| (vn f).symm.trans <|
      (primeQ.valuation_of_algebraMap _).trans <| primeQ.intValuation_singleton irq.ne_zero rfl
    have ht : n t = 0 := (nzero t).2 (V _ (monic_X_add_C 1).ne_zero (by compute_degree!))
    have hd : (det f t : Functionsˣ) = t := by simp [det, hf, ht]
    have hz : detect (sym Functions 0 f t) = 0 := by
      refine (AddSubgroup.closure_le detect.ker).2 ?_ H
      rintro z ⟨i,j,rfl⟩
      have E : det (f^i) (f^j) = 1 := Subtype.ext (by simp [det, n, ← zpow_mul, mul_left_comm])
      exact (detect_sym _ _).trans (by rw [E, map_one, ofMul_one])
    have hh := (resone _).1 ((detect_sym f t).symm.trans hz)
    rw [hd, show (t : Functions) - 1 = algebraMap Base[X] Functions X by simp [t, polyUnit], V X X_ne_zero (by simp)] at hh
    exact lt_irrefl _ hh
