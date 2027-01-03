import OMAReductions.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Finite exponential jets for the weighted Kummer congruence. The target formulation
follows Hanan Beer and Brasca et al.; the proof uses Mathlib’s Bernoulli generating series.
The mod p coefficients are reductions of p-adic integer power series. -/
namespace KJet
open PowerSeries
variable {R : Type*} [CommRing R]
def geom (k : ℕ) (t : R) : R := ∑ i ∈ Finset.range k, t ^ i
noncomputable def ed : Derivation R R⟦X⟧ R⟦X⟧ := (X : R⟦X⟧) • d⁄dX R
lemma coeff_ed (f : R⟦X⟧) (n : ℕ) : coeff n (ed f) = coeff n f * n := by
  cases n <;> simp [ed, coeff_derivative]
lemma map_ed {S : Type*} [CommRing S] (φ : R →+* S) (f : R⟦X⟧) : map φ (ed f) = ed (map φ f) := by
  ext; simp [coeff_ed]
lemma ed_dvd {N : ℕ} {f : R⟦X⟧} (h : X ^ N ∣ f) : X ^ N ∣ ed f :=
  X_pow_dvd_iff.mpr fun n hn => by rw [coeff_ed, X_pow_dvd_iff.mp h n hn, zero_mul]
lemma ed_prod {ι : Type*} (s : Finset ι) (f L : ι → R⟦X⟧) (a : ι → ℕ) (h : ∀ i, ed (f i) = f i * L i) :
    ed (∏ i ∈ s, f i ^ a i) = (∏ i ∈ s, f i ^ a i) * ∑ i ∈ s, a i * L i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ed.leibniz, ed.leibniz_pow, ih, h]
    cases a i <;> simp [pow_succ] <;> ring
lemma logsum {m N : ℕ} (f L : Fin m → R⟦X⟧) (hf : ∀ i, IsUnit (f i))
    (hL : ∀ i, ed (f i) = f i * L i) (e : Fin m → ℤ) (c : R⟦X⟧)
    (hc : ed c = 0) (h : X ^ N ∣ (∏ i, f i ^ (e i).toNat) - c * ∏ i, f i ^ (-e i).toNat)
    {n : ℕ} (hn : n < N) : ∑ i, (e i : R) * coeff n (L i) = 0 := by
  have H : X ^ N ∣ (∏ i, f i ^ (e i).toNat) * ∑ i, (e i : R⟦X⟧) * L i := by
    have J (i) := congrArg (Int.cast : ℤ → R⟦X⟧) (Int.toNat_sub_toNat_neg (e i))
    push_cast at J
    convert dvd_sub (ed_dvd h) (h.mul_right (∑ i, ((-e i).toNat : R⟦X⟧) * L i)) using 1
    rw [map_sub, ed.leibniz, ed_prod _ f L _ hL, ed_prod _ f L _ hL, hc]
    simp only [← J, sub_mul, Finset.sum_sub_distrib, smul_eq_mul, mul_zero, add_zero]; ring
  have := X_pow_dvd_iff.mp ((IsUnit.prod_iff.mpr fun i _ => (hf i).pow _).dvd_mul_left.mp H) n hn
  simpa only [map_sum, ← map_intCast (C : R →+* R⟦X⟧), coeff_C_mul] using this
end KJet

open PowerSeries KJet in
theorem OMA.solution : OMA.R_RegularPrimes_isRegularPrime_iff_Bernoulli_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro p hp h5
  dsimp only
  intro e ⟨c,h⟩ j
  generalize hn : 2*(j.val+1) = n
  have hnp : n < p-1 := by have := j.isLt; omega
  let T : ℤ_[p]⟦X⟧ := mk fun i => Ring.inverse i.factorial
  let E := map PadicInt.toZMod T
  have key (k b : ℕ) (hk : 0 < k) (hkp : k < p) (hb : 0 < b) (hb1 : (b : ZMod p)^n = 1) :
      ∃ L, IsUnit (geom k (E^b)) ∧ ed (geom k (E^b)) = geom k (E^b) * L ∧
        coeff n L * (n.factorial * (bernoulli n).den) = ((k : ZMod p)^n - 1) * (bernoulli n).num := by
    let g := geom k (T^b)
    have hg : IsUnit g := isUnit_iff_constantCoeff.mpr (by
      simpa [g, geom, T] using PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
        (Nat.coprime_of_lt_prime hk.ne' hkp hp.out)))
    obtain ⟨u, hu⟩ := hg.exists_left_inv
    have hl : ed g * u * g = ed g := by rw [mul_assoc, hu, mul_one]
    have e1 : geom k (E^b) = map PadicInt.toZMod g := by simp [g, E, geom]
    refine ⟨map PadicInt.toZMod (ed g * u), e1 ▸ hg.map _, ?_, ?_⟩
    · rw [e1, ← map_ed, ← map_mul, mul_comm, hl]
    let ι : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
    let B (a : ℕ) := rescale (a : ℚ_[p]) (bernoulli'PowerSeries ℚ_[p])
    let G := geom k (exp ℚ_[p] ^ b)
    have bern (a : ℕ) : B a * (exp ℚ_[p] ^ a - 1) = (X : ℚ_[p]⟦X⟧) * a * exp ℚ_[p] ^ a := by
      have := congrArg (rescale (a : ℚ_[p])) (bernoulli'PowerSeries_mul_exp_sub_one ℚ_[p])
      simpa [B, exp_pow_eq_rescale_exp, rescale_X, mul_comm, mul_left_comm] using this
    have dE (a : ℕ) : d⁄dX ℚ_[p] (exp ℚ_[p] ^ a) = a * exp ℚ_[p] ^ a := by
      rw [derivative_pow, derivative_exp]; cases a <;> simp [pow_succ, mul_assoc]
    have hG : ed G = (B (b*k) - B b) * G := by
      have h : G * (exp ℚ_[p] ^ b - 1) = exp ℚ_[p] ^ (b*k) - 1 := by rw [pow_mul]; exact geom_sum_mul _ _
      have hd := congrArg (d⁄dX ℚ_[p]) h
      simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, sub_zero, smul_eq_mul, dE] at hd
      have h2 := bern (b*k)
      rw [← h] at h2
      apply mul_right_cancel₀ (show exp ℚ_[p] ^ b - 1 ≠ 0 from fun h => by
        simpa [exp_pow_eq_rescale_exp, coeff_exp, hb.ne'] using congrArg (coeff 1) (sub_eq_zero.mp h))
      change X * d⁄dX ℚ_[p] G * _ = _
      linear_combination X * hd - h2 + G * bern b
    have hT : X^p ∣ map ι T - exp ℚ_[p] := X_pow_dvd_iff.mpr fun i hi => by
      have := congrArg ι (Ring.mul_inverse_cancel (i.factorial : ℤ_[p])
        (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_factorial_of_lt hi))))
      rw [map_mul, map_natCast, map_one] at this
      simp [T, coeff_exp, ← eq_inv_of_mul_eq_one_right this]
    have hg' : X^p ∣ map ι g - G := by
      simp only [g, G, geom, map_sum, map_pow, ← Finset.sum_sub_distrib, ← pow_mul]
      exact Finset.dvd_sum fun i _ => hT.trans (sub_dvd_pow_sub_pow _ _ _)
    have hL : X^p ∣ map ι (ed g * u) - (B (b*k) - B b) := by
      apply (hg.map (map ι)).dvd_mul_right.mp
      convert dvd_sub (ed_dvd hg') (hg'.mul_left (B (b*k) - B b)) using 1
      rw [sub_mul, ← map_mul, hl, map_ed, map_sub, hG]; ring
    have : coeff n (ed g * u) * (n.factorial * (bernoulli n).den) =
        (b : ℤ_[p])^n * ((k : ℤ_[p])^n - 1) * (bernoulli n).num := by
      apply Subtype.ext
      have hx : ((coeff n (ed g * u) : ℤ_[p]) : ℚ_[p]) = coeff n (B (b*k) - B b) := by
        have := X_pow_dvd_iff.mp hL n (by omega)
        rwa [map_sub, sub_eq_zero, coeff_map] at this
      have hq : (bernoulli n : ℚ_[p]) * (bernoulli n).den = (bernoulli n).num := mod_cast Rat.mul_den_eq_num _
      push_cast
      rw [hx, ← hq]
      simp [B, bernoulli'PowerSeries, ← bernoulli_eq_bernoulli'_of_ne_one (show n ≠ 1 by omega), mul_pow]
      field_simp [n.factorial_ne_zero]
    rw [coeff_map]; simpa [hb1] using congrArg PadicInt.toZMod this
  let m := (p-3)/2
  have hk (a : Fin m) : a.val+2 < p := by omega
  choose L1 u1 l1 c1 using fun a : Fin m => key (a.val+2) 1 (by omega) (hk a) one_pos (by simp)
  choose L2 u2 l2 c2 using fun a : Fin m => key (a.val+2) (p-1) (by omega) (hk a) (by omega)
    (by simp [Nat.cast_pred hp.out.pos, ← hn, pow_mul])
  let P (e : Fin m → ℤ) : Polynomial (ZMod p) := ∏ a, (geom (a.val+2) (1 + Polynomial.X) *
    geom (a.val+2) ((1 + Polynomial.X)^(p-1))) ^ (e a).toNat
  have hd := map_dvd (Polynomial.aeval (E - 1)) (AdjoinRoot.mk_eq_mk.mp (show
    AdjoinRoot.mk (Polynomial.X^(p-1)) (P e) = AdjoinRoot.mk _ (Polynomial.C c * P (-e)) by
      simpa [P, geom, AdjoinRoot.algebraMap_eq] using h))
  simp [P, geom] at hd
  have S := logsum _ (fun a => L1 a + L2 a) (fun a => (u1 a).mul (u2 a))
    (fun a => by rw [ed.leibniz, l1, l2, smul_eq_mul, smul_eq_mul]; ring) e (C c) (ed.map_algebraMap c)
    (by simpa [geom] using (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by change PadicInt.toZMod (constantCoeff T) - 1 = 0; simp [T])) _).trans hd) hnp
  apply mul_left_cancel₀ (a := (2 : ZMod p)) (Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega))
  rw [mul_zero, ← mul_assoc, Finset.mul_sum, ← zero_mul (n.factorial * (bernoulli n).den : ZMod p), ← S, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_add]
  linear_combination (-(e a : ZMod p)) * (c1 a + c2 a)
