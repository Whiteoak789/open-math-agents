import OMAReductions.R_mo_227809_R1
import Mathlib

-- Step mo-227809.R1.H1
-- Credit: @Cube-Oakley


-- Vinogradov's bound for exponential sums over primes (I. M. Vinogradov, 1937), in the form
-- obtained from Vaughan's identity (R. C. Vaughan, 1977); see H. Davenport, Multiplicative
-- Number Theory, ch. 25, and H. Iwaniec, E. Kowalski, Analytic Number Theory, Thm. 13.6.
-- https://mathoverflow.net/questions/227809

-- The finite Vaughan estimate below is reused from proofs/oeis-a091366-c2.lean, where it was
-- adapted from the proof of oeis-a284049 by @avivorly (Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a091366-c2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/proofs/oeis-a284049.lean#L1039-L1050 (via LTS Wiki)
-- Credit: @avivorly

section
namespace MinorArc227809
open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Torus := AddCircle (1 : ℝ)

noncomputable def trigSum (S : Finset ℤ) (w : ℤ → ℝ) (t : Torus) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * fourier i t

private def truncateArithmetic (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

/-- Vaughan's identity with independent cutoffs for the Möbius and von Mangoldt functions. -/
theorem vaughan_identity (U V : ℕ) :
    let u := truncateArithmetic U (μ : ArithmeticFunction ℝ)
    let v := truncateArithmetic V Λ
    Λ = v + u * ArithmeticFunction.log - u * v * ζ + (μ - u) * (Λ - v) * ζ := by
  dsimp only
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  calc
    Λ = truncateArithmetic V Λ + ((μ : ArithmeticFunction ℝ) * ζ) *
        (Λ - truncateArithmetic V Λ) := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
      ring
    _ = _ := by ring

noncomputable def mangoldtSum (N : ℕ) : Torus → ℂ :=
  trigSum (Finset.Icc 1 (N : ℤ)) (fun q => Λ q.toNat)

noncomputable def unweightedSum (N : ℕ) : Torus → ℂ :=
  trigSum (Finset.Icc 1 (N : ℤ)) (fun _ => 1)

private theorem norm_fourier_one (i : ℤ) (t : Torus) : ‖fourier i t‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private theorem fourier_one_eq_exp (β : ℝ) :
    fourier 1 (β : Torus) = Complex.exp (Complex.I * (↑(2 * Real.pi * β) : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem norm_fourier_one_sub_one_le (β : ℝ) :
    ‖fourier 1 (β : Torus) - 1‖ ≤ 2 * Real.pi * |β| := by
  rw [fourier_one_eq_exp]
  have h := @Real.norm_exp_I_mul_ofReal_sub_one_le (2 * Real.pi * β)
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using h

private theorem fourier_natCast_eq_pow (n : ℕ) (t : Torus) :
    fourier (n : ℤ) t = fourier 1 t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, pow_succ, ih]

private theorem trigSum_eq_range (N : ℕ) (w : ℤ → ℝ) (t : Torus) :
    trigSum (Finset.Icc 1 (N : ℤ)) w t =
      ∑ i ∈ Finset.range N, (w ((i : ℤ) + 1) : ℂ) * fourier ((i : ℤ) + 1) t := by
  let e : ℕ ↪ ℤ := ⟨fun i => (i : ℤ) + 1, fun i j he => by
    change (i : ℤ) + 1 = (j : ℤ) + 1 at he
    omega⟩
  have hI : (Finset.range N).map e = Finset.Icc (1 : ℤ) (N : ℤ) := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
      have hiN := Finset.mem_range.mp hi
      change (i : ℤ) + 1 ∈ Finset.Icc 1 (N : ℤ)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hq
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hq
      refine Finset.mem_map.mpr ⟨(q - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      change ((q - 1).toNat : ℤ) + 1 = q
      omega
  rw [trigSum, ← hI, Finset.sum_map]
  rfl

private theorem unweightedSum_eq_geomSum (N : ℕ) (t : Torus) :
    unweightedSum N t = (∑ i ∈ Finset.range N, fourier 1 t ^ i) * fourier 1 t := by
  rw [unweightedSum, trigSum_eq_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (1 : ℂ) * fourier ((i : ℤ) + 1) t = _
  rw [one_mul, fourier_add, fourier_natCast_eq_pow]

theorem norm_unweightedSum_le_inv (N : ℕ) {β : ℝ} (hβ₀ : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖unweightedSum N (β : Torus)‖ ≤ 1 / (2 * |β|) := by
  let t : Torus := β
  let z := fourier 1 t
  have hz : ‖z‖ = 1 := norm_fourier_one 1 t
  have hsep : 4 * |β| ≤ ‖z - 1‖ := by
    change 4 * |β| ≤ ‖fourier 1 (β : Torus) - 1‖
    rw [fourier_one_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show 2 * Real.pi * β / 2 = Real.pi * β by ring]
    have hangle : |Real.pi * β| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      linarith [mul_le_mul_of_nonneg_left hβ Real.pi_pos.le]
    have hsin := Real.mul_abs_le_abs_sin hangle
    rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
    have hid : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by
      field_simp
    rw [hid] at hsin
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hprod : ‖unweightedSum N t‖ * ‖z - 1‖ ≤ 2 := by
    rw [unweightedSum_eq_geomSum, norm_mul, hz, mul_one, ← norm_mul, geom_sum_mul]
    change ‖z ^ N - 1‖ ≤ 2
    simpa only [norm_pow, hz, one_pow, norm_one, one_add_one_eq_two] using
      norm_sub_le (z ^ N) (1 : ℂ)
  have hβpos : 0 < |β| := abs_pos.mpr hβ₀
  apply (le_div_iff₀ (by positivity)).2
  have hmul := mul_le_mul_of_nonneg_left hsep (norm_nonneg (unweightedSum N t))
  change ‖unweightedSum N t‖ * (2 * |β|) ≤ 1
  nlinarith


private theorem fourier_at_sum (i : ℤ) (a β : ℝ) :
    fourier i ((a + β : ℝ) : Torus) = fourier i (a : Torus) * fourier i (β : Torus) := by
  rw [AddCircle.coe_add]
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem norm_unweightedSum_le_card (N : ℕ) (t : Torus) : ‖unweightedSum N t‖ ≤ (N : ℝ) := by
  rw [unweightedSum, trigSum_eq_range]
  calc
    _ ≤ ∑ i ∈ Finset.range N, ‖(↑(1 : ℝ) : ℂ) * fourier ((i : ℤ) + 1) t‖ := norm_sum_le _ _
    _ = _ := by simp only [Complex.ofReal_one, one_mul, norm_fourier_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]

private theorem rational_separation {a b : ℚ} (hab : a ≠ b) :
    1 / ((a.den : ℝ) * (b.den : ℝ)) ≤ |(a : ℝ) - (b : ℝ)| := by
  have ha₀ : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hb₀ : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
  let z : ℤ := a.num * (b.den : ℤ) - b.num * (a.den : ℤ)
  have hz : z ≠ 0 := by
    intro h
    have he : (a : ℝ) = (b : ℝ) := by
      rw [Rat.cast_def, Rat.cast_def, div_eq_div_iff ha₀.ne' hb₀.ne']
      exact_mod_cast sub_eq_zero.mp h
    exact hab (by exact_mod_cast he)
  have hz₁ : (1 : ℤ) ≤ |z| := by have := abs_pos.mpr hz; omega
  have hsub : (a : ℝ) - (b : ℝ) = (z : ℝ) / ((a.den : ℝ) * (b.den : ℝ)) := by
    rw [Rat.cast_def, Rat.cast_def]
    dsimp [z]
    push_cast
    field_simp
  rw [hsub, abs_div, abs_of_pos (mul_pos ha₀ hb₀)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hz₁) (by positivity)

/-- Frequencies with a good rational approximation are separated within blocks of half its denominator. -/
theorem rationalApprox_mul_sub_int_separation {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) {n : ℕ}
    (hn : 0 < n) (hnq : 2 * n ≤ a.den) (m : ℤ) :
    1 / (2 * (a.den : ℝ)) ≤ |(n : ℝ) * α - (m : ℝ)| := by
  let b : ℚ := (m : ℚ) / (n : ℚ)
  have hden_dvd : b.den ∣ n := by
    have hb : b = Rat.divInt m (n : ℤ) := by
      simpa only [b, Int.cast_natCast] using Rat.intCast_div_eq_divInt m (n : ℤ)
    rw [hb]
    exact_mod_cast Rat.den_dvd m (n : ℤ)
  have hbden : b.den ≤ n := Nat.le_of_dvd hn hden_dvd
  have hab : a ≠ b := by
    intro hab
    have h := hab ▸ hnq
    omega
  have ha₀ : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hb₀ : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
  have hn₀ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnq' : 2 * (n : ℝ) ≤ (a.den : ℝ) := by exact_mod_cast hnq
  have hsep : 1 / ((a.den : ℝ) * (n : ℝ)) ≤ |(a : ℝ) - (b : ℝ)| := by
    apply le_trans _ (rational_separation hab)
    apply one_div_le_one_div_of_le (mul_pos ha₀ hb₀)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbden) ha₀.le
  have htri := abs_sub_le (a : ℝ) α (b : ℝ)
  have hnear : |(a : ℝ) - α| ≤ 1 / (a.den : ℝ) ^ 2 := by rwa [abs_sub_comm]
  have hdist : 1 / ((a.den : ℝ) * (n : ℝ)) ≤ 1 / (a.den : ℝ) ^ 2 + |α - (b : ℝ)| := by
    linarith
  have hr : (n : ℝ) * |α - (b : ℝ)| = |(n : ℝ) * α - (m : ℝ)| := by
    have hb : (b : ℝ) = (m : ℝ) / (n : ℝ) := by simp [b]
    calc
      _ = |(n : ℝ) * (α - (b : ℝ))| := by rw [abs_mul, abs_of_pos hn₀]
      _ = _ := by
        congr 1
        rw [hb]
        field_simp
  have hmul := mul_le_mul_of_nonneg_left hdist hn₀.le
  rw [mul_add, hr] at hmul
  have hcancel : (n : ℝ) * (1 / ((a.den : ℝ) * (n : ℝ))) = 1 / (a.den : ℝ) := by
    field_simp
  rw [hcancel, mul_one_div] at hmul
  have hsmall : (n : ℝ) / (a.den : ℝ) ^ 2 ≤ 1 / (2 * (a.den : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hnq' ha₀.le]
  have hhalf : 1 / (a.den : ℝ) = 2 * (1 / (2 * (a.den : ℝ))) := by field_simp
  linarith

end MinorArc227809

end

section

namespace MinorArc227809

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The representative of a frequency after subtracting its nearest integer. -/
noncomputable def centeredFrequency (β : ℝ) : ℝ := β - (round β : ℤ)

theorem abs_centeredFrequency_le_half (β : ℝ) : |centeredFrequency β| ≤ 1 / 2 :=
  abs_sub_round β

theorem coe_centeredFrequency (β : ℝ) : (centeredFrequency β : Torus) = (β : Torus) := by
  have hz : (((round β : ℤ) : ℝ) : Torus) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round β, by simp [zsmul_eq_mul]⟩
  rw [centeredFrequency, AddCircle.coe_sub, hz, sub_zero]

/-- A geometric sum is bounded by both its cardinality and the inverse distance to the integers. -/
theorem norm_unweightedSum_centered_le (N : ℕ) {β : ℝ} (hβ : centeredFrequency β ≠ 0) :
    ‖unweightedSum N (β : Torus)‖ ≤ min (N : ℝ) (1 / (2 * |centeredFrequency β|)) := by
  refine le_min (norm_unweightedSum_le_card N _) ?_
  rw [← coe_centeredFrequency β]
  exact norm_unweightedSum_le_inv N hβ (abs_centeredFrequency_le_half β)

/-- Shifting the summation interval multiplies the geometric sum by a unit character. -/
theorem norm_shiftedUnweightedSum_eq (N : ℕ) (m : ℤ) (t : Torus) :
    ‖∑ j ∈ Finset.Icc 1 (N : ℤ), fourier (m + j) t‖ = ‖unweightedSum N t‖ := by
  simp_rw [fourier_add, ← Finset.mul_sum, norm_mul]
  have h : ‖fourier m t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  rw [h, one_mul]
  simp only [unweightedSum, trigSum, Complex.ofReal_one, one_mul]

/-- Centered frequencies in a short block are separated by the reciprocal Dirichlet denominator. -/
theorem centeredFrequency_mul_separation {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) {u v : ℕ}
    (huv : u < v) (hblock : 2 * (v - u) ≤ a.den) :
    1 / (2 * (a.den : ℝ)) ≤ |centeredFrequency ((v : ℝ) * α) - centeredFrequency ((u : ℝ) * α)| := by
  let m : ℤ := round ((v : ℝ) * α) - round ((u : ℝ) * α)
  have h := rationalApprox_mul_sub_int_separation a happrox (Nat.sub_pos_of_lt huv) hblock m
  have he : ((v - u : ℕ) : ℝ) * α - (m : ℝ) =
      centeredFrequency ((v : ℝ) * α) - centeredFrequency ((u : ℝ) * α) := by
    simp only [Nat.cast_sub huv.le, m, Int.cast_sub, centeredFrequency]
    ring
  rwa [← he]

end MinorArc227809

end

section

namespace MinorArc227809

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem sum_geometricSums_of_absolute_separation {α : ℝ} {q : ℕ} (hq : 0 < q)
    (S : Finset ℕ) (N : ℝ) (M : ℕ → ℕ) (hN₀ : 0 ≤ N)
    (hN : ∀ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ N)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      1 / (2 * (q : ℝ)) ≤
        abs (|centeredFrequency ((u : ℝ) * α)| - |centeredFrequency ((v : ℝ) * α)|)) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      N + (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, 1 / (j : ℝ) := by
  classical
  let f (n : ℕ) := centeredFrequency ((n : ℝ) * α)
  let b (n : ℕ) := ⌊2 * (q : ℝ) * |f n|⌋₊
  let g (j : ℕ) : ℝ := if j = 0 then N else (q : ℝ) / (j : ℝ)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hscaled (n : ℕ) : 0 ≤ 2 * (q : ℝ) * |f n| := by positivity
  have hb (n : ℕ) : (b n : ℝ) ≤ 2 * (q : ℝ) * |f n| := Nat.floor_le (hscaled n)
  have hlt (n : ℕ) : 2 * (q : ℝ) * |f n| < (b n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcap (n : ℕ) : b n ≤ q := by
    apply Nat.floor_le_of_le
    calc
      _ ≤ 2 * (q : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left (abs_centeredFrequency_le_half _) (by positivity)
      _ = _ := by ring
  have hinj : Set.InjOn b ↑S := by
    intro u hu v hv he
    by_contra hne
    have hlo := hb u
    have hhi := hlt u
    rw [he] at hlo hhi
    have hvlo := hb v
    have hvhi := hlt v
    have hclose : abs (2 * (q : ℝ) * |f u| - 2 * (q : ℝ) * |f v|) < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (q : ℝ))] at hclose
    have hfar := mul_le_mul_of_nonneg_left (hsep u hu v hv hne) (by positivity : 0 ≤ 2 * (q : ℝ))
    change 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) ≤ 2 * (q : ℝ) * abs (|f u| - |f v|) at hfar
    have hone : 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by field_simp
    linarith
  have hterm (n : ℕ) (hn : n ∈ S) :
      ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ g (b n) := by
    by_cases hb₀ : b n = 0
    · simp only [g, if_pos hb₀]
      exact hN n hn
    · simp only [g, if_neg hb₀]
      have hbpos : 0 < (b n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb₀
      have hf₀ : f n ≠ 0 := by
        intro he
        have h := hb n
        rw [he, abs_zero, mul_zero] at h
        linarith
      refine (norm_unweightedSum_centered_le (M n) hf₀).trans ((min_le_right _ _).trans ?_)
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * |f n|) hbpos).2
      nlinarith only [hb n]
  have himage : S.image b ⊆ insert 0 (Finset.Icc 1 q) := by
    intro j hj
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hj
    by_cases hn : b n = 0
    · simp [hn]
    · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, hcap n⟩)
  calc
    _ ≤ ∑ n ∈ S, g (b n) := Finset.sum_le_sum hterm
    _ = ∑ j ∈ S.image b, g j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ insert 0 (Finset.Icc 1 q), g j :=
      Finset.sum_le_sum_of_subset_of_nonneg himage (fun j _ _ => by dsimp [g]; split_ifs <;> positivity)
    _ = _ := by
      have hz : g 0 = N := by simp [g]
      rw [Finset.sum_insert (by simp), hz, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj₀ : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp only [g, if_neg hj₀]
      ring

private theorem sum_norm_unweightedSum_shortBlock_of_bound {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (N : ℝ) (M : ℕ → ℕ) (hN₀ : 0 ≤ N)
    (hN : ∀ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ N)
    (hblock : ∀ u ∈ S, ∀ v ∈ S, u < v → 2 * (v - u) ≤ a.den) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      2 * N + 2 * (a.den : ℝ) * ∑ j ∈ Finset.Icc 1 a.den, 1 / (j : ℝ) := by
  classical
  let f (n : ℕ) := centeredFrequency ((n : ℝ) * α)
  let P : Finset ℕ := S.filter (fun n => 0 ≤ f n)
  let C : Finset ℕ := S.filter (fun n => ¬ 0 ≤ f n)
  have hsep (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ S) (hne : u ≠ v) :
      1 / (2 * (a.den : ℝ)) ≤ |f u - f v| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_sub_comm]
      exact centeredFrequency_mul_separation a happrox h (hblock u hu v hv h)
    · exact centeredFrequency_mul_separation a happrox h (hblock v hv u hu h)
  have hP := sum_geometricSums_of_absolute_separation (α := α) a.den_pos P N M hN₀
    (fun n hn => hN n (Finset.mem_filter.mp hn).1)
    (fun u hu v hv hne => by
      obtain ⟨huS, hu₀⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvS, hv₀⟩ := Finset.mem_filter.mp hv
      change _ ≤ abs (|f u| - |f v|)
      rw [abs_of_nonneg hu₀, abs_of_nonneg hv₀]
      exact hsep u huS v hvS hne)
  have hC := sum_geometricSums_of_absolute_separation (α := α) a.den_pos C N M hN₀
    (fun n hn => hN n (Finset.mem_filter.mp hn).1)
    (fun u hu v hv hne => by
      obtain ⟨huS, hu₀⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvS, hv₀⟩ := Finset.mem_filter.mp hv
      change _ ≤ abs (|f u| - |f v|)
      rw [abs_of_neg (lt_of_not_ge hu₀), abs_of_neg (lt_of_not_ge hv₀)]
      rw [show -f u - -f v = -(f u - f v) by ring, abs_neg]
      exact hsep u huS v hvS hne)
  have hsum := add_le_add hP hC
  dsimp only [P, C] at hsum
  rw [Finset.sum_filter_add_sum_filter_not] at hsum
  exact hsum.trans_eq (by ring)

/-- A short block of geometric sums costs two peak terms and a harmonic sum. -/
theorem sum_norm_unweightedSum_shortBlock_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (N : ℕ) (M : ℕ → ℕ) (hM : ∀ n ∈ S, M n ≤ N)
    (hblock : ∀ u ∈ S, ∀ v ∈ S, u < v → 2 * (v - u) ≤ a.den) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      2 * (N : ℝ) + 2 * (a.den : ℝ) * ∑ j ∈ Finset.Icc 1 a.den, 1 / (j : ℝ) :=
  sum_norm_unweightedSum_shortBlock_of_bound a happrox S N M (by positivity)
    (fun n hn => (norm_unweightedSum_le_card _ _).trans (by exact_mod_cast hM n hn)) hblock

private theorem sum_reciprocal_le_one_add_log (q : ℕ) :
    (∑ j ∈ Finset.Icc 1 q, 1 / (j : ℝ)) ≤ 1 + Real.log (q : ℝ) := by
  have h := harmonic_le_one_add_log q
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using h

/-- Short blocks of positive multiples next to zero have no large peak term. -/
theorem sum_norm_unweightedSum_initialBlock_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (M : ℕ → ℕ) (hsmall : ∀ n ∈ S, 0 < n ∧ 2 * n ≤ a.den) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      2 * (a.den : ℝ) * (2 + Real.log (a.den : ℝ)) := by
  have hq : 0 < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hnorm (n : ℕ) (hn : n ∈ S) :
      ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ (a.den : ℝ) := by
    obtain ⟨hp, hb⟩ := hsmall n hn
    have hgap := centeredFrequency_mul_separation a happrox hp (by simpa only [Nat.sub_zero] using hb)
    have hzero : centeredFrequency 0 = 0 := by simp [centeredFrequency]
    simp only [Nat.cast_zero, zero_mul, hzero, sub_zero] at hgap
    have hne : centeredFrequency ((n : ℝ) * α) ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hgap
      exact (not_lt_of_ge hgap) (by positivity)
    have hmain := (norm_unweightedSum_centered_le (M n) hne).trans (min_le_right _ _)
    refine hmain.trans ((div_le_iff₀ (by positivity)).2 ?_)
    have h := (div_le_iff₀ (by positivity : 0 < 2 * (a.den : ℝ))).1 hgap
    nlinarith only [h]
  have hblock (u : ℕ) (_ : u ∈ S) (v : ℕ) (hv : v ∈ S) (_ : u < v) :
      2 * (v - u) ≤ a.den :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hsmall v hv).2
  calc
    _ ≤ 2 * (a.den : ℝ) + 2 * (a.den : ℝ) * ∑ j ∈ Finset.Icc 1 a.den, 1 / (j : ℝ) :=
      sum_norm_unweightedSum_shortBlock_of_bound a happrox S a.den M hq.le hnorm hblock
    _ ≤ 2 * (a.den : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ)) := by
      gcongr
      exact sum_reciprocal_le_one_add_log a.den
    _ = _ := by ring

/-- Splitting an interval into blocks of half the denominator gives a uniform geometric-sum bound. -/
theorem sum_norm_unweightedSum_le_of_dirichlet {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (U N : ℕ) (M : ℕ → ℕ)
    (hU : ∀ n ∈ S, n ≤ U) (hM : ∀ n ∈ S, M n ≤ N) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      ((U / (a.den / 2 + 1) + 1 : ℕ) : ℝ) *
        (2 * (N : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ))) := by
  classical
  let w := a.den / 2 + 1
  let B := Finset.range (U / w + 1)
  let g (n : ℕ) := n / w
  have hw : 0 < w := by dsimp [w]; omega
  have hmaps (n : ℕ) (hn : n ∈ S) : g n ∈ B :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hU n hn)))
  have hblock (b u v : ℕ) (hu : u ∈ S.filter (fun n => g n = b))
      (hv : v ∈ S.filter (fun n => g n = b)) (huv : u < v) : 2 * (v - u) ≤ a.den := by
    have he : u / w = v / w := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    have hu' := Nat.mod_add_div u w
    have hv' := Nat.mod_add_div v w
    rw [he] at hu'
    have hrem := Nat.mod_lt v hw
    have hdiff : v - u ≤ w - 1 := by omega
    have hwidth : 2 * (w - 1) ≤ a.den := by dsimp [w]; omega
    exact (Nat.mul_le_mul_left 2 hdiff).trans hwidth
  have hharm := sum_reciprocal_le_one_add_log a.den
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _b ∈ B, (2 * (N : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ))) := by
      refine Finset.sum_le_sum (fun b _ => ?_)
      refine (sum_norm_unweightedSum_shortBlock_le a happrox _ N M
        (fun n hn => hM n (Finset.mem_filter.mp hn).1)
        (fun u hu v hv huv => hblock b u v hu hv huv)).trans ?_
      gcongr
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, B, Finset.card_range, w]

end MinorArc227809

end

section

namespace MinorArc227809

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A dyadic block in a Type I sum has a uniform bound even when each prefix
length is chosen independently. -/
theorem sum_norm_unweightedSum_dyadicBlock_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (T L : ℕ) (hL : 0 < L) (P : ℕ → ℕ)
    (hS : ∀ n ∈ S, L ≤ n ∧ n ≤ 2 * L) (hP : ∀ n ∈ S, P n ≤ T / n) :
    (∑ n ∈ S, ‖unweightedSum (P n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      16 * ((T : ℝ) / (a.den : ℝ)) +
        (8 * (L : ℝ) + 4 * (a.den : ℝ)) * (1 + Real.log (a.den : ℝ)) := by
  let q := a.den
  let w := q / 2 + 1
  let H := 1 + Real.log (q : ℝ)
  have hq : 0 < (q : ℝ) := by exact_mod_cast a.den_pos
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast a.den_pos)
  have hH : 0 ≤ H := by dsimp [H]; linarith
  by_cases hsmall : 4 * L ≤ q
  · have hs (n : ℕ) (hn : n ∈ S) : 0 < n ∧ 2 * n ≤ a.den := by
      obtain ⟨hnL, hnU⟩ := hS n hn
      exact ⟨hL.trans_le hnL, by change _ ≤ q; omega⟩
    calc
      _ ≤ 2 * (q : ℝ) * (2 + Real.log (q : ℝ)) :=
        sum_norm_unweightedSum_initialBlock_le a happrox S P hs
      _ ≤ 4 * (q : ℝ) * H := by dsimp [H]; nlinarith only [mul_nonneg hq.le hlog]
      _ ≤ _ := by
        change 4 * (q : ℝ) * H ≤ 16 * ((T : ℝ) / (q : ℝ)) + (8 * (L : ℝ) + 4 * (q : ℝ)) * H
        have h₁ : 0 ≤ (T : ℝ) / (q : ℝ) := by positivity
        have h₂ : 0 ≤ (L : ℝ) * H := by positivity
        nlinarith only [h₁, h₂]
  · have hP' (n : ℕ) (hn : n ∈ S) : P n ≤ T / L :=
      (hP n hn).trans (Nat.div_le_div_left (hS n hn).1 hL)
    have hraw := sum_norm_unweightedSum_le_of_dirichlet a happrox S (2 * L) (T / L) P
      (fun n hn => (hS n hn).2) hP'
    have hwidth : q ≤ 2 * w := by dsimp [w]; omega
    have hnum : ((2 * L) / w) * q ≤ 4 * L := by
      calc
        _ ≤ ((2 * L) / w) * (2 * w) := Nat.mul_le_mul_left _ hwidth
        _ = 2 * (((2 * L) / w) * w) := by ring
        _ ≤ _ := by
          have h := Nat.div_mul_le_self (2 * L) w
          omega
    have hcount : (((2 * L) / w + 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) / (q : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      gcongr
      exact (le_div_iff₀ hq).2 (by exact_mod_cast hnum)
    have hlen : ((T / L : ℕ) : ℝ) ≤ (T : ℝ) / (L : ℝ) :=
      (le_div_iff₀ hL').2 (by exact_mod_cast Nat.div_mul_le_self T L)
    have hpeak : 4 * (L : ℝ) / (q : ℝ) + 1 ≤ 8 * (L : ℝ) / (q : ℝ) := by
      have hlt : (q : ℝ) < 4 * (L : ℝ) := by exact_mod_cast lt_of_not_ge hsmall
      have hone := (le_div_iff₀ hq).2 (show (1 : ℝ) * (q : ℝ) ≤ 4 * (L : ℝ) by linarith)
      calc
        _ ≤ 4 * (L : ℝ) / (q : ℝ) + 4 * (L : ℝ) / (q : ℝ) := add_le_add le_rfl hone
        _ = _ := by ring
    change _ ≤ (((2 * L) / w + 1 : ℕ) : ℝ) * (2 * ((T / L : ℕ) : ℝ) + 2 * (q : ℝ) * H) at hraw
    calc
      _ ≤ (((2 * L) / w + 1 : ℕ) : ℝ) * (2 * ((T / L : ℕ) : ℝ) + 2 * (q : ℝ) * H) := hraw
      _ ≤ (4 * (L : ℝ) / (q : ℝ) + 1) * (2 * ((T : ℝ) / (L : ℝ)) + 2 * (q : ℝ) * H) := by
        gcongr
      _ = (4 * (L : ℝ) / (q : ℝ) + 1) * (2 * ((T : ℝ) / (L : ℝ))) +
            (8 * (L : ℝ) + 2 * (q : ℝ)) * H := by
        field_simp; ring
      _ ≤ (8 * (L : ℝ) / (q : ℝ)) * (2 * ((T : ℝ) / (L : ℝ))) +
            (8 * (L : ℝ) + 4 * (q : ℝ)) * H := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hpeak (by positivity)
        · apply mul_le_mul_of_nonneg_right _ hH
          linarith
      _ = _ := by
        change (8 * (L : ℝ) / (q : ℝ)) * (2 * ((T : ℝ) / (L : ℝ))) +
          (8 * (L : ℝ) + 4 * (q : ℝ)) * H =
          16 * ((T : ℝ) / (q : ℝ)) + (8 * (L : ℝ) + 4 * (q : ℝ)) * H
        field_simp; ring

/-- Summing the dyadic block estimate gives a Type I bound for arbitrary prefix lengths. -/
theorem sum_norm_unweightedSum_typeI_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (T D : ℕ) (P : ℕ → ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ D) (hP : ∀ n ∈ S, P n ≤ T / n) :
    (∑ n ∈ S, ‖unweightedSum (P n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      ((Nat.log 2 D + 1 : ℕ) : ℝ) *
        (16 * ((T : ℝ) / (a.den : ℝ)) +
          (8 * (D : ℝ) + 4 * (a.den : ℝ)) * (1 + Real.log (a.den : ℝ))) := by
  classical
  let B := Finset.range (Nat.log 2 D + 1)
  let H := 1 + Real.log (a.den : ℝ)
  let C := 16 * ((T : ℝ) / (a.den : ℝ)) + (8 * (D : ℝ) + 4 * (a.den : ℝ)) * H
  have hH : 0 ≤ H := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ a.den by exact_mod_cast a.den_pos)
    dsimp [H]
    linarith
  by_cases hD : D = 0
  · have hS₀ : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun n hn => by
      have := hS n hn
      omega
    rw [hS₀, Finset.sum_empty]
    positivity
  have hmaps (n : ℕ) (hn : n ∈ S) : Nat.log 2 n ∈ B :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hS n hn).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _k ∈ B, C := by
      apply Finset.sum_le_sum
      intro k hk
      let L := 2 ^ k
      have hL : 0 < L := by dsimp [L]; positivity
      have hLD : L ≤ D := by
        have hk' : k ≤ Nat.log 2 D := by
          have h := Finset.mem_range.mp hk
          omega
        exact (Nat.pow_le_pow_right (by decide) hk').trans (Nat.pow_log_le_self 2 hD)
      have hb (n : ℕ) (hn : n ∈ S.filter (fun n => Nat.log 2 n = k)) :
          L ≤ n ∧ n ≤ 2 * L := by
        obtain ⟨hnS, he⟩ := Finset.mem_filter.mp hn
        have h₁ := Nat.pow_log_le_self 2 (Nat.ne_of_gt (hS n hnS).1)
        have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
        rw [he] at h₁ h₂
        exact ⟨h₁, by rw [Nat.pow_succ, Nat.mul_comm] at h₂; exact h₂.le⟩
      refine (sum_norm_unweightedSum_dyadicBlock_le a happrox _ T L hL P hb
        (fun n hn => hP n (Finset.mem_filter.mp hn).1)).trans ?_
      change 16 * _ + (8 * (L : ℝ) + 4 * (a.den : ℝ)) * H ≤ C
      dsimp [C]
      gcongr
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, B, Finset.card_range, C, H]

end MinorArc227809

end

section

namespace MinorArc227809

open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def arithmeticExpSum (T : ℕ) (f : ArithmeticFunction ℝ) (t : Torus) : ℂ :=
  ∑ n ∈ Finset.Icc 1 T, (f n : ℂ) * fourier (n : ℤ) t

private theorem natSum_eq_trigSum (T : ℕ) (w : ℕ → ℝ) (t : Torus) :
    (∑ n ∈ Finset.Icc 1 T, (w n : ℂ) * fourier (n : ℤ) t) =
      trigSum (Finset.Icc 1 (T : ℤ)) (fun n => w n.toNat) t := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hI : (Finset.Icc 1 T).map e = Finset.Icc (1 : ℤ) (T : ℤ) := by
    ext n
    constructor
    · intro hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hk
      change (k : ℤ) ∈ Finset.Icc 1 (T : ℤ)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hn
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
      refine Finset.mem_map.mpr ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      change (n.toNat : ℤ) = n
      omega
  rw [trigSum, ← hI, Finset.sum_map]
  rfl

theorem arithmeticExpSum_vonMangoldt (T : ℕ) (t : Torus) :
    arithmeticExpSum T Λ t = mangoldtSum T t :=
  natSum_eq_trigSum T _ t

theorem unweightedSum_eq_natSum (T : ℕ) (t : Torus) :
    unweightedSum T t = ∑ n ∈ Finset.Icc 1 T, fourier (n : ℤ) t := by
  simpa only [Complex.ofReal_one, one_mul, unweightedSum] using
    (natSum_eq_trigSum T (fun _ => 1) t).symm

theorem arithmeticExpSum_add (T : ℕ) (f g : ArithmeticFunction ℝ) (t : Torus) :
    arithmeticExpSum T (f + g) t = arithmeticExpSum T f t + arithmeticExpSum T g t := by
  simp only [arithmeticExpSum, ArithmeticFunction.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib]

theorem arithmeticExpSum_sub (T : ℕ) (f g : ArithmeticFunction ℝ) (t : Torus) :
    arithmeticExpSum T (f - g) t = arithmeticExpSum T f t - arithmeticExpSum T g t := by
  have h (n : ℕ) : (f - g) n = f n - g n := rfl
  simp only [arithmeticExpSum, h, Complex.ofReal_sub,
    sub_mul, Finset.sum_sub_distrib]

/-- Dirichlet convolution under a finite exponential sum becomes a sum over a hyperbola. -/
theorem arithmeticExpSum_mul (T : ℕ) (f g : ArithmeticFunction ℝ) (t : Torus) :
    arithmeticExpSum T (f * g) t =
      ∑ d ∈ Finset.Icc 1 T, (f d : ℂ) *
        ∑ e ∈ Finset.Icc 1 (T / d), (g e : ℂ) * fourier ((d : ℤ) * (e : ℤ)) t := by
  let S := (Finset.Icc 1 T).sigma (fun n => n.divisorsAntidiagonal)
  let R := (Finset.Icc 1 T).sigma (fun d => Finset.Icc 1 (T / d))
  let φ (p : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨p.2.1, p.2.2⟩
  have hS (p : Σ _ : ℕ, ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ p.1 ≤ T ∧ p.2.1 * p.2.2 = p.1 := by
    obtain ⟨hn, hp⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact ⟨hl, hu, (Nat.mem_divisorsAntidiagonal.mp hp).1⟩
  calc
    _ = ∑ p ∈ S, ((f p.2.1 : ℂ) * (g p.2.2 : ℂ)) * fourier (p.1 : ℤ) t := by
      dsimp only [arithmeticExpSum, S]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro n _
      simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    _ = ∑ p ∈ R, ((f p.1 : ℂ) * (g p.2 : ℂ)) * fourier ((p.1 : ℤ) * (p.2 : ℤ)) t := by
      refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hn, hT, heq⟩ := hS p hp
        have hprod : 0 < p.2.1 * p.2.2 := by rwa [heq]
        have hd := Nat.pos_of_mul_pos_right hprod
        have he := Nat.pos_of_mul_pos_left hprod
        have hdT : p.2.1 ≤ T := (Nat.le_mul_of_pos_right _ he).trans (heq ▸ hT)
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨hd, hdT⟩, Finset.mem_Icc.mpr ⟨he, ?_⟩⟩
        apply (Nat.le_div_iff_mul_le hd).2
        change p.2.2 * p.2.1 ≤ T
        simpa only [mul_comm p.2.2 p.2.1, heq] using hT
      · intro p hp z hz he
        have hpair₁ := congrArg (fun s : Σ _ : ℕ, ℕ => s.1) he
        have hpair₂ := congrArg (fun s : Σ _ : ℕ, ℕ => s.2) he
        change p.2.1 = z.2.1 at hpair₁
        change p.2.2 = z.2.2 at hpair₂
        have hfirst : p.1 = z.1 := by
          rw [← (hS p hp).2.2, ← (hS z hz).2.2, hpair₁, hpair₂]
        exact Sigma.ext hfirst (heq_of_eq (Prod.ext hpair₁ hpair₂))
      · intro p hp
        obtain ⟨hd, he⟩ := Finset.mem_sigma.mp hp
        have hd₀ := (Finset.mem_Icc.mp hd).1
        obtain ⟨he₀, heT⟩ := Finset.mem_Icc.mp he
        have hprod : 0 < p.1 * p.2 := Nat.mul_pos hd₀ he₀
        have hT : p.1 * p.2 ≤ T := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hd₀).mp heT
        refine ⟨⟨p.1 * p.2, p.1, p.2⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Finset.mem_Icc.mpr ⟨hprod, hT⟩
        · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hprod.ne'⟩
      · intro p hp
        dsimp only [φ]
        rw [← Nat.cast_mul, (hS p hp).2.2]
    _ = _ := by
      dsimp only [R]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- Truncate the support of an arithmetic function at a natural-number cutoff. -/
def vaughanCutoff (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

/-- The four sums in Vaughan's identity with their exact finite cutoffs. -/
theorem mangoldtSum_vaughan (T U V : ℕ) (t : Torus) :
    let u := vaughanCutoff U (μ : ArithmeticFunction ℝ)
    let v := vaughanCutoff V Λ
    mangoldtSum T t =
      arithmeticExpSum T v t +
      arithmeticExpSum T (u * ArithmeticFunction.log) t -
      arithmeticExpSum T (u * v * ζ) t +
      arithmeticExpSum T ((μ - u) * ((Λ - v) * ζ)) t := by
  intro u v
  rw [← arithmeticExpSum_vonMangoldt]
  have hv : Λ = v + u * ArithmeticFunction.log - u * v * ζ + (μ - u) * (Λ - v) * ζ :=
    vaughan_identity U V
  calc
    _ = arithmeticExpSum T (v + u * ArithmeticFunction.log - u * v * ζ + (μ - u) * (Λ - v) * ζ) t :=
      congrArg (fun f => arithmeticExpSum T f t) hv
    _ = _ := by
      simp only [arithmeticExpSum_add, arithmeticExpSum_sub, mul_assoc]

end MinorArc227809

end

section

namespace MinorArc227809

open AddCircle
open scoped ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def hyperbolaLinearAt (T : ℕ) (R : Finset ℕ) (b : ℕ → ℂ)
    (t : Torus) (m : ℕ) : ℂ :=
  ∑ n ∈ R, if m * n ≤ T then b n * fourier ((m : ℤ) * (n : ℤ)) t else 0

noncomputable def hyperbolaKernel (T : ℕ) (S : Finset ℕ) (t : Torus) (n r : ℕ) : ℂ :=
  ∑ m ∈ S with m * n ≤ T ∧ m * r ≤ T,
    fourier ((m : ℤ) * ((n : ℤ) - (r : ℤ))) t

private theorem norm_sum_weighted_sq_le {ι : Type*} (S : Finset ι) {a b : ι → ℂ}
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ S, a i * b i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖b i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ S, a i * b i‖ ≤ ∑ i ∈ S, ‖b i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg (b i))
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖b i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa using h)

private theorem sum_hyperbolaNormSq_eq (T : ℕ) (S R : Finset ℕ) (b : ℕ → ℂ) (t : Torus) :
    (↑(∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ R, ∑ r ∈ R, b n * conj (b r) * hyperbolaKernel T S t n r := by
  classical
  let c (m n : ℕ) : ℂ := if m * n ≤ T then b n * fourier ((m : ℤ) * (n : ℤ)) t else 0
  have hLin (m : ℕ) : hyperbolaLinearAt T R b t m = ∑ n ∈ R, c m n := rfl
  calc
    _ = ∑ m ∈ S, ∑ n ∈ R, ∑ r ∈ R, c m n * conj (c m r) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [Complex.ofReal_pow, ← Complex.mul_conj', hLin, map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ n ∈ R, ∑ r ∈ R, ∑ m ∈ S, c m n * conj (c m r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro r _
      rw [hyperbolaKernel, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hn : m * n ≤ T <;> by_cases hr : m * r ≤ T
      · simp only [c, hn, hr, and_self, if_true, map_mul]
        have hf : fourier ((m : ℤ) * (n : ℤ)) t * conj (fourier ((m : ℤ) * (r : ℤ)) t) =
            fourier ((m : ℤ) * ((n : ℤ) - (r : ℤ))) t := by
          rw [← fourier_neg, ← fourier_add]
          apply congrArg (fun z : ℤ => fourier z t)
          ring
        calc
          _ = b n * conj (b r) *
              (fourier ((m : ℤ) * (n : ℤ)) t * conj (fourier ((m : ℤ) * (r : ℤ)) t)) := by ring
          _ = _ := by rw [hf]
      · simp [c, hn, hr]
      · simp [c, hn, hr]
      · simp [c, hn, hr]

/-- Cauchy–Schwarz reduces a weighted Type II sum to its geometric kernels. -/
theorem norm_hyperbolaBilinear_sq_le (T : ℕ) (S R : Finset ℕ) (a b : ℕ → ℂ)
    (t : Torus) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m ∈ S, ‖a m‖ ≤ 1) (hb : ∀ n ∈ R, ‖b n‖ ≤ B) :
    ‖∑ m ∈ S, a m * hyperbolaLinearAt T R b t m‖ ^ 2 ≤
      (S.card : ℝ) * (B ^ 2 * ∑ n ∈ R, ∑ r ∈ R, ‖hyperbolaKernel T S t n r‖) := by
  refine (norm_sum_weighted_sq_le S ha).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hnonneg : (0 : ℝ) ≤ ∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : ‖(↑(∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 : ℝ) : ℂ)‖ =
      ∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [← he, sum_hyperbolaNormSq_eq]
  refine (norm_sum_le _ _).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun r hr => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb n hn) (hb r hr) (norm_nonneg _) hB) (norm_nonneg _)

private theorem norm_Ioc_fourier_eq (L U : ℕ) (t : Torus) :
    ‖∑ m ∈ Finset.Ioc L U, fourier (m : ℤ) t‖ = ‖unweightedSum (U - L) t‖ := by
  have hindex :
      (∑ m ∈ Finset.Ioc L U, fourier (m : ℤ) t) =
        ∑ j ∈ Finset.Icc 1 ((U - L : ℕ) : ℤ), fourier ((L : ℤ) + j) t := by
    refine Finset.sum_bij (fun m _ => (m : ℤ) - (L : ℤ)) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmL, hmU⟩ := Finset.mem_Ioc.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m _ n _ h
      omega
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      refine ⟨((L : ℤ) + j).toNat, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m _
      apply congrArg (fun z : ℤ => fourier z t)
      omega
  rw [hindex, norm_shiftedUnweightedSum_eq]

theorem norm_hyperbolaKernel_swap (T : ℕ) (S : Finset ℕ) (t : Torus) (n r : ℕ) :
    ‖hyperbolaKernel T S t n r‖ = ‖hyperbolaKernel T S t r n‖ := by
  have h : hyperbolaKernel T S t n r = conj (hyperbolaKernel T S t r n) := by
    unfold hyperbolaKernel
    have hfilter : S.filter (fun m => m * r ≤ T ∧ m * n ≤ T) =
        S.filter (fun m => m * n ≤ T ∧ m * r ≤ T) :=
      Finset.filter_congr fun _ _ => and_comm
    rw [hfilter, map_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← fourier_neg]
    apply congrArg (fun z : ℤ => fourier z t)
    ring
  rw [h, Complex.norm_conj]

/-- The product constraints cut out an interval, whose Fourier sum depends on the index gap. -/
theorem norm_hyperbolaKernel_Ioc_eq (T L U n r : ℕ) (hn : 0 < n)
    (hrn : r ≤ n) (α : ℝ) :
    ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖ =
      ‖unweightedSum (min U (T / n) - L) ((((n - r : ℕ) : ℝ) * α : ℝ) : Torus)‖ := by
  let V := min U (T / n)
  have hindex : (Finset.Ioc L U).filter (fun m => m * n ≤ T ∧ m * r ≤ T) =
      Finset.Ioc L V := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, V, le_min_iff, Nat.le_div_iff_mul_le hn]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1⟩,
      fun h => ⟨⟨h.1, h.2.1⟩, h.2.2, (Nat.mul_le_mul_left m hrn).trans h.2.2⟩⟩
  dsimp only [hyperbolaKernel]
  rw [hindex]
  have hphase (m : ℕ) : fourier ((m : ℤ) * ((n : ℤ) - (r : ℤ))) (α : Torus) =
      fourier (m : ℤ) ((((n - r : ℕ) : ℝ) * α : ℝ) : Torus) := by
    rw [fourier_coe_apply, fourier_coe_apply]
    push_cast [Nat.cast_sub hrn]
    apply congrArg Complex.exp
    ring
  simp_rw [hphase]
  exact norm_Ioc_fourier_eq L V _

/-- Summing the kernels with one fixed index reduces to two sums of geometric progressions. -/
theorem sum_norm_hyperbolaKernel_left_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T L U M n : ℕ) (R : Finset ℕ) (hn : 0 < n) (hnM : n ≤ M)
    (hR : ∀ r ∈ R, 0 < r ∧ r ≤ M) :
    (∑ r ∈ R, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤
      2 * (((M / (a.den / 2 + 1) + 1 : ℕ) : ℝ) *
        (2 * ((U - L : ℕ) : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ)))) := by
  let P := R.filter (fun r => r ≤ n)
  let Q := R.filter (fun r => ¬ r ≤ n)
  let gap₁ (r : ℕ) := n - r
  let gap₂ (r : ℕ) := r - n
  let len (r : ℕ) := min U (T / r) - L
  let value (r d : ℕ) := ‖unweightedSum (len r) ((((d : ℝ) * α : ℝ) : Torus))‖
  let K := ((M / (a.den / 2 + 1) + 1 : ℕ) : ℝ) *
    (2 * ((U - L : ℕ) : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ)))
  have hlen (r : ℕ) : len r ≤ U - L := Nat.sub_le_sub_right (min_le_left _ _) _
  have hinj₁ : Set.InjOn gap₁ ↑P := by
    intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    change n - x = n - y at he
    omega
  have hinj₂ : Set.InjOn gap₂ ↑Q := by
    intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    change x - n = y - n at he
    omega
  have hcap₁ (d : ℕ) (hd : d ∈ P.image gap₁) : d ≤ M := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hd
    exact (Nat.sub_le _ _).trans hnM
  have hcap₂ (d : ℕ) (hd : d ∈ Q.image gap₂) : d ≤ M := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    exact (Nat.sub_le _ _).trans (hR r (Finset.mem_filter.mp hr).1).2
  have hP : (∑ r ∈ P, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤ K := by
    calc
      _ = ∑ r ∈ P, value n (gap₁ r) := by
        refine Finset.sum_congr rfl (fun r hr => ?_)
        exact norm_hyperbolaKernel_Ioc_eq T L U n r hn (Finset.mem_filter.mp hr).2 α
      _ = ∑ d ∈ P.image gap₁, value n d := (Finset.sum_image hinj₁).symm
      _ ≤ K := sum_norm_unweightedSum_le_of_dirichlet a happrox (P.image gap₁) M (U - L)
        (fun _ => len n) hcap₁ (fun _ _ => hlen n)
  have hQ : (∑ r ∈ Q, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤ K := by
    calc
      _ = ∑ r ∈ Q, value (n + gap₂ r) (gap₂ r) := by
        refine Finset.sum_congr rfl (fun r hr => ?_)
        obtain ⟨hrR, hrn⟩ := Finset.mem_filter.mp hr
        have he : n + gap₂ r = r := by dsimp [gap₂]; omega
        rw [he, norm_hyperbolaKernel_swap]
        exact norm_hyperbolaKernel_Ioc_eq T L U r n (hR r hrR).1 (by omega) α
      _ = ∑ d ∈ Q.image gap₂, value (n + d) d := by rw [Finset.sum_image hinj₂]
      _ ≤ K := sum_norm_unweightedSum_le_of_dirichlet a happrox (Q.image gap₂) M (U - L)
        (fun d => len (n + d)) hcap₂ (fun d _ => hlen (n + d))
  have h := add_le_add hP hQ
  dsimp only [P, Q] at h
  rw [Finset.sum_filter_add_sum_filter_not] at h
  exact h.trans_eq (by change K + K = 2 * K; ring)

/-- A quantitative Type II estimate for a block of the first variable. -/
theorem norm_hyperbolaBilinear_Ioc_sq_le_of_dirichlet {α : ℝ} (a₀ : ℚ)
    (happrox : |α - (a₀ : ℝ)| ≤ 1 / (a₀.den : ℝ) ^ 2)
    (T L U M : ℕ) (R : Finset ℕ) (a b : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m ∈ Finset.Ioc L U, ‖a m‖ ≤ 1) (hb : ∀ n ∈ R, ‖b n‖ ≤ B)
    (hR : ∀ n ∈ R, 0 < n ∧ n ≤ M) :
    ‖∑ m ∈ Finset.Ioc L U, a m * hyperbolaLinearAt T R b (α : Torus) m‖ ^ 2 ≤
      ((U - L : ℕ) : ℝ) * B ^ 2 * (R.card : ℝ) *
        (2 * (((M / (a₀.den / 2 + 1) + 1 : ℕ) : ℝ) *
          (2 * ((U - L : ℕ) : ℝ) + 2 * (a₀.den : ℝ) * (1 + Real.log (a₀.den : ℝ))))) := by
  let H := 2 * (((M / (a₀.den / 2 + 1) + 1 : ℕ) : ℝ) *
    (2 * ((U - L : ℕ) : ℝ) + 2 * (a₀.den : ℝ) * (1 + Real.log (a₀.den : ℝ))))
  have hsum : (∑ n ∈ R, ∑ r ∈ R, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤
      (R.card : ℝ) * H := by
    calc
      _ ≤ ∑ _n ∈ R, H := Finset.sum_le_sum fun n hn =>
        sum_norm_hyperbolaKernel_left_le a₀ happrox T L U M n R (hR n hn).1 (hR n hn).2 hR
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  refine (norm_hyperbolaBilinear_sq_le T (Finset.Ioc L U) R a b (α : Torus) hB ha hb).trans ?_
  rw [Nat.card_Ioc]
  calc
    _ ≤ ((U - L : ℕ) : ℝ) * (B ^ 2 * ((R.card : ℝ) * H)) := by gcongr
    _ = _ := by
      change ((U - L : ℕ) : ℝ) * (B ^ 2 * ((R.card : ℝ) * H)) =
        ((U - L : ℕ) : ℝ) * B ^ 2 * (R.card : ℝ) * H
      ring

end MinorArc227809

end

section

namespace MinorArc227809

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def typeIIBlockBound (T U V q : ℕ) (B : ℝ) : ℝ :=
  8 * (T : ℝ) * B ^ 2 *
    (4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (V : ℝ) +
      (2 * ((T : ℝ) / (U : ℝ)) + (q : ℝ)) * (1 + Real.log (q : ℝ)))

private theorem cast_nat_div_le (T n : ℕ) (hn : 0 < n) :
    ((T / n : ℕ) : ℝ) ≤ (T : ℝ) / (n : ℝ) :=
  (le_div_iff₀ (by exact_mod_cast hn)).2 (by exact_mod_cast Nat.div_mul_le_self T n)

/-- Type II on a short interval, with the bounds imposed by the two Vaughan cutoffs. -/
theorem norm_typeII_block_sq_le {α : ℝ} (a₀ : ℚ)
    (happrox : |α - (a₀ : ℝ)| ≤ 1 / (a₀.den : ℝ) ^ 2)
    (T U V L P : ℕ) (hU : 0 < U) (hV : 0 < V) (hUL : U ≤ L)
    (hP : P ≤ T / (V + 1)) (hspan : P - L ≤ 2 * L)
    (a b : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m ∈ Finset.Ioc L P, ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Finset.Ioc V (T / L), ‖b n‖ ≤ B) :
    ‖∑ m ∈ Finset.Ioc L P, a m * hyperbolaLinearAt T (Finset.Ioc V (T / L)) b (α : Torus) m‖ ^ 2 ≤
      typeIIBlockBound T U V a₀.den B := by
  let q := a₀.den
  let w := q / 2 + 1
  let M := T / L
  let S := P - L
  let H := 1 + Real.log (q : ℝ)
  let R := Finset.Ioc V M
  have hL : 0 < L := hU.trans_le hUL
  have hq : 0 < (q : ℝ) := by exact_mod_cast a₀.den_pos
  have hH : 0 ≤ H := by
    dsimp [H]
    have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast a₀.den_pos)
    linarith
  have hR (n : ℕ) (hn : n ∈ R) : 0 < n ∧ n ≤ M := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
    exact ⟨hV.trans hl, hu⟩
  have hraw := norm_hyperbolaBilinear_Ioc_sq_le_of_dirichlet a₀ happrox T L P M R a b hB ha hb hR
  have hRC : (R.card : ℝ) ≤ M := by
    rw [show R.card = M - V by exact Nat.card_Ioc V M]
    exact_mod_cast Nat.sub_le M V
  have hSM : (S : ℝ) * (M : ℝ) ≤ 2 * (T : ℝ) := by
    have hNat : S * M ≤ 2 * T := by
      calc
        _ ≤ (2 * L) * M := Nat.mul_le_mul_right _ hspan
        _ = 2 * (M * L) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self T L)
    exact_mod_cast hNat
  have hS : (S : ℝ) ≤ (T : ℝ) / (V : ℝ) := by
    have hNat : S ≤ T / V :=
      ((Nat.sub_le P L).trans hP).trans (Nat.div_le_div_left (Nat.le_succ V) hV)
    exact (show (S : ℝ) ≤ ((T / V : ℕ) : ℝ) by exact_mod_cast hNat).trans (cast_nat_div_le T V hV)
  have hM : (M : ℝ) ≤ (T : ℝ) / (U : ℝ) :=
    (show (M : ℝ) ≤ ((T / U : ℕ) : ℝ) by exact_mod_cast Nat.div_le_div_left hUL hU).trans
      (cast_nat_div_le T U hU)
  have hcount : (((M / w + 1 : ℕ) : ℝ)) ≤ 2 * (M : ℝ) / (q : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    gcongr
    refine (le_div_iff₀ hq).2 ?_
    have hwidth : q ≤ 2 * w := by dsimp [w]; omega
    have hn : (M / w) * q ≤ 2 * M := by
      calc
        _ ≤ (M / w) * (2 * w) := Nat.mul_le_mul_left _ hwidth
        _ = 2 * ((M / w) * w) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self M w)
    exact_mod_cast hn
  have hfactor : 2 * ((((M / w + 1 : ℕ) : ℝ)) * (2 * (S : ℝ) + 2 * (q : ℝ) * H)) ≤
      4 * (4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (V : ℝ) +
        (2 * ((T : ℝ) / (U : ℝ)) + (q : ℝ)) * H) := by
    calc
      _ ≤ 2 * ((2 * (M : ℝ) / (q : ℝ) + 1) * (2 * (S : ℝ) + 2 * (q : ℝ) * H)) := by gcongr
      _ = 4 * (2 * ((S : ℝ) * (M : ℝ)) / (q : ℝ) + (S : ℝ) + (2 * (M : ℝ) + (q : ℝ)) * H) := by
        field_simp
        ring
      _ ≤ _ := by
        have ht : 2 * ((S : ℝ) * (M : ℝ)) / (q : ℝ) ≤ 4 * ((T : ℝ) / (q : ℝ)) := by
          calc
            _ ≤ 2 * (2 * (T : ℝ)) / (q : ℝ) := by gcongr
            _ = _ := by ring
        gcongr
  have houter : (S : ℝ) * B ^ 2 * (R.card : ℝ) ≤ 2 * (T : ℝ) * B ^ 2 := by
    calc
      _ ≤ (S : ℝ) * B ^ 2 * (M : ℝ) := by gcongr
      _ = ((S : ℝ) * (M : ℝ)) * B ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine hraw.trans ?_
  change (S : ℝ) * B ^ 2 * (R.card : ℝ) *
      (2 * ((((M / w + 1 : ℕ) : ℝ)) * (2 * (S : ℝ) + 2 * (q : ℝ) * H))) ≤ _
  calc
    _ ≤ (2 * (T : ℝ) * B ^ 2) * (4 * (4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (V : ℝ) +
      (2 * ((T : ℝ) / (U : ℝ)) + (q : ℝ)) * H)) := by gcongr
    _ = _ := by dsimp [typeIIBlockBound, H, q]; ring

end MinorArc227809

end

section

namespace MinorArc227809

open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem vaughanCutoff_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    vaughanCutoff U f n = if n ≤ U then f n else 0 := rfl

theorem sub_vaughanCutoff_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    (f - vaughanCutoff U f) n = if n ≤ U then 0 else f n := by
  change f n - (if n ≤ U then f n else 0) = _
  split <;> simp

private theorem abs_real_moebius_le_one (n : ℕ) : |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [ArithmeticFunction.intCoe_apply]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

theorem abs_cutoff_moebius_le_one (U n : ℕ) :
    |vaughanCutoff U (μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [vaughanCutoff_apply]
  split
  · exact abs_real_moebius_le_one n
  · simp

theorem abs_sub_cutoff_moebius_le_one (U n : ℕ) :
    |((μ : ArithmeticFunction ℝ) - vaughanCutoff U μ) n| ≤ 1 := by
  rw [sub_vaughanCutoff_apply]
  split
  · simp
  · exact abs_real_moebius_le_one n

theorem cutoff_vonMangoldt_bounds (V n : ℕ) :
    0 ≤ vaughanCutoff V Λ n ∧ vaughanCutoff V Λ n ≤ Λ n := by
  rw [vaughanCutoff_apply]
  split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem sub_cutoff_vonMangoldt_bounds (V n : ℕ) :
    0 ≤ (Λ - vaughanCutoff V Λ) n ∧ (Λ - vaughanCutoff V Λ) n ≤ Λ n := by
  rw [sub_vaughanCutoff_apply]
  split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem cutoff_moebius_mul_vonMangoldt_support (U V n : ℕ) (hn : U * V < n) :
    (vaughanCutoff U (μ : ArithmeticFunction ℝ) * vaughanCutoff V Λ) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases hu : p.1 ≤ U
  · have hv : ¬p.2 ≤ V := by
      intro hv
      have h := Nat.mul_le_mul hu hv
      omega
    simp only [vaughanCutoff_apply V, if_neg hv, mul_zero]
  · simp only [vaughanCutoff_apply U, if_neg hu, zero_mul]

theorem abs_cutoff_moebius_mul_vonMangoldt_le (U V n : ℕ) :
    |(vaughanCutoff U (μ : ArithmeticFunction ℝ) * vaughanCutoff V Λ) n| ≤
      Real.log (n : ℝ) := by
  rw [ArithmeticFunction.mul_apply, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖vaughanCutoff U (μ : ArithmeticFunction ℝ) p.1 *
        vaughanCutoff V Λ p.2‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, Λ p.2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hv := cutoff_vonMangoldt_bounds V p.2
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv.1]
      simpa only [one_mul] using
        (mul_le_mul (abs_cutoff_moebius_le_one U p.1) hv.2 hv.1 (by norm_num : (0 : ℝ) ≤ 1))
    _ = Real.log (n : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d => Λ d), ArithmeticFunction.vonMangoldt_sum]

theorem sub_cutoff_vonMangoldt_mul_zeta_bounds (V n : ℕ) :
    0 ≤ ((Λ - vaughanCutoff V Λ) * ζ) n ∧
      ((Λ - vaughanCutoff V Λ) * ζ) n ≤ Real.log (n : ℝ) := by
  rw [ArithmeticFunction.coe_mul_zeta_apply, ← ArithmeticFunction.vonMangoldt_sum]
  exact ⟨Finset.sum_nonneg fun d _ => (sub_cutoff_vonMangoldt_bounds V d).1,
    Finset.sum_le_sum fun d _ => (sub_cutoff_vonMangoldt_bounds V d).2⟩

theorem sub_cutoff_vonMangoldt_mul_zeta_support (V n : ℕ) (hn : n ≤ V) :
    ((Λ - vaughanCutoff V Λ) * ζ) n = 0 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨hdiv, hn₀⟩ := Nat.mem_divisors.mp hd
  have hdV := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) hdiv).trans hn
  rw [sub_vaughanCutoff_apply, if_pos hdV]

end MinorArc227809

end

section

namespace MinorArc227809

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem inner_eq_hyperbola (T V L m : ℕ) (hL : 0 < L) (hm : L < m)
    (g : ArithmeticFunction ℝ) (hg : ∀ n ≤ V, g n = 0) (t : Torus) :
    (∑ n ∈ Finset.Icc 1 (T / m), (g n : ℂ) * fourier ((m : ℤ) * (n : ℤ)) t) =
      hyperbolaLinearAt T (Finset.Ioc V (T / L)) (fun n => (g n : ℂ)) t m := by
  let S := Finset.Ioc V (T / m)
  let R := Finset.Ioc V (T / L)
  let a (n : ℕ) := (g n : ℂ) * fourier ((m : ℤ) * (n : ℤ)) t
  have h₁ : (∑ n ∈ S, a n) = ∑ n ∈ Finset.Icc 1 (T / m), a n := by
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hmiss => ?_)
    · obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.zero_lt_of_lt hl, hu⟩
    · have hnV : n ≤ V := by
        have hu := (Finset.mem_Icc.mp hn).2
        by_contra! hl
        exact hmiss (Finset.mem_Ioc.mpr ⟨hl, hu⟩)
      simp [a, hg n hnV]
  have h₂ : R.filter (fun n => m * n ≤ T) = S := by
    have hm₀ := hL.trans hm
    have hq := Nat.div_le_div_left hm.le hL (a := T)
    ext n
    simp only [S, R, Finset.mem_filter, Finset.mem_Ioc]
    rw [mul_comm m n, ← Nat.le_div_iff_mul_le hm₀]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hq⟩, h.2⟩⟩
  change (∑ n ∈ Finset.Icc 1 (T / m), a n) = ∑ n ∈ R, if m * n ≤ T then a n else 0
  rw [← Finset.sum_filter, h₂, h₁]

/-- Finite Type II estimate summed over dyadic intervals of the outside variable. -/
theorem norm_arithmeticExpSum_mul_typeII_le {α : ℝ} (a₀ : ℚ)
    (happrox : |α - (a₀ : ℝ)| ≤ 1 / (a₀.den : ℝ) ^ 2)
    (T U V : ℕ) (hU : 0 < U) (hV : 0 < V) (f g : ArithmeticFunction ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n ≤ T, |g n| ≤ B)
    (hfs : ∀ n ≤ U, f n = 0) (hgs : ∀ n ≤ V, g n = 0) :
    ‖arithmeticExpSum T (f * g) (α : Torus)‖ ≤
      ((Nat.log 2 (T / (V + 1)) + 1 : ℕ) : ℝ) *
        Real.sqrt (typeIIBlockBound T U V a₀.den B) := by
  let E := T / (V + 1)
  let S := Finset.Ioc U E
  let D := Finset.range (Nat.log 2 E + 1)
  let F (m : ℕ) := (f m : ℂ) * ∑ n ∈ Finset.Icc 1 (T / m),
    (g n : ℂ) * fourier ((m : ℤ) * (n : ℤ)) (α : Torus)
  have hfull : arithmeticExpSum T (f * g) (α : Torus) = ∑ m ∈ Finset.Icc 1 T, F m :=
    arithmeticExpSum_mul T f g _
  have hcut : (∑ m ∈ S, F m) = ∑ m ∈ Finset.Icc 1 T, F m := by
    refine Finset.sum_subset (fun m hm => ?_) (fun m hm hmiss => ?_)
    · obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm
      exact Finset.mem_Icc.mpr ⟨hU.trans hl, hu.trans (Nat.div_le_self _ _)⟩
    · by_cases hmu : m ≤ U
      · simp [F, hfs m hmu]
      · have hmE : E < m := by
          by_contra! hmE
          exact hmiss (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hmu, hmE⟩)
        have hm₀ := (Finset.mem_Icc.mp hm).1
        have hmul : T < m * (V + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos V)).mp hmE
        have hdiv : T / m < V + 1 :=
          (Nat.div_lt_iff_lt_mul hm₀).mpr (by simpa only [mul_comm] using hmul)
        have hzero : (∑ n ∈ Finset.Icc 1 (T / m), (g n : ℂ) *
            fourier ((m : ℤ) * (n : ℤ)) (α : Torus)) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hn' : n ≤ V := (Finset.mem_Icc.mp hn).2.trans (Nat.le_of_lt_succ hdiv)
          simp [hgs n hn']
        simp only [F, hzero, mul_zero]
  rw [hfull, ← hcut]
  have hmaps (m : ℕ) (hm : m ∈ S) : Nat.log 2 m ∈ D :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_Ioc.mp hm).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  let C := Real.sqrt (typeIIBlockBound T U V a₀.den B)
  calc
    _ ≤ ∑ _k ∈ D, C := by
      refine Finset.sum_le_sum fun k _ => ?_
      let L := max U (2 ^ k - 1)
      let P := min E (2 ^ (k + 1) - 1)
      have hUL : U ≤ L := le_max_left _ _
      have hL := hU.trans_le hUL
      have hP : P ≤ E := min_le_left _ _
      have hspan : P - L ≤ 2 * L := by
        have hPow : 0 < 2 ^ k := by positivity
        have h₂ : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
        have hPl : P ≤ 2 ^ (k + 1) - 1 := min_le_right _ _
        have hLl : 2 ^ k - 1 ≤ L := le_max_right _ _
        omega
      have hblock : S.filter (fun m => Nat.log 2 m = k) = Finset.Ioc L P := by
        ext m
        simp only [S, Finset.mem_filter, Finset.mem_Ioc, L, P, max_lt_iff, le_min_iff]
        constructor
        · rintro ⟨⟨hmU, hmE⟩, hlog⟩
          have hmn : m ≠ 0 := (hU.trans hmU).ne'
          have h := (Nat.log_eq_iff (Or.inr ⟨by decide, hmn⟩)).mp hlog
          have hpow : 0 < 2 ^ k := by positivity
          omega
        · rintro ⟨⟨hmU, hmlo⟩, hmE, hmhi⟩
          have hmn : m ≠ 0 := (hU.trans hmU).ne'
          have hpow : 0 < 2 ^ (k + 1) := by positivity
          exact ⟨⟨hmU, hmE⟩, (Nat.log_eq_iff (Or.inr ⟨by decide, hmn⟩)).mpr ⟨by omega, by omega⟩⟩
      rw [hblock]
      have heq : (∑ m ∈ Finset.Ioc L P, F m) = ∑ m ∈ Finset.Ioc L P,
          (f m : ℂ) * hyperbolaLinearAt T (Finset.Ioc V (T / L)) (fun n => (g n : ℂ)) (α : Torus) m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [F, inner_eq_hyperbola T V L m hL (Finset.mem_Ioc.mp hm).1 g hgs]
      rw [heq]
      refine le_trans (le_of_eq (Real.sqrt_sq (norm_nonneg _)).symm) (Real.sqrt_le_sqrt ?_)
      refine norm_typeII_block_sq_le a₀ happrox T U V L P hU hV hUL hP hspan
        (fun m => (f m : ℂ)) (fun n => (g n : ℂ)) hB ?_ ?_
      · intro m _
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hf m
      · intro n hn
        simpa only [Complex.norm_real, Real.norm_eq_abs] using
          hg n ((Finset.mem_Ioc.mp hn).2.trans (Nat.div_le_self _ _))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, D, Finset.card_range, E, C]

end MinorArc227809

end

section

namespace MinorArc227809

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem sum_Icc_one_eq_range {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → R) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ i ∈ Finset.range N, f (i + 1) := by
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_range.mpr (by omega)
  · intro n hn m hm he
    have hl := (Finset.mem_Icc.mp hn).1
    have hl' := (Finset.mem_Icc.mp hm).1
    omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1]

noncomputable def logExpSum (N : ℕ) (t : Torus) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * fourier (n : ℤ) t

private theorem log_increment_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, (Real.log (((i + 1 + 1 : ℕ) : ℝ)) -
      Real.log (((i + 1 : ℕ) : ℝ)))) = Real.log (((N + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    change Real.log (((N + 1 : ℕ) : ℝ)) +
      (Real.log (((N + 1 + 1 : ℕ) : ℝ)) - Real.log (((N + 1 : ℕ) : ℝ))) =
        Real.log (((N + 1 + 1 : ℕ) : ℝ))
    ring

/-- Monotone logarithmic weights cost at most twice the logarithm times the largest prefix. -/
theorem norm_logExpSum_le_of_prefix (N : ℕ) (t : Torus) {W : ℝ}
    (hprefix : ∀ n ≤ N, ‖unweightedSum n t‖ ≤ W) :
    ‖logExpSum N t‖ ≤ 2 * Real.log (N : ℝ) * W := by
  by_cases hN : N = 0
  · subst N
    simp [logExpSum]
  have hpos : 0 < N := Nat.pos_of_ne_zero hN
  let f (i : ℕ) : ℂ := (Real.log (((i + 1 : ℕ) : ℝ)) : ℂ)
  let g (i : ℕ) : ℂ := fourier ((i + 1 : ℕ) : ℤ) t
  let F (n : ℕ) : ℂ := ∑ i ∈ Finset.range n, g i
  let a (i : ℕ) : ℝ := Real.log (((i + 1 + 1 : ℕ) : ℝ)) - Real.log (((i + 1 : ℕ) : ℝ))
  have hF (n : ℕ) : F n = unweightedSum n t := by
    rw [unweightedSum_eq_natSum, sum_Icc_one_eq_range]
  have hLast : ‖f (N - 1)‖ = Real.log (N : ℝ) := by
    simp only [f, Nat.sub_add_cancel hpos, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpos))
  have hinc (i : ℕ) : ‖f (i + 1) - f i‖ = a i := by
    dsimp only [f, a]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply abs_of_nonneg
    apply sub_nonneg.mpr
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (i + 1))
  have habel : logExpSum N t = f (N - 1) * F N -
      ∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) * F (i + 1) := by
    rw [logExpSum, sum_Icc_one_eq_range]
    simpa only [f, g, F, smul_eq_mul] using Finset.sum_range_by_parts f g N
  rw [habel]
  calc
    _ ≤ ‖f (N - 1) * F N‖ +
          ‖∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) * F (i + 1)‖ := norm_sub_le _ _
    _ ≤ Real.log (N : ℝ) * W + ∑ i ∈ Finset.range (N - 1), a i * W := by
      apply add_le_add
      · rw [norm_mul, hLast, hF]
        exact mul_le_mul_of_nonneg_left (hprefix N le_rfl) (Real.log_nonneg (by exact_mod_cast hpos))
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
        rw [norm_mul, hF, ← hinc]
        exact mul_le_mul_of_nonneg_left (hprefix _ hi') (norm_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, log_increment_sum, Nat.sub_add_cancel hpos]
      ring

theorem exists_prefix_for_logExpSum (N : ℕ) (t : Torus) :
    ∃ p ≤ N, ‖logExpSum N t‖ ≤ 2 * Real.log (N : ℝ) * ‖unweightedSum p t‖ := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.Icc 0 N)
    (fun j => ‖unweightedSum j t‖) ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  refine ⟨i, (Finset.mem_Icc.mp hi).2, norm_logExpSum_le_of_prefix N t ?_⟩
  exact fun p hp => hmax p (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp⟩)

end MinorArc227809

end

section

namespace MinorArc227809

open AddCircle
open scoped ArithmeticFunction.zeta

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def typeIBound (T D q : ℕ) : ℝ :=
  ((Nat.log 2 D + 1 : ℕ) : ℝ) *
    (16 * ((T : ℝ) / (q : ℝ)) +
      (8 * (D : ℝ) + 4 * (q : ℝ)) * (1 + Real.log (q : ℝ)))

private theorem fourier_mul_frequency (d n : ℕ) (α : ℝ) :
    fourier ((d : ℤ) * (n : ℤ)) (α : Torus) =
      fourier (n : ℤ) (((d : ℝ) * α : ℝ) : Torus) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  push_cast
  apply congrArg Complex.exp
  ring

/-- A Type I estimate when each inner sum is controlled by one unweighted prefix. -/
private theorem norm_sum_le_typeIBound {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (T D : ℕ) {C : ℝ} (hC : 0 ≤ C) (F : ℕ → ℂ)
    (hS : ∀ d ∈ S, 0 < d ∧ d ≤ D)
    (hF : ∀ d : ℕ, ∃ p ≤ T / d,
      ‖F d‖ ≤ C * ‖unweightedSum p (((d : ℝ) * α : ℝ) : Torus)‖) :
    ‖∑ d ∈ S, F d‖ ≤ C * typeIBound T D a.den := by
  choose P hP hbound using hF
  calc
    _ ≤ ∑ d ∈ S, ‖F d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ S, C * ‖unweightedSum (P d) (((d : ℝ) * α : ℝ) : Torus)‖ :=
      Finset.sum_le_sum fun d _ => hbound d
    _ = C * ∑ d ∈ S, ‖unweightedSum (P d) (((d : ℝ) * α : ℝ) : Torus)‖ :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_norm_unweightedSum_typeI_le a happrox S T D P hS (fun d _ => hP d)) hC

private theorem sum_Icc_mul_cutoff (T D : ℕ) (f g : ℕ → ℂ)
    (hD : ∀ n, D < n → f n = 0) :
    (∑ d ∈ Finset.Icc 1 (min T D), f d * g d) = ∑ d ∈ Finset.Icc 1 T, f d * g d := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) ?_
  intro d hd hmiss
  simp only [Finset.mem_Icc, le_min_iff, not_and] at hmiss
  obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hd
  rw [hD d (lt_of_not_ge (hmiss hdlo hdhi)), zero_mul]

/-- The logarithmically weighted Type I term, with arbitrary outer coefficients. -/
theorem norm_arithmeticExpSum_mul_log_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n, |f n| ≤ A) (hD : ∀ n, D < n → f n = 0) (hT : 0 < T) :
    ‖arithmeticExpSum T (f * ArithmeticFunction.log) (α : Torus)‖ ≤
      (2 * A * Real.log (T : ℝ)) * typeIBound T D a.den := by
  let S := Finset.Icc 1 (min T D)
  let F (d : ℕ) := (f d : ℂ) * logExpSum (T / d) (((d : ℝ) * α : ℝ) : Torus)
  have hfull : arithmeticExpSum T (f * ArithmeticFunction.log) (α : Torus) =
      ∑ d ∈ Finset.Icc 1 T, F d := by
    rw [arithmeticExpSum_mul]
    simp only [F, logExpSum, ArithmeticFunction.log_apply, fourier_mul_frequency]
  have heq : (∑ d ∈ S, F d) = ∑ d ∈ Finset.Icc 1 T, F d :=
    sum_Icc_mul_cutoff T D (fun d => (f d : ℂ)) _ (fun d hd => by simp [hD d hd])
  rw [hfull, ← heq]
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  apply norm_sum_le_typeIBound a happrox S T D (by positivity) F
  · intro d hd
    obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hd
    exact ⟨hdlo, hdhi.trans (min_le_right _ _)⟩
  · intro d
    let t : Torus := (((d : ℝ) * α : ℝ) : Torus)
    obtain ⟨p, hp, hmax⟩ := exists_prefix_for_logExpSum (T / d) t
    refine ⟨p, hp, ?_⟩
    have hlog : Real.log ((T / d : ℕ) : ℝ) ≤ Real.log (T : ℝ) := by
      by_cases hq : T / d = 0
      · simpa [hq] using hlogT
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq)
          (by exact_mod_cast Nat.div_le_self T d)
    change ‖(f d : ℂ) * logExpSum (T / d) t‖ ≤
      2 * A * Real.log (T : ℝ) * ‖unweightedSum p t‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ A * (2 * Real.log ((T / d : ℕ) : ℝ) * ‖unweightedSum p t‖) := by
        gcongr
        exact hf d
      _ ≤ A * (2 * Real.log (T : ℝ) * ‖unweightedSum p t‖) := by gcongr
      _ = _ := by ring

/-- The Type I term with constant inner weights on the positive integers. -/
theorem norm_arithmeticExpSum_mul_zeta_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n ∈ Finset.Icc 1 (min T D), |f n| ≤ A)
    (hD : ∀ n, D < n → f n = 0) :
    ‖arithmeticExpSum T (f * ζ) (α : Torus)‖ ≤ A * typeIBound T D a.den := by
  let S := Finset.Icc 1 (min T D)
  let t (d : ℕ) : Torus := (((d : ℝ) * α : ℝ) : Torus)
  let F (d : ℕ) : ℂ := if d ∈ S then (f d : ℂ) * unweightedSum (T / d) (t d) else 0
  have hfull : arithmeticExpSum T (f * ζ) (α : Torus) =
      ∑ d ∈ Finset.Icc 1 T, (f d : ℂ) * unweightedSum (T / d) (t d) := by
    rw [arithmeticExpSum_mul]
    refine Finset.sum_congr rfl fun d _ => congrArg ((f d : ℂ) * ·) ?_
    rw [unweightedSum_eq_natSum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn₀ : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn₀]
    simpa only [Nat.cast_one, Complex.ofReal_one, one_mul] using fourier_mul_frequency d n α
  rw [hfull, ← sum_Icc_mul_cutoff T D (fun d => (f d : ℂ)) _ (fun d hd => by simp [hD d hd])]
  have heq : (∑ d ∈ Finset.Icc 1 (min T D), (f d : ℂ) * unweightedSum (T / d) (t d)) =
      ∑ d ∈ S, F d := Finset.sum_congr rfl fun d hd => (if_pos hd).symm
  rw [heq]
  apply norm_sum_le_typeIBound a happrox S T D hA F
  · intro d hd
    obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hd
    exact ⟨hdlo, hdhi.trans (min_le_right _ _)⟩
  · intro d
    refine ⟨T / d, le_rfl, ?_⟩
    by_cases hd : d ∈ S
    · dsimp only [F]
      rw [if_pos hd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hf d hd) (norm_nonneg _)
    · simpa only [F, if_neg hd, norm_zero] using mul_nonneg hA (norm_nonneg (unweightedSum (T / d) (t d)))

end MinorArc227809

end

section

namespace MinorArc227809

open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem norm_mangoldtCutoff_le (T V : ℕ) (hT : 0 < T) (t : Torus) :
    ‖arithmeticExpSum T (vaughanCutoff V Λ) t‖ ≤ (V : ℝ) * Real.log (T : ℝ) := by
  let S := Finset.Icc 1 (min T V)
  let A (n : ℕ) := (vaughanCutoff V Λ n : ℂ) * fourier (n : ℤ) t
  have hs : (∑ n ∈ S, A n) = ∑ n ∈ Finset.Icc 1 T, A n := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) (fun n hn hmiss => ?_)
    obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
    have hnV : V < n := by
      by_contra! h
      exact hmiss (Finset.mem_Icc.mpr ⟨hnl, le_min hnu h⟩)
    simp [A, vaughanCutoff_apply, if_neg hnV.not_ge]
  change ‖∑ n ∈ Finset.Icc 1 T, A n‖ ≤ _
  rw [← hs]
  calc
    _ ≤ ∑ n ∈ S, ‖A n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, Real.log (T : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
      have hF : ‖fourier (n : ℤ) t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
      dsimp only [A]
      rw [norm_mul, hF, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutoff_vonMangoldt_bounds V n).1]
      exact (cutoff_vonMangoldt_bounds V n).2.trans
        (ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hnl) (by exact_mod_cast hnu.trans (min_le_left T V))))
    _ = (S.card : ℝ) * Real.log (T : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hc : S.card ≤ V := by simpa only [S, Nat.card_Icc, Nat.add_sub_cancel] using min_le_right T V
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_nonneg (by exact_mod_cast hT))

noncomputable def vaughanMinorArcBound (T U V q : ℕ) : ℝ :=
  (V : ℝ) * Real.log (T : ℝ) +
    (2 * Real.log (T : ℝ)) * typeIBound T U q +
    Real.log (T : ℝ) * typeIBound T (U * V) q +
    ((Nat.log 2 (T / (V + 1)) + 1 : ℕ) : ℝ) *
      Real.sqrt (typeIIBlockBound T U V q (Real.log (T : ℝ)))

/-- Vaughan's identity and the Type I and II estimates give a finite minor-arc bound. -/
theorem norm_mangoldtSum_le_vaughanMinorArcBound {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T U V : ℕ) (hT : 0 < T) (hU : 0 < U) (hV : 0 < V) :
    ‖mangoldtSum T (α : Torus)‖ ≤ vaughanMinorArcBound T U V a.den := by
  let u := vaughanCutoff U (μ : ArithmeticFunction ℝ)
  let v := vaughanCutoff V Λ
  let t : Torus := (α : Torus)
  let L := Real.log (T : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hT)
  let S := arithmeticExpSum T v t
  let I₁ := arithmeticExpSum T (u * ArithmeticFunction.log) t
  let I₂ := arithmeticExpSum T (u * v * ζ) t
  let II := arithmeticExpSum T ((μ - u) * ((Λ - v) * ζ)) t
  have heq : mangoldtSum T t = S + I₁ - I₂ + II := mangoldtSum_vaughan T U V t
  have h₀ : ‖S‖ ≤ (V : ℝ) * L := norm_mangoldtCutoff_le T V hT t
  have h₁ : ‖I₁‖ ≤ (2 * L) * typeIBound T U a.den := by
    simpa only [mul_one] using norm_arithmeticExpSum_mul_log_le a happrox T U u zero_le_one
      (abs_cutoff_moebius_le_one U) (fun n hn => by simp [u, vaughanCutoff_apply, if_neg hn.not_ge]) hT
  have h₂ : ‖I₂‖ ≤ L * typeIBound T (U * V) a.den := by
    refine norm_arithmeticExpSum_mul_zeta_le a happrox T (U * V) (u * v) hL ?_
      (cutoff_moebius_mul_vonMangoldt_support U V)
    intro n hn
    obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
    exact (abs_cutoff_moebius_mul_vonMangoldt_le U V n).trans
      (Real.log_le_log (by exact_mod_cast hnl) (by exact_mod_cast hnu.trans (min_le_left T (U * V))))
  have h₃ : ‖II‖ ≤ ((Nat.log 2 (T / (V + 1)) + 1 : ℕ) : ℝ) *
      Real.sqrt (typeIIBlockBound T U V a.den L) := by
    refine norm_arithmeticExpSum_mul_typeII_le a happrox T U V hU hV (μ - u) ((Λ - v) * ζ) hL
      (abs_sub_cutoff_moebius_le_one U) ?_ ?_ (sub_cutoff_vonMangoldt_mul_zeta_support V)
    · intro n hn
      have h := sub_cutoff_vonMangoldt_mul_zeta_bounds V n
      rw [abs_of_nonneg h.1]
      by_cases hn₀ : n = 0
      · simpa [hn₀] using hL
      · exact h.2.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn₀) (by exact_mod_cast hn))
    · intro n hn
      dsimp only [u]
      rw [sub_vaughanCutoff_apply, if_pos hn]
  calc
    _ = ‖S + I₁ - I₂ + II‖ := congrArg norm heq
    _ ≤ ‖S + I₁ - I₂‖ + ‖II‖ := norm_add_le _ _
    _ ≤ ‖S + I₁‖ + ‖I₂‖ + ‖II‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖S‖ + ‖I₁‖ + ‖I₂‖ + ‖II‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃

end MinorArc227809

end

namespace MinorArc227809

open AddCircle

lemma dyadic_le (N n : ℕ) (hN : 2 ≤ N) (hn : n ≤ N) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 4 * Real.log (N : ℝ) := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hk : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    by_cases h0 : n = 0
    · subst h0; simp; linarith
    · have hp : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.pow_log_le_self 2 h0).trans hn
      have := Real.log_le_log (by positivity) hp
      push_cast at this
      rwa [Real.log_pow] at this
  have hk0 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h2 hk0
  push_cast
  linarith

lemma half_le (L S : ℝ) (hL : 1 / 2 ≤ L) (hS : 0 ≤ S) : S ≤ 2 * (L * S) := by
  have := mul_le_mul_of_nonneg_right hL hS
  linarith

lemma typeI_abs (L G S k d p y : ℝ) (hL : 1 / 2 ≤ L) (hG0 : 0 ≤ G) (hG : G ≤ 3 * L)
    (hS : 0 ≤ S) (hk0 : 0 ≤ k) (hk : k ≤ 4 * L) (hd0 : 0 ≤ d) (hd : d ≤ S)
    (hp0 : 0 ≤ p) (hp : p ≤ S) (hy0 : 0 ≤ y) (hy : y ≤ S) :
    k * (16 * p + (8 * d + 4 * y) * G) ≤ 300 * (L ^ 2 * S) := by
  have hL0 : 0 ≤ L := by linarith
  have h1 : (8 * d + 4 * y) * G ≤ (12 * S) * (3 * L) :=
    mul_le_mul (by linarith) hG hG0 (by linarith)
  have h2 := half_le L S hL hS
  have h3 : 16 * p + (8 * d + 4 * y) * G ≤ 70 * (L * S) := by
    have : 0 ≤ L * S := by positivity
    linarith
  calc _ ≤ (4 * L) * (70 * (L * S)) := mul_le_mul hk h3 (by positivity) (by positivity)
    _ = 280 * (L ^ 2 * S) := by ring
    _ ≤ _ := by
      have : 0 ≤ L ^ 2 * S := by positivity
      linarith

lemma typeII_abs (L G S x p y r t A D : ℝ) (hL : 1 / 2 ≤ L) (hG0 : 0 ≤ G) (hG : G ≤ 3 * L)
    (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hy0 : 0 ≤ y) (hr0 : 0 ≤ r) (hr : r ≤ 2 * t)
    (hA0 : 0 ≤ A) (hD0 : 0 ≤ D) (hB0 : 0 ≤ S - A - D)
    (hW : x * (p + t + y) = A ^ 2 + (S - A - D) ^ 2 + D ^ 2) :
    Real.sqrt (8 * x * L ^ 2 * (4 * p + r + (2 * r + y) * G)) ≤ 30 * (L ^ 2 * S) := by
  have hL0 : 0 ≤ L := by linarith
  have hS : 0 ≤ S := by linarith
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨W, hWdef⟩ : ∃ W, W = p + t + y := ⟨_, rfl⟩
  rw [← hWdef] at hW
  have hW0 : 0 ≤ W := by linarith
  have h1 : (2 * r + y) * G ≤ (4 * W) * (3 * L) :=
    mul_le_mul (by linarith) hG hG0 (by linarith)
  have h2 := half_le L W hL hW0
  have h3 : 4 * p + r + (2 * r + y) * G ≤ 40 * (L * W) := by
    have : 0 ≤ L * W := by positivity
    linarith
  have h4 : x * W ≤ S ^ 2 := by
    rw [hW]
    have e : S ^ 2 - (A ^ 2 + (S - A - D) ^ 2 + D ^ 2) =
        2 * (A * (S - A - D) + A * D + (S - A - D) * D) := by ring
    have : 0 ≤ A * (S - A - D) + A * D + (S - A - D) * D := by positivity
    linarith
  have h5 := half_le L (L ^ 3 * S ^ 2) hL (by positivity)
  rw [Real.sqrt_le_left (by positivity)]
  calc _ ≤ 8 * x * L ^ 2 * (40 * (L * W)) := by gcongr
    _ = 320 * L ^ 3 * (x * W) := by ring
    _ ≤ 320 * L ^ 3 * S ^ 2 := by gcongr
    _ = 320 * (L ^ 3 * S ^ 2) := by ring
    _ ≤ 450 * (2 * (L * (L ^ 3 * S ^ 2))) := by
      have : 0 ≤ L ^ 3 * S ^ 2 := by positivity
      linarith
    _ = _ := by ring

lemma total_abs (L S u I1 I2 k3 R : ℝ) (hL : 1 / 2 ≤ L) (hS : 0 ≤ S) (hu : u ≤ S)
    (h1 : I1 ≤ 300 * (L ^ 2 * S)) (h2 : I2 ≤ 300 * (L ^ 2 * S)) (hk : k3 ≤ 4 * L)
    (hR0 : 0 ≤ R) (hR : R ≤ 30 * (L ^ 2 * S)) :
    u * L + 2 * L * I1 + L * I2 + k3 * R ≤ 10000 * S * L ^ 4 := by
  have hL0 : 0 ≤ L := by linarith
  have t0 : u * L ≤ 4 * (L ^ 3 * S) := by
    have a1 : u * L ≤ S * L := mul_le_mul_of_nonneg_right hu hL0
    have a2 := half_le L (L * S) hL (by positivity)
    have a3 := half_le L (L ^ 2 * S) hL (by positivity)
    linarith
  have t1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * L)
  have t2 := mul_le_mul_of_nonneg_left h2 hL0
  have t3 := mul_le_mul hk hR hR0 (by positivity)
  have t4 := half_le L (L ^ 3 * S) hL (by positivity)
  have t5 : 0 ≤ L ^ 3 * S := by positivity
  have t6 : 0 ≤ L ^ 4 * S := by positivity
  linarith

lemma core_bound (N q U : ℕ) (s : ℝ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N) (hU : 1 ≤ U)
    (hs : 1 ≤ s) (hsN : s ^ 5 = (N : ℝ)) (hU1 : (U : ℝ) ≤ s ^ 2) (hU2 : s ^ 2 ≤ 2 * (U : ℝ)) :
    vaughanMinorArcBound N U U q ≤
      10000 * ((N : ℝ) / Real.sqrt (q : ℝ) + s ^ 4 + Real.sqrt ((N : ℝ) * (q : ℝ))) *
        (Real.log (N : ℝ)) ^ 4 := by
  have hL : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (by norm_num) (by exact_mod_cast hN : (2 : ℝ) ≤ N)
    linarith [Real.log_two_gt_d9]
  have hq0 : (0 : ℝ) ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hqL : Real.log (q : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqN)
  have hs45 : s ^ 4 ≤ (N : ℝ) := hsN ▸ pow_le_pow_right₀ hs (by norm_num)
  have hs24 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have huu : (U : ℝ) * U ≤ s ^ 4 := by
    calc (U : ℝ) * U ≤ s ^ 2 * s ^ 2 := mul_le_mul hU1 hU1 (by positivity) (by positivity)
      _ = s ^ 4 := by ring
  have hd1 := dyadic_le N U hN (by exact_mod_cast (show (U : ℝ) ≤ N by linarith))
  have hd2 := dyadic_le N (U * U) hN (by exact_mod_cast (show (U : ℝ) * U ≤ N by linarith))
  have hd3 := dyadic_le N (N / (U + 1)) hN (Nat.div_le_self _ _)
  have hy : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hyx : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hu : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hx0 : (0 : ℝ) ≤ N := by linarith
  have hy0 : (0 : ℝ) ≤ q := by linarith
  have hA0 : 0 ≤ (N : ℝ) / Real.sqrt (q : ℝ) := by positivity
  have hD0 : 0 ≤ Real.sqrt ((N : ℝ) * (q : ℝ)) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ s ^ 4 := by positivity
  have hA2 : ((N : ℝ) / Real.sqrt (q : ℝ)) ^ 2 = N * (N / q) := by
    rw [div_pow, Real.sq_sqrt hy0]; ring
  have hD2 : Real.sqrt ((N : ℝ) * (q : ℝ)) ^ 2 = N * q := Real.sq_sqrt (by positivity)
  have hp0 : (0 : ℝ) ≤ (N : ℝ) / q := by positivity
  have hpA : (N : ℝ) / q ≤ (N : ℝ) / Real.sqrt (q : ℝ) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero hA0
    rw [hA2, sq]; exact mul_le_mul_of_nonneg_right (div_le_self hx0 hy) hp0
  have hyD : (q : ℝ) ≤ Real.sqrt ((N : ℝ) * (q : ℝ)) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero hD0
    rw [hD2, sq]; exact mul_le_mul_of_nonneg_right hyx hy0
  have hxu : (N : ℝ) / U ≤ 2 * s ^ 3 := by
    rw [div_le_iff₀ (by linarith), ← hsN]
    calc s ^ 5 = s ^ 3 * s ^ 2 := by ring
      _ ≤ s ^ 3 * (2 * U) := mul_le_mul_of_nonneg_left hU2 (by positivity)
      _ = _ := by ring
  set A := (N : ℝ) / Real.sqrt (q : ℝ)
  set D := Real.sqrt ((N : ℝ) * (q : ℝ))
  set L := Real.log (N : ℝ)
  have hG0 : 0 ≤ 1 + Real.log (q : ℝ) := by linarith
  have hG : 1 + Real.log (q : ℝ) ≤ 3 * L := by linarith
  have hS : 0 ≤ A + s ^ 4 + D := by positivity
  have hI1 := typeI_abs L _ (A + s ^ 4 + D) _ U _ q hL hG0 hG hS (Nat.cast_nonneg _) hd1
    (Nat.cast_nonneg _) (by linarith) hp0 (by linarith) hy0 (by linarith)
  have hI2 := typeI_abs L _ (A + s ^ 4 + D) _ ((U * U : ℕ) : ℝ) _ q hL hG0 hG hS
    (Nat.cast_nonneg _) hd2 (Nat.cast_nonneg _) (by push_cast; linarith) hp0 (by linarith) hy0
    (by linarith)
  have hR := typeII_abs L _ (A + s ^ 4 + D) N ((N : ℝ) / q) q ((N : ℝ) / U) (s ^ 3) A D hL hG0 hG
    hx0 hp0 hy0 (by positivity) hxu hA0 hD0 (by linarith) (by
      rw [hA2, hD2, ← hsN]; ring)
  exact total_abs L _ U _ _ _ _ hL hS (by linarith) hI1 hI2 hd3 (Real.sqrt_nonneg _) hR

lemma sum_eq (N : ℕ) (α : ℝ) :
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))) =
      mangoldtSum N (α : Torus) := by
  rw [← arithmeticExpSum_vonMangoldt]
  unfold arithmeticExpSum
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [fourier_coe_apply]
  congr 2
  push_cast
  ring

theorem main : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N q : ℕ) (a : ℤ) (α : ℝ), 2 ≤ N → 1 ≤ q →
    Nat.Coprime (Int.natAbs a) q → |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
    ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖
      ≤ C * ((N : ℝ) / Real.sqrt (q : ℝ) + (N : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt ((N : ℝ) * (q : ℝ))) * (Real.log (N : ℝ)) ^ 4 := by
  refine ⟨10000, by norm_num, ?_⟩
  intro N q a α hN hq hcop happ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (by norm_num) (by exact_mod_cast hN : (2 : ℝ) ≤ N)
    linarith [Real.log_two_gt_d9]
  set s : ℝ := (N : ℝ) ^ (1 / 5 : ℝ) with hsdef
  have hs : 1 ≤ s := Real.one_le_rpow hN1 (by norm_num)
  have hsN : s ^ 5 = (N : ℝ) := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hs4 : (N : ℝ) ^ (4 / 5 : ℝ) = s ^ 4 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  rw [hs4]
  by_cases hqN : q ≤ N
  · rw [sum_eq]
    let r : ℚ := ⟨a, q, by omega, hcop⟩
    have hr : (r : ℝ) = (a : ℝ) / (q : ℝ) := by rw [Rat.cast_def]
    have happ' : |α - (r : ℝ)| ≤ 1 / (r.den : ℝ) ^ 2 := by rw [hr]; exact happ
    have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
    set U := ⌊s ^ 2⌋₊ with hUdef
    have hU : 1 ≤ U := Nat.le_floor (by exact_mod_cast hs2)
    have hU1 : (U : ℝ) ≤ s ^ 2 := Nat.floor_le (by positivity)
    have hU2 : s ^ 2 ≤ 2 * (U : ℝ) := by
      have h1 : s ^ 2 < U + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ U := by exact_mod_cast hU
      linarith
    exact (norm_mangoldtSum_le_vaughanMinorArcBound r happ' N U U (by omega) hU hU).trans
      (core_bound N q U s hN hq hqN hU hs hsN hU1 hU2)
  · have htriv := OMA.R_mo_227809_R1.aux_norm_sum_le N α
    refine htriv.trans ?_
    have hNq : (N : ℝ) ≤ q := by exact_mod_cast (show N ≤ q by omega)
    have hD : (N : ℝ) ≤ Real.sqrt ((N : ℝ) * (q : ℝ)) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    set S := (N : ℝ) / Real.sqrt (q : ℝ) + s ^ 4 + Real.sqrt ((N : ℝ) * (q : ℝ)) with hSdef
    have hS : (N : ℝ) ≤ S := by
      have : 0 ≤ (N : ℝ) / Real.sqrt (q : ℝ) + s ^ 4 := by positivity
      linarith
    set L := Real.log (N : ℝ)
    have hL3 : (1 : ℝ) ≤ 8 * L ^ 3 := by
      have : (1 / 2 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
      norm_num at this; linarith
    have hL0 : 0 ≤ L := by linarith
    have hS0 : 0 ≤ S := by linarith
    calc (N : ℝ) * L ≤ S * L := mul_le_mul_of_nonneg_right hS hL0
      _ ≤ S * L * (8 * L ^ 3) := le_mul_of_one_le_right (by positivity) hL3
      _ ≤ 10000 * S * L ^ 4 := by
        have : 0 ≤ S * L ^ 4 := by positivity
        nlinarith

end MinorArc227809

theorem OMA.solution : OMA.R_mo_227809_R1.H1 :=
  MinorArc227809.main
