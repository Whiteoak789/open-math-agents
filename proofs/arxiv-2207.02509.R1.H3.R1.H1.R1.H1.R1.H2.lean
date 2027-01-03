import OMAReductions.R_arxiv_2207_02509_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Step arxiv-2207.02509.R1.H3.R1.H1.R1.H1.R1.H2
-- Credit: @Cube-Oakley
-- Bastien's criterion (1915): a prime p = 1 mod 8 with (1 + sqrt 2 / p) = -1 is not congruent.
-- See N. Bruin and B. Hemenway, On congruent primes and class numbers of imaginary
-- quadratic fields, Acta Arith. 159 (2013), Lemma 6.1,
-- and T. Evink, J. Top, J. D. Top, https://www.math.rug.nl/~top/Quaestiones.pdf

namespace CubeBastienSplit

/-- `x` is a nonzero square modulo `p`. -/
def S {p : ℕ} (x : ZMod p) : Prop := ∃ y : ZMod p, y ≠ 0 ∧ x = y * y

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem S.mul {x y : ZMod p} (hx : S x) (hy : S y) : S (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, mul_ne_zero ha hb, by ring⟩

theorem S.sq {x : ZMod p} (hx : x ≠ 0) : S (x * x) := ⟨x, hx, rfl⟩

theorem S.of_mul {x y : ZMod p} (hx : S x) (h : S (x * y)) : S y := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b / a, div_ne_zero hb ha, ?_⟩
  field_simp
  linear_combination h

theorem S.ne {x : ZMod p} (hx : S x) : x ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact mul_ne_zero ha ha

/-- If `N * M` is a square and `N`, `M` share no odd prime, then `N` is a square mod `p`. -/
theorem core (h2 : S (2 : ZMod p)) (N : ℕ) :
    ∀ M w : ℕ, N * M = w * w → ¬ p ∣ N →
      (∀ q : ℕ, q.Prime → q ∣ N → q ∣ M → q = 2) → S (N : ZMod p) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro M w h hN hg
    have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero p)
    by_cases h1 : N = 1
    · subst h1; exact ⟨1, one_ne_zero, by simp⟩
    obtain ⟨q, hq, N1, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hq1 : 1 < q := hq.one_lt
    have hN1 : 0 < N1 := Nat.pos_of_ne_zero (by rintro rfl; simp at hN0)
    have hlt : N1 < q * N1 := by nlinarith
    by_cases hq2 : q = 2
    · subst hq2
      have := ih N1 hlt (2 * M) w (by rw [← h]; ring) (fun d => hN (d.mul_left 2))
        (fun r hr hr1 hr2 => by
          rcases (Nat.Prime.dvd_mul hr).mp hr2 with d | d
          · exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d
          · exact hg r hr (hr1.mul_left 2) d)
      push_cast
      exact h2.mul this
    · have hM : ¬ q ∣ M := fun d => hq2 (hg q hq (dvd_mul_right q N1) d)
      have hw : q ∣ w := by
        have : q ∣ w * w := h ▸ (dvd_mul_right q N1).mul_right M
        exact ((Nat.Prime.dvd_mul hq).mp this).elim id id
      obtain ⟨w1, rfl⟩ := hw
      have h' : N1 * M = q * (w1 * w1) := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        calc q * (N1 * M) = q * N1 * M := by ring
          _ = _ := by rw [h]; ring
      have hd : q ∣ N1 := ((Nat.Prime.dvd_mul hq).mp (h' ▸ dvd_mul_right q _)).resolve_right hM
      obtain ⟨N2, rfl⟩ := hd
      have h'' : N2 * M = w1 * w1 := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        rw [← h']; ring
      have hlt2 : N2 < q * (q * N2) := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hq.pos) hlt
      have := ih N2 hlt2 M w1 h'' (fun d => hN ((d.mul_left q).mul_left q))
        (fun r hr hr1 hr2 => hg r hr ((hr1.mul_left q).mul_left q) hr2)
      have hq0 : (q : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun d => hN (d.mul_right _)
      have e : ((q * (q * N2) : ℕ) : ZMod p) = (q * q) * N2 := by push_cast; ring
      rw [e]
      exact (S.sq hq0).mul this

theorem coreZ (h2 : S (2 : ZMod p)) (hm : S (-1 : ZMod p)) (F G w : ℤ) (h : F * G = w * w)
    (hF : (F : ZMod p) ≠ 0)
    (hg : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ F → (q : ℤ) ∣ G → q = 2) : S (F : ZMod p) := by
  have hF' : ¬ (p : ℤ) ∣ F := fun d => hF ((ZMod.intCast_zmod_eq_zero_iff_dvd F p).mpr d)
  have key := core h2 F.natAbs G.natAbs w.natAbs
    (by rw [← Int.natAbs_mul, ← Int.natAbs_mul, h])
    (fun d => hF' (Int.natCast_dvd.mpr d))
    (fun q hq d1 d2 => hg q hq (Int.natCast_dvd.mpr d1) (Int.natCast_dvd.mpr d2))
  rcases le_or_gt 0 F with e | e
  · have : ((F.natAbs : ℤ) : ZMod p) = F := by rw [Int.natAbs_of_nonneg e]
    rw [← this, Int.cast_natCast]; exact key
  · have : ((F.natAbs : ℤ) : ZMod p) = -F := by rw [Int.ofNat_natAbs_of_nonpos e.le]; push_cast; rfl
    rw [Int.cast_natCast] at this
    have := hm.mul (this ▸ key)
    simpa using this

end

theorem int_sq (z : ℚ) (k : ℤ) (h : z * z = k) : ∃ w : ℤ, k = w * w :=
  Rat.isSquare_intCast_iff.mp ⟨z, h.symm⟩

/-- No prime divides both coordinates of a coprime pair. -/
theorem cop {m n : ℤ} (hc : IsCoprime m n) {q : ℕ} (hq : q.Prime)
    (h1 : (m : ZMod q) = 0) (h2 : (n : ZMod q) = 0) : False := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  exact (Nat.prime_iff_prime_int.mp hq).not_isUnit (hc.isUnit_of_dvd' h1 h2)

theorem two_ne {q : ℕ} (hq : q.Prime) (h : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro e
  have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast e
  rw [ZMod.natCast_eq_zero_iff] at this
  exact h ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)

def sqb (p c : ℕ) : Bool := (List.range p).any (fun y => y * y % p == c % p)

theorem nsq {p : ℕ} [NeZero p] (c : ℕ) (h : sqb p c = false) : ¬ S (c : ZMod p) := by
  rintro ⟨y, -, e⟩
  have : sqb p c = true := by
    refine List.any_eq_true.mpr ⟨y.val, List.mem_range.mpr y.val_lt, ?_⟩
    rw [beq_iff_eq, ← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val, e]
  simp [this] at h

def okp (k : ℕ) : Bool :=
  k ≤ 150 || k % 8 != 1 || [193, 233, 241, 257, 281].contains k ||
    (List.range 20).any (fun d => 2 ≤ d && d < k && k % d == 0)

theorem okp_all : (List.range 301).all okp = true := by decide +kernel

theorem cases_p (p : ℕ) (h1 : 150 < p) (h2 : p ≤ 300) (h3 : p.Prime) (h4 : p % 8 = 1) :
    p = 193 ∨ p = 233 ∨ p = 241 ∨ p = 257 ∨ p = 281 := by
  have := List.all_eq_true.mp okp_all p (List.mem_range.mpr (by omega))
  simp only [okp, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at this
  rcases this with ((h | h) | h) | ⟨d, -, ⟨hd, hlt⟩, hmod⟩
  · omega
  · exact absurd h4 h
  · exact h
  · rcases (Nat.dvd_prime h3).mp (Nat.dvd_of_mod_eq_zero hmod) with e | e <;> omega

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem side (h2 : S (2 : ZMod p)) (hm : S (-1 : ZMod p)) (r : ZMod p) (hr : r * r = 2)
    (hns : ¬ S (1 + r)) (m n w : ℤ) (hc : IsCoprime m n)
    (h : (m * m + 2 * m * n - n * n) * (p * (m * m - 2 * m * n - n * n)) = w * w)
    (hG : ((m * m - 2 * m * n - n * n : ℤ) : ZMod p) = 0) : False := by
  push_cast at hG
  set M : ZMod p := (m : ZMod p)
  set N : ZMod p := (n : ZMod p)
  have hN : N ≠ 0 := by
    intro e
    rw [e] at hG
    exact cop hc hp.out (mul_self_eq_zero.mp (by linear_combination hG)) e
  have hns' : ¬ S (1 - r) := by
    intro hs
    apply hns
    apply hs.of_mul
    have : (1 - r) * (1 + r) = -1 := by linear_combination -hr
    rwa [this]
  have hF : ¬ S (M * M + 2 * M * N - N * N) := by
    have h4 : S (2 * N * (2 * N)) := S.sq (mul_ne_zero h2.ne hN)
    have hroot : (M - N - r * N) * (M - N + r * N) = 0 := by
      linear_combination hG - N * N * hr
    intro hs
    rcases mul_eq_zero.mp hroot with e | e
    · apply hns
      apply h4.of_mul
      have : 2 * N * (2 * N) * (1 + r) = M * M + 2 * M * N - N * N := by
        linear_combination -hG - 4 * N * e
      rwa [this]
    · apply hns'
      apply h4.of_mul
      have : 2 * N * (2 * N) * (1 - r) = M * M + 2 * M * N - N * N := by
        linear_combination -hG - 4 * N * e
      rwa [this]
  have hF0 : ((m * m + 2 * m * n - n * n : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    intro e
    have : 2 * 2 * M * N = 0 := by linear_combination e - hG
    have hM : M = 0 := by
      have := (mul_eq_zero.mp this).resolve_right hN
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2.ne h2.ne)
    rw [hM] at hG
    exact hN (mul_self_eq_zero.mp (by linear_combination -hG))
  apply hF
  have := coreZ h2 hm _ _ w h hF0 (by
    intro q hq d1 d2
    by_contra hq2
    have := Fact.mk hq
    have t2 := two_ne hq hq2
    have d3 : (q : ℤ) ∣ m * m - 2 * m * n - n * n := by
      rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd d2 with d | d
      · have := (Nat.prime_dvd_prime_iff_eq hq hp.out).mp (Int.natCast_dvd_natCast.mp d)
        subst this
        exact absurd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d1) hF0
      · exact d
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at d1 d3
    push_cast at d1 d3
    have a1 : 2 * 2 * ((m : ZMod q) * n) = 0 := by linear_combination d1 - d3
    have a2 : 2 * ((m : ZMod q) * m - n * n) = 0 := by linear_combination d1 + d3
    have a1 := (mul_eq_zero.mp a1).resolve_left (mul_ne_zero t2 t2)
    have a2 := (mul_eq_zero.mp a2).resolve_left t2
    rcases mul_eq_zero.mp a1 with e | e
    · exact cop hc hq e (mul_self_eq_zero.mp (by linear_combination -a2 + m * e))
    · exact cop hc hq (mul_self_eq_zero.mp (by linear_combination a2 + n * e)) e)
  push_cast at this
  exact this

theorem main (h2 : S (2 : ZMod p)) (hm : S (-1 : ZMod p)) (r : ZMod p) (hr : r * r = 2)
    (hns : ¬ S (1 + r)) (t z : ℚ)
    (h : z ^ 2 = (p : ℚ) * ((t ^ 2 - 2 * t - 1) * (t ^ 2 + 2 * t - 1))) : False := by
  have hc : IsCoprime t.num (t.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr t.reduced
  have ht' : t * ((t.den : ℤ) : ℚ) = t.num := by exact_mod_cast Rat.mul_den_eq_num t
  generalize t.num = m at hc ht'
  generalize (t.den : ℤ) = n at hc ht'
  obtain ⟨w, hw⟩ := int_sq (z * n * n)
    ((m * m + 2 * m * n - n * n) * (p * (m * m - 2 * m * n - n * n))) (by
      push_cast
      rw [← ht']
      linear_combination (n : ℚ) ^ 4 * h)
  have hd : (p : ℤ) ∣ w * w := ⟨(m * m + 2 * m * n - n * n) * (m * m - 2 * m * n - n * n), by
    rw [← hw]; ring⟩
  obtain ⟨v, rfl⟩ := ((Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd hd).elim id id
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hv : (m * m + 2 * m * n - n * n) * (m * m - 2 * m * n - n * n) = p * (v * v) := by
    apply mul_left_cancel₀ hp0
    linear_combination hw
  have hd2 : (p : ℤ) ∣ (m * m + 2 * m * n - n * n) * (m * m - 2 * m * n - n * n) := ⟨_, hv⟩
  rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd hd2 with d | d
  · refine side h2 hm r hr hns m (-n) (p * v) hc.neg_right ?_ ?_
    · linear_combination hw
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      rwa [show m * m - 2 * m * -n - -n * -n = m * m + 2 * m * n - n * n by ring]
  · exact side h2 hm r hr hns m n (p * v) hc hw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d)

theorem cert (r i : ℕ) (h : ((r : ZMod p) * r = 2 ∧ (r : ZMod p) ≠ 0 ∧ (i : ZMod p) * i = -1 ∧
    (i : ZMod p) ≠ 0) ∧ sqb p (1 + r) = false) (t z : ℚ)
    (hz : z ^ 2 = (p : ℚ) * ((t ^ 2 - 2 * t - 1) * (t ^ 2 + 2 * t - 1))) : False := by
  obtain ⟨⟨a, b, c, d⟩, e⟩ := h
  exact main ⟨r, b, a.symm⟩ ⟨i, d, c.symm⟩ r a (by exact_mod_cast nsq _ e) t z hz

end

theorem solve : ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → p % 8 = 1 →
    (∃ t z : ℚ, t ≠ 0 ∧ z ≠ 0 ∧
      z ^ 2 = (p : ℚ) * ((t ^ 2 - 2 * t - 1) * (t ^ 2 + 2 * t - 1))) →
      ∃ q y : ℚ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ y ^ 2 = 2 * (p : ℚ) * (q ^ 4 + 1) := by
  rintro p h1 h2 h3 h4 ⟨t, z, -, -, h⟩
  have := Fact.mk h3
  rcases cases_p p h1 h2 h3 h4 with rfl | rfl | rfl | rfl | rfl
  · exact (cert (p := 193) 52 81 (by decide +kernel +revert) t z h).elim
  · exact (cert (p := 233) 85 89 (by decide +kernel +revert) t z h).elim
  · exact (cert (p := 241) 22 64 (by decide +kernel +revert) t z h).elim
  · exact ⟨32437 / 6645, 23875090802 / 44156025, by norm_num, by norm_num, by norm_num⟩
  · exact (cert (p := 281) 132 53 (by decide +kernel +revert) t z h).elim

end CubeBastienSplit

theorem OMA.solution : OMA.R_arxiv_2207_02509_R1_H3_R1_H1_R1_H1_R1.H2 := CubeBastienSplit.solve
