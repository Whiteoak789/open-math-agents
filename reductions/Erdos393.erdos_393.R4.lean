import FormalConjectures.ErdosProblems.«393»

/-!
# Erdős 393 from abc, with the abc proof split at a tensor "no crossing" estimate

Credit and licence. The deduction of Erdős 393 from abc (`lower`, `Span393`, `P393` below) is from
github.com/CGandGameEngineLearner/goldbach-proofs at commit ffa9dbd2c729ffd36e4c9271afee5bdd2690e4c1
(Apache License 2.0): Conjectures/Erdos/P393.lean and Conjectures/Goldbach/AlpogeResearchNormCubicSupport.lean.
The abc proof behind `H1` and `H2` is OpenAI's (github.com/openai/math, 0a7d702, Apache License 2.0),
in the Lean 4.33.1 adaptation by @jsbls (proofs/FermatCatalanConjecture.fermat_catalan.lean).
Modified: flattened, comments removed, ported to Lean v4.33.1, the local `rad` definition inlined, and
the abc hypothesis taken in the form of `H2`'s conclusion (`ltform` converts it).
The split at the crossing estimate follows @laurilehtinen and @ddanila
(ABC.abc.variants.lt_constant_mul.R3) and @mjkang-estrella's merged reductions (e.g. mo-121104.R2).

* `H1`: the identity 4-tensor on `Fin (2^w)` has no cheap approximate decomposition into
  `r ≤ 2^(w/D)` signed power-of-two multiples of contractions of four small integer tables.
* `H2`: `H1` implies the abc conjecture (radical = product of the prime factors).
-/

namespace OMA.R_Erdos393_erdos_393_R4

open Filter

/-- No cheap approximate decomposition of the identity 4-tensor on `Fin (2^w)`. -/
def H1 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (t₁ t₂ t₃ t₄ : ∀ i, Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧ (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ ((C * w : ℕ) : ℤ) ∧ ∀ x a b,
        |t₁ i x a b| ≤ 2 ^ (C * w) ∧ |t₂ i x a b| ≤ 2 ^ (C * w) ∧
        |t₃ i x a b| ≤ 2 ^ (C * w) ∧ |t₄ i x a b| ≤ 2 ^ (C * w)) ∧
      ∀ x₁ x₂ x₃ x₄ : Fin (2 ^ w), ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
          - (∑ i, (2 : ℝ) ^ e i * ((∑ j, ∑ k, ∑ a, ∑ b,
              t₁ i x₁ j b * t₂ i x₂ j a * t₃ i x₃ k a * t₄ i x₄ k b : ℤ) : ℝ))
          - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹

/-- The no-crossing estimate implies the abc conjecture. -/
def H2 : Prop :=
  (¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (t₁ t₂ t₃ t₄ : ∀ i, Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧ (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ ((C * w : ℕ) : ℤ) ∧ ∀ x a b,
        |t₁ i x a b| ≤ 2 ^ (C * w) ∧ |t₂ i x a b| ≤ 2 ^ (C * w) ∧
        |t₃ i x a b| ≤ 2 ^ (C * w) ∧ |t₄ i x a b| ≤ 2 ^ (C * w)) ∧
      ∀ x₁ x₂ x₃ x₄ : Fin (2 ^ w), ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
          - (∑ i, (2 : ℝ) ^ e i * ((∑ j, ∑ k, ∑ a, ∑ b,
              t₁ i x₁ j b * t₂ i x₂ j a * t₃ i x₃ k a * t₄ i x₄ k b : ℤ) : ℝ))
          - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹) →
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

theorem ltform (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      ({x,y,z} : Set ℕ).Pairwise Nat.Coprime → x+y=z →
      (z:ℝ) < K * ((Finset.prod (Nat.primeFactors (x*y*z)) id : ℕ):ℝ) ^ (1+δ) := by
  intro δ hδ
  obtain ⟨K, _, bound⟩ := h δ hδ
  refine ⟨K + 1, fun a b c ha hb hc hp hs => ?_⟩
  have hab : Nat.Coprime a b := by
    rcases eq_or_ne a b with h | h
    · have hac : Nat.Coprime a c := hp (by simp) (by simp) (by omega)
      rw [show c = 2 * a by omega] at hac
      rw [← h]
      exact Nat.Coprime.coprime_dvd_right (dvd_mul_left a 2) hac
    · exact hp (by simp) (by simp) h
  have hR : 0 < ((Finset.prod (Nat.primeFactors (a*b*c)) id : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun _ hq => Nat.pos_of_mem_primeFactors hq)
  exact lt_of_le_of_lt (bound a b c ha hb hc hs hab)
    (mul_lt_mul_of_pos_right (lt_add_one K) (Real.rpow_pos_of_pos hR _))

section
namespace Conjectures.Goldbach.AlpogeResearchNormCubicSupportAux
lemma rad_pos (n : ℕ) : 0 < (Finset.prod (Nat.primeFactors n) id : ℕ) :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
lemma rad_le {n : ℕ} (hn : 0 < n) : (Finset.prod (Nat.primeFactors n) id : ℕ) ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
lemma rad_mul_le (m n : ℕ) : (Finset.prod (Nat.primeFactors (m*n)) id : ℕ) ≤ (Finset.prod (Nat.primeFactors m) id : ℕ) * (Finset.prod (Nat.primeFactors n) id : ℕ) := by
  have h : (Finset.prod (Nat.primeFactors (m.gcd n)) id : ℕ) * (Finset.prod (Nat.primeFactors (m*n)) id : ℕ) = (Finset.prod (Nat.primeFactors m) id : ℕ) * (Finset.prod (Nat.primeFactors n) id : ℕ) :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul m n id
  rw [← h]
  exact Nat.le_mul_of_pos_left _ (rad_pos _)
lemma pairwise {x y z : ℕ} (h : x.Coprime y) (hs : x+y=z) :
    ({x,y,z} : Set ℕ).Pairwise Nat.Coprime := by
  subst z
  have hx := Nat.coprime_self_add_right.mpr h
  have hy := Nat.coprime_add_self_right.mpr h.symm
  intro a ha b hb hab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (hab rfl).elim | exact h | exact h.symm | exact hx | exact hx.symm |
      exact hy | exact hy.symm
open Filter
lemma lower
    (abc : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      ({x,y,z} : Set ℕ).Pairwise Nat.Coprime → x+y=z →
      (z:ℝ) < K * ((Finset.prod (Nat.primeFactors (x*y*z)) id : ℕ):ℝ) ^ (1+δ))
    (d k C D : ℕ) (hk : 0 < k) (hC : 0 < C) (hD : 0 < D)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ x y z R : ℕ, 0 < x → 0 < y →
      x.Coprime y → x+y=z → N^(d+k) ≤ C*z → (Finset.prod (Nat.primeFactors (x*y*z)) id : ℕ) ≤ D*N^d*R →
      (N:ℝ)^k ≤ (R:ℝ)^(1+ε) := by
  let t := (d:ℝ) + (k:ℝ)/(1+ε)
  have ht : 0 < t := by unfold t; positivity
  have hgap : t < ((d+k:ℕ):ℝ) := by
    unfold t
    rw [Nat.cast_add]
    exact add_lt_add_right (div_lt_self (by positivity) (by linarith)) _
  let δ := (((d+k:ℕ):ℝ) - t) / (2*t)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hexp : 0 < ((d+k:ℕ):ℝ) - t*(1+δ) := by
    have he : 2*t*δ = ((d+k:ℕ):ℝ) - t := by
      unfold δ
      exact mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨K, hK⟩ := abc δ hδ
  have hlim := (tendsto_rpow_atTop hexp).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_ge_atTop ((C:ℝ) * K * (D:ℝ)^(1+δ))))
  refine ⟨max N₀ 1, ?_⟩
  intro N hN x y z R hx hy hxy hs hh hr
  have hN' : (0:ℝ) < N := by exact_mod_cast (le_trans (le_max_right N₀ 1) hN : 1 ≤ N)
  have hz : 0 < z := by omega
  have hub := hK x y z hx hy hz (pairwise hxy hs) hs
  have hKpos : 0 < K :=
    pos_of_mul_pos_left ((Nat.cast_pos.mpr hz).trans hub) (by positivity)
  by_contra! hsmall
  have hR : (R:ℝ) ≤ (N:ℝ)^((k:ℝ)/(1+ε)) := by
    rw [div_eq_mul_inv, Real.rpow_natCast_mul hN'.le]
    exact (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by linarith)).mpr hsmall.le
  have hu : ((Finset.prod (Nat.primeFactors (x*y*z)) id : ℕ):ℝ) ≤ D*(N:ℝ)^t := by
    unfold t
    rw [Real.rpow_add hN', Real.rpow_natCast, ← mul_assoc]
    exact le_trans (show ((Finset.prod (Nat.primeFactors (x*y*z)) id : ℕ):ℝ) ≤ D*(N:ℝ)^d*R by exact_mod_cast hr)
      (mul_le_mul_of_nonneg_left hR (by positivity))
  have hconst : (C:ℝ)*K*(D:ℝ)^(1+δ) ≤ (N:ℝ)^(((d+k:ℕ):ℝ) - t*(1+δ)) :=
    hN₀ N (le_trans (le_max_left _ _) hN)
  apply lt_irrefl ((N:ℝ)^(d+k))
  calc
    (N:ℝ)^(d+k) ≤ C*(z:ℝ) := by exact_mod_cast hh
    _ < C*(K * ((Finset.prod (Nat.primeFactors (x*y*z)) id : ℕ):ℝ) ^ (1+δ)) := mul_lt_mul_of_pos_left hub (by positivity)
    _ ≤ C*(K * ((D:ℝ)*(N:ℝ)^t) ^ (1+δ)) := by
      gcongr
    _ = (C:ℝ)*K*(D:ℝ)^(1+δ) * (N:ℝ)^(t*(1+δ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hN'.le]
      ring
    _ ≤ (N:ℝ)^(((d+k:ℕ):ℝ) - t*(1+δ)) * (N:ℝ)^(t*(1+δ)) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (N:ℝ)^(d+k) := by rw [← Real.rpow_add hN', sub_add_cancel, Real.rpow_natCast]
end Conjectures.Goldbach.AlpogeResearchNormCubicSupportAux
open Conjectures.Goldbach.AlpogeResearchNormCubicSupportAux
end
section
open Conjectures.Goldbach.AlpogeResearchNormCubicSupportAux
open Filter
namespace Span393
lemma big (B n : ℕ) (hB : 1 ≤ B) (hn : 2 * (B ^ 2 + 1) ≤ n) :
    B ^ n < n.factorial := by
  let k := n / 2
  have hk : B ^ 2 < k := by unfold k; omega
  have hp : 0 < n - k := by unfold k; omega
  calc
    B ^ n ≤ B ^ (2 * (n - k)) := Nat.pow_le_pow_right hB (by unfold k; omega)
    _ = (B ^ 2) ^ (n - k) := pow_mul _ _ _
    _ < k ^ (n - k) := Nat.pow_lt_pow_left hk hp.ne'
    _ ≤ k.factorial * k ^ (n - k) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ n.factorial := Nat.factorial_mul_pow_sub_le_factorial (by unfold k; omega)
lemma rd {x n : ℕ} (h : x ∣ n.factorial) : (Finset.prod (Nat.primeFactors x) id : ℕ) ≤ 4 ^ n := by
  apply le_trans _ (primorial_le_four_pow n)
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (pr.dvd_factorial.mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) h))), pr⟩
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2.pos
end Span393
open Span393
theorem P393 (hC : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) : (open Filter Asymptotics in
open scoped Nat in
let f (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
    ∏ i ∈ s, i = n !};
Tendsto f atTop atTop) := by
  intro f
  obtain ⟨L, hl⟩ := lower (ltform hC)
    0 1 1 1 (by decide) (by decide) (by decide) 1 (by norm_num)
  apply tendsto_atTop.2
  intro M
  let B := 4 + M + L
  let C := B ^ (7 * (M + 1))
  have hb : 4 ≤ B := by unfold B; omega
  filter_upwards [eventually_ge_atTop (2 * (C ^ 2 + 1))] with n hn
  have hn2 : 2 ≤ n := by omega
  have hf := hn2.trans (Nat.self_le_factorial n)
  let S := {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
    ∏ i ∈ s, i = n.factorial}
  have hs : S.Nonempty := by
    refine ⟨n.factorial - 1, by omega, 1, {1, n.factorial}, ?_⟩
    rw [show 1 + (n.factorial - 1) = n.factorial by omega]
    refine ⟨?_, by simp, by simp, by simp [show 1 ≠ n.factorial by omega]⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]
    omega
  change M ≤ sInf S
  by_contra! bad
  let m := sInf S
  have hm : m < M := bad
  obtain ⟨hm1, a, s, hsub, ha, htop, he⟩ := (show m ∈ S from Nat.sInf_mem hs)
  have dv (i) (hi : i ∈ s) : i ∣ n.factorial := by
    rw [← he]
    exact Finset.dvd_prod_of_mem id hi
  have ha0 := Nat.pos_of_dvd_of_pos (dv a ha) (Nat.factorial_pos _)
  let g := a.gcd m
  let x := a / g
  let y := m / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m ha0
  have ex : g * x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a m)
  have ey : g * y = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right a m)
  have ez : g * (x+y) = a+m := by rw [mul_add, ex, ey]
  have hx : 0 < x := Nat.pos_of_mul_pos_left (ex.symm ▸ ha0 : 0 < g*x)
  have hy : 0 < y := Nat.pos_of_mul_pos_left (ey.symm ▸ hm1 : 0 < g*y)
  have cp : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  let T := B ^ n
  have ht : B ≤ T := Nat.le_self_pow (by omega) _
  have h4 : 4 ^ n ≤ T := Nat.pow_le_pow_left hb n
  have hgm : g ≤ m := Nat.le_of_dvd hm1 (Nat.gcd_dvd_right a m)
  have hmt : m ≤ T := by unfold B at ht; omega
  have hlt : L ≤ T := by unfold B at ht; omega
  have hxy : x+y ≤ T^6 := by
    by_cases h : L ≤ x+y
    · have hrad : (Finset.prod (Nat.primeFactors (x*y*(x+y))) id) ≤ T*T*T := by
        have dx : x ∣ a := ⟨g, by rw [mul_comm, ex]⟩
        have dz : x+y ∣ a+m := ⟨g, by rw [mul_comm, ez]⟩
        exact (rad_mul_le _ _).trans (Nat.mul_le_mul
          ((rad_mul_le _ _).trans (Nat.mul_le_mul
            ((rd (dx.trans (dv a ha))).trans h4)
            ((rad_le hy).trans ((Nat.div_le_self m g).trans hmt))))
          ((rd (dz.trans (dv _ htop))).trans h4))
      have u := hl (x+y) h x y (x+y) (T*T*T) hx hy cp rfl
        (by simp) (by simpa using hrad)
      rw [pow_one, show (1+1:ℝ) = ↑(2:ℕ) by norm_num, Real.rpow_natCast] at u
      have v : x+y ≤ (T*T*T)^2 := by exact_mod_cast u
      exact v.trans_eq (by ring)
    exact (le_trans (by omega : x+y ≤ T) (Nat.le_self_pow (by decide) _))
  have hab : a+m ≤ T^7 := by
    rw [← ez, pow_succ']
    exact Nat.mul_le_mul (hgm.trans hmt) hxy
  have sc : s.card ≤ M+1 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  apply (big C n (by unfold C; exact Nat.pow_pos (by omega : 0 < B)) hn).not_ge
  calc
    n.factorial = ∏ i ∈ s, i := he.symm
    _ ≤ ∏ _i ∈ s, T^7 := Finset.prod_le_prod' fun i hi =>
      (Finset.mem_Icc.mp (hsub hi)).2.trans hab
    _ = (T^7)^s.card := Finset.prod_const _
    _ ≤ (T^7)^(M+1) := Nat.pow_le_pow_right (Nat.pow_pos (by omega : 0 < T)) sc
    _ = C^n := by unfold T C; simp only [← pow_mul]; ring
end

theorem main : H1 → H2 → type_of% @Erdos393.erdos_393 := by
  intro h1 h2
  have h := P393 (h2 h1)
  exact h

end OMA.R_Erdos393_erdos_393_R4
