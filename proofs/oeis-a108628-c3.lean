import OMAStatements.S_oeis_a108628_c3
import Mathlib

/-!
Proof of the lattice count and four congruence conjectures for OEIS A108628.
Source: https://oeis.org/A108628

For the lattice count, fix the positive support away from one coordinate.
The sum-zero condition determines the omitted coordinate. The radius bound
then gives separate budgets for the positive and negative masses.
Counting the two budgets by weak compositions gives the primary binomial sum.

Overview of the congruence proof:
1. By the telescoping identity of `oeis-a108628-c2`, `a(n) = Sum_{k=0..n} C(n,k) C(n+1,k) C(n+k+1,k)`.
2. We prove a universal Clausen-Euler identity via a 3rd-order power series ODE over any
   commutative ring with `1/2`:
     `Sum_{r=0..n} H_r = Sum_{i+j=n} u_i u_j`
   Applying it over `ℚ` gives `g(n) = Sum_{r=0..n} hNegHalf(r) = Sum_{i+j=n} e_i e_j`,
   where `hNegHalf(r) = -(2r+1)/(2r-1) * C(2r,r)^3 / 64^r` and
   `e_k = (4k+1) * (prod_{j<k} (4j+1) / (4^k k!))^2`.
   Applying it over `DualNumber ℚ` gives both the `S_0` identity and its derivative
   `3 * (2 * S_h - S_H) ≡ 0 (mod p)` for primes `p ≡ 3 (mod 4)`.
3. Elementary `padicValNat` counting on `e_i e_j` shows `v_p(g((p^r-1)/2))` is at least
   `2` (for `r=1, p≡1 mod 4`), `2` (for `r=2`, any odd `p`), `3` (for `r=3, p≡1 mod 4`),
   `2` (for `r=3, p≡3 mod 4`), and `v_p(g(qp+(p-1)/2)), v_p(g(qp-1)) ≥ 2` for `p≡1 mod 4`.
4. An exact product factorization relates `balaTerm n k` to `hNegHalf k` for `n = (p^r-1)/2`,
   reducing all four conjectures to the `g` valuations, Lucas's theorem, and the symmetry
   relation `2 * S_h + S_H ≡ 0 (mod p)` for `p ≡ 3 (mod 4)`.
-/

open scoped BigOperators
open Finset PowerSeries

namespace OMA.P_oeis_a108628_c3

open OMA.S_oeis_a108628_c3 (crystalBall crystalCount)

private def Budget (α : Type) [Fintype α] (r s : ℕ) :=
  {u : α → ℕ // (∑ i, u i) + s ≤ r}

private instance budgetFinite (α : Type) [Fintype α] (r s : ℕ) :
    Finite (Budget α r s) := by
  classical
  let f (u : Budget α r s) (i : α) : Fin (r + 1) :=
    ⟨u.1 i, by
      have h := Finset.single_le_sum (f := u.1) (fun j _ => Nat.zero_le (u.1 j))
        (Finset.mem_univ i)
      have hu := u.2
      omega⟩
  exact Finite.of_injective f fun u v h => Subtype.ext (funext fun i =>
    congrArg Fin.val (congrFun h i))

private noncomputable def budgetEquiv (α : Type) [Fintype α] (r : ℕ) :
    Budget α r 0 ≃ {v : Option α → ℕ // ∑ i, v i = r} where
  toFun u := ⟨Option.elim' (r - ∑ i, u.1 i) u.1, by
    rw [Fintype.sum_option]
    have hu := u.2
    change r - (∑ i, u.1 i) + (∑ i, u.1 i) = r
    omega⟩
  invFun v := ⟨fun i => v.1 (some i), by
    have h := v.2
    rw [Fintype.sum_option] at h
    change (∑ i, v.1 (some i)) + 0 ≤ r
    omega⟩
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | some i => rfl
    | none =>
      have h := v.2
      rw [Fintype.sum_option] at h
      change r - (∑ i, v.1 (some i)) = v.1 none
      omega

private lemma card_budget (α : Type) [Fintype α] (r s : ℕ) :
    Nat.card (Budget α r s) =
      if s ≤ r then (r - s + Fintype.card α).choose (r - s) else 0 := by
  classical
  split_ifs with h
  · let e : Budget α r s ≃ Budget α (r - s) 0 :=
      { toFun := fun u => ⟨u.1, by have := u.2; omega⟩
        invFun := fun u => ⟨u.1, by have := u.2; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_congr (budgetEquiv α _),
      ← Nat.card_congr (Sym.equivNatSumOfFintype (α := Option α) (n := r - s)),
      Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card, Fintype.card_option]
    congr 1
    omega
  · letI : IsEmpty (Budget α r s) := ⟨fun u => by have := u.2; omega⟩
    exact Nat.card_of_isEmpty

private lemma pos_neg_total {α : Type} [Fintype α] (z : α → ℤ) :
    (∑ i, z i) = (↑(∑ i, (z i).toNat) : ℤ) - ↑(∑ i, (-z i).toNat) := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by omega

private lemma ball_budget {α : Type} [Fintype α] (x : Option α → ℤ) (r : ℕ)
    (hx : ∑ i, x i = 0) :
    (∑ i, (x i).toNat) ≤ r ↔
      (∑ i : α, (x (some i)).toNat) ≤ r ∧ (∑ i : α, (-x (some i)).toNat) ≤ r := by
  rw [pos_neg_total] at hx
  simp only [Fintype.sum_option] at hx
  rw [Fintype.sum_option]
  by_cases h : 0 ≤ x none
  · have hz : (-x none).toNat = 0 := by omega
    rw [hz, zero_add] at hx
    omega
  · have hz : (x none).toNat = 0 := by omega
    rw [hz, zero_add] at hx ⊢
    omega

private def SplitBudget (d r : ℕ) :=
  Σ s : Finset (Fin d), Budget (↥s) r s.card × Budget {i : Fin d // i ∉ s} r 0

private def signedTail {d r : ℕ} (b : SplitBudget d r) (i : Fin d) : ℤ :=
  if h : i ∈ b.1 then (b.2.1.1 ⟨i, h⟩ : ℤ) + 1 else -(b.2.2.1 ⟨i, h⟩ : ℤ)

private lemma signedTail_pos {d r : ℕ} (b : SplitBudget d r) (i : Fin d) :
    0 < signedTail b i ↔ i ∈ b.1 := by
  unfold signedTail
  split <;> simp_all

private def balance {α : Type} [Fintype α] (z : α → ℤ) : Option α → ℤ :=
  Option.elim' (-(∑ i, z i)) z

private def splitToBall {d r : ℕ} (b : SplitBudget d r) : crystalBall d r :=
  ⟨balance (signedTail b), by
    have hz : ∑ i, balance (signedTail b) i = 0 := by
      rw [Fintype.sum_option]
      simp [balance]
    refine ⟨hz, (ball_budget _ _ hz).mpr ⟨?_, ?_⟩⟩
    · change (∑ i, (signedTail b i).toNat) ≤ r
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ b.1)]
      have hp (i : ↥b.1) : (signedTail b i).toNat = b.2.1.1 i + 1 := by
        simp [signedTail, i.2]
      have hn (i : {i : Fin d // i ∉ b.1}) : (signedTail b i).toNat = 0 := by
        simp [signedTail, i.2]
      simp only [hp, hn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, Nat.nsmul_eq_mul, mul_one, mul_zero, add_zero]
      rw [show Subtype.fintype (fun i => i ∈ b.1) = Finset.Subtype.fintype b.1 from
        Subsingleton.elim _ _]
      exact b.2.1.2
    · change (∑ i, (-signedTail b i).toNat) ≤ r
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ b.1)]
      have hp (i : ↥b.1) : (-signedTail b i).toNat = 0 := by
        simp only [signedTail, dif_pos i.2]
        omega
      have hn (i : {i : Fin d // i ∉ b.1}) : (-signedTail b i).toNat = b.2.2.1 i := by
        simp [signedTail, i.2]
      simp only [hp, hn, Finset.sum_const_zero, zero_add]
      simpa only [add_zero] using b.2.2.2⟩

private lemma splitToBall_injective (d r : ℕ) :
    Function.Injective (splitToBall (d := d) (r := r)) := by
  rintro ⟨s, u, v⟩ ⟨t, w, z⟩ h
  have he (i : Fin d) : signedTail (⟨s, u, v⟩ : SplitBudget d r) i =
      signedTail (⟨t, w, z⟩ : SplitBudget d r) i :=
    congrArg (fun x : crystalBall d r => x.1 (some i)) h
  have hs : s = t := by
    ext i
    rw [← signedTail_pos (⟨s, u, v⟩ : SplitBudget d r) i,
      ← signedTail_pos (⟨t, w, z⟩ : SplitBudget d r) i, he]
  subst t
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    funext i
    have hi := he i
    simp [signedTail, i.2] at hi
    exact hi
  · apply Subtype.ext
    funext i
    have hi := he i
    simp [signedTail, i.2] at hi
    exact hi

private lemma splitToBall_surjective (d r : ℕ) :
    Function.Surjective (splitToBall (d := d) (r := r)) := by
  intro x
  let s : Finset (Fin d) := univ.filter fun i => 0 < x.1 (some i)
  have hs (i : Fin d) : i ∈ s ↔ 0 < x.1 (some i) := by simp [s]
  let u (i : ↥s) := (x.1 (some i)).toNat - 1
  let v (i : {i : Fin d // i ∉ s}) := (-x.1 (some i)).toNat
  have hb := (ball_budget x.1 r x.2.1).mp x.2.2
  have hu : (∑ i, u i) + s.card ≤ r := by
    have hterm (i : ↥s) : u i + 1 = (x.1 (some i)).toNat := by
      have := (hs i).mp i.2
      dsimp [u]
      omega
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s)] at hb
    have hp := hb.1
    rw [show Subtype.fintype (fun i => i ∈ s) = Finset.Subtype.fintype s from
      Subsingleton.elim _ _] at hp
    have hsum : (∑ i, u i) + s.card = ∑ i : ↥s, (x.1 (some i)).toNat := by
      simp [← hterm, Finset.sum_add_distrib]
    rw [hsum]
    exact (Nat.le_add_right _ _).trans hp
  have hv : (∑ i, v i) + 0 ≤ r := by
    have hn := hb.2
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s)] at hn
    dsimp [v]
    omega
  let b : SplitBudget d r := ⟨s, ⟨u, hu⟩, ⟨v, hv⟩⟩
  have htail (i : Fin d) : signedTail b i = x.1 (some i) := by
    change (if h : i ∈ s then (u ⟨i, h⟩ : ℤ) + 1 else -(v ⟨i, h⟩ : ℤ)) = _
    split
    · rename_i hi
      have := (hs i).mp hi
      dsimp [u]
      omega
    · rename_i hi
      have : ¬ 0 < x.1 (some i) := fun hi' => hi ((hs i).mpr hi')
      dsimp [v]
      omega
  refine ⟨b, Subtype.ext (funext fun i => ?_)⟩
  cases i with
  | some i => exact htail i
  | none =>
    have h := x.2.1
    rw [Fintype.sum_option] at h
    change -(∑ i, signedTail b i) = x.1 none
    simp_rw [htail]
    omega


private lemma lattice_term (n j : ℕ) (hj : j ∈ range (n + 2)) :
    (n + 1).choose (n + 1 - j) *
      ((if n + 1 - j ≤ n then n.choose (n - (n + 1 - j)) else 0) *
      (n + (n + 1 - (n + 1 - j))).choose n) =
    ((n + 1).choose j) ^ 2 * (if j = 0 then 0 else (n + j).choose (j - 1)) := by
  have hjle : j ≤ n + 1 := by simpa [Nat.lt_succ_iff] using hj
  rw [Nat.choose_symm hjle, show n + 1 - (n + 1 - j) = j by omega]
  by_cases hz : j = 0
  · subst j
    simp
  · have hs : n + 1 - j ≤ n := by omega
    simp only [if_pos hs, if_neg hz]
    rw [show n - (n + 1 - j) = j - 1 by omega,
      Nat.choose_symm_of_eq_add (show n + j = n + j by rfl)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    simp only [Nat.succ_sub_one]
    have h₁ := Nat.add_one_mul_choose_eq n k
    have h₂ := Nat.choose_succ_right_eq (n + k + 1) k
    rw [show n + k + 1 - k = n + 1 by omega] at h₂
    rw [Nat.succ_eq_add_one, ← add_assoc]
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k + 1 by omega)
    calc
      _ = (n + 1).choose (k + 1) * (n.choose k * ((n + k + 1).choose (k + 1) * (k + 1))) := by ring
      _ = (n + 1).choose (k + 1) * (((n + 1) * n.choose k) * (n + k + 1).choose k) := by rw [h₂]; ring
      _ = _ := by rw [h₁]; ring

private lemma crystal_eq_a (n : ℕ) : crystalCount n = OMA.S_oeis_a108628_c3.a n := by
  classical
  unfold crystalCount
  rw [← Nat.card_congr (Equiv.ofBijective splitToBall
    ⟨splitToBall_injective (n + 1) n, splitToBall_surjective (n + 1) n⟩)]
  unfold SplitBudget
  rw [Nat.card_sigma]
  simp_rw [Nat.card_prod, card_budget, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_fin, zero_le, if_true, Nat.sub_zero]
  let f (j : ℕ) := (if j ≤ n then n.choose (n - j) else 0) * (n + (n + 1 - j)).choose n
  have hf (s : Finset (Fin (n + 1))) :
      (if s.card ≤ n then (n - s.card + s.card).choose (n - s.card) else 0) *
      (n + (n + 1 - s.card)).choose n = f s.card := by
    by_cases h : s.card ≤ n <;> simp [f, h, Nat.sub_add_cancel]
  simp_rw [hf]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  rw [← Finset.sum_range_reflect]
  unfold OMA.S_oeis_a108628_c3.a
  exact Finset.sum_congr rfl fun j hj => by simpa only [f, Nat.add_sub_cancel] using lattice_term n j hj

/-! Section 1: Telescoping identity for `a n` -/

private lemma a108628_key (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) ^ 2 * Nat.choose (n + k + 1) k
      + Nat.choose n (k + 1) ^ 2 * Nat.choose (n + k + 2) (k + 1)
    = Nat.choose n (k + 1) * Nat.choose (n + 1) (k + 1) * Nat.choose (n + k + 2) (k + 1)
      + Nat.choose n k ^ 2 * Nat.choose (n + k + 1) k := by
  have hA : Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k := by
    have := Nat.add_one_mul_choose_eq n k; linarith
  have hB : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) :=
    Nat.choose_succ_right_eq n k
  have hC : Nat.choose (n + k + 2) (k + 1) * (k + 1) = (n + k + 2) * Nat.choose (n + k + 1) k := by
    have := Nat.add_one_mul_choose_eq (n + k + 1) k; linarith
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (k + 1) ^ 3 by positivity)
  set A := Nat.choose (n + 1) (k + 1)
  set B := Nat.choose n (k + 1)
  set C := Nat.choose (n + k + 2) (k + 1)
  set Xc := Nat.choose n k
  set Y := Nat.choose (n + k + 1) k
  calc (A ^ 2 * Y + B ^ 2 * C) * (k + 1) ^ 3
      = (A * (k + 1)) ^ 2 * Y * (k + 1) + (B * (k + 1)) ^ 2 * (C * (k + 1)) := by ring
    _ = ((n + 1) * Xc) ^ 2 * Y * (k + 1) + (Xc * (n - k)) ^ 2 * ((n + k + 2) * Y) := by
        rw [hA, hB, hC]
    _ = (Xc * (n - k)) * ((n + 1) * Xc) * ((n + k + 2) * Y) + Xc ^ 2 * Y * (k + 1) ^ 3 := by
        rcases Nat.lt_or_ge n k with h | h
        · have : Xc = 0 := Nat.choose_eq_zero_of_lt h
          rw [this]; ring
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [show k + m - k = m by omega]; ring
    _ = (B * (k + 1)) * (A * (k + 1)) * (C * (k + 1)) + Xc ^ 2 * Y * (k + 1) ^ 3 := by
        rw [hA, hB, hC]
    _ = (B * A * C + Xc ^ 2 * Y) * (k + 1) ^ 3 := by ring

private lemma a_eq_bala (n : ℕ) :
    OMA.S_oeis_a108628_c3.a n = ∑ k ∈ Finset.range (n + 1),
      Nat.choose n k * Nat.choose (n + 1) k * Nat.choose (n + k + 1) k := by
  set u : ℕ → ℕ := fun j => Nat.choose n j ^ 2 * Nat.choose (n + j + 1) j with hu
  have tel : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, Nat.choose (n + 1) (j + 1) ^ 2 * Nat.choose (n + j + 1) j) + u N
        = (∑ j ∈ Finset.range N,
            Nat.choose n (j + 1) * Nat.choose (n + 1) (j + 1) * Nat.choose (n + j + 2) (j + 1))
            + u 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hk := a108628_key n N
      simp only [hu] at ih ⊢
      rw [show n + (N + 1) + 1 = n + N + 2 by ring]
      linarith
  have h1 := tel (n + 1)
  have hu1 : u (n + 1) = 0 := by simp [hu]
  have hu0 : u 0 = 1 := by simp [hu]
  rw [hu1, hu0, add_zero] at h1
  unfold OMA.S_oeis_a108628_c3.a
  rw [Finset.sum_range_succ' _ (n + 1)]
  rw [Finset.sum_range_succ' (fun k => Nat.choose n k * Nat.choose (n + 1) k * Nat.choose (n + k + 1) k) n]
  simp only [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, if_true, mul_zero, add_zero,
    Nat.choose_zero_right]
  simp only [← add_assoc] at h1 ⊢
  rw [h1, Finset.sum_range_succ]
  simp

/-! Section 2: `p`-divisibility in `ℚ` -/

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), b.Coprime p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) :
    PDiv p k₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb, ?_⟩
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private lemma PDiv.neg {p k : ℕ} {q : ℚ} (h : PDiv p k q) : PDiv p k (-q) := by
  rcases h with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by push_cast; ring⟩

private lemma PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; field_simp [hb₁0, hb₂0]

private lemma PDiv.sub {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]; exact h₁.add hp h₂.neg

private lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

private lemma PDiv.pow {p k : ℕ} {q : ℚ} (h : PDiv p k q) (m : ℕ) :
    PDiv p (m * k) (q ^ m) := by
  induction m with
  | zero => simpa using PDiv.natCast p 1
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

private lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma PDiv.prod {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p 0 (f i)) : PDiv p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.natCast p 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : d.Coprime p) :
    PDiv p k (q / (d : ℚ)) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  push_cast; ring

private lemma PDiv.mul_zero_left {p k : ℕ} {q₁ q₂ : ℚ} (h₁ : PDiv p 0 q₁) (h₂ : PDiv p k q₂) :
    PDiv p k (q₁ * q₂) := by simpa using h₁.mul h₂

private lemma PDiv.mul_zero_right {p k : ℕ} {q₁ q₂ : ℚ} (h₁ : PDiv p k q₁) (h₂ : PDiv p 0 q₂) :
    PDiv p k (q₁ * q₂) := by simpa using h₁.mul h₂

private lemma PDiv.pow_zero {p : ℕ} {q : ℚ} (h : PDiv p 0 q) (m : ℕ) :
    PDiv p 0 (q ^ m) := by simpa using h.pow m

private lemma PDiv.div_int_coprime {p k : ℕ} {d : ℤ} {q : ℚ} (h : PDiv p k q)
    (hd : d.natAbs.Coprime p) : PDiv p k (q / (d : ℚ)) := by
  rcases Int.natAbs_eq d with hpos | hneg
  · have : (d : ℚ) = (d.natAbs : ℚ) := by rw [← Int.cast_natCast, ← hpos]
    rw [this]; exact h.div_nat_coprime hd
  · have : (d : ℚ) = -(d.natAbs : ℚ) := by rw [← Int.cast_natCast, ← Int.cast_neg, ← hneg]
    rw [this, div_neg]; exact (h.div_nat_coprime hd).neg

private lemma PDiv.of_nat_pow_dvd {p k n : ℕ} (hd : p ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨(m : ℤ), 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.of_int_pow_dvd {p k : ℕ} {n : ℤ} (hd : (p : ℤ) ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.of_modEq {p a b : ℕ} (h : a ≡ b [MOD p]) :
    PDiv p 1 ((a : ℚ) - (b : ℚ)) := by
  have hd : (p : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    rw [← Int.modEq_iff_dvd]
    exact Int.natCast_modEq_iff.mpr h.symm
  have := PDiv.of_int_pow_dvd (k := 1) (by simpa using hd)
  simpa using this

private lemma PDiv.of_nat_ratio {p k a b : ℕ} (hp : p.Prime) (hb : b ≠ 0)
    (hval : k + padicValNat p b ≤ padicValNat p a) :
    PDiv p k ((a : ℚ) / (b : ℚ)) := by
  by_cases ha : a = 0
  · subst ha; simp; exact PDiv.zero p k
  haveI : Fact p.Prime := ⟨hp⟩
  have hpa : p ^ padicValNat p a ∣ a := pow_padicValNat_dvd
  have hpb : p ^ padicValNat p b ∣ b := pow_padicValNat_dvd
  rcases hpa with ⟨a', ha'⟩
  rcases hpb with ⟨b', hb'⟩
  have hcop : b'.Coprime p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hd
    have hmul : p ^ (padicValNat p b + 1) ∣ b := by
      rw [pow_succ]; conv_rhs => rw [hb']
      exact mul_dvd_mul_left (p ^ padicValNat p b) hd
    have hle := (padicValNat_dvd_iff_le hb).mp hmul
    omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpb0 : (p : ℚ) ^ padicValNat p b ≠ 0 := pow_ne_zero _ hp0
  have heq : (a : ℚ) / (b : ℚ) =
      ((a' * p ^ (padicValNat p a - (k + padicValNat p b)) : ℕ) : ℤ) * (p : ℚ) ^ k / (b' : ℚ) := by
    have haq : (a : ℚ) = (p : ℚ) ^ padicValNat p a * (a' : ℚ) := by exact_mod_cast ha'
    have hbq : (b : ℚ) = (p : ℚ) ^ padicValNat p b * (b' : ℚ) := by exact_mod_cast hb'
    have hpow : (p : ℚ) ^ padicValNat p a =
        (p : ℚ) ^ padicValNat p b * (p : ℚ) ^ (padicValNat p a - (k + padicValNat p b)) * (p : ℚ) ^ k := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    rw [haq, hbq, hpow]
    push_cast
    have hb'0 : (b' : ℚ) ≠ 0 := by
      intro h0; have : b' = 0 := by exact_mod_cast h0
      subst this; exact hb (by simpa using hb')
    field_simp [hpb0, hb'0]
  exact ⟨(a' * p ^ (padicValNat p a - (k + padicValNat p b)) : ℕ), b', hcop, heq⟩

private lemma PDiv.of_int_nat_ratio {p k : ℕ} {a : ℤ} {b : ℕ} (hp : p.Prime) (hb : b ≠ 0)
    (hval : k + padicValNat p b ≤ padicValNat p a.natAbs) :
    PDiv p k ((a : ℚ) / (b : ℚ)) := by
  have h := PDiv.of_nat_ratio hp hb hval
  rcases Int.natAbs_eq a with hpos | hneg
  · have : (a : ℚ) = (a.natAbs : ℚ) := by rw [← Int.cast_natCast, ← hpos]
    rwa [this]
  · have : (a : ℚ) = -(a.natAbs : ℚ) := by rw [← Int.cast_natCast, ← Int.cast_neg, ← hneg]
    rw [this, neg_div]; exact h.neg

private lemma PDiv.of_nat_pow_val {p k a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hval : k ≤ padicValNat p a) : PDiv p k (a : ℚ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact PDiv.of_nat_pow_dvd ((padicValNat_dvd_iff_le ha).mpr hval)

private lemma PDiv.cancel_coprime_mul {p k d : ℕ} {q : ℚ} (hp : p.Prime)
    (hd : d.Coprime p) (h : PDiv p k ((d : ℚ) * q)) : PDiv p k q := by
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h0; have : d = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hd)
  have hdiv := h.div_nat_coprime hd
  have : (d : ℚ) * q / (d : ℚ) = q := by field_simp [hd0]
  rwa [this] at hdiv

private lemma PDiv.nat_dvd_of_pdiv {p k n : ℕ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    p ^ k ∣ n := by
  rcases h with ⟨a, b, hb, heq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have hq : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [heq]; field_simp [hb0]
  have hz : (n : ℤ) * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast hq
  have hdvd : ((p : ℤ) ^ k) ∣ (b : ℤ) * (n : ℤ) := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : (p ^ k).Coprime b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  have hzdvd : ((p : ℤ) ^ k) ∣ (n : ℤ) := hcop.dvd_of_dvd_mul_left hdvd
  exact_mod_cast hzdvd

private lemma PDiv.prod_sub_one {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PDiv p k (f i - 1)) :
    PDiv p k ((∏ i ∈ s, f i) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i - 1) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hfa0 : PDiv p 0 (f a) := by
      have : f a = (f a - 1) + 1 := by ring
      rw [this]; exact (hfa.mono (Nat.zero_le k)).add hp (PDiv.natCast p 1)
    have hrew : f a * (∏ i ∈ s, f i) - 1 = f a * ((∏ i ∈ s, f i) - 1) + (f a - 1) := by ring
    rw [hrew]
    have hmul : PDiv p k (f a * ((∏ i ∈ s, f i) - 1)) := by simpa using hfa0.mul hih
    exact hmul.add hp hfa

private lemma PDiv.prod_one_add_sub_linear {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (2 * k) ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (2 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hprod_sub : PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
      have hrew : (∏ i ∈ s, (1 + f i)) - 1 =
          ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + ∑ i ∈ s, f i := by ring
      rw [hrew]
      exact (hih.mono (by omega)).add hp (PDiv.sum hp s f hfs)
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
    rw [hrew]
    exact hih.add hp (by simpa [two_mul] using hfa.mul hprod_sub)

private lemma PDiv.prod_sub_prod {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι)
    (f g : ι → ℚ) (hf : ∀ i ∈ s, PDiv p 0 (f i)) (hg : ∀ i ∈ s, PDiv p 0 (g i))
    (hdiff : ∀ i ∈ s, PDiv p k (f i - g i)) :
    PDiv p k ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hda := hdiff a (Finset.mem_insert_self a s)
    have hgs := PDiv.prod s g (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hdiff i (Finset.mem_insert_of_mem hi))
    have hrew : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        f a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) + (f a - g a) * (∏ i ∈ s, g i) := by ring
    rw [hrew]
    have hm1 : PDiv p k (f a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i))) := by simpa using hfa.mul hih
    have hm2 : PDiv p k ((f a - g a) * (∏ i ∈ s, g i)) := by simpa using hda.mul hgs
    exact hm1.add hp hm2

/-! Section 3: Universal Clausen-Euler power series ODE identity -/

private lemma ps_coeff_X_mul {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_succ_X_mul]

private lemma ps_coeff_D1 {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative R f) =
      (n : R) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

private lemma ps_coeff_D2 {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ 2 * PowerSeries.derivative R (PowerSeries.derivative R f) +
        PowerSeries.X * PowerSeries.derivative R f) =
      (n : R) ^ 2 * PowerSeries.coeff n f := by
  have h : PowerSeries.X * PowerSeries.derivative R (PowerSeries.X * PowerSeries.derivative R f) =
      PowerSeries.X ^ 2 * PowerSeries.derivative R (PowerSeries.derivative R f) +
        PowerSeries.X * PowerSeries.derivative R f := by
    rw [Derivation.leibniz, PowerSeries.derivative_X]
    simp only [smul_eq_mul, one_mul]; ring
  rw [← h, ps_coeff_D1, ps_coeff_D1]; ring

private lemma ps_coeff_D3 {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n
      (PowerSeries.X ^ 3 * PowerSeries.derivative R (PowerSeries.derivative R (PowerSeries.derivative R f)) +
        3 * PowerSeries.X ^ 2 * PowerSeries.derivative R (PowerSeries.derivative R f) +
        PowerSeries.X * PowerSeries.derivative R f) =
      (n : R) ^ 3 * PowerSeries.coeff n f := by
  have h : PowerSeries.X * PowerSeries.derivative R
      (PowerSeries.X ^ 2 * PowerSeries.derivative R (PowerSeries.derivative R f) +
        PowerSeries.X * PowerSeries.derivative R f) =
      PowerSeries.X ^ 3 * PowerSeries.derivative R (PowerSeries.derivative R (PowerSeries.derivative R f)) +
        3 * PowerSeries.X ^ 2 * PowerSeries.derivative R (PowerSeries.derivative R f) +
        PowerSeries.X * PowerSeries.derivative R f := by
    rw [map_add, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_pow,
      PowerSeries.derivative_X]
    simp only [smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
    ring
  rw [← h, ps_coeff_D1, ps_coeff_D2]; ring

private lemma clausen_euler_universal {R : Type*} [CommRing R] (inv2 α β : R)
    (h2 : (2 : R) * inv2 = 1) (u : ℕ → R) (hu0 : u 0 = 1)
    (hrec : ∀ k : ℕ,
      ((k + 1 : ℕ) : R) * (α + β - inv2 + (k : R)) * u (k + 1) =
        (α + (k : R)) * (β + (k : R)) * u k) :
    let H := (1 - PowerSeries.X) * (PowerSeries.mk u) ^ 2
    (PowerSeries.coeff 0 H = 1) ∧
    (∀ n : ℕ, ∑ r ∈ Finset.range (n + 1), PowerSeries.coeff r H =
      ∑ i ∈ Finset.range (n + 1), u i * u (n - i)) ∧
    (∀ n : ℕ,
      ((n + 1 : ℕ) : R) * ((n : R) + α + β - inv2) * ((n : R) + 2 * α + 2 * β - 2) *
        PowerSeries.coeff (n + 1) H =
      ((n : R) + 2 * α - 1) * ((n : R) + 2 * β - 1) * ((n : R) + α + β - 1) *
        PowerSeries.coeff n H) := by
  set γ : R := α + β - inv2
  set f0 : PowerSeries R := PowerSeries.mk u
  set f1 : PowerSeries R := PowerSeries.derivative R f0
  set f2 : PowerSeries R := PowerSeries.derivative R f1
  set f3 : PowerSeries R := PowerSeries.derivative R f2
  set G0 : PowerSeries R := f0 ^ 2
  set H0 : PowerSeries R := (1 - PowerSeries.X) * G0
  have hH0 : PowerSeries.coeff 0 H0 = 1 := by
    simp [H0, G0, f0, hu0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_mk]
  have hsum : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 1), PowerSeries.coeff r H0 =
      ∑ i ∈ Finset.range (n + 1), u i * u (n - i) := by
    have hcoeff_H : ∀ r : ℕ, PowerSeries.coeff (r + 1) H0 =
        PowerSeries.coeff (r + 1) G0 - PowerSeries.coeff r G0 := by
      intro r
      have : H0 = G0 - PowerSeries.X * G0 := by dsimp [H0]; ring
      rw [this, map_sub, PowerSeries.coeff_succ_X_mul]
    have htel : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 1), PowerSeries.coeff r H0 =
        PowerSeries.coeff n G0 := by
      intro n
      induction n with
      | zero => simp [H0, G0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hcoeff_H]; ring
    intro n
    rw [htel n]
    simp only [G0, sq, PowerSeries.coeff_mul, f0, PowerSeries.coeff_mk]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => u x * u y) n
  have hE1 : PowerSeries.X * (1 - PowerSeries.X) * f2 +
      (PowerSeries.C γ - PowerSeries.C (α + β + 1) * PowerSeries.X) * f1 -
      PowerSeries.C (α * β) * f0 = 0 := by
    ext k
    have hrew : PowerSeries.X * (1 - PowerSeries.X) * f2 +
        (PowerSeries.C γ - PowerSeries.C (α + β + 1) * PowerSeries.X) * f1 -
        PowerSeries.C (α * β) * f0 =
        PowerSeries.X * f2 - PowerSeries.X ^ 2 * f2 + PowerSeries.C γ * f1 -
        PowerSeries.C (α + β + 1) * (PowerSeries.X * f1) - PowerSeries.C (α * β) * f0 := by ring
    rw [hrew, map_sub, map_sub, map_add, map_sub, map_zero,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    have hf1 : ∀ m, PowerSeries.coeff m f1 = ((m + 1 : ℕ) : R) * u (m + 1) := by
      intro m; simp [f1, f0, PowerSeries.coeff_derivative]; ring
    have hf2 : ∀ m, PowerSeries.coeff m f2 =
        ((m + 1 : ℕ) : R) * ((m + 2 : ℕ) : R) * u (m + 2) := by
      intro m
      rw [show f2 = PowerSeries.derivative R f1 from rfl, PowerSeries.coeff_derivative, hf1]
      push_cast; ring
    have hxf1 : PowerSeries.coeff k (PowerSeries.X * f1) = (k : R) * u k := by
      cases k with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      | succ k => rw [PowerSeries.coeff_succ_X_mul, hf1]
    have hxf2 : PowerSeries.coeff k (PowerSeries.X * f2) =
        (k : R) * ((k + 1 : ℕ) : R) * u (k + 1) := by
      cases k with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, hf2]
    have hx2f2 : PowerSeries.coeff k (PowerSeries.X ^ 2 * f2) =
        (k : R) * ((k : R) - 1) * u k := by
      cases k with
      | zero => simp [pow_two, mul_assoc, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      | succ k =>
        cases k with
        | zero =>
          rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
          simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        | succ k =>
          rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, hf2]
          push_cast; ring
    rw [hxf2, hx2f2, hf1, hxf1]
    simp only [f0, PowerSeries.coeff_mk]
    have hr := hrec k
    have : γ = α + β - inv2 := rfl
    rw [this]
    linear_combination hr
  have df0 : PowerSeries.derivative R f0 = f1 := rfl
  have df1 : PowerSeries.derivative R f1 = f2 := rfl
  have df2 : PowerSeries.derivative R f2 = f3 := rfl
  have hder1 : PowerSeries.derivative R (1 : PowerSeries R) = 0 := Derivation.map_one_eq_zero _
  have hder2 : PowerSeries.derivative R (2 : PowerSeries R) = 0 := by
    rw [show (2 : PowerSeries R) = 1 + 1 by norm_num, map_add, hder1, add_zero]
  have hder4 : PowerSeries.derivative R (4 : PowerSeries R) = 0 := by
    rw [show (4 : PowerSeries R) = 2 + 2 by norm_num, map_add, hder2, add_zero]
  have hE2 : PowerSeries.X * (1 - PowerSeries.X) * f3 +
      (PowerSeries.C (1 + γ) - PowerSeries.C (α + β + 3) * PowerSeries.X) * f2 -
      PowerSeries.C (α + β + 1 + α * β) * f1 = 0 := by
    have hd := congrArg (PowerSeries.derivative R) hE1
    rw [map_zero] at hd
    have hcalc : PowerSeries.derivative R
        (PowerSeries.X * (1 - PowerSeries.X) * f2 +
          (PowerSeries.C γ - PowerSeries.C (α + β + 1) * PowerSeries.X) * f1 -
          PowerSeries.C (α * β) * f0) =
        PowerSeries.X * (1 - PowerSeries.X) * f3 +
          (PowerSeries.C (1 + γ) - PowerSeries.C (α + β + 3) * PowerSeries.X) * f2 -
          PowerSeries.C (α + β + 1 + α * β) * f1 := by
      simp only [map_sub, map_add, Derivation.leibniz, PowerSeries.derivative_X,
        PowerSeries.derivative_C, hder1, df0, df1, df2, smul_eq_mul, zero_mul, mul_zero,
        add_zero, sub_zero, mul_one, one_mul, map_one, map_ofNat]
      ring
    rwa [hcalc] at hd
  set H1 : PowerSeries R := PowerSeries.derivative R H0
  set H2 : PowerSeries R := PowerSeries.derivative R H1
  set H3 : PowerSeries R := PowerSeries.derivative R H2
  have hH1 : H1 = (1 - PowerSeries.X) * (2 * f0 * f1) - f0 ^ 2 := by
    change PowerSeries.derivative R ((1 - PowerSeries.X) * f0 ^ 2) = _
    rw [Derivation.leibniz, map_sub, hder1, PowerSeries.derivative_X,
      PowerSeries.derivative_pow]
    simp only [df0, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hH2 : H2 = (1 - PowerSeries.X) * (2 * f1 ^ 2 + 2 * f0 * f2) - 4 * f0 * f1 := by
    change PowerSeries.derivative R H1 = _
    rw [hH1]
    simp only [map_sub, Derivation.leibniz, PowerSeries.derivative_pow, hder1, hder2,
      PowerSeries.derivative_X, df0, df1, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, zero_mul, mul_zero, add_zero]
    ring
  have hH3 : H3 = (1 - PowerSeries.X) * (6 * f1 * f2 + 2 * f0 * f3) -
      3 * (2 * f1 ^ 2 + 2 * f0 * f2) := by
    change PowerSeries.derivative R H2 = _
    rw [hH2]
    simp only [map_sub, map_add, Derivation.leibniz, PowerSeries.derivative_pow, hder1, hder2, hder4,
      PowerSeries.derivative_X, df0, df1, df2, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, zero_mul, mul_zero, add_zero]
    ring
  set D1 : PowerSeries R := PowerSeries.X * H1
  set D2 : PowerSeries R := PowerSeries.X ^ 2 * H2 + PowerSeries.X * H1
  set D3 : PowerSeries R := PowerSeries.X ^ 3 * H3 + 3 * PowerSeries.X ^ 2 * H2 + PowerSeries.X * H1
  set e1 : R := 3 * (α + β - 1)
  set e2 : R := (2 * α - 1) * (2 * β - 1) + 2 * (α + β - 1) ^ 2
  set e3 : R := (2 * α - 1) * (2 * β - 1) * (α + β - 1)
  have hODE : D3 + PowerSeries.C (3 * γ - 3) * D2 + PowerSeries.C (2 * γ ^ 2 - 4 * γ + 2) * D1 -
      PowerSeries.X * (D3 + PowerSeries.C e1 * D2 + PowerSeries.C e2 * D1 +
        PowerSeries.C e3 * H0) = 0 := by
    have hC2 : (2 : PowerSeries R) * PowerSeries.C inv2 = 1 := by
      have : (2 : PowerSeries R) = PowerSeries.C (2 : R) := (map_ofNat (PowerSeries.C (R := R)) 2).symm
      rw [this, ← map_mul, h2, map_one]
    set hA : PowerSeries R := 2 * PowerSeries.X ^ 2 * (1 - PowerSeries.X) * f0
    set hB : PowerSeries R := 2 * PowerSeries.X *
      (3 * PowerSeries.X * (1 - PowerSeries.X) * f1 +
        PowerSeries.C (2 * (α + β)) * (1 - PowerSeries.X) * f0 - 2 * f0)
    have hcomb :
        D3 + PowerSeries.C (3 * γ - 3) * D2 + PowerSeries.C (2 * γ ^ 2 - 4 * γ + 2) * D1 -
          PowerSeries.X * (D3 + PowerSeries.C e1 * D2 + PowerSeries.C e2 * D1 +
            PowerSeries.C e3 * H0) =
        hA * (PowerSeries.X * (1 - PowerSeries.X) * f3 +
          (PowerSeries.C (1 + γ) - PowerSeries.C (α + β + 3) * PowerSeries.X) * f2 -
          PowerSeries.C (α + β + 1 + α * β) * f1) +
        hB * (PowerSeries.X * (1 - PowerSeries.X) * f2 +
          (PowerSeries.C γ - PowerSeries.C (α + β + 1) * PowerSeries.X) * f1 -
          PowerSeries.C (α * β) * f0) := by
      simp only [D3, D2, D1, hH3, hH2, hH1, H0, G0, hA, hB, e1, e2, e3, γ,
        map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
      linear_combination
        (PowerSeries.X * f0 *
          (2 * PowerSeries.X ^ 2 * f2 + 2 * PowerSeries.X * PowerSeries.C α * f1 +
            2 * PowerSeries.X * PowerSeries.C β * f1 - 2 * PowerSeries.X * f1 * PowerSeries.C inv2 +
            4 * PowerSeries.X * f1 - 2 * PowerSeries.X * f2 + 2 * PowerSeries.C α * f0 -
            2 * PowerSeries.C α * f1 + 2 * PowerSeries.C β * f0 - 2 * PowerSeries.C β * f1 -
            f0 * PowerSeries.C inv2 - f0 + 2 * f1 * PowerSeries.C inv2)) * hC2
    rw [hcomb, hE2, hE1]; ring
  refine ⟨hH0, hsum, ?_⟩
  intro n
  have hc := congrArg (PowerSeries.coeff (n + 1)) hODE
  have hcL : PowerSeries.coeff (n + 1)
      (D3 + PowerSeries.C (3 * γ - 3) * D2 + PowerSeries.C (2 * γ ^ 2 - 4 * γ + 2) * D1) =
      ((n + 1 : ℕ) : R) ^ 3 * PowerSeries.coeff (n + 1) H0 +
      (3 * γ - 3) * (((n + 1 : ℕ) : R) ^ 2 * PowerSeries.coeff (n + 1) H0) +
      (2 * γ ^ 2 - 4 * γ + 2) * (((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) H0) := by
    rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      ps_coeff_D3, ps_coeff_D2, ps_coeff_D1]
  have hcR : PowerSeries.coeff (n + 1)
      (PowerSeries.X * (D3 + PowerSeries.C e1 * D2 + PowerSeries.C e2 * D1 + PowerSeries.C e3 * H0)) =
      (n : R) ^ 3 * PowerSeries.coeff n H0 +
      e1 * ((n : R) ^ 2 * PowerSeries.coeff n H0) +
      e2 * ((n : R) * PowerSeries.coeff n H0) +
      e3 * PowerSeries.coeff n H0 := by
    rw [PowerSeries.coeff_succ_X_mul, map_add, map_add, map_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      ps_coeff_D3, ps_coeff_D2, ps_coeff_D1]
  rw [map_zero, map_sub, hcL, hcR] at hc
  have hγ : γ = α + β - inv2 := rfl
  rw [hγ] at hc
  simp only [e1, e2, e3] at hc
  push_cast at hc ⊢
  linear_combination hc + (((n : R) + 1) * (α + β - inv2 + (n : R)) * PowerSeries.coeff (n + 1) H0) * h2

/-! Section 4: Specializing Clausen-Euler to `ℚ` and `DualNumber ℚ` -/

private def hNegHalf (k : ℕ) : ℚ :=
  -((2 * (k : ℤ) + 1 : ℤ) : ℚ) / ((2 * (k : ℤ) - 1 : ℤ) : ℚ) *
    ((Nat.choose (2 * k) k : ℚ) ^ 3 / (64 : ℚ) ^ k)

private def c3 (k : ℕ) : ℚ :=
  (Nat.choose (2 * k) k : ℚ) ^ 3 / (64 : ℚ) ^ k

private def eCoeff (k : ℕ) : ℚ :=
  ((4 * k + 1 : ℕ) : ℚ) *
    ((∏ j ∈ Finset.range k, ((4 * j + 1 : ℕ) : ℚ)) / ((4 : ℚ) ^ k * (k.factorial : ℚ))) ^ 2

private def dCoeff (k : ℕ) : ℚ :=
  ((∏ j ∈ Finset.range k, ((4 * j + 3 : ℕ) : ℚ)) / ((4 : ℚ) ^ k * (k.factorial : ℚ))) ^ 2

private def hOdd (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, (1 : ℚ) / ((2 * j + 1 : ℕ) : ℚ)

private def hHarm (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)

private def dDeriv (k : ℕ) : ℚ :=
  dCoeff k * ∑ j ∈ Finset.range k, ((4 : ℚ) / ((4 * j + 3 : ℕ) : ℚ) - (1 : ℚ) / ((j + 1 : ℕ) : ℚ))

private lemma choose_two_mul_succ (k : ℕ) :
    ((Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℚ) =
      ((2 * (2 * k + 1) : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) * ((Nat.choose (2 * k) k : ℕ) : ℚ) := by
  have h1 : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
      2 * (2 * k + 1) * Nat.choose (2 * k) k := by
    have ha := Nat.add_one_mul_choose_eq (2 * k + 1) k
    have hb := Nat.choose_succ_right_eq (2 * k + 1) k
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k]
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at hb
    have hd : (k + 1) * Nat.choose (2 * k + 1) (k + 1) = (2 * k + 1) * Nat.choose (2 * k) k := by
      have := Nat.add_one_mul_choose_eq (2 * k) k
      linarith
    have he : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      rw [show 2 * k + 1 - k = k + 1 by omega] at this
      exact this
    rw [he] at hd
    linarith
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hq : ((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) =
      ((2 * (2 * k + 1) : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ) := by exact_mod_cast h1
  field_simp [hk1]
  linarith

private lemma hNegHalf_rec (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) ^ 3 * hNegHalf (k + 1) =
      ((k : ℚ) - 1 / 2) * ((k : ℚ) + 3 / 2) * ((k : ℚ) + 1 / 2) * hNegHalf k := by
  unfold hNegHalf
  rw [choose_two_mul_succ, pow_succ (64 : ℚ) k]
  push_cast
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2k1 : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
  have h2km1 : 2 * (k : ℚ) - 1 ≠ 0 := by
    cases k with
    | zero => norm_num
    | succ k => push_cast; linarith
  have h64 : (64 : ℚ) ^ k ≠ 0 := by positivity
  have h2kp1 : 2 * ((k : ℚ) + 1) - 1 = 2 * (k : ℚ) + 1 := by ring
  rw [h2kp1]
  have hcancel : ((k : ℚ) - 1 / 2) * (-(2 * (k : ℚ) + 1) / (2 * (k : ℚ) - 1)) =
      -(2 * (k : ℚ) + 1) / 2 := by
    have h1 : (k : ℚ) - 1 / 2 = (2 * (k : ℚ) - 1) / 2 := by ring
    rw [h1, div_mul_div_comm, mul_comm (2 : ℚ) (2 * (k : ℚ) - 1), mul_div_mul_left _ _ h2km1]
  have hrhs : ((k : ℚ) - 1 / 2) * ((k : ℚ) + 3 / 2) * ((k : ℚ) + 1 / 2) *
      (-(2 * (k : ℚ) + 1) / (2 * (k : ℚ) - 1) * ((Nat.choose (2 * k) k : ℚ) ^ 3 / (64 : ℚ) ^ k)) =
      (((k : ℚ) - 1 / 2) * (-(2 * (k : ℚ) + 1) / (2 * (k : ℚ) - 1))) *
      (((k : ℚ) + 3 / 2) * ((k : ℚ) + 1 / 2) * ((Nat.choose (2 * k) k : ℚ) ^ 3 / (64 : ℚ) ^ k)) := by ring
  rw [hrhs, hcancel]
  field_simp [hk1, h2k1, h64]
  ring

private lemma eCoeff_rec (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) ^ 2 * eCoeff (k + 1) =
      ((1 / 4 : ℚ) + k) * ((5 / 4 : ℚ) + k) * eCoeff k := by
  unfold eCoeff
  rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
  have h4k1 : ((4 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hk1, hfk, h4k1]
  ring

private lemma clausen_euler_T (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), hNegHalf r =
      ∑ i ∈ Finset.range (n + 1), eCoeff i * eCoeff (n - i) := by
  have hrec : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℚ) * ((1 / 4 : ℚ) + (5 / 4 : ℚ) - (1 / 2 : ℚ) + (k : ℚ)) * eCoeff (k + 1) =
        ((1 / 4 : ℚ) + (k : ℚ)) * ((5 / 4 : ℚ) + (k : ℚ)) * eCoeff k := by
    intro k
    have he := eCoeff_rec k
    have : (1 / 4 : ℚ) + 5 / 4 - 1 / 2 + (k : ℚ) = ((k + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [this, ← sq]; exact he
  have h0 : eCoeff 0 = 1 := by simp [eCoeff]
  obtain ⟨hH0, hsum, hHrec⟩ :=
    clausen_euler_universal (R := ℚ) (1 / 2) (1 / 4) (5 / 4) (by norm_num) eCoeff h0 hrec
  set H := (1 - PowerSeries.X) * (PowerSeries.mk eCoeff) ^ 2
  have hEq : ∀ r : ℕ, PowerSeries.coeff r H = hNegHalf r := by
    intro r
    induction r with
    | zero => simp [hH0, hNegHalf]
    | succ r ih =>
      have hr := hHrec r
      have hT := hNegHalf_rec r
      have hden : ((r + 1 : ℕ) : ℚ) ^ 3 ≠ 0 := by positivity
      apply mul_left_cancel₀ hden
      rw [hT, ← ih]
      have h1 : ((r + 1 : ℕ) : ℚ) * ((r : ℚ) + 1 / 4 + 5 / 4 - 1 / 2) *
          ((r : ℚ) + 2 * (1 / 4) + 2 * (5 / 4) - 2) = ((r + 1 : ℕ) : ℚ) ^ 3 := by
        push_cast; ring
      have h2 : ((r : ℚ) + 2 * (1 / 4) - 1) * ((r : ℚ) + 2 * (5 / 4) - 1) *
          ((r : ℚ) + 1 / 4 + 5 / 4 - 1) =
          ((r : ℚ) - 1 / 2) * ((r : ℚ) + 3 / 2) * ((r : ℚ) + 1 / 2) := by ring
      rw [h1, h2] at hr
      exact hr
  rw [← hsum n]
  exact Finset.sum_congr rfl (fun r _ => (hEq r).symm)

private lemma c3_rec (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) ^ 3 * c3 (k + 1) = ((k : ℚ) + 1 / 2) ^ 3 * c3 k := by
  unfold c3
  rw [choose_two_mul_succ, pow_succ]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hk1]
  ring

private lemma dCoeff_rec (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) ^ 2 * dCoeff (k + 1) = ((3 / 4 : ℚ) + k) ^ 2 * dCoeff k := by
  unfold dCoeff
  rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hk1, hfk]
  ring

private lemma clausen_euler_S0_and_deriv (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), c3 r =
      ∑ i ∈ Finset.range (n + 1), dCoeff i * dCoeff (n - i)) ∧
    (3 * ∑ r ∈ Finset.range (n + 1), c3 r * (2 * hOdd r - hHarm r) =
      ∑ i ∈ Finset.range (n + 1), (dCoeff i * dDeriv (n - i) + dDeriv i * dCoeff (n - i))) := by
  let u : ℕ → DualNumber ℚ := fun k => TrivSqZeroExt.inl (dCoeff k) + TrivSqZeroExt.inr (dDeriv k)
  let α : DualNumber ℚ := TrivSqZeroExt.inl (3 / 4 : ℚ) + TrivSqZeroExt.inr (1 : ℚ)
  let β : DualNumber ℚ := TrivSqZeroExt.inl (3 / 4 : ℚ)
  let inv2 : DualNumber ℚ := TrivSqZeroExt.inl (1 / 2 : ℚ)
  have hfst1 : TrivSqZeroExt.fst (1 : DualNumber ℚ) = 1 := rfl
  have hsnd1 : TrivSqZeroExt.snd (1 : DualNumber ℚ) = 0 := rfl
  have hfst2 : TrivSqZeroExt.fst (2 : DualNumber ℚ) = 2 := by
    rw [show (2 : DualNumber ℚ) = (1 : DualNumber ℚ) + 1 by norm_num]; simp; norm_num
  have hsnd2 : TrivSqZeroExt.snd (2 : DualNumber ℚ) = 0 := by
    rw [show (2 : DualNumber ℚ) = (1 : DualNumber ℚ) + 1 by norm_num]; simp
  have h2 : (2 : DualNumber ℚ) * inv2 = 1 := by
    apply TrivSqZeroExt.ext
    · simp only [inv2, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, hfst2, hfst1]; norm_num
    · simp only [inv2, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl,
        hfst2, hsnd2, hsnd1, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        mul_zero, zero_mul, add_zero]
  have hu0 : u 0 = 1 := by
    apply TrivSqZeroExt.ext <;> simp [u, dCoeff, dDeriv]
  have hrec : ∀ k : ℕ,
      ((k + 1 : ℕ) : DualNumber ℚ) * (α + β - inv2 + (k : DualNumber ℚ)) * u (k + 1) =
        (α + (k : DualNumber ℚ)) * (β + (k : DualNumber ℚ)) * u k := by
    intro k
    have hd := dCoeff_rec k
    have h4k3 : ((4 * k + 3 : ℕ) : ℚ) ≠ 0 := by positivity
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply TrivSqZeroExt.ext
    · simp only [u, α, β, inv2, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.fst_natCast, add_zero]
      have : ((k + 1 : ℕ) : ℚ) * (3 / 4 + 3 / 4 - 1 / 2 + (k : ℚ)) = ((k + 1 : ℕ) : ℚ) ^ 2 := by
        push_cast; ring
      rw [this, hd]; ring
    · simp only [u, α, β, inv2, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_natCast, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.fst_natCast, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, add_zero, sub_zero, zero_mul, mul_zero, zero_add]
      unfold dDeriv
      rw [Finset.sum_range_succ]
      set S := ∑ j ∈ Finset.range k, ((4 : ℚ) / ((4 * j + 3 : ℕ) : ℚ) - 1 / ((j + 1 : ℕ) : ℚ))
      have hLHS : ((k + 1 : ℕ) : ℚ) * (3 / 4 + 3 / 4 - 1 / 2 + (k : ℚ)) *
          (dCoeff (k + 1) * (S + (4 / ((4 * k + 3 : ℕ) : ℚ) - 1 / ((k + 1 : ℕ) : ℚ)))) +
          dCoeff (k + 1) * ((k + 1 : ℕ) : ℚ) =
          (((k + 1 : ℕ) : ℚ) ^ 2 * dCoeff (k + 1)) * S +
          (((k + 1 : ℕ) : ℚ) ^ 2 * dCoeff (k + 1)) * (4 / ((4 * k + 3 : ℕ) : ℚ)) := by
        push_cast; field_simp [hk1, h4k3]; ring
      have hEq1 : ((k + 1 : ℕ) : ℚ) * (3 / 4 + 3 / 4 - 1 / 2 + (k : ℚ)) *
            (dCoeff (k + 1) * (S + (4 / ((4 * k + 3 : ℕ) : ℚ) - 1 / ((k + 1 : ℕ) : ℚ)))) +
          dCoeff (k + 1) * (((k + 1 : ℕ) : ℚ) * 1) =
          (3 / 4 + (k : ℚ)) * (3 / 4 + (k : ℚ)) * (dCoeff k * S) +
          dCoeff k * ((3 / 4 + (k : ℚ)) * 1) := by
        rw [mul_one, hLHS, hd, mul_one]
        push_cast; field_simp [h4k3]; ring
      linarith
  obtain ⟨hH0, hsum, hHrec⟩ := clausen_euler_universal inv2 α β h2 u hu0 hrec
  set H := (1 - PowerSeries.X) * (PowerSeries.mk u) ^ 2
  let target : ℕ → DualNumber ℚ := fun k =>
    TrivSqZeroExt.inl (c3 k) + TrivSqZeroExt.inr (3 * c3 k * (2 * hOdd k - hHarm k))
  have hEq : ∀ r : ℕ, PowerSeries.coeff r H = target r := by
    intro r
    induction r with
    | zero =>
      rw [hH0]
      apply TrivSqZeroExt.ext <;> simp [target, c3, hOdd, hHarm]
    | succ r ih =>
      have hr := hHrec r
      rw [ih] at hr
      have hc := c3_rec r
      have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h2r1 : ((2 * r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hfst : (PowerSeries.coeff (r + 1) H).fst = c3 (r + 1) := by
        have h1 := congrArg TrivSqZeroExt.fst hr
        simp only [target, α, β, inv2, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          TrivSqZeroExt.fst_natCast, hfst1, hfst2, add_zero] at h1
        apply mul_left_cancel₀ (show ((r + 1 : ℕ) : ℚ) ^ 3 ≠ 0 by positivity)
        rw [hc]
        have hL : ((r + 1 : ℕ) : ℚ) * ((r : ℚ) + 3 / 4 + 3 / 4 - 1 / 2) *
            ((r : ℚ) + 2 * (3 / 4) + 2 * (3 / 4) - 2) = ((r + 1 : ℕ) : ℚ) ^ 3 := by
          push_cast; ring
        have hR : ((r : ℚ) + 2 * (3 / 4) - 1) * ((r : ℚ) + 2 * (3 / 4) - 1) *
            ((r : ℚ) + 3 / 4 + 3 / 4 - 1) = ((r : ℚ) + 1 / 2) ^ 3 := by ring
        rw [hL, hR] at h1
        exact h1
      have hsnd : (PowerSeries.coeff (r + 1) H).snd =
          3 * c3 (r + 1) * (2 * hOdd (r + 1) - hHarm (r + 1)) := by
        have h2s := congrArg TrivSqZeroExt.snd hr
        simp only [target, α, β, inv2, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.snd_natCast, hsnd1, hsnd2,
          TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_natCast,
          hfst1, hfst2, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op, add_zero, sub_zero, zero_mul, mul_zero, zero_add] at h2s
        rw [hfst] at h2s
        apply mul_left_cancel₀ (show ((r + 1 : ℕ) : ℚ) ^ 3 ≠ 0 by positivity)
        unfold hOdd hHarm
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        set S1 := ∑ j ∈ Finset.range r, (1 : ℚ) / ((2 * j + 1 : ℕ) : ℚ)
        set S2 := ∑ j ∈ Finset.range r, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)
        have hS1 : hOdd r = S1 := rfl
        have hS2 : hHarm r = S2 := rfl
        rw [hS1, hS2] at h2s
        have h1 : ((r + 1 : ℕ) : ℚ) ^ 3 * (PowerSeries.coeff (r + 1) H).snd =
            ((r : ℚ) + 1 / 2) ^ 3 * (3 * c3 r * (2 * S1 - S2)) +
            3 * ((r : ℚ) + 1 / 2) ^ 2 * c3 r -
            3 * ((r + 1 : ℕ) : ℚ) ^ 2 * c3 (r + 1) := by
          push_cast at h2s ⊢; linarith
        rw [h1]
        have hgoal : ((r + 1 : ℕ) : ℚ) ^ 3 *
            (3 * c3 (r + 1) * (2 * (S1 + 1 / ((2 * r + 1 : ℕ) : ℚ)) - (S2 + 1 / ((r + 1 : ℕ) : ℚ)))) =
            3 * (((r + 1 : ℕ) : ℚ) ^ 3 * c3 (r + 1)) * (2 * S1 - S2) +
            6 * (((r + 1 : ℕ) : ℚ) ^ 3 * c3 (r + 1)) / ((2 * r + 1 : ℕ) : ℚ) -
            3 * ((r + 1 : ℕ) : ℚ) ^ 2 * c3 (r + 1) := by
          push_cast; field_simp [hr1, h2r1]; ring
        rw [hgoal, hc]
        push_cast; field_simp [h2r1]; ring
      exact TrivSqZeroExt.ext (by simpa [target] using hfst) (by simpa [target] using hsnd)
  have hsum' := hsum n
  constructor
  · have h1 := congrArg (TrivSqZeroExt.fstHom ℚ ℚ ℚ) hsum'
    simp only [map_sum, hEq, target, u, TrivSqZeroExt.fstHom_apply,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] at h1
    exact h1
  · have h2s := congrArg (TrivSqZeroExt.sndHom ℚ ℚ) hsum'
    simp only [map_sum, hEq, target, u, TrivSqZeroExt.sndHom_apply,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_zero, zero_add] at h2s
    rw [Finset.mul_sum]
    have hL : ∑ r ∈ Finset.range (n + 1), 3 * (c3 r * (2 * hOdd r - hHarm r)) =
        ∑ r ∈ Finset.range (n + 1), 3 * c3 r * (2 * hOdd r - hHarm r) :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [hL, h2s]

/-! Section 5: `padicValNat` bounds for `eCoeff`, `dCoeff`, `dDeriv`, `choose (2k) k` -/

private lemma card_filter_mod_eq (k M r : ℕ) (hM : 0 < M) (hr : r < M) :
    ((Finset.range k).filter (fun j => j % M = r)).card = (k + M - 1 - r) / M := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      have hdiv : k + 1 + M - 1 - r = (k + M - 1 - r) + 1 := by omega
      rw [hdiv]
      have hmod : (k + M - 1 - r) % M = M - 1 := by
        have hk : k = M * (k / M) + r := by rw [← h]; exact (Nat.div_add_mod k M).symm
        have hrew : k + M - 1 - r = M * (k / M) + (M - 1) := by omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hstep : ((k + M - 1 - r) + 1) / M = (k + M - 1 - r) / M + 1 := by
        have := Nat.div_add_mod (k + M - 1 - r) M
        have hq : k + M - 1 - r + 1 = M * ((k + M - 1 - r) / M + 1) := by
          rw [mul_add, mul_one]; omega
        rw [hq, Nat.mul_div_right _ hM]
      omega
    · rw [ih]
      have hdiv : k + 1 + M - 1 - r = (k + M - 1 - r) + 1 := by omega
      rw [hdiv]
      have hmod : (k + M - 1 - r) % M < M - 1 := by
        have hlt := Nat.mod_lt (k + M - 1 - r) hM
        by_contra hge
        have heq : (k + M - 1 - r) % M = M - 1 := by omega
        have hmod0 : (k + M - 1 - r + 1) % M = 0 := by
          rw [Nat.add_mod, heq]
          have h1 : (M - 1 + 1 % M) % M = (M - 1 + 1) % M := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have : k % M = r := by
          have hk : k + M - r = k + M - 1 - r + 1 := by omega
          have hdvd : M ∣ (k + M - r) := Nat.dvd_of_mod_eq_zero (by rwa [hk])
          rcases hdvd with ⟨q, hq⟩
          have : k = M * (q - 1) + r := by
            have hq1 : 1 ≤ q := by
              by_contra hq0
              have : q = 0 := by omega
              subst this; omega
            have hMq : M * q = M * (q - 1) + M := by
              rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
            omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        exact h this
      have hstep : ((k + M - 1 - r) + 1) / M = (k + M - 1 - r) / M := by
        have hq : k + M - 1 - r + 1 = M * ((k + M - 1 - r) / M) + ((k + M - 1 - r) % M + 1) := by
          have := Nat.div_add_mod (k + M - 1 - r) M; omega
        have hzero : ((k + M - 1 - r) % M + 1) / M = 0 := Nat.div_eq_of_lt (by omega)
        rw [hq, Nat.mul_add_div hM, hzero, add_zero]
      omega

private lemma padicValNat_eq_sum_dvd {p m b : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hmb : m < p ^ b) :
    padicValNat p m = ∑ s ∈ Finset.Ico 1 b, if p ^ s ∣ m then 1 else 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hlt : padicValNat p m < b := by
    by_contra hge
    have hle : p ^ b ≤ p ^ padicValNat p m := Nat.pow_le_pow_right hp.pos (by omega)
    have hd : p ^ padicValNat p m ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) pow_padicValNat_dvd
    linarith
  rw [Finset.sum_boole]
  have hfil : (Finset.Ico 1 b).filter (fun s => p ^ s ∣ m) = Finset.Icc 1 (padicValNat p m) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, padicValNat_dvd_iff_le hm]
    omega
  rw [hfil, Nat.card_Icc]; simp

private lemma padicValNat_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [padicValNat.mul hfa hprod_ne, ih hfs]

private lemma exists_unique_mod_linear {p s c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ r < p ^ s, ∀ j : ℕ, p ^ s ∣ 4 * j + c ↔ j % p ^ s = r := by
  have hcop : Nat.Coprime 4 (p ^ s) := by
    have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by
        have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
    have h4p : Nat.Coprime 4 p := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact this.pow_left 2
    exact h4p.pow_right s
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  by_cases hs : s = 0
  · subst hs; refine ⟨0, by simp, fun j => by simp [Nat.mod_one]⟩
  have hgt1 : 1 < p ^ s := Nat.one_lt_pow hs hp.one_lt
  obtain ⟨u, hu⟩ : ∃ u, 4 * u % p ^ s = 1 := by
    have hbez : (1 : ℤ) = (4 : ℤ) * Nat.gcdA 4 (p ^ s) + (p ^ s : ℤ) * Nat.gcdB 4 (p ^ s) := by
      have := Nat.gcd_eq_gcd_ab 4 (p ^ s)
      rw [hcop.gcd_eq_one] at this
      simpa using this
    let a := Nat.gcdA 4 (p ^ s) % (p ^ s : ℤ)
    have ha0 : 0 ≤ a := Int.emod_nonneg _ (by exact_mod_cast hpos.ne')
    refine ⟨a.toNat, ?_⟩
    have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
    have hmod_z : ((4 * a.toNat : ℕ) : ℤ) % (p ^ s : ℤ) = (1 : ℤ) % (p ^ s : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ha_eq]
      dsimp [a]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have h1 : (4 : ℤ) * Nat.gcdA 4 (p ^ s) = 1 + (p ^ s : ℤ) * (-Nat.gcdB 4 (p ^ s)) := by linarith
      rw [h1, Int.add_mul_emod_self_left]
    have h1 : (1 : ℤ) % (p ^ s : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hgt1)
    rw [h1] at hmod_z
    exact_mod_cast hmod_z
  let r := (u * (p ^ s - c % p ^ s)) % p ^ s
  refine ⟨r, Nat.mod_lt _ hpos, ?_⟩
  intro j
  have h4r : (4 * r + c) % p ^ s = 0 := by
    have h1 : (4 * r) % p ^ s = (4 * u * (p ^ s - c % p ^ s)) % p ^ s := by
      dsimp [r]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc]
    have h2 : (4 * u * (p ^ s - c % p ^ s)) % p ^ s = (p ^ s - c % p ^ s) % p ^ s := by
      rw [Nat.mul_mod, hu, one_mul, Nat.mod_mod]
    have hle : c % p ^ s < p ^ s := Nat.mod_lt c hpos
    rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
    have h3 : ((p ^ s - c % p ^ s) + c % p ^ s) % p ^ s = 0 := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt hle), Nat.mod_self]
    rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h3
  constructor
  · intro hd
    have hmod : (4 * j + c) % p ^ s = 0 := Nat.mod_eq_zero_of_dvd hd
    have hcong : 4 * j ≡ 4 * r [MOD p ^ s] := by
      change (4 * j) % p ^ s = (4 * r) % p ^ s
      have hj : ((4 * j) % p ^ s + c % p ^ s) % p ^ s = 0 := by rwa [← Nat.add_mod]
      have hr' : ((4 * r) % p ^ s + c % p ^ s) % p ^ s = 0 := by rwa [← Nat.add_mod]
      have h1 : (4 * j) % p ^ s < p ^ s := Nat.mod_lt _ hpos
      have h2 : (4 * r) % p ^ s < p ^ s := Nat.mod_lt _ hpos
      have h3 : c % p ^ s < p ^ s := Nat.mod_lt _ hpos
      by_cases hc0 : c % p ^ s = 0
      · rw [hc0, add_zero, Nat.mod_eq_of_lt h1] at hj
        rw [hc0, add_zero, Nat.mod_eq_of_lt h2] at hr'
        omega
      · have hj2 : (4 * j) % p ^ s + c % p ^ s = p ^ s := by
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hj
          have hlt : p ^ s * t < p ^ s * 2 := by linarith
          have ht2 : t < 2 := Nat.lt_of_mul_lt_mul_left hlt
          have htne0 : t ≠ 0 := by intro h0; subst h0; simp at ht; omega
          have ht1 : t = 1 := by omega
          rw [ht, ht1, mul_one]
        have hr2 : (4 * r) % p ^ s + c % p ^ s = p ^ s := by
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hr'
          have hlt : p ^ s * t < p ^ s * 2 := by linarith
          have ht2 : t < 2 := Nat.lt_of_mul_lt_mul_left hlt
          have htne0 : t ≠ 0 := by intro h0; subst h0; simp at ht; omega
          have ht1 : t = 1 := by omega
          rw [ht, ht1, mul_one]
        omega
    have hcancel := Nat.ModEq.cancel_left_of_coprime hcop.symm hcong
    change j % p ^ s = r % p ^ s at hcancel
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hpos)] at hcancel
  · intro hj
    have hr_lt : r < p ^ s := Nat.mod_lt _ hpos
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hj, ← Nat.mod_eq_of_lt hr_lt,
      ← Nat.mul_mod, ← Nat.add_mod]
    exact h4r

private lemma padicValNat_linear_prod_ge {p c : ℕ} (k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hc : 0 < c)
    (B : ℕ) (r : ℕ → ℕ) (hr_lt : ∀ s ∈ Finset.Ico 1 B, r s < p ^ s)
    (hr_dvd : ∀ s ∈ Finset.Ico 1 B, p ^ s ∣ 4 * r s + c) :
    padicValNat p k.factorial +
      ∑ s ∈ Finset.Ico 1 B, (if r s < k % p ^ s then 1 else 0) ≤
    padicValNat p (∏ j ∈ Finset.range k, (4 * j + c)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let b := max B (max (Nat.log p (4 * k + c) + 1) (Nat.log p k + 1))
  have hbB : B ≤ b := le_max_left _ _
  have hbk : Nat.log p k < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hbc : ∀ j ∈ Finset.range k, 4 * j + c < p ^ b := by
    intro j hj
    have hjlt : 4 * j + c ≤ 4 * k + c := by rw [Finset.mem_range] at hj; omega
    have hlt := Nat.lt_pow_succ_log_self hp.one_lt (4 * k + c)
    exact lt_of_le_of_lt hjlt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right hp.pos
      (le_trans (le_max_left _ _) (le_max_right _ _))))
  rw [padicValNat_factorial hbk]
  have hprod_ne : ∀ j ∈ Finset.range k, 4 * j + c ≠ 0 := fun j _ => by omega
  rw [padicValNat_finset_prod hp _ _ hprod_ne]
  have hrew : ∑ j ∈ Finset.range k, padicValNat p (4 * j + c) =
      ∑ s ∈ Finset.Ico 1 b, ((Finset.range k).filter (fun j => p ^ s ∣ 4 * j + c)).card := by
    calc ∑ j ∈ Finset.range k, padicValNat p (4 * j + c)
        = ∑ j ∈ Finset.range k, ∑ s ∈ Finset.Ico 1 b, if p ^ s ∣ 4 * j + c then 1 else 0 := by
          refine Finset.sum_congr rfl fun j hj => padicValNat_eq_sum_dvd hp (hprod_ne j hj) (hbc j hj)
      _ = ∑ s ∈ Finset.Ico 1 b, ∑ j ∈ Finset.range k, if p ^ s ∣ 4 * j + c then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ s ∈ Finset.Ico 1 b, ((Finset.range k).filter (fun j => p ^ s ∣ 4 * j + c)).card := by
          refine Finset.sum_congr rfl fun s _ => by rw [Finset.sum_boole]; simp
  rw [hrew]
  have hsub : Finset.Ico 1 B ⊆ Finset.Ico 1 b := Finset.Ico_subset_Ico_right hbB
  have hsum_le : ∑ s ∈ Finset.Ico 1 B, (if r s < k % p ^ s then 1 else 0) =
      ∑ s ∈ Finset.Ico 1 b, if s < B ∧ r s < k % p ^ s then 1 else 0 := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_Ico] at hs; simp [hs.2]
    · intro s hs hnot
      rw [Finset.mem_Ico] at hs hnot
      have : ¬ s < B := fun h => hnot ⟨hs.1, h⟩
      simp [this]
  rw [hsum_le, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s hs => ?_
  obtain ⟨r0, hr0_lt, hr0_iff⟩ := exists_unique_mod_linear (p := p) (s := s) (c := c) hp hp2
  have hcard : ((Finset.range k).filter (fun j => p ^ s ∣ 4 * j + c)).card =
      (k + p ^ s - 1 - r0) / p ^ s := by
    rw [show (Finset.range k).filter (fun j => p ^ s ∣ 4 * j + c) =
        (Finset.range k).filter (fun j => j % p ^ s = r0) by
      ext j; simp [hr0_iff]]
    exact card_filter_mod_eq k (p ^ s) r0 (pow_pos hp.pos s) hr0_lt
  rw [hcard]
  have hM : 0 < p ^ s := pow_pos hp.pos s
  have hbase : k / p ^ s ≤ (k + p ^ s - 1 - r0) / p ^ s :=
    Nat.div_le_div_right (by omega)
  split_ifs with hcond
  · have hsB : s ∈ Finset.Ico 1 B := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1, hcond.1⟩
    have hr0_eq : r0 = r s := by
      have := (hr0_iff (r s)).mp (hr_dvd s hsB)
      rw [Nat.mod_eq_of_lt (hr_lt s hsB)] at this
      exact this.symm
    rw [hr0_eq]
    have hge : p ^ s * (k / p ^ s + 1) ≤ k + p ^ s - 1 - r s := by
      have hdm := Nat.div_add_mod k (p ^ s)
      have hgt := hcond.2
      have hle : r s + 1 ≤ k % p ^ s := hgt
      have h1 : p ^ s * (k / p ^ s + 1) + r s + 1 = p ^ s * (k / p ^ s) + p ^ s + (r s + 1) := by ring
      omega
    exact (Nat.le_div_iff_mul_le hM).mpr (by rw [mul_comm]; exact hge)
  · omega

private lemma eCoeff_pdiv_base {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    PDiv p 0 (eCoeff k) := by
  have hval := padicValNat_linear_prod_ge (c := 1) k hp hp2 (by omega) 1 (fun _ => 0)
    (by simp) (by simp)
  simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at hval
  have hrat : PDiv p 0 (((∏ j ∈ Finset.range k, (4 * j + 1) : ℕ) : ℚ) / (k.factorial : ℚ)) := by
    exact PDiv.of_nat_ratio hp (Nat.factorial_ne_zero k) (by simpa using hval)
  have h4 : (4 ^ k).Coprime p := by
    have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
    have h4p : Nat.Coprime 4 p := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact this.pow_left 2
    exact h4p.pow_left k
  have hquot : PDiv p 0 ((∏ j ∈ Finset.range k, ((4 * j + 1 : ℕ) : ℚ)) / ((4 : ℚ) ^ k * (k.factorial : ℚ))) := by
    have : (∏ j ∈ Finset.range k, ((4 * j + 1 : ℕ) : ℚ)) / ((4 : ℚ) ^ k * (k.factorial : ℚ)) =
        (((∏ j ∈ Finset.range k, (4 * j + 1) : ℕ) : ℚ) / (k.factorial : ℚ)) / ((4 ^ k : ℕ) : ℚ) := by
      push_cast; ring
    rw [this]; exact hrat.div_nat_coprime h4
  have hsq : PDiv p 0 (((∏ j ∈ Finset.range k, ((4 * j + 1 : ℕ) : ℚ)) / ((4 : ℚ) ^ k * (k.factorial : ℚ))) ^ 2) := by
    simpa using hquot.pow 2
  simpa [eCoeff] using (PDiv.natCast p (4 * k + 1)).mul hsq

private lemma eCoeff_pdiv_levels {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k B : ℕ)
    (r : ℕ → ℕ) (hr_lt : ∀ s ∈ Finset.Ico 1 B, r s < p ^ s)
    (hr_dvd : ∀ s ∈ Finset.Ico 1 B, p ^ s ∣ 4 * r s + 1) :
    PDiv p (∑ s ∈ Finset.Ico 1 B,
        (if r s < k % p ^ s then 2 else if k % p ^ s = r s then 1 else 0))
      (eCoeff k) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hprod_val := padicValNat_linear_prod_ge (c := 1) k hp hp2 (by omega) B r hr_lt hr_dvd
  let A := ∑ s ∈ Finset.Ico 1 B, if r s < k % p ^ s then 1 else 0
  let C := ∑ s ∈ Finset.Ico 1 B, if k % p ^ s = r s then 1 else 0
  have hC_val : C ≤ padicValNat p (4 * k + 1) := by
    let b := max B (Nat.log p (4 * k + 1) + 1)
    have hlt : 4 * k + 1 < p ^ b := by
      have := Nat.lt_pow_succ_log_self hp.one_lt (4 * k + 1)
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right hp.pos (le_max_right _ _))
    rw [padicValNat_eq_sum_dvd hp (by omega) hlt]
    have hsub : Finset.Ico 1 B ⊆ Finset.Ico 1 b := Finset.Ico_subset_Ico_right (le_max_left _ _)
    calc C ≤ ∑ s ∈ Finset.Ico 1 B, if p ^ s ∣ 4 * k + 1 then 1 else 0 := by
          refine Finset.sum_le_sum fun s hs => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            have hd : p ^ s ∣ 4 * k + 1 := by
              rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, h1,
                ← Nat.mod_eq_of_lt (hr_lt s hs), ← Nat.mul_mod, ← Nat.add_mod]
              exact Nat.mod_eq_zero_of_dvd (hr_dvd s hs)
            exact h2 hd
          · exact Nat.zero_le _
          · exact le_rfl
      _ ≤ ∑ s ∈ Finset.Ico 1 b, if p ^ s ∣ 4 * k + 1 then 1 else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hsum_eq : ∑ s ∈ Finset.Ico 1 B,
      (if r s < k % p ^ s then 2 else if k % p ^ s = r s then 1 else 0) = C + (A + A) := by
    dsimp [A, C]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> omega
  rw [hsum_eq]
  have hrat : PDiv p A (((∏ j ∈ Finset.range k, (4 * j + 1) : ℕ) : ℚ) / (k.factorial : ℚ)) := by
    exact PDiv.of_nat_ratio hp (Nat.factorial_ne_zero k) (by omega)
  have h4 : (4 ^ k).Coprime p := by
    have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
    have h4p : Nat.Coprime 4 p := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact this.pow_left 2
    exact h4p.pow_left k
  have hquot : PDiv p A ((∏ j ∈ Finset.range k, ((4 * j + 1 : ℕ) : ℚ)) / ((4 : ℚ) ^ k * (k.factorial : ℚ))) := by
    have : (∏ j ∈ Finset.range k, ((4 * j + 1 : ℕ) : ℚ)) / ((4 : ℚ) ^ k * (k.factorial : ℚ)) =
        (((∏ j ∈ Finset.range k, (4 * j + 1) : ℕ) : ℚ) / (k.factorial : ℚ)) / ((4 ^ k : ℕ) : ℚ) := by
      push_cast; ring
    rw [this]; exact hrat.div_nat_coprime h4
  have hsq : PDiv p (A + A) (((∏ j ∈ Finset.range k, ((4 * j + 1 : ℕ) : ℚ)) / ((4 : ℚ) ^ k * (k.factorial : ℚ))) ^ 2) := by
    simpa [two_mul] using hquot.pow 2
  have h4k1 : PDiv p C ((4 * k + 1 : ℕ) : ℚ) := PDiv.of_nat_pow_val hp (by omega) hC_val
  simpa [eCoeff] using h4k1.mul hsq

private lemma pair_level_ge_two {M i j : ℕ} (hM1 : M % 4 = 1) (hMgt : 1 < M)
    (hij : (i + j) % M = (M - 1) / 2 ∨ (i + j) % M = M - 1) :
    2 ≤ (if (M - 1) / 4 < i % M then 2 else if i % M = (M - 1) / 4 then 1 else 0) +
        (if (M - 1) / 4 < j % M then 2 else if j % M = (M - 1) / 4 then 1 else 0) := by
  have hi := Nat.mod_lt i (by omega : 0 < M)
  have hj := Nat.mod_lt j (by omega : 0 < M)
  have hsum : (i % M + j % M) % M = (i + j) % M := (Nat.add_mod i j M).symm
  have hcase : i % M + j % M = (i + j) % M ∨ i % M + j % M = M + (i + j) % M := by
    by_cases hlt : i % M + j % M < M
    · left; rw [← hsum, Nat.mod_eq_of_lt hlt]
    · right
      have hsub : i % M + j % M - M < M := by omega
      have hmod : (i % M + j % M) % M = i % M + j % M - M := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
      omega
  rcases hij with h | h <;> rcases hcase with hc | hc <;> (rw [h] at hc; split_ifs <;> omega)

private lemma g_sum_pdiv {p : ℕ} (n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (B : ℕ)
    (S : Finset ℕ) (hS : S ⊆ Finset.Ico 1 B)
    (hS_mod : ∀ s ∈ S, p ^ s % 4 = 1)
    (hS_n : ∀ s ∈ S, n % p ^ s = (p ^ s - 1) / 2 ∨ n % p ^ s = p ^ s - 1) :
    PDiv p (2 * S.card) (∑ r ∈ Finset.range (n + 1), hNegHalf r) := by
  rw [clausen_euler_T n]
  refine PDiv.sum hp _ _ fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  let r : ℕ → ℕ := fun s => if p ^ s % 4 = 1 then (p ^ s - 1) / 4 else (3 * p ^ s - 1) / 4
  have hr_lt : ∀ s ∈ Finset.Ico 1 B, r s < p ^ s := by
    intro s hs
    have hps : 1 < p ^ s := Nat.one_lt_pow (by rw [Finset.mem_Ico] at hs; omega) hp.one_lt
    dsimp [r]; split_ifs <;> omega
  have hr_dvd : ∀ s ∈ Finset.Ico 1 B, p ^ s ∣ 4 * r s + 1 := by
    intro s hs
    have hodd : p ^ s % 2 = 1 := by
      have : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      rw [Nat.pow_mod, this, one_pow, Nat.one_mod]
    dsimp [r]
    split_ifs with h1
    · exact ⟨1, by omega⟩
    · have : p ^ s % 4 = 3 := by omega
      exact ⟨3, by omega⟩
  have h1 := eCoeff_pdiv_levels hp hp2 i B r hr_lt hr_dvd
  have h2 := eCoeff_pdiv_levels hp hp2 (n - i) B r hr_lt hr_dvd
  have hmul := h1.mul h2
  refine hmul.mono ?_
  rw [← Finset.sum_add_distrib]
  calc 2 * S.card = ∑ _s ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ s ∈ S,
          ((if r s < i % p ^ s then 2 else if i % p ^ s = r s then 1 else 0) +
           (if r s < (n - i) % p ^ s then 2 else if (n - i) % p ^ s = r s then 1 else 0)) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hps1 : p ^ s % 4 = 1 := hS_mod s hs
        have hpsgt : 1 < p ^ s :=
          Nat.one_lt_pow (by have := hS hs; rw [Finset.mem_Ico] at this; omega) hp.one_lt
        have hrs : r s = (p ^ s - 1) / 4 := if_pos hps1
        rw [hrs]
        apply pair_level_ge_two hps1 hpsgt
        rw [Nat.add_sub_of_le hin]
        exact hS_n s hs
    _ ≤ ∑ s ∈ Finset.Ico 1 B,
          ((if r s < i % p ^ s then 2 else if i % p ^ s = r s then 1 else 0) +
           (if r s < (n - i) % p ^ s then 2 else if (n - i) % p ^ s = r s then 1 else 0)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)

private lemma g_p1_pdiv2 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    PDiv p 2 (∑ r ∈ Finset.range ((p - 1) / 2 + 1), hNegHalf r) := by
  have hp2 : p ≠ 2 := by omega
  have h := g_sum_pdiv ((p - 1) / 2) hp hp2 2 {1} (by decide)
    (fun s hs => by simp at hs; subst hs; simpa using hp4)
    (fun s hs => by
      simp at hs; subst hs; left
      rw [pow_one, Nat.mod_eq_of_lt (by omega)])
  simpa using h

private lemma g_p2_pdiv2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    PDiv p 2 (∑ r ∈ Finset.range ((p ^ 2 - 1) / 2 + 1), hNegHalf r) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp2_mod4 : p ^ 2 % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> rw [Nat.pow_mod, h]
  have h := g_sum_pdiv ((p ^ 2 - 1) / 2) hp hp2 3 {2} (by decide)
    (fun s hs => by simp at hs; subst hs; exact hp2_mod4)
    (fun s hs => by
      simp at hs; subst hs; left
      have hgt : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.one_lt
      rw [Nat.mod_eq_of_lt (by omega)])
  simpa using h

private lemma g_p3_pdiv3 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    PDiv p 3 (∑ r ∈ Finset.range ((p ^ 3 - 1) / 2 + 1), hNegHalf r) := by
  have hp2 : p ≠ 2 := by omega
  have hp2_mod4 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp4]
  have hodd : p % 2 = 1 := by omega
  have hodd2 : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
  have hodd3 : p ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hodd]
  have h := g_sum_pdiv ((p ^ 3 - 1) / 2) hp hp2 3 {1, 2} (by decide)
    (fun s hs => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · simpa using hp4
      · exact hp2_mod4)
    (fun s hs => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · left; rw [pow_one]
        have h1 : (p ^ 3 - 1) / 2 = p * ((p ^ 2 - 1) / 2) + (p - 1) / 2 := by
          have h2 : 2 * (p * ((p ^ 2 - 1) / 2) + (p - 1) / 2) + 1 = p ^ 3 := by
            have ha : 2 * ((p ^ 2 - 1) / 2) + 1 = p ^ 2 := by omega
            have hb : 2 * ((p - 1) / 2) + 1 = p := by omega
            calc 2 * (p * ((p ^ 2 - 1) / 2) + (p - 1) / 2) + 1
                = p * (2 * ((p ^ 2 - 1) / 2)) + (2 * ((p - 1) / 2) + 1) := by ring
              _ = p * (p ^ 2 - 1) + p := by rw [hb, show 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 by omega]
              _ = p ^ 3 := by
                  have hge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
                  zify [hge]; ring
          omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · left
        have h1 : (p ^ 3 - 1) / 2 = p ^ 2 * ((p - 1) / 2) + (p ^ 2 - 1) / 2 := by
          have h2 : 2 * (p ^ 2 * ((p - 1) / 2) + (p ^ 2 - 1) / 2) + 1 = p ^ 3 := by
            have ha : 2 * ((p ^ 2 - 1) / 2) + 1 = p ^ 2 := by omega
            have hb : 2 * ((p - 1) / 2) + 1 = p := by omega
            calc 2 * (p ^ 2 * ((p - 1) / 2) + (p ^ 2 - 1) / 2) + 1
                = p ^ 2 * (2 * ((p - 1) / 2)) + (2 * ((p ^ 2 - 1) / 2) + 1) := by ring
              _ = p ^ 2 * (p - 1) + p ^ 2 := by rw [ha, show 2 * ((p - 1) / 2) = p - 1 by omega]
              _ = p ^ 3 := by
                  have hge : 1 ≤ p := hp.pos
                  zify [hge]; ring
          omega
        have hgt : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.one_lt
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
  exact h.mono (by decide)

private lemma g_p3_mod3_pdiv2 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    PDiv p 2 (∑ r ∈ Finset.range ((p ^ 3 - 1) / 2 + 1), hNegHalf r) := by
  have hp2 : p ≠ 2 := by omega
  have hp2_mod4 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp4]
  have hodd : p % 2 = 1 := by omega
  have hodd2 : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
  have hodd3 : p ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hodd]
  have h := g_sum_pdiv ((p ^ 3 - 1) / 2) hp hp2 3 {2} (by decide)
    (fun s hs => by simp at hs; subst hs; exact hp2_mod4)
    (fun s hs => by
      simp at hs; subst hs; left
      have h1 : (p ^ 3 - 1) / 2 = p ^ 2 * ((p - 1) / 2) + (p ^ 2 - 1) / 2 := by
        have h2 : 2 * (p ^ 2 * ((p - 1) / 2) + (p ^ 2 - 1) / 2) + 1 = p ^ 3 := by
          have ha : 2 * ((p ^ 2 - 1) / 2) + 1 = p ^ 2 := by omega
          have hb : 2 * ((p - 1) / 2) + 1 = p := by omega
          calc 2 * (p ^ 2 * ((p - 1) / 2) + (p ^ 2 - 1) / 2) + 1
              = p ^ 2 * (2 * ((p - 1) / 2)) + (2 * ((p ^ 2 - 1) / 2) + 1) := by ring
            _ = p ^ 2 * (p - 1) + p ^ 2 := by rw [ha, show 2 * ((p - 1) / 2) = p - 1 by omega]
            _ = p ^ 3 := by
                have hge : 1 ≤ p := hp.pos
                zify [hge]; ring
        omega
      have hgt : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.one_lt
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
  simpa using h

private lemma g_block_pdiv2 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (q : ℕ) :
    PDiv p 2 (∑ r ∈ Finset.range ((p - 1) / 2 + 1), hNegHalf (q * p + r)) := by
  have hp2 : p ≠ 2 := by omega
  have h1 : PDiv p 2 (∑ k ∈ Finset.range (q * p + (p - 1) / 2 + 1), hNegHalf k) := by
    have := g_sum_pdiv (q * p + (p - 1) / 2) hp hp2 2 {1} (by decide)
      (fun s hs => by simp at hs; subst hs; simpa using hp4)
      (fun s hs => by
        simp at hs; subst hs; left
        rw [pow_one, mul_comm q p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
    simpa using this
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using h1
  · have h2 : PDiv p 2 (∑ k ∈ Finset.range (q * p - 1 + 1), hNegHalf k) := by
      have := g_sum_pdiv (q * p - 1) hp hp2 2 {1} (by decide)
        (fun s hs => by simp at hs; subst hs; simpa using hp4)
        (fun s hs => by
          simp at hs; subst hs; right
          rw [pow_one]
          have hrew : q * p - 1 = p * (q - 1) + (p - 1) := by
            have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
            have hmul : q * p = p * (q - 1) + p := by
              rw [mul_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
            omega
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
      simpa using this
    have hsplit : ∑ k ∈ Finset.range (q * p + (p - 1) / 2 + 1), hNegHalf k =
        (∑ k ∈ Finset.range (q * p), hNegHalf k) +
        ∑ r ∈ Finset.range ((p - 1) / 2 + 1), hNegHalf (q * p + r) := by
      rw [show q * p + (p - 1) / 2 + 1 = q * p + ((p - 1) / 2 + 1) by omega,
        Finset.sum_range_add]
    have hqp : q * p - 1 + 1 = q * p := Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hq) hp.pos)
    rw [hqp] at h2
    have hsub : ∑ r ∈ Finset.range ((p - 1) / 2 + 1), hNegHalf (q * p + r) =
        (∑ k ∈ Finset.range (q * p + (p - 1) / 2 + 1), hNegHalf k) -
        ∑ k ∈ Finset.range (q * p), hNegHalf k := by linarith
    rw [hsub]
    exact h1.sub hp h2

/-! Section 6: `S_0 ≡ 0 (mod p)` and `S_h ≡ 0 (mod p)` for `p ≡ 3 (mod 4), p ≥ 5` -/

private lemma dCoeff_dDeriv_pdiv {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (k : ℕ)
    (hk : k ≤ (p - 1) / 2) :
    PDiv p 0 (dCoeff k) ∧ PDiv p 0 (dDeriv k) ∧
    ((p - 3) / 4 < k → PDiv p 2 (dCoeff k) ∧ PDiv p 1 (dDeriv k)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have h4 : (4 ^ k).Coprime p := by
    have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
    have h4p : Nat.Coprime 4 p := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact this.pow_left 2
    exact h4p.pow_left k
  have hfk_cop : k.factorial.Coprime p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := hp.dvd_factorial.mp hd; omega)
  have hd0 : PDiv p 0 (dCoeff k) := by
    have hnum : PDiv p 0 ((∏ j ∈ Finset.range k, ((4 * j + 3 : ℕ) : ℚ)) ^ 2) :=
      (PDiv.prod _ _ (fun j _ => PDiv.natCast p (4 * j + 3))).pow 2
    have hden : (4 ^ k * k.factorial).Coprime p := h4.mul_left hfk_cop
    have hrew : dCoeff k = ((∏ j ∈ Finset.range k, ((4 * j + 3 : ℕ) : ℚ)) ^ 2) /
        (((4 ^ k * k.factorial) ^ 2 : ℕ) : ℚ) := by
      unfold dCoeff; push_cast; ring
    rw [hrew]; exact hnum.div_nat_coprime (hden.pow_left 2)
  have hbig : (p - 3) / 4 < k → PDiv p 2 (dCoeff k) := by
    intro hgt
    have hr_mem : (p - 3) / 4 ∈ Finset.range k := Finset.mem_range.mpr hgt
    have hmul : PDiv p 1 (∏ j ∈ Finset.range k, ((4 * j + 3 : ℕ) : ℚ)) := by
      rw [← Finset.mul_prod_erase _ _ hr_mem]
      have hp_eq : ((4 * ((p - 3) / 4) + 3 : ℕ) : ℚ) = (p : ℚ) := by
        have : 4 * ((p - 3) / 4) + 3 = p := by omega
        exact_mod_cast this
      rw [hp_eq]
      have h1 : PDiv p 1 (p : ℚ) := PDiv.of_nat_pow_dvd (k := 1) (by simp)
      have h2 : PDiv p 0 (∏ j ∈ (Finset.range k).erase ((p - 3) / 4), ((4 * j + 3 : ℕ) : ℚ)) :=
        PDiv.prod _ _ (fun j _ => PDiv.natCast p (4 * j + 3))
      simpa using h1.mul h2
    have hden : (4 ^ k * k.factorial).Coprime p := h4.mul_left hfk_cop
    have hrew : dCoeff k = ((∏ j ∈ Finset.range k, ((4 * j + 3 : ℕ) : ℚ)) ^ 2) /
        (((4 ^ k * k.factorial) ^ 2 : ℕ) : ℚ) := by
      unfold dCoeff; push_cast; ring
    rw [hrew]
    have hmul2 : PDiv p 2 ((∏ j ∈ Finset.range k, ((4 * j + 3 : ℕ) : ℚ)) ^ 2) := by
      simpa using hmul.pow 2
    exact hmul2.div_nat_coprime (hden.pow_left 2)
  have hterm : ∀ j ∈ Finset.range k,
      PDiv p 0 (dCoeff k * (4 / ((4 * j + 3 : ℕ) : ℚ) - 1 / ((j + 1 : ℕ) : ℚ))) ∧
      ((p - 3) / 4 < k →
        PDiv p 1 (dCoeff k * (4 / ((4 * j + 3 : ℕ) : ℚ) - 1 / ((j + 1 : ℕ) : ℚ)))) := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    have hj1_cop : (j + 1).Coprime p := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
    have h2 : ∀ m, PDiv p m (dCoeff k) → PDiv p m (dCoeff k * (1 / ((j + 1 : ℕ) : ℚ))) := by
      intro m hm
      rw [mul_one_div]; exact hm.div_nat_coprime hj1_cop
    by_cases hjeq : j = (p - 3) / 4
    · subst hjeq
      have hgt : (p - 3) / 4 < k := hjlt
      have hp_eq : ((4 * ((p - 3) / 4) + 3 : ℕ) : ℚ) = (p : ℚ) := by
        have : 4 * ((p - 3) / 4) + 3 = p := by omega
        exact_mod_cast this
      have hdivp : PDiv p 1 (dCoeff k * (4 / ((4 * ((p - 3) / 4) + 3 : ℕ) : ℚ))) := by
        rcases hbig hgt with ⟨a, b, hb, heq⟩
        rw [hp_eq, heq]
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        refine ⟨4 * a, b, hb, ?_⟩
        push_cast; field_simp [hp0]
      have h1_res := hdivp.sub hp ((h2 2 (hbig hgt)).mono (by omega))
      have hrew : dCoeff k * (4 / ((4 * ((p - 3) / 4) + 3 : ℕ) : ℚ) - 1 / (((p - 3) / 4 + 1 : ℕ) : ℚ)) =
          dCoeff k * (4 / ((4 * ((p - 3) / 4) + 3 : ℕ) : ℚ)) -
          dCoeff k * (1 / (((p - 3) / 4 + 1 : ℕ) : ℚ)) := by ring
      rw [hrew]
      exact ⟨h1_res.mono (by omega), fun _ => h1_res⟩
    · have hj4_cop : (4 * j + 3).Coprime p := by
        rw [Nat.coprime_comm]
        refine hp.coprime_iff_not_dvd.mpr ?_
        intro hd
        rcases hd with ⟨t, ht⟩
        have hlt3p : 4 * j + 3 < 3 * p := by omega
        have htlt : t < 3 := by
          have : p * t < p * 3 := by linarith
          exact Nat.lt_of_mul_lt_mul_left this
        have htne0 : t ≠ 0 := by
          intro h0; subst h0; simp at ht
        have htne2 : t ≠ 2 := by
          intro h2; subst h2; omega
        have ht1 : t = 1 := by omega
        subst ht1; omega
      have h1 : ∀ m, PDiv p m (dCoeff k) → PDiv p m (dCoeff k * (4 / ((4 * j + 3 : ℕ) : ℚ))) := by
        intro m hm
        have : dCoeff k * (4 / ((4 * j + 3 : ℕ) : ℚ)) = (dCoeff k * (4 : ℕ)) / ((4 * j + 3 : ℕ) : ℚ) := by
          push_cast; ring
        rw [this]
        have hm4 : PDiv p m (dCoeff k * ((4 : ℕ) : ℚ)) := by simpa using hm.mul (PDiv.natCast p 4)
        exact hm4.div_nat_coprime hj4_cop
      have hrew : dCoeff k * (4 / ((4 * j + 3 : ℕ) : ℚ) - 1 / ((j + 1 : ℕ) : ℚ)) =
          dCoeff k * (4 / ((4 * j + 3 : ℕ) : ℚ)) - dCoeff k * (1 / ((j + 1 : ℕ) : ℚ)) := by ring
      rw [hrew]
      exact ⟨(h1 0 hd0).sub hp (h2 0 hd0),
        fun hgt => ((h1 2 (hbig hgt)).sub hp (h2 2 (hbig hgt))).mono (by omega)⟩
  refine ⟨hd0, ?_, fun hgt => ⟨hbig hgt, ?_⟩⟩
  · unfold dDeriv; rw [Finset.mul_sum]
    exact PDiv.sum hp _ _ (fun j hj => (hterm j hj).1)
  · unfold dDeriv; rw [Finset.mul_sum]
    exact PDiv.sum hp _ _ (fun j hj => (hterm j hj).2 hgt)

private lemma S0_and_diff_pdiv {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    PDiv p 2 (∑ r ∈ Finset.range ((p - 1) / 2 + 1), c3 r) ∧
    PDiv p 1 (3 * ∑ r ∈ Finset.range ((p - 1) / 2 + 1), c3 r * (2 * hOdd r - hHarm r)) := by
  obtain ⟨hS0, hSd⟩ := clausen_euler_S0_and_deriv ((p - 1) / 2)
  rw [hS0, hSd]
  constructor
  · refine PDiv.sum hp _ _ fun i hi => ?_
    have hin : i ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := dCoeff_dDeriv_pdiv hp hp4 i hin
    have h2 := dCoeff_dDeriv_pdiv hp hp4 ((p - 1) / 2 - i) (by omega)
    by_cases h : (p - 3) / 4 < i
    · simpa using (h1.2.2 h).1.mul h2.1
    · have h' : (p - 3) / 4 < (p - 1) / 2 - i := by omega
      simpa using h1.1.mul (h2.2.2 h').1
  · refine PDiv.sum hp _ _ fun i hi => ?_
    have hin : i ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := dCoeff_dDeriv_pdiv hp hp4 i hin
    have h2 := dCoeff_dDeriv_pdiv hp hp4 ((p - 1) / 2 - i) (by omega)
    by_cases h : (p - 3) / 4 < i
    · have ha : PDiv p 1 (dCoeff i * dDeriv ((p - 1) / 2 - i)) :=
        ((h1.2.2 h).1.mul h2.2.1).mono (by omega)
      have hb : PDiv p 1 (dDeriv i * dCoeff ((p - 1) / 2 - i)) :=
        by simpa using (h1.2.2 h).2.mul h2.1
      exact ha.add hp hb
    · have h' : (p - 3) / 4 < (p - 1) / 2 - i := by omega
      have ha : PDiv p 1 (dCoeff i * dDeriv ((p - 1) / 2 - i)) :=
        by simpa using h1.1.mul (h2.2.2 h').2
      have hb : PDiv p 1 (dDeriv i * dCoeff ((p - 1) / 2 - i)) :=
        (h1.2.1.mul (h2.2.2 h').1).mono (by omega)
      exact ha.add hp hb

private lemma central_binom_pdiv_choose {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : k ≤ (p - 1) / 2) :
    PDiv p 1 ((-1 : ℚ) ^ k * (Nat.choose (2 * k) k : ℚ) / (4 : ℚ) ^ k -
      (Nat.choose ((p - 1) / 2) k : ℚ)) := by
  set m := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by
    have : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2; omega
  have hfk_cop : k.factorial.Coprime p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := hp.dvd_factorial.mp hd; omega)
  have h2k_cop : (2 ^ k).Coprime p := by
    have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
    exact this.pow_left k
  -- Exact identity: (-1)^k * C(2k, k) / 4^k = (∏ j < k, (-(2j+1) : ℚ)) / (2^k * k!)
  have hLHS : ∀ k : ℕ, (-1 : ℚ) ^ k * (Nat.choose (2 * k) k : ℚ) / (4 : ℚ) ^ k =
      (∏ j ∈ Finset.range k, (-((2 * j + 1 : ℕ) : ℚ))) / ((2 : ℚ) ^ k * (k.factorial : ℚ)) := by
    intro k'
    induction k' with
    | zero => simp
    | succ k' ih =>
      rw [Finset.prod_range_succ, pow_succ, pow_succ, pow_succ, Nat.factorial_succ,
        choose_two_mul_succ]
      have hfk : (k'.factorial : ℚ) ≠ 0 := by positivity
      have hk1 : ((k' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h2k : (2 : ℚ) ^ k' ≠ 0 := by positivity
      have h4k : (4 : ℚ) ^ k' ≠ 0 := by positivity
      have hprev : (∏ j ∈ Finset.range k', (-((2 * j + 1 : ℕ) : ℚ))) =
          (-1 : ℚ) ^ k' * (Nat.choose (2 * k') k' : ℚ) / (4 : ℚ) ^ k' * ((2 : ℚ) ^ k' * (k'.factorial : ℚ)) := by
        rw [ih]; field_simp [h2k, hfk]
      rw [hprev]; push_cast; field_simp [hk1, hfk, h2k, h4k]; ring
  -- Exact identity: C(m, k) = (∏ j < k, (2*(m - j) : ℚ)) / (2^k * k!)
  have hRHS : (Nat.choose m k : ℚ) =
      (∏ j ∈ Finset.range k, ((2 * (m - j) : ℕ) : ℚ)) / ((2 : ℚ) ^ k * (k.factorial : ℚ)) := by
    have hprod : (∏ j ∈ Finset.range k, (m - j)) = Nat.descFactorial m k := by
      rw [Nat.descFactorial_eq_prod_range]
    have hch : Nat.choose m k * k.factorial = Nat.descFactorial m k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have h2prod : (∏ j ∈ Finset.range k, ((2 * (m - j) : ℕ) : ℚ)) =
        (2 : ℚ) ^ k * ((∏ j ∈ Finset.range k, (m - j) : ℕ) : ℚ) := by
      push_cast; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [h2prod, hprod, ← hch]
    have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
    have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
    push_cast; field_simp [h2k, hfk]
  rw [hLHS k, hRHS, ← sub_div]
  have hdiff : PDiv p 1 ((∏ j ∈ Finset.range k, (-((2 * j + 1 : ℕ) : ℚ))) -
      (∏ j ∈ Finset.range k, ((2 * (m - j) : ℕ) : ℚ))) := by
    refine PDiv.prod_sub_prod hp _ _ _ (fun j _ => (PDiv.natCast p _).neg)
      (fun j _ => PDiv.natCast p _) fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hsum : (2 * j + 1) + 2 * (m - j) = p := by omega
    have hrew : -((2 * j + 1 : ℕ) : ℚ) - ((2 * (m - j) : ℕ) : ℚ) = -((p : ℕ) : ℚ) := by
      have : ((2 * j + 1 : ℕ) : ℚ) + ((2 * (m - j) : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast hsum
      linarith
    rw [hrew]; exact (PDiv.of_nat_pow_dvd (k := 1) (by simp)).neg
  have hden : (2 ^ k * k.factorial).Coprime p := h2k_cop.mul_left hfk_cop
  have hcast : ((2 : ℚ) ^ k * (k.factorial : ℚ)) = ((2 ^ k * k.factorial : ℕ) : ℚ) := by push_cast; ring
  rw [hcast]
  exact hdiff.div_nat_coprime hden

private lemma c3_symm_pdiv {p k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (hk : k ≤ (p - 1) / 2) :
    PDiv p 1 (c3 ((p - 1) / 2 - k) + c3 k) := by
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 2
  have h1 := central_binom_pdiv_choose hp hp2 hk
  have h2 := central_binom_pdiv_choose hp hp2 (show m - k ≤ m by omega)
  rw [Nat.choose_symm hk] at h2
  have hdiff := h2.sub hp h1
  have hsub : ((-1 : ℚ) ^ (m - k) * (Nat.choose (2 * (m - k)) (m - k) : ℚ) / 4 ^ (m - k) -
      (Nat.choose m k : ℚ)) -
      ((-1 : ℚ) ^ k * (Nat.choose (2 * k) k : ℚ) / 4 ^ k - (Nat.choose m k : ℚ)) =
      (-1 : ℚ) ^ (m - k) * (Nat.choose (2 * (m - k)) (m - k) : ℚ) / 4 ^ (m - k) -
      (-1 : ℚ) ^ k * (Nat.choose (2 * k) k : ℚ) / 4 ^ k := by ring
  rw [hsub] at hdiff
  set u := (-1 : ℚ) ^ (m - k) * (Nat.choose (2 * (m - k)) (m - k) : ℚ) / 4 ^ (m - k)
  set v := (-1 : ℚ) ^ k * (Nat.choose (2 * k) k : ℚ) / 4 ^ k
  have hu0 : PDiv p 0 u := by
    have : u = (u - (Nat.choose m k : ℚ)) + (Nat.choose m k : ℚ) := by ring
    rw [this]; exact (h2.mono (by omega)).add hp (PDiv.natCast p _)
  have hv0 : PDiv p 0 v := by
    have : v = (v - (Nat.choose m k : ℚ)) + (Nat.choose m k : ℚ) := by ring
    rw [this]; exact (h1.mono (by omega)).add hp (PDiv.natCast p _)
  have hcube : PDiv p 1 (u ^ 3 - v ^ 3) := by
    have hfac : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
    rw [hfac]
    have hq0 : PDiv p 0 (u ^ 2 + u * v + v ^ 2) := by
      have ha : PDiv p 0 (u ^ 2) := by simpa using hu0.pow 2
      have hb : PDiv p 0 (u * v) := by simpa using hu0.mul hv0
      have hc : PDiv p 0 (v ^ 2) := by simpa using hv0.pow 2
      exact (ha.add hp hb).add hp hc
    simpa using hdiff.mul hq0
  have hneg1_cube : ∀ j : ℕ, ((-1 : ℚ) ^ j) ^ 3 = (-1 : ℚ) ^ j := by
    intro j
    rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht, ← two_mul, pow_mul]; norm_num
    · rw [ht, pow_add, pow_one, pow_mul]; norm_num
  have hu3 : u ^ 3 = (-1 : ℚ) ^ (m - k) * c3 (m - k) := by
    dsimp [u, c3]
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
    have h64 : ((4 : ℚ) ^ (m - k)) ^ 3 = (64 : ℚ) ^ (m - k) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [show (-1 : ℚ) ^ ((m - k) * 3) = ((-1 : ℚ) ^ (m - k)) ^ 3 by rw [pow_mul],
      show (4 : ℚ) ^ ((m - k) * 3) = ((4 : ℚ) ^ (m - k)) ^ 3 by rw [pow_mul], hneg1_cube, h64]
    ring
  have hv3 : v ^ 3 = (-1 : ℚ) ^ k * c3 k := by
    dsimp [v, c3]
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
    have h64 : ((4 : ℚ) ^ k) ^ 3 = (64 : ℚ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [show (-1 : ℚ) ^ (k * 3) = ((-1 : ℚ) ^ k) ^ 3 by rw [pow_mul],
      show (4 : ℚ) ^ (k * 3) = ((4 : ℚ) ^ k) ^ 3 by rw [pow_mul], hneg1_cube, h64]
    ring
  rw [hu3, hv3] at hcube
  have hm_odd : Odd m := ⟨(p - 3) / 4, by omega⟩
  have hsgn_eq : (-1 : ℚ) ^ (m - k) = -(-1 : ℚ) ^ k := by
    rcases hm_odd with ⟨t, ht⟩
    rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hmk : m - k = 2 * (t - s) + 1 := by omega
      rw [hmk, hs, ← two_mul, pow_succ, pow_mul, pow_mul]; norm_num
    · have hmk : m - k = 2 * (t - s) := by omega
      rw [hmk, hs, pow_succ, pow_mul, pow_mul]; norm_num
  rw [hsgn_eq] at hcube
  have hmul : PDiv p 1 ((-1 : ℚ) ^ k * ((-(-1 : ℚ) ^ k) * c3 (m - k) - (-1 : ℚ) ^ k * c3 k)) := by
    have h10 : PDiv p 0 ((-1 : ℚ) ^ k) := (PDiv.intCast p (-1)).pow k |> fun h => by simpa using h
    simpa using h10.mul hcube
  have hsimp : (-1 : ℚ) ^ k * ((-(-1 : ℚ) ^ k) * c3 (m - k) - (-1 : ℚ) ^ k * c3 k) =
      -(c3 (m - k) + c3 k) := by
    have : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination -(c3 (m - k) + c3 k) * this
  rw [hsimp] at hmul
  simpa using hmul.neg

private lemma hOdd_symm_pdiv {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≤ (p - 1) / 2) :
    PDiv p 1 (hOdd ((p - 1) / 2 - k) - hOdd ((p - 1) / 2) - (1 / 2 : ℚ) * hHarm k) := by
  set m := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by
    have : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2; omega
  have hsplit : hOdd m = hOdd (m - k) +
      ∑ i ∈ Finset.range k, (1 : ℚ) / ((2 * (m - 1 - i) + 1 : ℕ) : ℚ) := by
    unfold hOdd
    have hadd : m = (m - k) + k := by omega
    conv_lhs => rw [hadd, Finset.sum_range_add]
    congr 1
    refine Finset.sum_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨k - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_range] at hj
      congr 2; omega
  have hrew : hOdd (m - k) - hOdd m - (1 / 2 : ℚ) * hHarm k =
      -∑ i ∈ Finset.range k,
        ((1 : ℚ) / ((2 * (m - 1 - i) + 1 : ℕ) : ℚ) + (1 : ℚ) / ((2 * (i + 1) : ℕ) : ℚ)) := by
    rw [hsplit]
    unfold hHarm
    rw [Finset.mul_sum]
    have hcongr : ∑ i ∈ Finset.range k,
        ((1 : ℚ) / ((2 * (m - 1 - i) + 1 : ℕ) : ℚ) + (1 / 2 : ℚ) * (1 / ((i + 1 : ℕ) : ℚ))) =
        ∑ i ∈ Finset.range k,
        ((1 : ℚ) / ((2 * (m - 1 - i) + 1 : ℕ) : ℚ) + (1 : ℚ) / ((2 * (i + 1) : ℕ) : ℚ)) := by
      refine Finset.sum_congr rfl fun i _ => by
        have h1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have h2 : ((2 * (i + 1) : ℕ) : ℚ) = 2 * ((i + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [h2]; field_simp [h1]
    rw [← hcongr, Finset.sum_add_distrib]
    ring
  rw [hrew]
  refine (PDiv.sum hp _ _ fun i hi => ?_).neg
  have hilt : i < k := Finset.mem_range.mp hi
  have hsum_p : (2 * (m - 1 - i) + 1) + 2 * (i + 1) = p := by omega
  have ha0 : ((2 * (m - 1 - i) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hb0 : ((2 * (i + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  have heq : (1 : ℚ) / ((2 * (m - 1 - i) + 1 : ℕ) : ℚ) + (1 : ℚ) / ((2 * (i + 1) : ℕ) : ℚ) =
      (p : ℚ) / (((2 * (m - 1 - i) + 1) * (2 * (i + 1)) : ℕ) : ℚ) := by
    have hpq : ((2 * (m - 1 - i) + 1 : ℕ) : ℚ) + ((2 * (i + 1) : ℕ) : ℚ) = (p : ℚ) := by
      exact_mod_cast hsum_p
    have hmul : (((2 * (m - 1 - i) + 1) * (2 * (i + 1)) : ℕ) : ℚ) =
        ((2 * (m - 1 - i) + 1 : ℕ) : ℚ) * ((2 * (i + 1) : ℕ) : ℚ) := Nat.cast_mul _ _
    rw [hmul]
    field_simp [ha0, hb0]
    linarith
  rw [heq]
  have hcop1 : (2 * (m - 1 - i) + 1).Coprime p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have hcop2 : (2 * (i + 1)).Coprime p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  exact (PDiv.of_nat_pow_dvd (k := 1) (by simp)).div_nat_coprime (hcop1.mul_left hcop2)

private lemma c3_pdiv0 {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : PDiv p 0 (c3 k) := by
  have h64 : (64 ^ k).Coprime p := by
    have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
    have h64p : Nat.Coprime 64 p := by rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact this.pow_left 6
    exact h64p.pow_left k
  have hrew : c3 k = (((Nat.choose (2 * k) k) ^ 3 : ℕ) : ℚ) / ((64 ^ k : ℕ) : ℚ) := by
    unfold c3; push_cast; ring
  rw [hrew]
  exact (PDiv.natCast p _).div_nat_coprime h64

private lemma hOdd_pdiv0 {p k : ℕ} (hp : p.Prime) (hk : k ≤ (p - 1) / 2) : PDiv p 0 (hOdd k) := by
  unfold hOdd
  refine PDiv.sum hp _ _ fun j hj => ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have hcop : (2 * j + 1).Coprime p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  exact (PDiv.natCast p 1).div_nat_coprime hcop

private lemma hHarm_pdiv0 {p k : ℕ} (hp : p.Prime) (hk : k ≤ (p - 1) / 2) : PDiv p 0 (hHarm k) := by
  unfold hHarm
  refine PDiv.sum hp _ _ fun j hj => ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have hcop : (j + 1).Coprime p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  exact (PDiv.natCast p 1).div_nat_coprime hcop

private lemma Sh_pdiv1_mod3 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (hp5 : 5 ≤ p) :
    PDiv p 1 (∑ k ∈ Finset.range ((p - 1) / 2 + 1), c3 k * hOdd k) := by
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 2
  set S0 := ∑ k ∈ Finset.range (m + 1), c3 k
  set Sh := ∑ k ∈ Finset.range (m + 1), c3 k * hOdd k
  set SH := ∑ k ∈ Finset.range (m + 1), c3 k * hHarm k
  obtain ⟨hS0_2, hdiff3⟩ := S0_and_diff_pdiv hp hp4
  have hS0 : PDiv p 1 S0 := hS0_2.mono (by omega)
  have hcop3 : Nat.Coprime 3 p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have hdiff1 : PDiv p 1 (2 * Sh - SH) := by
    have hrew : 3 * ∑ r ∈ Finset.range (m + 1), c3 r * (2 * hOdd r - hHarm r) =
        ((3 : ℕ) : ℚ) * (2 * Sh - SH) := by
      dsimp [Sh, SH]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      push_cast; ring_nf
    rw [hrew] at hdiff3
    exact PDiv.cancel_coprime_mul hp hcop3 hdiff3
  -- Prove 2 * Sh + SH ≡ 0 (mod p) via symmetry k ↦ m - k
  have hsymm : PDiv p 1 (2 * Sh + SH) := by
    have hrev : Sh = ∑ k ∈ Finset.range (m + 1), c3 (m - k) * hOdd (m - k) := by
      dsimp [Sh]
      refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_range] at hk
        rw [show m - (m - k) = k by omega]
    have hterm_sum : PDiv p 1 (∑ k ∈ Finset.range (m + 1),
        (c3 (m - k) * hOdd (m - k) + c3 k * (hOdd m + (1 / 2 : ℚ) * hHarm k))) := by
      refine PDiv.sum hp _ _ fun k hk => ?_
      have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hc := c3_symm_pdiv hp hp4 hkle
      have hh := hOdd_symm_pdiv hp hp2 hkle
      have hrew : c3 (m - k) * hOdd (m - k) + c3 k * (hOdd m + (1 / 2 : ℚ) * hHarm k) =
          (c3 (m - k) + c3 k) * hOdd (m - k) +
          (-c3 k) * (hOdd (m - k) - hOdd m - (1 / 2 : ℚ) * hHarm k) := by ring
      rw [hrew]
      have ha : PDiv p 1 ((c3 (m - k) + c3 k) * hOdd (m - k)) := by
        simpa using hc.mul (hOdd_pdiv0 hp (by omega))
      have hb : PDiv p 1 ((-c3 k) * (hOdd (m - k) - hOdd m - (1 / 2 : ℚ) * hHarm k)) := by
        simpa using (c3_pdiv0 hp hp2).neg.mul hh
      exact ha.add hp hb
    have hrew2 : ∑ k ∈ Finset.range (m + 1),
        (c3 (m - k) * hOdd (m - k) + c3 k * (hOdd m + (1 / 2 : ℚ) * hHarm k)) =
        Sh + hOdd m * S0 + (1 / 2 : ℚ) * SH := by
      rw [Finset.sum_add_distrib, ← hrev]
      have : ∑ k ∈ Finset.range (m + 1), c3 k * (hOdd m + (1 / 2 : ℚ) * hHarm k) =
          hOdd m * S0 + (1 / 2 : ℚ) * SH := by
        dsimp [S0, SH]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    rw [hrew2] at hterm_sum
    have hS0m : PDiv p 1 (hOdd m * S0) := by
      simpa using (hOdd_pdiv0 hp le_rfl).mul hS0
    have hhalf : PDiv p 1 (Sh + (1 / 2 : ℚ) * SH) := by
      have : Sh + (1 / 2 : ℚ) * SH = (Sh + hOdd m * S0 + (1 / 2 : ℚ) * SH) - hOdd m * S0 := by ring
      rw [this]; exact hterm_sum.sub hp hS0m
    have : 2 * Sh + SH = (2 : ℕ) * (Sh + (1 / 2 : ℚ) * SH) := by push_cast; ring
    rw [this]; simpa using (PDiv.natCast p 2).mul hhalf
  have h4Sh : PDiv p 1 (((4 : ℕ) : ℚ) * Sh) := by
    have : ((4 : ℕ) : ℚ) * Sh = (2 * Sh + SH) + (2 * Sh - SH) := by push_cast; ring
    rw [this]; exact hsymm.add hp hdiff1
  have hcop4 : Nat.Coprime 4 p := by
    have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact this.pow_left 2
  exact PDiv.cancel_coprime_mul hp hcop4 h4Sh

/-! Section 7: Exact factorization of `balaTerm n k / hNegHalf k` and Kummer / Lucas lemmas -/

private def balaTerm (n k : ℕ) : ℚ :=
  (Nat.choose n k : ℚ) * (Nat.choose (n + 1) k : ℚ) * (Nat.choose (n + k + 1) k : ℚ)

private lemma balaTerm_rec (n k : ℕ) :
    ((k + 1 : ℕ) : ℚ) ^ 3 * balaTerm n (k + 1) =
      ((n : ℚ) - k) * ((n : ℚ) + 1 - k) * ((n : ℚ) + k + 2) * balaTerm n k := by
  unfold balaTerm
  have hA : (Nat.choose (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (Nat.choose n k : ℚ) := by
    have := Nat.add_one_mul_choose_eq n k; exact_mod_cast (show _ by linarith)
  have hB : (Nat.choose n (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
      (Nat.choose n k : ℚ) * ((n - k : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have hB' : (Nat.choose (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
      (Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq (n + 1) k
  have hC : (Nat.choose (n + (k + 1) + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
      ((n + k + 2 : ℕ) : ℚ) * (Nat.choose (n + k + 1) k : ℚ) := by
    have := Nat.add_one_mul_choose_eq (n + k + 1) k
    have h2 : n + (k + 1) + 1 = (n + k + 1) + 1 := by omega
    rw [h2]; exact_mod_cast (show _ by linarith)
  have hmul : ((k + 1 : ℕ) : ℚ) ^ 3 *
      ((Nat.choose n (k + 1) : ℚ) * (Nat.choose (n + 1) (k + 1) : ℚ) *
        (Nat.choose (n + (k + 1) + 1) (k + 1) : ℚ)) =
      ((Nat.choose n (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) *
      ((Nat.choose (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) *
      ((Nat.choose (n + (k + 1) + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) := by ring
  rw [hmul, hB, hB', hC]
  rcases Nat.lt_or_ge n k with hlt | hle
  · have h0 : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt hlt
    rw [h0]; simp
  · have h1 : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
      rw [Nat.cast_sub hle]
    have h2 : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, h2]; push_cast; ring

private lemma balaTerm_eq_hNegHalf_mul (n k : ℕ) (hk : 1 ≤ k) :
    let M : ℚ := ((2 * n + 1 : ℕ) : ℚ)
    balaTerm n k = hNegHalf k *
      ((1 - M ^ 2) * (1 + M / ((2 * k + 1 : ℕ) : ℚ)) *
       (∏ j ∈ Finset.Icc 2 k, (1 - M ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2)) *
       (∏ j ∈ Finset.Icc 1 (k - 1), (1 - M / ((2 * j - 1 : ℕ) : ℚ)))) := by
  dsimp only
  set M : ℚ := ((2 * n + 1 : ℕ) : ℚ)
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [balaTerm, hNegHalf, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 1),
      Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 1 - 1), Finset.prod_empty, mul_one,
      Nat.choose_one_right, Nat.cast_one, pow_one]
    dsimp [M]; push_cast; ring
  | succ k hk ih =>
    have hk1 : ((k + 1 : ℕ) : ℚ) ^ 3 ≠ 0 := by positivity
    apply mul_left_cancel₀ hk1
    rw [balaTerm_rec, ih]
    have hH := hNegHalf_rec k
    have hIcc1 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 1 (k + 1 - 1) = insert k (Finset.Icc 1 (k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.prod_insert (by simp), hIcc2, Finset.prod_insert (by simp; omega)]
    set P1 := ∏ j ∈ Finset.Icc 2 k, (1 - M ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2)
    set P2 := ∏ j ∈ Finset.Icc 1 (k - 1), (1 - M / ((2 * j - 1 : ℕ) : ℚ))
    have hrew1 : ((2 * (k + 1) - 1 : ℕ) : ℚ) = (2 * (k : ℚ) + 1) := by
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]; push_cast; ring
    have hrew2 : ((2 * k - 1 : ℕ) : ℚ) = (2 * (k : ℚ) - 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2k1 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    have h2k3 : (2 * (k : ℚ) + 3) ≠ 0 := by positivity
    have h2km1 : (2 * (k : ℚ) - 1) ≠ 0 := by
      have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    have hM : (n : ℚ) = (M - 1) / 2 := by dsimp [M]; push_cast; ring
    rw [hrew1, hrew2]
    have hRHS_mul : ((k + 1 : ℕ) : ℚ) ^ 3 * (hNegHalf (k + 1) *
        ((1 - M ^ 2) * (1 + M / ((2 * (k + 1) + 1 : ℕ) : ℚ)) *
         ((1 - M ^ 2 / (2 * (k : ℚ) + 1) ^ 2) * P1) *
         ((1 - M / (2 * (k : ℚ) - 1)) * P2))) =
        (((k + 1 : ℕ) : ℚ) ^ 3 * hNegHalf (k + 1)) *
        ((1 - M ^ 2) * (1 + M / (2 * (k : ℚ) + 3)) *
         ((1 - M ^ 2 / (2 * (k : ℚ) + 1) ^ 2) * P1) *
         ((1 - M / (2 * (k : ℚ) - 1)) * P2)) := by
      push_cast; ring
    rw [hRHS_mul, hH, hM]
    push_cast
    field_simp [h2k1, h2k3, h2km1]
    ring

private lemma padicValNat_choose_two_mul_ge {p k : ℕ} (hp : p.Prime)
    (S : Finset ℕ) (hS_pos : ∀ s ∈ S, 1 ≤ s)
    (hS_carry : ∀ s ∈ S, p ^ s ≤ 2 * (k % p ^ s)) :
    S.card ≤ padicValNat p (Nat.choose (2 * k) k) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let B := (S.sup id) + 1
  let b := max B (Nat.log p (2 * k) + 1)
  have h2k_b : Nat.log p (2 * k) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hk_b : Nat.log p k < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) h2k_b
  have hch_eq : Nat.choose (2 * k) k * (k.factorial * k.factorial) = (2 * k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at this
    linarith
  have hval_eq : padicValNat p (Nat.choose (2 * k) k) + 2 * padicValNat p k.factorial =
      padicValNat p (2 * k).factorial := by
    have hne1 : Nat.choose (2 * k) k ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hne2 : k.factorial ≠ 0 := Nat.factorial_ne_zero k
    have := congrArg (padicValNat p) hch_eq
    rw [padicValNat.mul hne1 (mul_ne_zero hne2 hne2), padicValNat.mul hne2 hne2] at this
    omega
  rw [padicValNat_factorial h2k_b, padicValNat_factorial hk_b] at hval_eq
  have hS_sub : S ⊆ Finset.Ico 1 b := by
    intro s hs
    rw [Finset.mem_Ico]
    refine ⟨hS_pos s hs, ?_⟩
    have : s ≤ S.sup id := Finset.le_sup (f := id) hs
    omega
  have hdiff : ∑ s ∈ Finset.Ico 1 b, (2 * k / p ^ s - 2 * (k / p ^ s)) =
      padicValNat p (Nat.choose (2 * k) k) := by
    have hle : ∀ s ∈ Finset.Ico 1 b, 2 * (k / p ^ s) ≤ 2 * k / p ^ s := by
      intro s _
      have hM : 0 < p ^ s := pow_pos hp.pos s
      exact (Nat.le_div_iff_mul_le hM).mpr (by
        have := Nat.div_mul_le_self k (p ^ s); nlinarith)
    have hsum_add : (∑ s ∈ Finset.Ico 1 b, (2 * k / p ^ s - 2 * (k / p ^ s))) +
        2 * ∑ s ∈ Finset.Ico 1 b, (k / p ^ s) =
        ∑ s ∈ Finset.Ico 1 b, (2 * k / p ^ s) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => Nat.sub_add_cancel (hle s hs)
    omega
  rw [← hdiff]
  calc S.card = ∑ _s ∈ S, 1 := by simp
    _ ≤ ∑ s ∈ S, (2 * k / p ^ s - 2 * (k / p ^ s)) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hM : 0 < p ^ s := pow_pos hp.pos s
        have hdiv : 2 * (k / p ^ s) + 1 ≤ 2 * k / p ^ s := by
          refine (Nat.le_div_iff_mul_le hM).mpr ?_
          have h1 := Nat.div_add_mod k (p ^ s)
          have h2 := hS_carry s hs
          nlinarith
        omega
    _ ≤ ∑ s ∈ Finset.Ico 1 b, (2 * k / p ^ s - 2 * (k / p ^ s)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => Nat.zero_le _)

private lemma not_dvd_two_mul_sub_one_of_mod_le {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hr : k % p ≤ (p - 1) / 2) : ¬ p ∣ 2 * k - 1 := by
  intro hd
  have hmod : (2 * k - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hd
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hk1 : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  by_cases hkr0 : k % p = 0
  · have hkp : 1 ≤ k / p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hkr0)) hp.pos
    have h2k : 2 * k = p * (2 * (k / p)) := by
      conv_lhs => rw [hk1, hkr0, add_zero]
      ring
    have hrew : 2 * k - 1 = p * (2 * (k / p) - 1) + (p - 1) := by
      have hmul : p * (2 * (k / p)) = p * (2 * (k / p) - 1) + p := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have hpos : 1 ≤ p := hp.pos
      omega
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hmod
    have := hp.two_le; omega
  · have h2r_lt : 2 * (k % p) - 1 < p := by omega
    have hrew : 2 * k - 1 = p * (2 * (k / p)) + (2 * (k % p) - 1) := by
      have h2k : 2 * k = p * (2 * (k / p)) + 2 * (k % p) := by
        conv_lhs => rw [hk1]
        ring
      omega
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt h2r_lt] at hmod
    omega

private lemma hNegHalf_pdiv_of_low_digit {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : k % p ≤ (p - 1) / 2) : PDiv p 0 (hNegHalf k) := by
  have h2km1_cop : (2 * (k : ℤ) - 1).natAbs.Coprime p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    rcases eq_or_ne k 0 with rfl | hk
    · intro hd; simp at hd; exact hp.ne_one hd
    · have habs : (2 * (k : ℤ) - 1).natAbs = 2 * k - 1 := by omega
      rw [habs]
      exact not_dvd_two_mul_sub_one_of_mod_le hp hp2 (Nat.pos_of_ne_zero hk) hr
  have hnum : PDiv p 0 (-((2 * (k : ℤ) + 1 : ℤ) : ℚ) * c3 k) :=
    (PDiv.intCast p (2 * (k : ℤ) + 1)).neg.mul_zero_left (c3_pdiv0 hp hp2)
  have hrew : hNegHalf k = (-((2 * (k : ℤ) + 1 : ℤ) : ℚ) * c3 k) / ((2 * (k : ℤ) - 1 : ℤ) : ℚ) := by
    unfold hNegHalf c3; ring
  rw [hrew]
  exact hnum.div_int_coprime h2km1_cop

private lemma hNegHalf_pdiv_of_high_digit {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : (p - 1) / 2 < k % p) (hk : k ≤ (p ^ 3 - 1) / 2) :
    PDiv p 2 (hNegHalf k) ∧ (p ^ 2 ∣ 2 * k - 1 → PDiv p 4 (hNegHalf k)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0; simp at hr
  have h2km1_pos : 0 < 2 * k - 1 := by omega
  have h2km1_lt : 2 * k - 1 < p ^ 3 := by
    have hp3_odd : p ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hodd]
    omega
  have hval_2km1 : padicValNat p (2 * k - 1) ≤ 2 := by
    by_contra hge
    have h1 : p ^ 3 ≤ p ^ padicValNat p (2 * k - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : p ^ padicValNat p (2 * k - 1) ≤ 2 * k - 1 :=
      Nat.le_of_dvd h2km1_pos pow_padicValNat_dvd
    omega
  have h64 : (64 ^ k).Coprime p := by
    have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
    have h64p : Nat.Coprime 64 p := by rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact this.pow_left 6
    exact h64p.pow_left k
  have hrew : hNegHalf k = -((((2 * k + 1) * (Nat.choose (2 * k) k) ^ 3 : ℕ) : ℚ) /
      ((2 * k - 1 : ℕ) : ℚ)) / ((64 ^ k : ℕ) : ℚ) := by
    unfold hNegHalf
    have : ((2 * (k : ℤ) - 1 : ℤ) : ℚ) = ((2 * k - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; push_cast; ring
  have hcarry1 : 1 ≤ padicValNat p (Nat.choose (2 * k) k) := by
    have := padicValNat_choose_two_mul_ge (k := k) hp {1} (by simp) (by simp; omega)
    simpa using this
  have hval_num : 3 * padicValNat p (Nat.choose (2 * k) k) ≤
      padicValNat p ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 3) := by
    rw [padicValNat.mul (by omega) (pow_ne_zero 3 (Nat.choose_pos (by omega)).ne'),
      padicValNat.pow]
    omega
  have hcarry2 : p ^ 2 ∣ 2 * k - 1 → 2 ≤ padicValNat p (Nat.choose (2 * k) k) := by
    intro hd2
    have hp2_odd : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
    have hgt : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.one_lt
    have hmod2 : 2 * (k % p ^ 2) ≥ p ^ 2 := by
      rcases hd2 with ⟨t, ht⟩
      have ht_odd : t % 2 = 1 := by
        have : (p ^ 2 * t) % 2 = 1 := by omega
        rw [Nat.mul_mod, hp2_odd, one_mul, Nat.mod_mod] at this; exact this
      have hk_eq : k = p ^ 2 * ((t - 1) / 2) + (p ^ 2 + 1) / 2 := by
        have h1 : 2 * (p ^ 2 * ((t - 1) / 2) + (p ^ 2 + 1) / 2) = p ^ 2 * t + 1 := by
          have ht1 : 2 * ((t - 1) / 2) + 1 = t := by omega
          have hp1 : 2 * ((p ^ 2 + 1) / 2) = p ^ 2 + 1 := by omega
          calc 2 * (p ^ 2 * ((t - 1) / 2) + (p ^ 2 + 1) / 2)
              = p ^ 2 * (2 * ((t - 1) / 2)) + 2 * ((p ^ 2 + 1) / 2) := by ring
            _ = p ^ 2 * (2 * ((t - 1) / 2)) + (p ^ 2 + 1) := by rw [hp1]
            _ = p ^ 2 * (2 * ((t - 1) / 2) + 1) + 1 := by ring
            _ = p ^ 2 * t + 1 := by rw [ht1]
        omega
      rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    have hS := padicValNat_choose_two_mul_ge (k := k) hp {1, 2}
      (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
      (fun s hs => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · rw [pow_one]; omega
        · exact hmod2)
    have hcard : ({1, 2} : Finset ℕ).card = 2 := by decide
    omega
  constructor
  · by_cases hd2 : p ^ 2 ∣ 2 * k - 1
    · have hc2 := hcarry2 hd2
      rw [hrew]
      refine ((PDiv.of_nat_ratio hp h2km1_pos.ne' ?_).neg).div_nat_coprime h64
      omega
    · have hv1 : padicValNat p (2 * k - 1) ≤ 1 := by
        by_contra hge
        exact hd2 ((padicValNat_dvd_iff_le h2km1_pos.ne').mpr (by omega))
      rw [hrew]
      refine ((PDiv.of_nat_ratio hp h2km1_pos.ne' ?_).neg).div_nat_coprime h64
      omega
  · intro hd2
    have hc2 := hcarry2 hd2
    rw [hrew]
    refine ((PDiv.of_nat_ratio hp h2km1_pos.ne' ?_).neg).div_nat_coprime h64
    omega

private lemma hNegHalf_lucas_pdiv1 {p q r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r ≤ (p - 1) / 2) :
    PDiv p 1 (hNegHalf (q * p + r) - c3 q * hNegHalf r) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  -- First show C(2*(q*p + r), q*p + r) ≡ C(2*q, q) * C(2*r, r) [MOD p]
  have hch_mod : Nat.choose (2 * (q * p + r)) (q * p + r) ≡
      Nat.choose (2 * q) q * Nat.choose (2 * r) r [MOD p] := by
    have h2r_lt : 2 * r < p := by omega
    have hr_lt : r < p := by omega
    -- Use Choose.choose_modEq_choose_mod_mul_choose_div_nat or Choose.lucas_theorem_nat
    let a := Nat.log p (2 * (q * p + r)) + 2
    have ha1 : 2 * (q * p + r) < p ^ a := by
      have := Nat.lt_pow_succ_log_self hp.one_lt (2 * (q * p + r))
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right hp.pos (by omega))
    have ha2 : q * p + r < p ^ a := lt_of_le_of_lt (by omega) ha1
    have hL1 := Choose.lucas_theorem_nat (n := 2 * (q * p + r)) (k := q * p + r) (p := p) ha1 ha2
    have ha3 : 2 * q < p ^ (a - 1) := by
      have hpa : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      nlinarith
    have ha4 : q < p ^ (a - 1) := lt_of_le_of_lt (by omega) ha3
    have hL2 := Choose.lucas_theorem_nat (n := 2 * q) (k := q) (p := p) ha3 ha4
    have hprod_split : ∏ i ∈ Finset.range a,
        (2 * (q * p + r) / p ^ i % p).choose ((q * p + r) / p ^ i % p) =
        ((2 * r).choose r) * ∏ i ∈ Finset.range (a - 1),
          ((2 * q) / p ^ i % p).choose (q / p ^ i % p) := by
      have ha_eq : a = (a - 1) + 1 := by omega
      conv_lhs => rw [ha_eq, Finset.prod_range_succ']
      rw [mul_comm]
      congr 1
      · simp only [pow_zero, Nat.div_one]
        have h1 : 2 * (q * p + r) = p * (2 * q) + 2 * r := by ring
        have h2 : q * p + r = p * q + r := by ring
        rw [h1, h2, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h2r_lt,
          Nat.mod_eq_of_lt hr_lt]
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have h1 : 2 * (q * p + r) / p = 2 * q := by
          rw [show 2 * (q * p + r) = p * (2 * q) + 2 * r by ring,
            Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h2r_lt, add_zero]
        have h2 : (q * p + r) / p = q := by
          rw [show q * p + r = p * q + r by ring,
            Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr_lt, add_zero]
        rw [h1, h2]
    rw [hprod_split] at hL1
    exact hL1.trans (Nat.ModEq.mul_left _ hL2.symm) |>.trans (by rw [mul_comm])
  -- Fermat: 64 ^ p ≡ 64 [MOD p]
  have h64_cop : Nat.Coprime 64 p := by
    have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact this.pow_left 6
  have h64_pow : PDiv p 1 ((64 : ℚ) ^ (q * p + r) - (64 : ℚ) ^ (q + r)) := by
    have hfermat : 64 ^ p ≡ 64 [MOD p] := by
      have h1 : (64 : ZMod p) ^ p = (64 : ZMod p) := ZMod.pow_card (64 : ZMod p)
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by push_cast; exact h1)
    have hpow : 64 ^ (q * p + r) ≡ 64 ^ (q + r) [MOD p] := by
      rw [pow_add, pow_add, mul_comm q p, pow_mul]
      exact (hfermat.pow q).mul_right (64 ^ r)
    exact_mod_cast PDiv.of_modEq hpow
  -- Put everything over common coprime denominator (2*(qp+r)-1)*(2*r-1)*64^(qp+r)*64^(q+r)
  have h64_cop1 : (64 ^ (q * p + r)).Coprime p := h64_cop.pow_left _
  have h64_cop2 : (64 ^ (q + r)).Coprime p := h64_cop.pow_left _
  have h2rm1_cop : (2 * (r : ℤ) - 1).natAbs.Coprime p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hd
    rcases eq_or_ne r 0 with rfl | hr0
    · simp at hd; exact hp.ne_one hd
    · have : (2 * (r : ℤ) - 1).natAbs = 2 * r - 1 := by omega
      rw [this] at hd; have := Nat.le_of_dvd (by omega) hd; omega
  have h2km1_cop : (2 * ((q * p + r : ℕ) : ℤ) - 1).natAbs.Coprime p := by
    have hmod : (2 * ((q * p + r : ℕ) : ℤ) - 1) - (2 * (r : ℤ) - 1) = (p : ℤ) * (2 * q) := by
      push_cast; ring
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hd
    have hzd : (p : ℤ) ∣ 2 * ((q * p + r : ℕ) : ℤ) - 1 := Int.natCast_dvd.mpr hd
    have hzd2 : (p : ℤ) ∣ 2 * (r : ℤ) - 1 := by
      have : 2 * (r : ℤ) - 1 = (2 * ((q * p + r : ℕ) : ℤ) - 1) - (p : ℤ) * (2 * q) := by linarith
      rw [this]; exact dvd_sub hzd (dvd_mul_right _ _)
    exact (hp.coprime_iff_not_dvd.mp h2rm1_cop.symm) (Int.natCast_dvd.mp hzd2)
  have h2rm1_ne : ((2 * (r : ℤ) - 1 : ℤ) : ℚ) ≠ 0 := by
    cases r with | zero => norm_num | succ r => push_cast; linarith
  have h2km1_ne : ((2 * ((q * p + r : ℕ) : ℤ) - 1 : ℤ) : ℚ) ≠ 0 := by
    rcases eq_or_ne (q * p + r) 0 with h0 | hne
    · rw [h0]; norm_num
    · have h1 : (1 : ℚ) ≤ ((q * p + r : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have hcast : ((2 * ((q * p + r : ℕ) : ℤ) - 1 : ℤ) : ℚ) = 2 * ((q * p + r : ℕ) : ℚ) - 1 := by
        push_cast; ring
      rw [hcast]; linarith
  have hfrac : hNegHalf (q * p + r) - c3 q * hNegHalf r =
      (-((2 * ((q * p + r : ℕ) : ℤ) + 1 : ℤ) : ℚ) * ((2 * (r : ℤ) - 1 : ℤ) : ℚ) *
          ((Nat.choose (2 * (q * p + r)) (q * p + r) : ℚ) ^ 3) * (64 : ℚ) ^ (q + r) +
        ((2 * ((q * p + r : ℕ) : ℤ) - 1 : ℤ) : ℚ) * ((2 * (r : ℤ) + 1 : ℤ) : ℚ) *
          (((Nat.choose (2 * q) q * Nat.choose (2 * r) r : ℕ) : ℚ) ^ 3) * (64 : ℚ) ^ (q * p + r)) /
      ((2 * ((q * p + r : ℕ) : ℤ) - 1 : ℤ) : ℚ) /
      ((2 * (r : ℤ) - 1 : ℤ) : ℚ) /
      ((64 ^ (q * p + r) * 64 ^ (q + r) : ℕ) : ℚ) := by
    unfold hNegHalf c3
    have h64a : (64 : ℚ) ^ (q * p + r) ≠ 0 := by positivity
    have h64b : (64 : ℚ) ^ q ≠ 0 := by positivity
    have h64c : (64 : ℚ) ^ r ≠ 0 := by positivity
    have h64d : ((64 ^ (q * p + r) * 64 ^ (q + r) : ℕ) : ℚ) =
        (64 : ℚ) ^ (q * p + r) * ((64 : ℚ) ^ q * (64 : ℚ) ^ r) := by
      push_cast; rw [pow_add (64 : ℚ) q r]
    rw [h64d, Nat.cast_mul]
    field_simp [h2km1_ne, h2rm1_ne, h64a, h64b, h64c]
    ring
  rw [hfrac]
  refine (((?num : PDiv p 1 _).div_int_coprime h2km1_cop).div_int_coprime h2rm1_cop).div_nat_coprime
    (h64_cop1.mul_left h64_cop2)
  have h1 : PDiv p 1 (((2 * ((q * p + r : ℕ) : ℤ) + 1 : ℤ) : ℚ) - ((2 * (r : ℤ) + 1 : ℤ) : ℚ)) := by
    have : ((2 * ((q * p + r : ℕ) : ℤ) + 1 : ℤ) : ℚ) - ((2 * (r : ℤ) + 1 : ℤ) : ℚ) =
        ((p : ℤ) * (2 * q) : ℤ) := by push_cast; ring
    rw [this]; exact PDiv.of_int_pow_dvd (k := 1) ⟨2 * q, by ring⟩
  have h2 : PDiv p 1 (((2 * ((q * p + r : ℕ) : ℤ) - 1 : ℤ) : ℚ) - ((2 * (r : ℤ) - 1 : ℤ) : ℚ)) := by
    have : ((2 * ((q * p + r : ℕ) : ℤ) - 1 : ℤ) : ℚ) - ((2 * (r : ℤ) - 1 : ℤ) : ℚ) =
        ((p : ℤ) * (2 * q) : ℤ) := by push_cast; ring
    rw [this]; exact PDiv.of_int_pow_dvd (k := 1) ⟨2 * q, by ring⟩
  have h3 : PDiv p 1 (((Nat.choose (2 * (q * p + r)) (q * p + r) : ℚ) ^ 3) -
      (((Nat.choose (2 * q) q * Nat.choose (2 * r) r : ℕ) : ℚ) ^ 3)) := by
    exact_mod_cast PDiv.of_modEq (hch_mod.pow 3)
  set A1 : ℚ := ((2 * ((q * p + r : ℕ) : ℤ) + 1 : ℤ) : ℚ)
  set B1 : ℚ := ((2 * (r : ℤ) + 1 : ℤ) : ℚ)
  set A2 : ℚ := ((2 * ((q * p + r : ℕ) : ℤ) - 1 : ℤ) : ℚ)
  set B2 : ℚ := ((2 * (r : ℤ) - 1 : ℤ) : ℚ)
  set A3 : ℚ := (Nat.choose (2 * (q * p + r)) (q * p + r) : ℚ) ^ 3
  set B3 : ℚ := ((Nat.choose (2 * q) q * Nat.choose (2 * r) r : ℕ) : ℚ) ^ 3
  set A4 : ℚ := (64 : ℚ) ^ (q * p + r)
  set B4 : ℚ := (64 : ℚ) ^ (q + r)
  have hrew : -A1 * B2 * A3 * B4 + A2 * B1 * B3 * A4 =
      -(A1 - B1) * (B2 * A3 * B4) + (A2 - B2) * (B1 * B3 * A4) -
      (A3 - B3) * (B1 * B2 * B4) + (A4 - B4) * (B1 * B2 * B3) := by ring
  rw [hrew]
  have hA30 : PDiv p 0 A3 := (PDiv.natCast p (Nat.choose (2 * (q * p + r)) (q * p + r))).pow_zero 3
  have hB30 : PDiv p 0 B3 := (PDiv.natCast p (Nat.choose (2 * q) q * Nat.choose (2 * r) r)).pow_zero 3
  have hA40 : PDiv p 0 A4 := (PDiv.natCast p 64).pow_zero (q * p + r)
  have hB40 : PDiv p 0 B4 := (PDiv.natCast p 64).pow_zero (q + r)
  have hB10 : PDiv p 0 B1 := PDiv.intCast p _
  have hB20 : PDiv p 0 B2 := PDiv.intCast p _
  exact (((h1.neg.mul_zero_right ((hB20.mul_zero_left hA30).mul_zero_left hB40)).add hp
    (h2.mul_zero_right ((hB10.mul_zero_left hB30).mul_zero_left hA40))).sub hp
    (h3.mul_zero_right ((hB10.mul_zero_left hB20).mul_zero_left hB40))).add hp
    (h64_pow.mul_zero_right ((hB10.mul_zero_left hB20).mul_zero_left hB30))

/-! Section 8: Proving Bala's four congruences -/

/-- Helper: `hNegHalf k * (M / (2k+1))` has extra `M`-divisibility because `2k+1` cancels! -/
private lemma hNegHalf_mul_div_two_k_add_one (M : ℚ) (k : ℕ) :
    hNegHalf k * (M / ((2 * k + 1 : ℕ) : ℚ)) =
      -M / ((2 * (k : ℤ) - 1 : ℤ) : ℚ) * c3 k := by
  unfold hNegHalf c3
  have h2k1 : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [h2k1]

/-- Conjecture 1: `a((p - 1) / 2) ≡ 0 (mod p)` for primes `p ≡ 1 (mod 4)`. -/
private lemma conj1 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    p ∣ OMA.S_oeis_a108628_c3.a ((p - 1) / 2) := by
  have hp2 : p ≠ 2 := by omega
  set n := (p - 1) / 2
  have hM : 2 * n + 1 = p := by omega
  have ha_q : (OMA.S_oeis_a108628_c3.a n : ℚ) = ∑ k ∈ Finset.range (n + 1), balaTerm n k := by
    rw [a_eq_bala]; unfold balaTerm; push_cast; rfl
  have hdiff : PDiv p 1 ((OMA.S_oeis_a108628_c3.a n : ℚ) -
      ∑ k ∈ Finset.range (n + 1), hNegHalf k) := by
    rw [ha_q, ← Finset.sum_sub_distrib]
    refine PDiv.sum hp _ _ fun k hk => ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [balaTerm, hNegHalf]; exact PDiv.zero p 1
    have hfac := balaTerm_eq_hNegHalf_mul n k (Nat.pos_of_ne_zero hk0)
    simp only [hM] at hfac
    set P1 := ∏ j ∈ Finset.Icc 2 k, (1 - (p : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2)
    set P2 := ∏ j ∈ Finset.Icc 1 (k - 1), (1 - (p : ℚ) / ((2 * j - 1 : ℕ) : ℚ))
    have hP1 : PDiv p 1 (P1 - 1) := by
      refine PDiv.prod_sub_one hp _ _ fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hcop : (2 * j - 1).Coprime p := by
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
      have hsub : 1 - (p : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2 - 1 =
          -(((p ^ 2 : ℕ) : ℚ) / (((2 * j - 1) ^ 2 : ℕ) : ℚ)) := by push_cast; ring
      rw [hsub]
      exact ((PDiv.of_nat_pow_dvd (k := 2) dvd_rfl).div_nat_coprime (hcop.pow_left 2)).neg.mono (by omega)
    have hP2 : PDiv p 1 (P2 - 1) := by
      refine PDiv.prod_sub_one hp _ _ fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hcop : (2 * j - 1).Coprime p := by
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
      have hsub : 1 - (p : ℚ) / ((2 * j - 1 : ℕ) : ℚ) - 1 =
          -((p : ℚ) / ((2 * j - 1 : ℕ) : ℚ)) := by ring
      rw [hsub]
      exact ((PDiv.of_nat_pow_dvd (k := 1) (by simp)).div_nat_coprime hcop).neg
    have hrest : PDiv p 1 ((1 - (p : ℚ) ^ 2) * P1 * P2 - 1) := by
      have h0 : PDiv p 1 ((1 - (p : ℚ) ^ 2) - 1) := by
        have : (1 - (p : ℚ) ^ 2) - 1 = -((p ^ 2 : ℕ) : ℚ) := by push_cast; ring
        rw [this]; exact (PDiv.of_nat_pow_dvd (k := 2) dvd_rfl).neg.mono (by omega)
      have hP10 : PDiv p 0 P1 := by
        have : P1 = (P1 - 1) + 1 := by ring
        rw [this]; exact (hP1.mono (by omega)).add hp (PDiv.natCast p 1)
      have hP20 : PDiv p 0 P2 := by
        have : P2 = (P2 - 1) + 1 := by ring
        rw [this]; exact (hP2.mono (by omega)).add hp (PDiv.natCast p 1)
      have h10 : PDiv p 0 (1 - (p : ℚ) ^ 2) := by
        have : 1 - (p : ℚ) ^ 2 = ((1 - (p : ℚ) ^ 2) - 1) + 1 := by ring
        rw [this]; exact (h0.mono (by omega)).add hp (PDiv.natCast p 1)
      have hrew : (1 - (p : ℚ) ^ 2) * P1 * P2 - 1 =
          ((1 - (p : ℚ) ^ 2) - 1) * (P1 * P2) + (P1 - 1) * P2 + (P2 - 1) := by ring
      rw [hrew]
      exact ((h0.mul_zero_right (hP10.mul_zero_left hP20)).add hp
        (hP1.mul_zero_right hP20)).add hp hP2
    have hH0 : PDiv p 0 (hNegHalf k) := hNegHalf_pdiv_of_low_digit hp hp2 (by rw [Nat.mod_eq_of_lt (by omega)]; exact hkle)
    have hH2k1 : PDiv p 1 (hNegHalf k * ((p : ℚ) / ((2 * k + 1 : ℕ) : ℚ))) := by
      rw [hNegHalf_mul_div_two_k_add_one]
      have hcop : (2 * (k : ℤ) - 1).natAbs.Coprime p := by
        rw [Nat.coprime_comm]
        refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
        have : (2 * (k : ℤ) - 1).natAbs = 2 * k - 1 := by omega
        rw [this] at hd; have := Nat.le_of_dvd (by omega) hd; omega
      have h1 : PDiv p 1 (-(p : ℚ) / ((2 * (k : ℤ) - 1 : ℤ) : ℚ)) :=
        ((PDiv.of_nat_pow_dvd (k := 1) (by simp)).neg).div_int_coprime hcop
      exact h1.mul_zero_right (c3_pdiv0 hp hp2)
    have htot : balaTerm n k - hNegHalf k =
        hNegHalf k * ((1 - (p : ℚ) ^ 2) * P1 * P2 - 1) +
        (hNegHalf k * ((p : ℚ) / ((2 * k + 1 : ℕ) : ℚ))) * ((1 - (p : ℚ) ^ 2) * P1 * P2) := by
      rw [hfac]; ring
    rw [htot]
    have hR0 : PDiv p 0 ((1 - (p : ℚ) ^ 2) * P1 * P2) := by
      have : (1 - (p : ℚ) ^ 2) * P1 * P2 = ((1 - (p : ℚ) ^ 2) * P1 * P2 - 1) + 1 := by ring
      rw [this]; exact (hrest.mono (by omega)).add hp (PDiv.natCast p 1)
    exact (hH0.mul_zero_left hrest).add hp (hH2k1.mul_zero_right hR0)
  have hg := (g_p1_pdiv2 hp hp4).mono (by omega : 1 ≤ 2)
  have ha1 : PDiv p 1 (OMA.S_oeis_a108628_c3.a n : ℚ) := by
    have : (OMA.S_oeis_a108628_c3.a n : ℚ) =
        ((OMA.S_oeis_a108628_c3.a n : ℚ) - ∑ k ∈ Finset.range (n + 1), hNegHalf k) +
        ∑ k ∈ Finset.range (n + 1), hNegHalf k := by ring
    rw [this]; exact hdiff.add hp hg
  simpa using PDiv.nat_dvd_of_pdiv hp ha1

/-- Conjecture 4: `a((p ^ 2 - 1) / 2) ≡ 0 (mod p ^ 2)` for primes `p ≥ 5`. -/
private lemma conj4 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ^ 2 ∣ OMA.S_oeis_a108628_c3.a ((p ^ 2 - 1) / 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set m := (p - 1) / 2
  set n := (p ^ 2 - 1) / 2
  have hM : 2 * n + 1 = p ^ 2 := by
    have : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
    omega
  have hnm : n = m * p + m := by
    have hp2_odd : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
    have hm2 : 2 * m + 1 = p := by omega
    have h1 : 2 * (m * p + m) + 1 = p ^ 2 := by nlinarith
    omega
  have ha_q : (OMA.S_oeis_a108628_c3.a n : ℚ) = ∑ k ∈ Finset.range (n + 1), balaTerm n k := by
    rw [a_eq_bala]; unfold balaTerm; push_cast; rfl
  have hhigh : ∀ k ∈ Finset.range (n + 1), m < k % p →
      PDiv p 2 (balaTerm n k - hNegHalf k) := by
    intro k hk hr
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0; simp at hr
    have hn_le_p3 : n ≤ (p ^ 3 - 1) / 2 := by
      have hp3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by omega)
      exact Nat.div_le_div_right (Nat.sub_le_sub_right hp3 1)
    have hH2 : PDiv p 2 (hNegHalf k) :=
      (hNegHalf_pdiv_of_high_digit hp hp2 hr (le_trans hkle hn_le_p3)).1
    have hfac := balaTerm_eq_hNegHalf_mul n k hk_pos
    simp only [hM] at hfac
    set P1 := ∏ j ∈ Finset.Icc 2 k, (1 - ((p ^ 2 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2)
    set P2 := ∏ j ∈ Finset.Icc 1 (k - 1), (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))
    have hval_j : ∀ j, 1 ≤ j → j ≤ k → padicValNat p (2 * j - 1) ≤ 1 := by
      intro j hj1 hjk
      by_contra hge
      have : p ^ 2 ≤ 2 * j - 1 := le_trans (Nat.pow_le_pow_right hp.pos (by omega))
        (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
      omega
    have hP10 : PDiv p 0 P1 := by
      refine PDiv.prod _ _ fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hv := hval_j j (by omega) hj.2
      have hrat : PDiv p 0 (((p ^ 4 : ℕ) : ℚ) / (((2 * j - 1) ^ 2 : ℕ) : ℚ)) := by
        refine PDiv.of_nat_ratio hp (pow_ne_zero 2 (by omega)) ?_
        rw [padicValNat.pow, padicValNat.pow, padicValNat.self hp.one_lt]; omega
      have hrew : 1 - ((p ^ 2 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2 =
          1 - (((p ^ 4 : ℕ) : ℚ) / (((2 * j - 1) ^ 2 : ℕ) : ℚ)) := by push_cast; ring
      rw [hrew]; exact (PDiv.natCast p 1).sub hp hrat
    have hP20 : PDiv p 0 P2 := by
      refine PDiv.prod _ _ fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hv := hval_j j hj.1 (by omega)
      have hrat : PDiv p 0 (((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ)) := by
        refine PDiv.of_nat_ratio hp (by omega) ?_
        rw [padicValNat.pow, padicValNat.self hp.one_lt]; omega
      exact (PDiv.natCast p 1).sub hp hrat
    have hH2k1 : PDiv p 2 (hNegHalf k * (((p ^ 2 : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ))) := by
      rw [hNegHalf_mul_div_two_k_add_one]
      have hv := hval_j k hk_pos le_rfl
      have hrat : PDiv p 1 (((p ^ 2 : ℕ) : ℚ) / ((2 * k - 1 : ℕ) : ℚ)) := by
        refine PDiv.of_nat_ratio hp (by omega) ?_
        rw [padicValNat.pow, padicValNat.self hp.one_lt]; omega
      have hch1 : 1 ≤ padicValNat p (Nat.choose (2 * k) k) := by
        simpa using padicValNat_choose_two_mul_ge hp {1} (by simp) (by simp; omega)
      have h64 : (64 ^ k).Coprime p := by
        have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
        have h64p : Nat.Coprime 64 p := by rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact this.pow_left 6
        exact h64p.pow_left k
      have hc3_3 : PDiv p 3 (c3 k) := by
        have hrew : c3 k = (((Nat.choose (2 * k) k) ^ 3 : ℕ) : ℚ) / ((64 ^ k : ℕ) : ℚ) := by
          unfold c3; push_cast; ring
        rw [hrew]
        refine (PDiv.of_nat_pow_val hp (pow_ne_zero 3 (Nat.choose_pos (by omega)).ne') ?_).div_nat_coprime h64
        rw [padicValNat.pow]; omega
      have hcast : ((2 * (k : ℤ) - 1 : ℤ) : ℚ) = ((2 * k - 1 : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast, neg_div]
      exact (hrat.neg.mul hc3_3).mono (by omega)
    have hR0 : PDiv p 0 ((1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) * P1 * P2) := by
      have h10 : PDiv p 0 (1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) :=
        (PDiv.natCast p 1).sub hp ((PDiv.natCast p (p ^ 2)).pow_zero 2)
      exact (h10.mul_zero_left hP10).mul_zero_left hP20
    have hB2 : PDiv p 2 (balaTerm n k) := by
      have hrew : balaTerm n k =
          hNegHalf k * ((1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) * P1 * P2) +
          (hNegHalf k * (((p ^ 2 : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ))) *
            ((1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) * P1 * P2) := by
        rw [hfac]; ring
      rw [hrew]
      exact (hH2.mul_zero_right hR0).add hp (hH2k1.mul_zero_right hR0)
    exact hB2.sub hp hH2
  have hlow : ∀ q ∈ Finset.range (m + 1), ∀ r ∈ Finset.range (m + 1),
      PDiv p 2 (balaTerm n (q * p + r) - hNegHalf (q * p + r) +
        (p : ℚ) * hOdd q * hNegHalf (q * p + r)) := by
    intro q hq r hr
    have hqle : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set k := q * p + r
    have hkle : k ≤ n := by
      have : q * p ≤ m * p := Nat.mul_le_mul_right p hqle
      omega
    rcases eq_or_ne k 0 with hk0 | hk0
    · have hq0 : q = 0 := by
        by_contra h; have : p ≤ q * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero h); omega
      have hr0 : r = 0 := by omega
      subst hq0; subst hr0
      simp [k, balaTerm, hNegHalf, hOdd]; norm_num; exact PDiv.zero p 2
    have hfac := balaTerm_eq_hNegHalf_mul n k (Nat.pos_of_ne_zero hk0)
    simp only [hM] at hfac
    set P1 := ∏ j ∈ Finset.Icc 2 k, (1 - ((p ^ 2 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2)
    set P2 := ∏ j ∈ Finset.Icc 1 (k - 1), (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))
    have hval_j : ∀ j, 1 ≤ j → j ≤ k → padicValNat p (2 * j - 1) ≤ 1 := by
      intro j hj1 hjk
      by_contra hge
      have : p ^ 2 ≤ 2 * j - 1 := le_trans (Nat.pow_le_pow_right hp.pos (by omega))
        (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
      omega
    have hP1 : PDiv p 2 (P1 - 1) := by
      refine PDiv.prod_sub_one hp _ _ fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hv := hval_j j (by omega) hj.2
      have hrat : PDiv p 2 (((p ^ 4 : ℕ) : ℚ) / (((2 * j - 1) ^ 2 : ℕ) : ℚ)) := by
        refine PDiv.of_nat_ratio hp (pow_ne_zero 2 (by omega)) ?_
        rw [padicValNat.pow, padicValNat.pow, padicValNat.self hp.one_lt]; omega
      have hrew : 1 - ((p ^ 2 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2 - 1 =
          -(((p ^ 4 : ℕ) : ℚ) / (((2 * j - 1) ^ 2 : ℕ) : ℚ)) := by push_cast; ring
      rw [hrew]; exact hrat.neg
    have hP2_split : PDiv p 2 (P2 - (1 - (p : ℚ) * hOdd q)) := by
      let S := (Finset.Icc 1 (k - 1)).filter (fun j => p ∣ 2 * j - 1)
      let T := (Finset.Icc 1 (k - 1)).filter (fun j => ¬ p ∣ 2 * j - 1)
      have hST : P2 = (∏ j ∈ S, (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) *
          (∏ j ∈ T, (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) := by
        dsimp [P2, S, T]
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (k - 1)) (fun j => p ∣ 2 * j - 1)]
      have hT : PDiv p 2 ((∏ j ∈ T, (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) - 1) := by
        refine PDiv.prod_sub_one hp _ _ fun j hj => ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        have hcop : (2 * j - 1).Coprime p := by
          rw [Nat.coprime_comm]; exact hp.coprime_iff_not_dvd.mpr hj.2
        have hrew : 1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ) - 1 =
            -(((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ)) := by ring
        rw [hrew]; exact ((PDiv.of_nat_pow_dvd (k := 2) dvd_rfl).div_nat_coprime hcop).neg
      have hS_eq : ∏ j ∈ S, (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ)) =
          ∏ i ∈ Finset.range q, (1 + (-(p : ℚ) / ((2 * i + 1 : ℕ) : ℚ))) := by
        refine Finset.prod_bij (fun j _ => ((2 * j - 1) / p - 1) / 2) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          rcases hj.2 with ⟨t, ht⟩
          have ht_odd : t % 2 = 1 := by
            have : (p * t) % 2 = 1 := by omega
            rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
          have hdiv : (2 * j - 1) / p = t := by rw [ht, Nat.mul_div_right _ hp.pos]
          rw [Finset.mem_range, hdiv]
          have hpt : p * t < p * (2 * q + 1) := by
            have h2m : 2 * m + 1 = p := by omega
            have h1 : p * (2 * q + 1) = 2 * (q * p) + p := by ring
            omega
          have : t < 2 * q + 1 := Nat.lt_of_mul_lt_mul_left hpt
          omega
        · intro a ha b hb hab
          rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
          rcases ha.2 with ⟨ta, hta⟩; rcases hb.2 with ⟨tb, htb⟩
          have hta_odd : ta % 2 = 1 := by
            have : (p * ta) % 2 = 1 := by omega
            rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
          have htb_odd : tb % 2 = 1 := by
            have : (p * tb) % 2 = 1 := by omega
            rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
          rw [hta, htb, Nat.mul_div_right _ hp.pos, Nat.mul_div_right _ hp.pos] at hab
          have : ta = tb := by omega
          have : 2 * a - 1 = 2 * b - 1 := by rw [hta, htb, this]
          omega
        · intro i hi
          rw [Finset.mem_range] at hi
          let j := i * p + (p + 1) / 2
          have hj_2 : 2 * j - 1 = p * (2 * i + 1) := by
            have hp1 : 2 * ((p + 1) / 2) = p + 1 := by omega
            have : 2 * j = p * (2 * i + 1) + 1 := by dsimp [j]; linarith
            omega
          have hj_mem : j ∈ S := by
            rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by dsimp [j]; omega, ?_⟩, ⟨2 * i + 1, hj_2⟩⟩
            have hip : (i + 1) * p ≤ q * p := Nat.mul_le_mul_right p hi
            have h2 : i * p + p = (i + 1) * p := by ring
            have h3 : (p + 1) / 2 + 1 ≤ p := by omega
            dsimp [j, k]; omega
          refine ⟨j, hj_mem, ?_⟩
          rw [hj_2, Nat.mul_div_right _ hp.pos]; omega
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          rcases hj.2 with ⟨t, ht⟩
          have ht_odd : t % 2 = 1 := by
            have : (p * t) % 2 = 1 := by omega
            rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
          rw [ht, Nat.mul_div_right _ hp.pos]
          have ht2 : 2 * ((t - 1) / 2) + 1 = t := by omega
          rw [ht2]
          have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have ht0 : (t : ℚ) ≠ 0 := by
            have : 0 < t := by omega
            exact_mod_cast this.ne'
          push_cast; field_simp [hp0, ht0]; ring
      have hS_lin : PDiv p 2 ((∏ i ∈ Finset.range q, (1 + (-(p : ℚ) / ((2 * i + 1 : ℕ) : ℚ)))) -
          1 - ∑ i ∈ Finset.range q, (-(p : ℚ) / ((2 * i + 1 : ℕ) : ℚ))) := by
        simpa using PDiv.prod_one_add_sub_linear (k := 1) hp (Finset.range q)
          (fun i => -(p : ℚ) / ((2 * i + 1 : ℕ) : ℚ)) fun i hi => by
          have hilt : i < q := Finset.mem_range.mp hi
          have hcop : (2 * i + 1).Coprime p := by
            rw [Nat.coprime_comm]
            exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
          exact ((PDiv.of_nat_pow_dvd (k := 1) (by simp)).neg).div_nat_coprime hcop
      have hsum_neg : ∑ i ∈ Finset.range q, (-(p : ℚ) / ((2 * i + 1 : ℕ) : ℚ)) = -(p : ℚ) * hOdd q := by
        unfold hOdd; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_neg] at hS_lin
      have hS_p : PDiv p 2 ((∏ j ∈ S, (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) -
          (1 - (p : ℚ) * hOdd q)) := by
        rw [hS_eq]
        have hrew_s : (∏ i ∈ Finset.range q, (1 + -(p : ℚ) / ((2 * i + 1 : ℕ) : ℚ))) - (1 - (p : ℚ) * hOdd q) =
            (∏ i ∈ Finset.range q, (1 + -(p : ℚ) / ((2 * i + 1 : ℕ) : ℚ))) - 1 - (-(p : ℚ) * hOdd q) := by ring
        rw [hrew_s]; exact hS_lin
      have hS0 : PDiv p 0 (∏ j ∈ S, (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) := by
        have h10 : PDiv p 0 (1 - (p : ℚ) * hOdd q) :=
          (PDiv.natCast p 1).sub hp ((PDiv.natCast p p).mul_zero_left (hOdd_pdiv0 hp hqle))
        have : (∏ j ∈ S, (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) =
            ((∏ j ∈ S, (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) - (1 - (p : ℚ) * hOdd q)) +
            (1 - (p : ℚ) * hOdd q) := by ring
        rw [this]; exact (hS_p.mono (by omega)).add hp h10
      have hrew : P2 - (1 - (p : ℚ) * hOdd q) =
          (∏ j ∈ S, (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) *
            ((∏ j ∈ T, (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) - 1) +
          ((∏ j ∈ S, (1 - ((p ^ 2 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) - (1 - (p : ℚ) * hOdd q)) := by
        rw [hST]; ring
      rw [hrew]
      exact (hS0.mul_zero_left hT).add hp hS_p
    have hk_mod : k % p = r := by
      dsimp [k]; rw [mul_comm q p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hH0 : PDiv p 0 (hNegHalf k) := hNegHalf_pdiv_of_low_digit hp hp2 (by rw [hk_mod]; exact hrle)
    have h2km1_cop : (2 * (k : ℤ) - 1).natAbs.Coprime p := by
      have habs : (2 * (k : ℤ) - 1).natAbs = 2 * k - 1 := by omega
      rw [habs, Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr
        (not_dvd_two_mul_sub_one_of_mod_le hp hp2 (Nat.pos_of_ne_zero hk0) (by rw [hk_mod]; exact hrle))
    have hH2k1 : PDiv p 2 (hNegHalf k * (((p ^ 2 : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ))) := by
      rw [hNegHalf_mul_div_two_k_add_one]
      have h1 : PDiv p 2 (-((p ^ 2 : ℕ) : ℚ) / ((2 * (k : ℤ) - 1 : ℤ) : ℚ)) :=
        ((PDiv.of_nat_pow_dvd (k := 2) dvd_rfl).neg).div_int_coprime h2km1_cop
      exact h1.mul_zero_right (c3_pdiv0 hp hp2)
    have hrest : PDiv p 2 ((1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) * P1 * P2 - (1 - (p : ℚ) * hOdd q)) := by
      have h0 : PDiv p 2 ((1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) - 1) := by
        have : (1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) - 1 = -((p ^ 4 : ℕ) : ℚ) := by push_cast; ring
        rw [this]; exact (PDiv.of_nat_pow_dvd (k := 4) dvd_rfl).neg.mono (by omega)
      have hP10 : PDiv p 0 P1 := by
        have : P1 = (P1 - 1) + 1 := by ring
        rw [this]; exact (hP1.mono (by omega)).add hp (PDiv.natCast p 1)
      have hP20 : PDiv p 0 P2 := by
        have h10 : PDiv p 0 (1 - (p : ℚ) * hOdd q) :=
          (PDiv.natCast p 1).sub hp ((PDiv.natCast p p).mul_zero_left (hOdd_pdiv0 hp hqle))
        have : P2 = (P2 - (1 - (p : ℚ) * hOdd q)) + (1 - (p : ℚ) * hOdd q) := by ring
        rw [this]; exact (hP2_split.mono (by omega)).add hp h10
      have hrew : (1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) * P1 * P2 - (1 - (p : ℚ) * hOdd q) =
          ((1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) - 1) * (P1 * P2) + (P1 - 1) * P2 +
          (P2 - (1 - (p : ℚ) * hOdd q)) := by ring
      rw [hrew]
      exact ((h0.mul_zero_right (hP10.mul_zero_left hP20)).add hp
        (hP1.mul_zero_right hP20)).add hp hP2_split
    have hR0 : PDiv p 0 ((1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) * P1 * P2) := by
      have h10 : PDiv p 0 (1 - (p : ℚ) * hOdd q) :=
        (PDiv.natCast p 1).sub hp ((PDiv.natCast p p).mul_zero_left (hOdd_pdiv0 hp hqle))
      have : (1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) * P1 * P2 =
          ((1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) * P1 * P2 - (1 - (p : ℚ) * hOdd q)) +
          (1 - (p : ℚ) * hOdd q) := by ring
      rw [this]; exact (hrest.mono (by omega)).add hp h10
    have htot : balaTerm n k - hNegHalf k + (p : ℚ) * hOdd q * hNegHalf k =
        hNegHalf k * ((1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) * P1 * P2 - (1 - (p : ℚ) * hOdd q)) +
        (hNegHalf k * (((p ^ 2 : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ))) *
          ((1 - ((p ^ 2 : ℕ) : ℚ) ^ 2) * P1 * P2) := by
      rw [hfac]; ring
    rw [htot]
    exact (hH0.mul_zero_left hrest).add hp (hH2k1.mul_zero_right hR0)
  -- Combine low and high digits over range (n + 1)
  have hsum_diff : PDiv p 2 ((OMA.S_oeis_a108628_c3.a n : ℚ) -
      (∑ k ∈ Finset.range (n + 1), hNegHalf k) +
      (p : ℚ) * (∑ q ∈ Finset.range (m + 1), hOdd q *
        ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r))) := by
    rw [ha_q, ← Finset.sum_sub_distrib]
    have hsplit : ∑ k ∈ Finset.range (n + 1), (balaTerm n k - hNegHalf k) =
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p ≤ m), (balaTerm n k - hNegHalf k)) +
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k % p ≤ m), (balaTerm n k - hNegHalf k)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hH_sum : PDiv p 2 (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k % p ≤ m),
        (balaTerm n k - hNegHalf k)) := by
      refine PDiv.sum hp _ _ fun k hk => ?_
      rw [Finset.mem_filter] at hk
      exact hhigh k hk.1 (by omega)
    have hL_bij : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p ≤ m), (balaTerm n k - hNegHalf k) =
        ∑ q ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
          (balaTerm n (q * p + r) - hNegHalf (q * p + r)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun k _ => (k / p, k % p)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        have hkp : k / p ≤ m := by
          have hdm := Nat.div_add_mod k p
          have hmp : p * (m + 1) = m * p + p := by ring
          have hm : m < p := by omega
          have : p * (k / p) < p * (m + 1) := by omega
          have : k / p < m + 1 := Nat.lt_of_mul_lt_mul_left this
          omega
        omega
      · intro a ha b hb hab
        simp only [Prod.mk.injEq] at hab
        have ha' := Nat.div_add_mod a p
        have hb' := Nat.div_add_mod b p
        rw [hab.1, hab.2] at ha'
        omega
      · intro qr hqr
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hqr
        refine ⟨qr.1 * p + qr.2, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          have hle1 : qr.1 * p ≤ m * p := Nat.mul_le_mul_right p (Nat.lt_succ_iff.mp hqr.1)
          refine ⟨by omega, ?_⟩
          rw [mul_comm qr.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        · ext
          · dsimp; rw [mul_comm qr.1 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
          · dsimp; rw [mul_comm qr.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · intro k _
        have : k / p * p + k % p = k := by rw [mul_comm]; exact Nat.div_add_mod k p
        rw [this]
    have hL_sum : PDiv p 2 ((∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p ≤ m),
        (balaTerm n k - hNegHalf k)) +
        (p : ℚ) * (∑ q ∈ Finset.range (m + 1), hOdd q *
          ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r))) := by
      rw [hL_bij, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine PDiv.sum hp _ _ fun q hq => ?_
      rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine PDiv.sum hp _ _ fun r hr => hlow q hq r hr
    have hrew : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p ≤ m), (balaTerm n k - hNegHalf k)) +
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k % p ≤ m), (balaTerm n k - hNegHalf k)) +
        (p : ℚ) * (∑ q ∈ Finset.range (m + 1), hOdd q *
          ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) =
        ((∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p ≤ m), (balaTerm n k - hNegHalf k)) +
          (p : ℚ) * (∑ q ∈ Finset.range (m + 1), hOdd q *
            ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r))) +
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k % p ≤ m), (balaTerm n k - hNegHalf k)) := by ring
    rw [hrew]; exact hL_sum.add hp hH_sum
  -- Show the O(p) correction term is PDiv p 2!
  have hcorr : PDiv p 2 ((p : ℚ) * (∑ q ∈ Finset.range (m + 1), hOdd q *
      ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r))) := by
    have hfac_mod : PDiv p 1 ((∑ q ∈ Finset.range (m + 1), hOdd q *
        ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) -
        (∑ q ∈ Finset.range (m + 1), c3 q * hOdd q) *
        (∑ r ∈ Finset.range (m + 1), hNegHalf r)) := by
      have hrew : (∑ q ∈ Finset.range (m + 1), hOdd q *
            ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) -
          (∑ q ∈ Finset.range (m + 1), c3 q * hOdd q) *
            (∑ r ∈ Finset.range (m + 1), hNegHalf r) =
          ∑ q ∈ Finset.range (m + 1), hOdd q *
            ∑ r ∈ Finset.range (m + 1), (hNegHalf (q * p + r) - c3 q * hNegHalf r) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      rw [hrew]
      refine PDiv.sum hp _ _ fun q hq => ?_
      have hqle : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hinner : PDiv p 1 (∑ r ∈ Finset.range (m + 1), (hNegHalf (q * p + r) - c3 q * hNegHalf r)) :=
        PDiv.sum hp _ _ fun r hr =>
          hNegHalf_lucas_pdiv1 hp hp2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      simpa using (hOdd_pdiv0 hp hqle).mul hinner
    have hprod1 : PDiv p 1 ((∑ q ∈ Finset.range (m + 1), c3 q * hOdd q) *
        (∑ r ∈ Finset.range (m + 1), hNegHalf r)) := by
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · have hg1 : PDiv p 1 (∑ r ∈ Finset.range (m + 1), hNegHalf r) :=
          (g_p1_pdiv2 hp h1).mono (by omega)
        have hSh0 : PDiv p 0 (∑ q ∈ Finset.range (m + 1), c3 q * hOdd q) :=
          PDiv.sum hp _ _ fun q hq => by
            simpa using (c3_pdiv0 hp hp2).mul (hOdd_pdiv0 hp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)))
        simpa using hSh0.mul hg1
      · have hSh1 := Sh_pdiv1_mod3 hp h3 hp5
        have hg0 : PDiv p 0 (∑ r ∈ Finset.range (m + 1), hNegHalf r) :=
          PDiv.sum hp _ _ fun r hr => hNegHalf_pdiv_of_low_digit hp hp2 (by
            have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [Nat.mod_eq_of_lt (by omega)]; exact hrle)
        simpa using hSh1.mul hg0
    have hsum1 : PDiv p 1 (∑ q ∈ Finset.range (m + 1), hOdd q *
        ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by
      have : (∑ q ∈ Finset.range (m + 1), hOdd q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) =
          ((∑ q ∈ Finset.range (m + 1), hOdd q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) -
            (∑ q ∈ Finset.range (m + 1), c3 q * hOdd q) * (∑ r ∈ Finset.range (m + 1), hNegHalf r)) +
          (∑ q ∈ Finset.range (m + 1), c3 q * hOdd q) * (∑ r ∈ Finset.range (m + 1), hNegHalf r) := by ring
      rw [this]; exact hfac_mod.add hp hprod1
    simpa using (PDiv.of_nat_pow_dvd (k := 1) (by simp)).mul hsum1
  have hg2 := g_p2_pdiv2 hp hp2
  have ha2 : PDiv p 2 (OMA.S_oeis_a108628_c3.a n : ℚ) := by
    have : (OMA.S_oeis_a108628_c3.a n : ℚ) =
        ((OMA.S_oeis_a108628_c3.a n : ℚ) - (∑ k ∈ Finset.range (n + 1), hNegHalf k) +
          (p : ℚ) * (∑ q ∈ Finset.range (m + 1), hOdd q *
            ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r))) +
        (∑ k ∈ Finset.range (n + 1), hNegHalf k) -
        (p : ℚ) * (∑ q ∈ Finset.range (m + 1), hOdd q *
          ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by ring
    rw [this]; exact (hsum_diff.add hp hg2).sub hp hcorr
  exact PDiv.nat_dvd_of_pdiv hp ha2

/-- Shared `r = 3` block decomposition: defines `C3 p q` and shows `balaTerm n k - hNegHalf k`
agrees with `C3 p q * hNegHalf k` mod `p^3` for all `k = q*p + r` with `r ≤ (p-1)/2`,
and is `0 mod p^3` for all `k` with `k % p > (p-1)/2`. -/
private def C3 (p q : ℕ) : ℚ :=
  (∏ i ∈ Finset.range q, (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / (((2 * i + 1) * p : ℕ) : ℚ) ^ 2)) *
  (∏ i ∈ Finset.range q, (1 - ((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ))) - 1

private lemma C3_pdiv1 {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q ≤ (p ^ 2 - 1) / 2) :
    PDiv p 1 (C3 p q) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hval_i : ∀ i ∈ Finset.range q, padicValNat p (2 * i + 1) ≤ 1 := by
    intro i hi
    have hilt : i < q := Finset.mem_range.mp hi
    by_contra hge
    have : p ^ 2 ≤ 2 * i + 1 := le_trans (Nat.pow_le_pow_right hp.pos (by omega))
      (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
    omega
  have hP1 : PDiv p 1 ((∏ i ∈ Finset.range q,
      (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / (((2 * i + 1) * p : ℕ) : ℚ) ^ 2)) - 1) := by
    refine PDiv.prod_sub_one hp _ _ fun i hi => ?_
    have hv := hval_i i hi
    have hrat : PDiv p 2 (((p ^ 6 : ℕ) : ℚ) / ((((2 * i + 1) * p) ^ 2 : ℕ) : ℚ)) := by
      refine PDiv.of_nat_ratio hp (pow_ne_zero 2 (mul_ne_zero (by omega) hp.ne_zero)) ?_
      rw [padicValNat.pow, padicValNat.pow, padicValNat.mul (by omega) hp.ne_zero,
        padicValNat.self hp.one_lt]; omega
    have hrew : 1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / (((2 * i + 1) * p : ℕ) : ℚ) ^ 2 - 1 =
        -(((p ^ 6 : ℕ) : ℚ) / ((((2 * i + 1) * p) ^ 2 : ℕ) : ℚ)) := by push_cast; ring
    rw [hrew]; exact hrat.neg.mono (by omega)
  have hP2 : PDiv p 1 ((∏ i ∈ Finset.range q,
      (1 - ((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ))) - 1) := by
    refine PDiv.prod_sub_one hp _ _ fun i hi => ?_
    have hv := hval_i i hi
    have hrat : PDiv p 1 (((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ)) := by
      refine PDiv.of_nat_ratio hp (mul_ne_zero (by omega) hp.ne_zero) ?_
      rw [padicValNat.pow, padicValNat.mul (by omega) hp.ne_zero,
        padicValNat.self hp.one_lt]; omega
    have hrew : 1 - ((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ) - 1 =
        -(((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ)) := by ring
    rw [hrew]; exact hrat.neg
  set A := ∏ i ∈ Finset.range q, (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / (((2 * i + 1) * p : ℕ) : ℚ) ^ 2)
  set B := ∏ i ∈ Finset.range q, (1 - ((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ))
  have hB0 : PDiv p 0 B := by
    have : B = (B - 1) + 1 := by ring
    rw [this]; exact (hP2.mono (by omega)).add hp (PDiv.natCast p 1)
  have hrew : C3 p q = (A - 1) * B + (B - 1) := by dsimp [C3, A, B]; ring
  rw [hrew]
  exact (hP1.mul_zero_right hB0).add hp hP2

private lemma r3_decomposition {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let m := (p - 1) / 2
    let n := (p ^ 3 - 1) / 2
    PDiv p 3 ((OMA.S_oeis_a108628_c3.a n : ℚ) -
      (∑ k ∈ Finset.range (n + 1), hNegHalf k) -
      ∑ q ∈ Finset.range ((p ^ 2 - 1) / 2 + 1),
        C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  dsimp only
  set m := (p - 1) / 2
  set n := (p ^ 3 - 1) / 2
  set Q := (p ^ 2 - 1) / 2
  have hM : 2 * n + 1 = p ^ 3 := by
    have : p ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hodd]
    omega
  have hnQ : n = Q * p + m := by
    have hp2_odd : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
    have hp3_odd : p ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hodd]
    have : 2 * Q + 1 = p ^ 2 := by omega
    have : 2 * m + 1 = p := by omega
    have : 2 * (Q * p + m) + 1 = p ^ 3 := by nlinarith
    omega
  have hval_j : ∀ j, 1 ≤ j → j ≤ n → padicValNat p (2 * j - 1) ≤ 2 := by
    intro j hj1 hjn
    by_contra hge
    have : p ^ 3 ≤ 2 * j - 1 := le_trans (Nat.pow_le_pow_right hp.pos (by omega))
      (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
    omega
  have ha_q : (OMA.S_oeis_a108628_c3.a n : ℚ) = ∑ k ∈ Finset.range (n + 1), balaTerm n k := by
    rw [a_eq_bala]; unfold balaTerm; push_cast; rfl
  -- High digits: k % p > m → PDiv p 3 (balaTerm n k - hNegHalf k)
  have hhigh : ∀ k ∈ Finset.range (n + 1), m < k % p →
      PDiv p 3 (balaTerm n k - hNegHalf k) := by
    intro k hk hr
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0; simp at hr
    have hH2 := (hNegHalf_pdiv_of_high_digit hp hp2 hr hkle).1
    have hfac := balaTerm_eq_hNegHalf_mul n k hk_pos
    simp only [hM] at hfac
    set P1 := ∏ j ∈ Finset.Icc 2 k, (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2)
    set P2 := ∏ j ∈ Finset.Icc 1 (k - 1), (1 - ((p ^ 3 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))
    have hP1 : PDiv p 1 (P1 - 1) := by
      refine PDiv.prod_sub_one hp _ _ fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hv := hval_j j (by omega) (by omega)
      have hrat : PDiv p 2 (((p ^ 6 : ℕ) : ℚ) / (((2 * j - 1) ^ 2 : ℕ) : ℚ)) := by
        refine PDiv.of_nat_ratio hp (pow_ne_zero 2 (by omega)) ?_
        rw [padicValNat.pow, padicValNat.pow, padicValNat.self hp.one_lt]; omega
      have hrew : 1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2 - 1 =
          -(((p ^ 6 : ℕ) : ℚ) / (((2 * j - 1) ^ 2 : ℕ) : ℚ)) := by push_cast; ring
      rw [hrew]; exact hrat.neg.mono (by omega)
    have hP2 : PDiv p 1 (P2 - 1) := by
      refine PDiv.prod_sub_one hp _ _ fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hv := hval_j j hj.1 (by omega)
      have hrat : PDiv p 1 (((p ^ 3 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ)) := by
        refine PDiv.of_nat_ratio hp (by omega) ?_
        rw [padicValNat.pow, padicValNat.self hp.one_lt]; omega
      have hrew : 1 - ((p ^ 3 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ) - 1 =
          -(((p ^ 3 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ)) := by ring
      rw [hrew]; exact hrat.neg
    have hrest : PDiv p 1 ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2 - 1) := by
      have h0 : PDiv p 1 ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) - 1) := by
        have : (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) - 1 = -((p ^ 6 : ℕ) : ℚ) := by push_cast; ring
        rw [this]; exact (PDiv.of_nat_pow_dvd (k := 6) dvd_rfl).neg.mono (by omega)
      have hP10 : PDiv p 0 P1 := by
        have : P1 = (P1 - 1) + 1 := by ring
        rw [this]; exact (hP1.mono (by omega)).add hp (PDiv.natCast p 1)
      have hP20 : PDiv p 0 P2 := by
        have : P2 = (P2 - 1) + 1 := by ring
        rw [this]; exact (hP2.mono (by omega)).add hp (PDiv.natCast p 1)
      have hrew : (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2 - 1 =
          ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) - 1) * (P1 * P2) + (P1 - 1) * P2 + (P2 - 1) := by ring
      rw [hrew]
      exact ((h0.mul_zero_right (hP10.mul_zero_left hP20)).add hp
        (hP1.mul_zero_right hP20)).add hp hP2
    have hR0 : PDiv p 0 ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2) := by
      have : (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2 =
          ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2 - 1) + 1 := by ring
      rw [this]; exact (hrest.mono (by omega)).add hp (PDiv.natCast p 1)
    have hH2k1 : PDiv p 3 (hNegHalf k * (((p ^ 3 : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ))) := by
      rw [hNegHalf_mul_div_two_k_add_one]
      have hv := hval_j k hk_pos hkle
      have hrat : PDiv p 1 (((p ^ 3 : ℕ) : ℚ) / ((2 * k - 1 : ℕ) : ℚ)) := by
        refine PDiv.of_nat_ratio hp (by omega) ?_
        rw [padicValNat.pow, padicValNat.self hp.one_lt]; omega
      have hch1 : 1 ≤ padicValNat p (Nat.choose (2 * k) k) := by
        simpa using padicValNat_choose_two_mul_ge hp {1} (by simp) (by simp; omega)
      have h64 : (64 ^ k).Coprime p := by
        have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
        have h64p : Nat.Coprime 64 p := by rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact this.pow_left 6
        exact h64p.pow_left k
      have hc3_3 : PDiv p 3 (c3 k) := by
        have hrew : c3 k = (((Nat.choose (2 * k) k) ^ 3 : ℕ) : ℚ) / ((64 ^ k : ℕ) : ℚ) := by
          unfold c3; push_cast; ring
        rw [hrew]
        refine (PDiv.of_nat_pow_val hp (pow_ne_zero 3 (Nat.choose_pos (by omega)).ne') ?_).div_nat_coprime h64
        rw [padicValNat.pow]; omega
      have hcast : ((2 * (k : ℤ) - 1 : ℤ) : ℚ) = ((2 * k - 1 : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast, neg_div]
      exact (hrat.neg.mul hc3_3).mono (by omega)
    have htot : balaTerm n k - hNegHalf k =
        hNegHalf k * ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2 - 1) +
        (hNegHalf k * (((p ^ 3 : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ))) *
          ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2) := by
      rw [hfac]; ring
    rw [htot]
    have hmul1 : PDiv p 3 (hNegHalf k * ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2 - 1)) := by
      simpa using hH2.mul hrest
    exact hmul1.add hp (hH2k1.mul_zero_right hR0)
  -- Low digits: k = q * p + r with q ≤ Q, r ≤ m
  have hlow : ∀ q ∈ Finset.range (Q + 1), ∀ r ∈ Finset.range (m + 1),
      PDiv p 3 (balaTerm n (q * p + r) - hNegHalf (q * p + r) - C3 p q * hNegHalf (q * p + r)) := by
    intro q hq r hr
    have hqle : q ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set k := q * p + r
    have hkle : k ≤ n := by
      have : q * p ≤ Q * p := Nat.mul_le_mul_right p hqle
      omega
    rcases eq_or_ne k 0 with hk0 | hk0
    · have hq0 : q = 0 := by
        by_contra h; have : p ≤ q * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero h); omega
      have hr0 : r = 0 := by omega
      subst hq0; subst hr0
      simp [k, balaTerm, hNegHalf, C3]; norm_num; exact PDiv.zero p 3
    have hfac := balaTerm_eq_hNegHalf_mul n k (Nat.pos_of_ne_zero hk0)
    simp only [hM] at hfac
    set P1 := ∏ j ∈ Finset.Icc 2 k, (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2)
    set P2 := ∏ j ∈ Finset.Icc 1 (k - 1), (1 - ((p ^ 3 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))
    set A1 := ∏ i ∈ Finset.range q, (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / (((2 * i + 1) * p : ℕ) : ℚ) ^ 2)
    set A2 := ∏ i ∈ Finset.range q, (1 - ((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ))
    -- Bijection: {j ∈ Icc 2 k : p ∣ 2j-1} ≅ range q AND {j ∈ Icc 1 (k-1) : p ∣ 2j-1} ≅ range q!
    -- Wait: check if j = k can have p ∣ (2k - 1)! NO! Because k % p = r ≤ m, so p ∤ (2k - 1)!
    -- And j = 1 has 2j - 1 = 1, so p ∤ 1!
    have h2km1_not_dvd : ¬ p ∣ 2 * k - 1 :=
      not_dvd_two_mul_sub_one_of_mod_le hp hp2 (Nat.pos_of_ne_zero hk0) (by
        dsimp [k]; rw [mul_comm q p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact hrle)
    have hbij_gen : ∀ (s : Finset ℕ),
        (∀ j, j ∈ s ↔ 1 ≤ j ∧ j ≤ k ∧ p ∣ 2 * j - 1) →
        ∀ f : ℕ → ℚ, (∏ j ∈ s, f (2 * j - 1)) = ∏ i ∈ Finset.range q, f ((2 * i + 1) * p) := by
      intro s hs f
      refine Finset.prod_bij (fun j _ => ((2 * j - 1) / p - 1) / 2) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨hj1, hjk, ⟨t, ht⟩⟩ := (hs j).mp hj
        have hjlt : j < k := lt_of_le_of_ne hjk (fun heq => by subst heq; exact h2km1_not_dvd ⟨t, ht⟩)
        have ht_odd : t % 2 = 1 := by
          have : (p * t) % 2 = 1 := by omega
          rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
        rw [ht, Nat.mul_div_right _ hp.pos, Finset.mem_range]
        have hlt_pt : p * t < p * (2 * q + 1) := by
          have h2m : 2 * m + 1 = p := by omega
          have h1 : p * (2 * q + 1) = 2 * (q * p) + p := by ring
          omega
        have : t < 2 * q + 1 := Nat.lt_of_mul_lt_mul_left hlt_pt
        omega
      · intro a ha b hb hab
        obtain ⟨ha1, _, ⟨ta, hta⟩⟩ := (hs a).mp ha
        obtain ⟨hb1, _, ⟨tb, htb⟩⟩ := (hs b).mp hb
        have hta_odd : ta % 2 = 1 := by
          have : (p * ta) % 2 = 1 := by omega
          rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
        have htb_odd : tb % 2 = 1 := by
          have : (p * tb) % 2 = 1 := by omega
          rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
        rw [hta, htb, Nat.mul_div_right _ hp.pos, Nat.mul_div_right _ hp.pos] at hab
        have htab : ta = tb := by omega
        have : 2 * a - 1 = 2 * b - 1 := by rw [hta, htb, htab]
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        let j := i * p + (p + 1) / 2
        have hp1 : 2 * ((p + 1) / 2) = p + 1 := by omega
        have hj_2 : 2 * j - 1 = p * (2 * i + 1) := by
          have : 2 * j = p * (2 * i + 1) + 1 := by dsimp [j]; linarith
          omega
        have hle_k : j ≤ k := by
          have h1 : (i + 1) * p ≤ q * p := Nat.mul_le_mul_right p hi
          have h2 : i * p + p = (i + 1) * p := by ring
          have h3 : (p + 1) / 2 ≤ p := by omega
          dsimp [j, k]; omega
        have hj_mem : j ∈ s := (hs j).mpr ⟨by dsimp [j]; omega, hle_k, ⟨2 * i + 1, hj_2⟩⟩
        refine ⟨j, hj_mem, ?_⟩
        rw [hj_2, Nat.mul_div_right _ hp.pos]; omega
      · intro j hj
        obtain ⟨hj1, _, ⟨t, ht⟩⟩ := (hs j).mp hj
        have ht_odd : t % 2 = 1 := by
          have : (p * t) % 2 = 1 := by omega
          rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
        rw [ht, Nat.mul_div_right _ hp.pos]
        have : (2 * ((t - 1) / 2) + 1) * p = p * t := by
          have : 2 * ((t - 1) / 2) + 1 = t := by omega
          rw [this, mul_comm]
        rw [this]
    have hP1_diff : PDiv p 3 (P1 - A1) := by
      let S1 := (Finset.Icc 2 k).filter (fun j => p ∣ 2 * j - 1)
      let T1 := (Finset.Icc 2 k).filter (fun j => ¬ p ∣ 2 * j - 1)
      have hsplit : P1 = (∏ j ∈ S1, (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2)) *
          (∏ j ∈ T1, (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2)) := by
        dsimp [P1, S1, T1]
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 2 k) (fun j => p ∣ 2 * j - 1)]
      have hS1_eq : (∏ j ∈ S1, (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2)) = A1 := by
        refine hbij_gen S1 (fun j => ?_) (fun t => 1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / (t : ℚ) ^ 2)
        simp only [S1, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hd⟩; exact ⟨by omega, h2, hd⟩
        · rintro ⟨h1, h2, hd⟩
          refine ⟨⟨?_, h2⟩, hd⟩
          by_contra hlt
          have hj1 : j = 1 := by omega
          subst hj1; simp at hd; exact hp.ne_one hd
      have hT1 : PDiv p 3 ((∏ j ∈ T1, (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2)) - 1) := by
        refine PDiv.prod_sub_one hp _ _ fun j hj => ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        have hcop : (2 * j - 1).Coprime p := by
          rw [Nat.coprime_comm]; exact hp.coprime_iff_not_dvd.mpr hj.2
        have hrew : 1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / ((2 * j - 1 : ℕ) : ℚ) ^ 2 - 1 =
            -(((p ^ 6 : ℕ) : ℚ) / (((2 * j - 1) ^ 2 : ℕ) : ℚ)) := by push_cast; ring
        rw [hrew]
        exact ((PDiv.of_nat_pow_dvd (k := 6) dvd_rfl).div_nat_coprime (hcop.pow_left 2)).neg.mono (by omega)
      have hA10 : PDiv p 0 A1 := by
        refine PDiv.prod _ _ fun i hi => ?_
        have hilt : i < q := Finset.mem_range.mp hi
        have hv : padicValNat p (2 * i + 1) ≤ 1 := by
          by_contra hge
          have : p ^ 2 ≤ 2 * i + 1 := le_trans (Nat.pow_le_pow_right hp.pos (by omega))
            (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
          omega
        have hrat : PDiv p 0 (((p ^ 6 : ℕ) : ℚ) / ((((2 * i + 1) * p) ^ 2 : ℕ) : ℚ)) := by
          refine PDiv.of_nat_ratio hp (pow_ne_zero 2 (mul_ne_zero (by omega) hp.ne_zero)) ?_
          rw [padicValNat.pow, padicValNat.pow, padicValNat.mul (by omega) hp.ne_zero,
            padicValNat.self hp.one_lt]; omega
        have hrew : 1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / (((2 * i + 1) * p : ℕ) : ℚ) ^ 2 =
            1 - (((p ^ 6 : ℕ) : ℚ) / ((((2 * i + 1) * p) ^ 2 : ℕ) : ℚ)) := by push_cast; ring
        rw [hrew]; exact (PDiv.natCast p 1).sub hp hrat
      rw [hsplit, hS1_eq, show A1 * (∏ j ∈ T1, _) - A1 = A1 * ((∏ j ∈ T1, _) - 1) by ring]
      simpa using hA10.mul hT1
    have hP2_diff : PDiv p 3 (P2 - A2) := by
      let S2 := (Finset.Icc 1 (k - 1)).filter (fun j => p ∣ 2 * j - 1)
      let T2 := (Finset.Icc 1 (k - 1)).filter (fun j => ¬ p ∣ 2 * j - 1)
      have hsplit : P2 = (∏ j ∈ S2, (1 - ((p ^ 3 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) *
          (∏ j ∈ T2, (1 - ((p ^ 3 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) := by
        dsimp [P2, S2, T2]
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (k - 1)) (fun j => p ∣ 2 * j - 1)]
      have hS2_eq : (∏ j ∈ S2, (1 - ((p ^ 3 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) = A2 := by
        refine hbij_gen S2 (fun j => ?_) (fun t => 1 - ((p ^ 3 : ℕ) : ℚ) / (t : ℚ))
        simp only [S2, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hd⟩; exact ⟨h1, by omega, hd⟩
        · rintro ⟨h1, h2, hd⟩
          refine ⟨⟨h1, ?_⟩, hd⟩
          have hne : j ≠ k := fun heq => by subst heq; exact h2km1_not_dvd hd
          omega
      have hT2 : PDiv p 3 ((∏ j ∈ T2, (1 - ((p ^ 3 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ))) - 1) := by
        refine PDiv.prod_sub_one hp _ _ fun j hj => ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        have hcop : (2 * j - 1).Coprime p := by
          rw [Nat.coprime_comm]; exact hp.coprime_iff_not_dvd.mpr hj.2
        have hrew : 1 - ((p ^ 3 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ) - 1 =
            -(((p ^ 3 : ℕ) : ℚ) / ((2 * j - 1 : ℕ) : ℚ)) := by ring
        rw [hrew]; exact ((PDiv.of_nat_pow_dvd (k := 3) dvd_rfl).div_nat_coprime hcop).neg
      have hA20 : PDiv p 0 A2 := by
        refine PDiv.prod _ _ fun i hi => ?_
        have hilt : i < q := Finset.mem_range.mp hi
        have hv : padicValNat p (2 * i + 1) ≤ 1 := by
          by_contra hge
          have : p ^ 2 ≤ 2 * i + 1 := le_trans (Nat.pow_le_pow_right hp.pos (by omega))
            (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
          omega
        have hrat : PDiv p 0 (((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ)) := by
          refine PDiv.of_nat_ratio hp (mul_ne_zero (by omega) hp.ne_zero) ?_
          rw [padicValNat.pow, padicValNat.mul (by omega) hp.ne_zero,
            padicValNat.self hp.one_lt]; omega
        exact (PDiv.natCast p 1).sub hp hrat
      rw [hsplit, hS2_eq, show A2 * (∏ j ∈ T2, _) - A2 = A2 * ((∏ j ∈ T2, _) - 1) by ring]
      simpa using hA20.mul hT2
    have hA10 : PDiv p 0 A1 := by
      have : A1 = A1 - 0 := by ring
      -- Already proved inline above; derive from C3_pdiv1? No, simple prod:
      refine PDiv.prod _ _ fun i hi => ?_
      have hilt : i < q := Finset.mem_range.mp hi
      have hv : padicValNat p (2 * i + 1) ≤ 1 := by
        by_contra hge
        have : p ^ 2 ≤ 2 * i + 1 := le_trans (Nat.pow_le_pow_right hp.pos (by omega))
          (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
        omega
      have hrat : PDiv p 0 (((p ^ 6 : ℕ) : ℚ) / ((((2 * i + 1) * p) ^ 2 : ℕ) : ℚ)) := by
        refine PDiv.of_nat_ratio hp (pow_ne_zero 2 (mul_ne_zero (by omega) hp.ne_zero)) ?_
        rw [padicValNat.pow, padicValNat.pow, padicValNat.mul (by omega) hp.ne_zero,
          padicValNat.self hp.one_lt]; omega
      have hrew : 1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / (((2 * i + 1) * p : ℕ) : ℚ) ^ 2 =
          1 - (((p ^ 6 : ℕ) : ℚ) / ((((2 * i + 1) * p) ^ 2 : ℕ) : ℚ)) := by push_cast; ring
      rw [hrew]; exact (PDiv.natCast p 1).sub hp hrat
    have hA20 : PDiv p 0 A2 := by
      refine PDiv.prod _ _ fun i hi => ?_
      have hilt : i < q := Finset.mem_range.mp hi
      have hv : padicValNat p (2 * i + 1) ≤ 1 := by
        by_contra hge
        have : p ^ 2 ≤ 2 * i + 1 := le_trans (Nat.pow_le_pow_right hp.pos (by omega))
          (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
        omega
      have hrat : PDiv p 0 (((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ)) := by
        refine PDiv.of_nat_ratio hp (mul_ne_zero (by omega) hp.ne_zero) ?_
        rw [padicValNat.pow, padicValNat.mul (by omega) hp.ne_zero,
          padicValNat.self hp.one_lt]; omega
      exact (PDiv.natCast p 1).sub hp hrat
    have hP10 : PDiv p 0 P1 := by
      have : P1 = (P1 - A1) + A1 := by ring
      rw [this]; exact (hP1_diff.mono (by omega)).add hp hA10
    have hP20 : PDiv p 0 P2 := by
      have : P2 = (P2 - A2) + A2 := by ring
      rw [this]; exact (hP2_diff.mono (by omega)).add hp hA20
    have hrest : PDiv p 3 ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2 - A1 * A2) := by
      have h0 : PDiv p 3 ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) - 1) := by
        have : (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) - 1 = -((p ^ 6 : ℕ) : ℚ) := by push_cast; ring
        rw [this]; exact (PDiv.of_nat_pow_dvd (k := 6) dvd_rfl).neg.mono (by omega)
      have hrew : (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2 - A1 * A2 =
          ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) - 1) * (P1 * P2) + (P1 - A1) * P2 + A1 * (P2 - A2) := by ring
      rw [hrew]
      exact ((h0.mul_zero_right (hP10.mul_zero_left hP20)).add hp
        (hP1_diff.mul_zero_right hP20)).add hp (hA10.mul_zero_left hP2_diff)
    have hR0 : PDiv p 0 ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2) := by
      have : (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2 =
          ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2 - A1 * A2) + A1 * A2 := by ring
      rw [this]; exact (hrest.mono (by omega)).add hp (hA10.mul_zero_left hA20)
    have hH0 : PDiv p 0 (hNegHalf k) := hNegHalf_pdiv_of_low_digit hp hp2 (by
      dsimp [k]; rw [mul_comm q p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact hrle)
    have h2km1_cop : (2 * (k : ℤ) - 1).natAbs.Coprime p := by
      have habs : (2 * (k : ℤ) - 1).natAbs = 2 * k - 1 := by omega
      rw [habs, Nat.coprime_comm]; exact hp.coprime_iff_not_dvd.mpr h2km1_not_dvd
    have hH2k1 : PDiv p 3 (hNegHalf k * (((p ^ 3 : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ))) := by
      rw [hNegHalf_mul_div_two_k_add_one]
      have h1 : PDiv p 3 (-((p ^ 3 : ℕ) : ℚ) / ((2 * (k : ℤ) - 1 : ℤ) : ℚ)) :=
        ((PDiv.of_nat_pow_dvd (k := 3) dvd_rfl).neg).div_int_coprime h2km1_cop
      simpa using h1.mul (c3_pdiv0 hp hp2)
    have htot : balaTerm n k - hNegHalf k - C3 p q * hNegHalf k =
        hNegHalf k * ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2 - A1 * A2) +
        (hNegHalf k * (((p ^ 3 : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ))) *
          ((1 - ((p ^ 3 : ℕ) : ℚ) ^ 2) * P1 * P2) := by
      rw [hfac]; dsimp [C3, A1, A2]; ring
    rw [htot]
    exact (hH0.mul_zero_left hrest).add hp (hH2k1.mul_zero_right hR0)
  -- Sum over range (n + 1), splitting into k % p ≤ m and k % p > m
  rw [ha_q, ← Finset.sum_sub_distrib]
  have hsplit : ∑ k ∈ Finset.range (n + 1), (balaTerm n k - hNegHalf k) =
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p ≤ m), (balaTerm n k - hNegHalf k)) +
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k % p ≤ m), (balaTerm n k - hNegHalf k)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have hH_sum : PDiv p 3 (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k % p ≤ m),
      (balaTerm n k - hNegHalf k)) := by
    refine PDiv.sum hp _ _ fun k hk => ?_
    rw [Finset.mem_filter] at hk; exact hhigh k hk.1 (by omega)
  have hL_bij : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p ≤ m), (balaTerm n k - hNegHalf k) =
      ∑ q ∈ Finset.range (Q + 1), ∑ r ∈ Finset.range (m + 1),
        (balaTerm n (q * p + r) - hNegHalf (q * p + r)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun k _ => (k / p, k % p)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hdiv_lt : p * (k / p) < p * (Q + 1) := by
        have := Nat.div_add_mod k p
        have hQp : p * (Q + 1) = Q * p + p := by ring
        have hmp : m < p := by omega
        omega
      have : k / p < Q + 1 := Nat.lt_of_mul_lt_mul_left hdiv_lt
      omega
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      have ha' := Nat.div_add_mod a p; have hb' := Nat.div_add_mod b p
      rw [hab.1, hab.2] at ha'; omega
    · intro qr hqr
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hqr
      refine ⟨qr.1 * p + qr.2, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        have hle_n : qr.1 * p + qr.2 ≤ n := by
          have : qr.1 * p ≤ Q * p := Nat.mul_le_mul_right p (by omega)
          omega
        refine ⟨by omega, ?_⟩
        rw [mul_comm qr.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      · ext
        · dsimp; rw [mul_comm qr.1 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
        · dsimp; rw [mul_comm qr.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · intro k _
      have : k / p * p + k % p = k := by rw [mul_comm]; exact Nat.div_add_mod k p
      rw [this]
  have hL_sum : PDiv p 3 ((∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p ≤ m),
      (balaTerm n k - hNegHalf k)) -
      ∑ q ∈ Finset.range (Q + 1), C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by
    rw [hL_bij, ← Finset.sum_sub_distrib]
    refine PDiv.sum hp _ _ fun q hq => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact PDiv.sum hp _ _ fun r hr => hlow q hq r hr
  have hrew : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p ≤ m), (balaTerm n k - hNegHalf k)) +
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k % p ≤ m), (balaTerm n k - hNegHalf k)) -
      ∑ q ∈ Finset.range (Q + 1), C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r) =
      ((∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % p ≤ m), (balaTerm n k - hNegHalf k)) -
        ∑ q ∈ Finset.range (Q + 1), C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) +
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k % p ≤ m), (balaTerm n k - hNegHalf k)) := by ring
  rw [hrew]; exact hL_sum.add hp hH_sum

/-- Conjecture 2: `a((p ^ 3 - 1) / 2) ≡ 0 (mod p ^ 3)` for primes `p ≡ 1 (mod 4)`. -/
private lemma conj2 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    p ^ 3 ∣ OMA.S_oeis_a108628_c3.a ((p ^ 3 - 1) / 2) := by
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 2
  set n := (p ^ 3 - 1) / 2
  set Q := (p ^ 2 - 1) / 2
  have hdec := r3_decomposition hp hp2
  have hg3 := g_p3_pdiv3 hp hp4
  have hCsum : PDiv p 3 (∑ q ∈ Finset.range (Q + 1),
      C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by
    refine PDiv.sum hp _ _ fun q hq => ?_
    have hqle : q ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have h1 := C3_pdiv1 hp hp2 hqle
    have h2 := g_block_pdiv2 hp hp4 q
    simpa using h1.mul h2
  have ha3 : PDiv p 3 (OMA.S_oeis_a108628_c3.a n : ℚ) := by
    have : (OMA.S_oeis_a108628_c3.a n : ℚ) =
        ((OMA.S_oeis_a108628_c3.a n : ℚ) - (∑ k ∈ Finset.range (n + 1), hNegHalf k) -
          ∑ q ∈ Finset.range (Q + 1), C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) +
        (∑ k ∈ Finset.range (n + 1), hNegHalf k) +
        (∑ q ∈ Finset.range (Q + 1), C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by ring
    rw [this]; exact (hdec.add hp hg3).add hp hCsum
  exact PDiv.nat_dvd_of_pdiv hp ha3

/-- Conjecture 3: `a((p ^ 3 - 1) / 2) ≡ 0 (mod p ^ 2)` for primes `p ≡ 3 (mod 4)` (including `p = 3`). -/
private lemma conj3 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    p ^ 2 ∣ OMA.S_oeis_a108628_c3.a ((p ^ 3 - 1) / 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set m := (p - 1) / 2
  set n := (p ^ 3 - 1) / 2
  set Q := (p ^ 2 - 1) / 2
  have hQm : Q = m * p + m := by
    have hp2_odd : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
    have : 2 * m + 1 = p := by omega
    have : 2 * (m * p + m) + 1 = p ^ 2 := by nlinarith
    omega
  have hdec := (r3_decomposition hp hp2).mono (by omega : 2 ≤ 3)
  have hg2 := g_p3_mod3_pdiv2 hp hp4
  -- Define C3_2 q2 = (∏ j ∈ range q2, (1 - p / (2*j + 1))) - 1
  let C3_2 : ℕ → ℚ := fun q2 =>
    (∏ j ∈ Finset.range q2, (1 - (p : ℚ) / ((2 * j + 1 : ℕ) : ℚ))) - 1
  have hC32_p1 : ∀ q2 ≤ m, PDiv p 1 (C3_2 q2) := by
    intro q2 hq2
    refine PDiv.prod_sub_one hp _ _ fun j hj => ?_
    have hjlt : j < q2 := Finset.mem_range.mp hj
    have hcop : (2 * j + 1).Coprime p := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
    have hrew : 1 - (p : ℚ) / ((2 * j + 1 : ℕ) : ℚ) - 1 = -((p : ℚ) / ((2 * j + 1 : ℕ) : ℚ)) := by ring
    rw [hrew]; exact ((PDiv.of_nat_pow_dvd (k := 1) (by simp)).div_nat_coprime hcop).neg
  -- For q with q % p > m: hNegHalf (q*p + r) is PDiv p 3 (from carry at level 2!)
  have hq_high : ∀ q ∈ Finset.range (Q + 1), m < q % p →
      PDiv p 2 (C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by
    intro q hq hqm
    have hqle : q ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have h1 := C3_pdiv1 hp hp2 hqle
    have h2 : PDiv p 1 (∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by
      refine PDiv.sum hp _ _ fun r hr => ?_
      have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      -- Use Lucas: hNegHalf (q*p + r) ≡ c3 q * hNegHalf r (mod p), and p ∣ C(2q, q) since q % p > m!
      have hluc := hNegHalf_lucas_pdiv1 (q := q) hp hp2 hrle
      have hch1 : 1 ≤ padicValNat p (Nat.choose (2 * q) q) := by
        simpa using padicValNat_choose_two_mul_ge hp {1} (by simp) (by simp; omega)
      have h64 : (64 ^ q).Coprime p := by
        have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
        have h64p : Nat.Coprime 64 p := by rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact this.pow_left 6
        exact h64p.pow_left q
      have hc3_1 : PDiv p 1 (c3 q) := by
        have hrew : c3 q = (((Nat.choose (2 * q) q) ^ 3 : ℕ) : ℚ) / ((64 ^ q : ℕ) : ℚ) := by
          unfold c3; push_cast; ring
        rw [hrew]
        refine ((PDiv.of_nat_pow_val hp (pow_ne_zero 3 (Nat.choose_pos (by omega)).ne') ?_).div_nat_coprime h64).mono (by omega)
        rw [padicValNat.pow]; omega
      have hHr0 := hNegHalf_pdiv_of_low_digit (k := r) hp hp2 (by rw [Nat.mod_eq_of_lt (by omega)]; exact hrle)
      have hrew : hNegHalf (q * p + r) = (hNegHalf (q * p + r) - c3 q * hNegHalf r) + c3 q * hNegHalf r := by ring
      rw [hrew]; exact hluc.add hp (hc3_1.mul_zero_right hHr0)
    simpa using h1.mul h2
  -- For q = q2 * p + q1 with q2 ≤ m, q1 ≤ m: PDiv p 2 (C3 p q - C3_2 q2)
  have hC3_approx : ∀ q2 ≤ m, ∀ q1 ≤ m, PDiv p 2 (C3 p (q2 * p + q1) - C3_2 q2) := by
    intro q2 hq2 q1 hq1
    set q := q2 * p + q1
    have hqle : q ≤ Q := by
      have : q2 * p ≤ m * p := Nat.mul_le_mul_right p hq2
      omega
    have hval_i : ∀ i ∈ Finset.range q, padicValNat p (2 * i + 1) ≤ 1 := by
      intro i hi
      have hilt : i < q := Finset.mem_range.mp hi
      by_contra hge
      have : p ^ 2 ≤ 2 * i + 1 := le_trans (Nat.pow_le_pow_right hp.pos (by omega))
        (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
      omega
    set A1 := ∏ i ∈ Finset.range q, (1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / (((2 * i + 1) * p : ℕ) : ℚ) ^ 2)
    set A2 := ∏ i ∈ Finset.range q, (1 - ((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ))
    have hA1 : PDiv p 2 (A1 - 1) := by
      refine PDiv.prod_sub_one hp _ _ fun i hi => ?_
      have hv := hval_i i hi
      have hrat : PDiv p 2 (((p ^ 6 : ℕ) : ℚ) / ((((2 * i + 1) * p) ^ 2 : ℕ) : ℚ)) := by
        refine PDiv.of_nat_ratio hp (pow_ne_zero 2 (mul_ne_zero (by omega) hp.ne_zero)) ?_
        rw [padicValNat.pow, padicValNat.pow, padicValNat.mul (by omega) hp.ne_zero,
          padicValNat.self hp.one_lt]; omega
      have hrew : 1 - ((p ^ 3 : ℕ) : ℚ) ^ 2 / (((2 * i + 1) * p : ℕ) : ℚ) ^ 2 - 1 =
          -(((p ^ 6 : ℕ) : ℚ) / ((((2 * i + 1) * p) ^ 2 : ℕ) : ℚ)) := by push_cast; ring
      rw [hrew]; exact hrat.neg
    have hA2 : PDiv p 2 (A2 - (C3_2 q2 + 1)) := by
      let S := (Finset.range q).filter (fun i => p ∣ 2 * i + 1)
      let T := (Finset.range q).filter (fun i => ¬ p ∣ 2 * i + 1)
      have hsplit : A2 = (∏ i ∈ S, (1 - ((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ))) *
          (∏ i ∈ T, (1 - ((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ))) := by
        dsimp [A2, S, T]
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range q) (fun i => p ∣ 2 * i + 1)]
      have hT : PDiv p 2 ((∏ i ∈ T, (1 - ((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ))) - 1) := by
        refine PDiv.prod_sub_one hp _ _ fun i hi => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hi
        have hcop : (2 * i + 1).Coprime p := by
          rw [Nat.coprime_comm]; exact hp.coprime_iff_not_dvd.mpr hi.2
        have hrew : 1 - ((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ) - 1 =
            -(((p ^ 2 : ℕ) : ℚ) / ((2 * i + 1 : ℕ) : ℚ)) := by
          have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
          push_cast; field_simp [hp0]; ring
        rw [hrew]; exact ((PDiv.of_nat_pow_dvd (k := 2) dvd_rfl).div_nat_coprime hcop).neg
      have hS_eq : (∏ i ∈ S, (1 - ((p ^ 3 : ℕ) : ℚ) / (((2 * i + 1) * p : ℕ) : ℚ))) = C3_2 q2 + 1 := by
        have hrhs : C3_2 q2 + 1 = ∏ j ∈ Finset.range q2, (1 - (p : ℚ) / ((2 * j + 1 : ℕ) : ℚ)) := by
          dsimp [C3_2]; ring
        rw [hrhs]
        refine Finset.prod_bij (fun i _ => ((2 * i + 1) / p - 1) / 2) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rcases hi.2 with ⟨t, ht⟩
          have ht_odd : t % 2 = 1 := by
            have : (p * t) % 2 = 1 := by omega
            rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
          rw [ht, Nat.mul_div_right _ hp.pos, Finset.mem_range]
          have hlt_pt : p * t < p * (2 * q2 + 1) := by
            have h2m : 2 * m + 1 = p := by omega
            have h1 : p * (2 * q2 + 1) = 2 * (q2 * p) + p := by ring
            omega
          have : t < 2 * q2 + 1 := Nat.lt_of_mul_lt_mul_left hlt_pt
          omega
        · intro a ha b hb hab
          rw [Finset.mem_filter, Finset.mem_range] at ha hb
          rcases ha.2 with ⟨ta, hta⟩; rcases hb.2 with ⟨tb, htb⟩
          have hta_odd : ta % 2 = 1 := by
            have : (p * ta) % 2 = 1 := by omega
            rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
          have htb_odd : tb % 2 = 1 := by
            have : (p * tb) % 2 = 1 := by omega
            rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
          rw [hta, htb, Nat.mul_div_right _ hp.pos, Nat.mul_div_right _ hp.pos] at hab
          have htab : ta = tb := by omega
          have : 2 * a + 1 = 2 * b + 1 := by rw [hta, htb, htab]
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          let i := j * p + m
          have h2m : 2 * m + 1 = p := by omega
          have hi_2 : 2 * i + 1 = p * (2 * j + 1) := by dsimp [i]; linarith
          have hi_lt : i < q := by
            have h1 : (j + 1) * p ≤ q2 * p := Nat.mul_le_mul_right p hj
            have h2 : j * p + p = (j + 1) * p := by ring
            have h3 : m < p := by omega
            dsimp [i, q]; omega
          have hi_mem : i ∈ S := by
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨hi_lt, ⟨2 * j + 1, hi_2⟩⟩
          refine ⟨i, hi_mem, ?_⟩
          rw [hi_2, Nat.mul_div_right _ hp.pos]; omega
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rcases hi.2 with ⟨t, ht⟩
          have ht_odd : t % 2 = 1 := by
            have : (p * t) % 2 = 1 := by omega
            rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at this; exact this
          rw [ht, Nat.mul_div_right _ hp.pos]
          have ht2 : 2 * ((t - 1) / 2) + 1 = t := by omega
          rw [ht2]
          have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have ht0 : (t : ℚ) ≠ 0 := by
            have : 0 < t := by omega
            exact_mod_cast this.ne'
          push_cast; field_simp [hp0, ht0]
      have hS0 : PDiv p 0 (C3_2 q2 + 1) :=
        ((hC32_p1 q2 hq2).mono (by omega)).add hp (PDiv.natCast p 1)
      rw [hsplit, hS_eq, show (C3_2 q2 + 1) * (∏ i ∈ T, _) - (C3_2 q2 + 1) =
        (C3_2 q2 + 1) * ((∏ i ∈ T, _) - 1) by ring]
      simpa using hS0.mul hT
    have hA20 : PDiv p 0 A2 := by
      have hS0 : PDiv p 0 (C3_2 q2 + 1) :=
        ((hC32_p1 q2 hq2).mono (by omega)).add hp (PDiv.natCast p 1)
      have : A2 = (A2 - (C3_2 q2 + 1)) + (C3_2 q2 + 1) := by ring
      rw [this]; exact (hA2.mono (by omega)).add hp hS0
    have hrew : C3 p q - C3_2 q2 = (A1 - 1) * A2 + (A2 - (C3_2 q2 + 1)) := by
      dsimp [C3, A1, A2]; ring
    rw [hrew]; exact (hA1.mul_zero_right hA20).add hp hA2
  -- Now show the total C3 sum is PDiv p 2!
  have hCsum : PDiv p 2 (∑ q ∈ Finset.range (Q + 1),
      C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by
    have hsplit : ∑ q ∈ Finset.range (Q + 1), C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r) =
        (∑ q ∈ (Finset.range (Q + 1)).filter (fun q => q % p ≤ m),
          C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) +
        (∑ q ∈ (Finset.range (Q + 1)).filter (fun q => ¬ q % p ≤ m),
          C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hH_sum : PDiv p 2 (∑ q ∈ (Finset.range (Q + 1)).filter (fun q => ¬ q % p ≤ m),
        C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by
      refine PDiv.sum hp _ _ fun q hq => ?_
      rw [Finset.mem_filter] at hq; exact hq_high q hq.1 (by omega)
    have hL_bij : ∑ q ∈ (Finset.range (Q + 1)).filter (fun q => q % p ≤ m),
          C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r) =
        ∑ q2 ∈ Finset.range (m + 1), ∑ q1 ∈ Finset.range (m + 1),
          C3 p (q2 * p + q1) * ∑ r ∈ Finset.range (m + 1), hNegHalf ((q2 * p + q1) * p + r) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun q _ => (q / p, q % p)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_range] at hq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        have hdiv_lt : p * (q / p) < p * (m + 1) := by
          have := Nat.div_add_mod q p
          have hmp : p * (m + 1) = m * p + p := by ring
          have hm : m < p := by omega
          omega
        have : q / p < m + 1 := Nat.lt_of_mul_lt_mul_left hdiv_lt
        omega
      · intro a _ b _ hab
        simp only [Prod.mk.injEq] at hab
        have ha' := Nat.div_add_mod a p; have hb' := Nat.div_add_mod b p
        rw [hab.1, hab.2] at ha'; omega
      · intro q21 hq21
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq21
        refine ⟨q21.1 * p + q21.2, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          have hle_Q : q21.1 * p + q21.2 ≤ Q := by
            have : q21.1 * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
            omega
          refine ⟨by omega, ?_⟩
          rw [mul_comm q21.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        · ext
          · dsimp; rw [mul_comm q21.1 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
          · dsimp; rw [mul_comm q21.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · intro q _
        have : q / p * p + q % p = q := by rw [mul_comm]; exact Nat.div_add_mod q p
        rw [this]
    have hL_sum : PDiv p 2 (∑ q2 ∈ Finset.range (m + 1), ∑ q1 ∈ Finset.range (m + 1),
        C3 p (q2 * p + q1) * ∑ r ∈ Finset.range (m + 1), hNegHalf ((q2 * p + q1) * p + r)) := by
      refine PDiv.sum hp _ _ fun q2 hq2 => ?_
      have hq2le : q2 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq2)
      -- Replace C3 p (q2*p + q1) by C3_2 q2 (error PDiv p 2)
      have hrep : PDiv p 2 ((∑ q1 ∈ Finset.range (m + 1),
            C3 p (q2 * p + q1) * ∑ r ∈ Finset.range (m + 1), hNegHalf ((q2 * p + q1) * p + r)) -
          C3_2 q2 * ∑ q1 ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
            hNegHalf ((q2 * p + q1) * p + r)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine PDiv.sum hp _ _ fun q1 hq1 => ?_
        have hq1le : q1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq1)
        have hd := hC3_approx q2 hq2le q1 hq1le
        have hinner0 : PDiv p 0 (∑ r ∈ Finset.range (m + 1), hNegHalf ((q2 * p + q1) * p + r)) := by
          refine PDiv.sum hp _ _ fun r hr => hNegHalf_pdiv_of_low_digit hp hp2 (by
            have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [mul_comm (q2 * p + q1) p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact hrle)
        rw [← sub_mul]
        simpa using hd.mul hinner0
      -- Show the inner double sum is PDiv p 1 via Lucas + S0 ≡ 0 (mod p)!
      have hinner1 : PDiv p 1 (∑ q1 ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
          hNegHalf ((q2 * p + q1) * p + r)) := by
        have hluc_sum : PDiv p 1 ((∑ q1 ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
              hNegHalf ((q2 * p + q1) * p + r)) -
            (c3 q2 * ∑ q1 ∈ Finset.range (m + 1), c3 q1) *
              (∑ r ∈ Finset.range (m + 1), hNegHalf r)) := by
          have hrew : (∑ q1 ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
                hNegHalf ((q2 * p + q1) * p + r)) -
              (c3 q2 * ∑ q1 ∈ Finset.range (m + 1), c3 q1) *
                (∑ r ∈ Finset.range (m + 1), hNegHalf r) =
              ∑ q1 ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
                ((hNegHalf ((q2 * p + q1) * p + r) - c3 (q2 * p + q1) * hNegHalf r) +
                  (c3 (q2 * p + q1) - c3 q2 * c3 q1) * hNegHalf r) := by
            have hprod : (c3 q2 * ∑ q1 ∈ Finset.range (m + 1), c3 q1) *
                (∑ r ∈ Finset.range (m + 1), hNegHalf r) =
                ∑ q1 ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1), c3 q2 * c3 q1 * hNegHalf r := by
              have h1 : c3 q2 * ∑ q1 ∈ Finset.range (m + 1), c3 q1 =
                  ∑ q1 ∈ Finset.range (m + 1), c3 q2 * c3 q1 := Finset.mul_sum _ _ _
              rw [h1, Finset.sum_mul]
              refine Finset.sum_congr rfl fun q1 _ => Finset.mul_sum _ _ _
            rw [hprod, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun q1 _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hrew]
          refine PDiv.sum hp _ _ fun q1 hq1 => PDiv.sum hp _ _ fun r hr => ?_
          have hq1le : q1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq1)
          have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have h1 := hNegHalf_lucas_pdiv1 hp hp2 (q := q2 * p + q1) hrle
          have h2 : PDiv p 1 (c3 (q2 * p + q1) - c3 q2 * c3 q1) := by
            -- Direct Lucas for c3:
            have hch_mod : Nat.choose (2 * (q2 * p + q1)) (q2 * p + q1) ≡
                Nat.choose (2 * q2) q2 * Nat.choose (2 * q1) q1 [MOD p] := by
              have h2q1_lt : 2 * q1 < p := by omega
              have hq1_lt : q1 < p := by omega
              let a := Nat.log p (2 * (q2 * p + q1)) + 2
              have ha1 : 2 * (q2 * p + q1) < p ^ a := by
                have := Nat.lt_pow_succ_log_self hp.one_lt (2 * (q2 * p + q1))
                exact lt_of_lt_of_le this (Nat.pow_le_pow_right hp.pos (by omega))
              have ha2 : q2 * p + q1 < p ^ a := lt_of_le_of_lt (by omega) ha1
              have hL1 := Choose.lucas_theorem_nat (n := 2 * (q2 * p + q1)) (k := q2 * p + q1) (p := p) ha1 ha2
              have ha3 : 2 * q2 < p ^ (a - 1) := by
                have hpa : p ^ a = p * p ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
                have : p * (2 * q2) < p * p ^ (a - 1) := by linarith
                exact Nat.lt_of_mul_lt_mul_left this
              have ha4 : q2 < p ^ (a - 1) := lt_of_le_of_lt (by omega) ha3
              have hL2 := Choose.lucas_theorem_nat (n := 2 * q2) (k := q2) (p := p) ha3 ha4
              have hprod_split : ∏ i ∈ Finset.range a,
                  (2 * (q2 * p + q1) / p ^ i % p).choose ((q2 * p + q1) / p ^ i % p) =
                  ((2 * q1).choose q1) * ∏ i ∈ Finset.range (a - 1),
                    ((2 * q2) / p ^ i % p).choose (q2 / p ^ i % p) := by
                have ha_eq : a = (a - 1) + 1 := by omega
                conv_lhs => rw [ha_eq, Finset.prod_range_succ']
                rw [mul_comm]
                congr 1
                · simp only [pow_zero, Nat.div_one]
                  rw [show 2 * (q2 * p + q1) = p * (2 * q2) + 2 * q1 by ring,
                    show q2 * p + q1 = p * q2 + q1 by ring,
                    Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h2q1_lt, Nat.mod_eq_of_lt hq1_lt]
                · refine Finset.prod_congr rfl fun i _ => ?_
                  rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
                  rw [show 2 * (q2 * p + q1) / p = 2 * q2 by
                    rw [show 2 * (q2 * p + q1) = p * (2 * q2) + 2 * q1 by ring,
                      Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h2q1_lt, add_zero]]
                  rw [show (q2 * p + q1) / p = q2 by
                    rw [show q2 * p + q1 = p * q2 + q1 by ring,
                      Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hq1_lt, add_zero]]
              rw [hprod_split] at hL1
              exact hL1.trans (Nat.ModEq.mul_left _ hL2.symm) |>.trans (by rw [mul_comm])
            have h64_cop : Nat.Coprime 64 p := by
              have : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
                (fun h => hp2 (hp.eq_two_or_odd.resolve_right (by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)))
              rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact this.pow_left 6
            have h64_pow : PDiv p 1 ((64 : ℚ) ^ (q2 * p + q1) - (64 : ℚ) ^ (q2 + q1)) := by
              have hfermat : 64 ^ p ≡ 64 [MOD p] := by
                have h1 : (64 : ZMod p) ^ p = (64 : ZMod p) := ZMod.pow_card (64 : ZMod p)
                exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by push_cast; exact h1)
              have hpow : 64 ^ (q2 * p + q1) ≡ 64 ^ (q2 + q1) [MOD p] := by
                rw [pow_add, pow_add, mul_comm q2 p, pow_mul]
                exact (hfermat.pow q2).mul_right (64 ^ q1)
              exact_mod_cast PDiv.of_modEq hpow
            have hch3 : PDiv p 1 (((Nat.choose (2 * (q2 * p + q1)) (q2 * p + q1) : ℚ) ^ 3) -
                (((Nat.choose (2 * q2) q2 * Nat.choose (2 * q1) q1 : ℕ) : ℚ) ^ 3)) := by
              exact_mod_cast PDiv.of_modEq (hch_mod.pow 3)
            have hfrac : c3 (q2 * p + q1) - c3 q2 * c3 q1 =
                (((Nat.choose (2 * (q2 * p + q1)) (q2 * p + q1) : ℚ) ^ 3 -
                    ((Nat.choose (2 * q2) q2 * Nat.choose (2 * q1) q1 : ℕ) : ℚ) ^ 3) *
                  (64 : ℚ) ^ (q2 + q1) -
                  ((Nat.choose (2 * q2) q2 * Nat.choose (2 * q1) q1 : ℕ) : ℚ) ^ 3 *
                  ((64 : ℚ) ^ (q2 * p + q1) - (64 : ℚ) ^ (q2 + q1))) /
                ((64 ^ (q2 * p + q1) * 64 ^ (q2 + q1) : ℕ) : ℚ) := by
              unfold c3
              have h64a : (64 : ℚ) ^ (q2 * p + q1) ≠ 0 := by positivity
              have h64b : (64 : ℚ) ^ q2 ≠ 0 := by positivity
              have h64c : (64 : ℚ) ^ q1 ≠ 0 := by positivity
              have h64d : ((64 ^ (q2 * p + q1) * 64 ^ (q2 + q1) : ℕ) : ℚ) =
                  (64 : ℚ) ^ (q2 * p + q1) * ((64 : ℚ) ^ q2 * (64 : ℚ) ^ q1) := by
                push_cast; rw [pow_add (64 : ℚ) q2 q1]
              rw [h64d]
              push_cast
              field_simp [h64a, h64b, h64c]; ring
            rw [hfrac]
            refine (((hch3.mul_zero_right ((PDiv.natCast p 64).pow_zero (q2 + q1))).sub hp
              (((PDiv.natCast p _).pow_zero 3).mul_zero_left h64_pow)).div_nat_coprime
              ((h64_cop.pow_left _).mul_left (h64_cop.pow_left _)))
          have hHr0 := hNegHalf_pdiv_of_low_digit (k := r) hp hp2 (by rw [Nat.mod_eq_of_lt (by omega)]; exact hrle)
          exact h1.add hp (h2.mul_zero_right hHr0)
        have hS01 : PDiv p 1 (∑ q1 ∈ Finset.range (m + 1), c3 q1) := (S0_and_diff_pdiv hp hp4).1.mono (by omega)
        have hprod1 : PDiv p 1 ((c3 q2 * ∑ q1 ∈ Finset.range (m + 1), c3 q1) *
            (∑ r ∈ Finset.range (m + 1), hNegHalf r)) := by
          have hg0 : PDiv p 0 (∑ r ∈ Finset.range (m + 1), hNegHalf r) :=
            PDiv.sum hp _ _ fun r hr => hNegHalf_pdiv_of_low_digit hp hp2 (by
              have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [Nat.mod_eq_of_lt (by omega)]; exact hrle)
          exact ((c3_pdiv0 hp hp2).mul_zero_left hS01).mul_zero_right hg0
        have hrew : (∑ q1 ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
              hNegHalf ((q2 * p + q1) * p + r)) =
            ((∑ q1 ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
              hNegHalf ((q2 * p + q1) * p + r)) -
              (c3 q2 * ∑ q1 ∈ Finset.range (m + 1), c3 q1) * (∑ r ∈ Finset.range (m + 1), hNegHalf r)) +
            (c3 q2 * ∑ q1 ∈ Finset.range (m + 1), c3 q1) * (∑ r ∈ Finset.range (m + 1), hNegHalf r) := by ring
        rw [hrew]; exact hluc_sum.add hp hprod1
      have hmain2 : PDiv p 2 (C3_2 q2 * ∑ q1 ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
          hNegHalf ((q2 * p + q1) * p + r)) := by
        simpa using (hC32_p1 q2 hq2le).mul hinner1
      have hrew : (∑ q1 ∈ Finset.range (m + 1),
            C3 p (q2 * p + q1) * ∑ r ∈ Finset.range (m + 1), hNegHalf ((q2 * p + q1) * p + r)) =
          ((∑ q1 ∈ Finset.range (m + 1),
            C3 p (q2 * p + q1) * ∑ r ∈ Finset.range (m + 1), hNegHalf ((q2 * p + q1) * p + r)) -
            C3_2 q2 * ∑ q1 ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
              hNegHalf ((q2 * p + q1) * p + r)) +
          C3_2 q2 * ∑ q1 ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
            hNegHalf ((q2 * p + q1) * p + r) := by ring
      rw [hrew]; exact hrep.add hp hmain2
    rw [hL_bij]; exact hL_sum.add hp hH_sum
  have ha2 : PDiv p 2 (OMA.S_oeis_a108628_c3.a n : ℚ) := by
    have : (OMA.S_oeis_a108628_c3.a n : ℚ) =
        ((OMA.S_oeis_a108628_c3.a n : ℚ) - (∑ k ∈ Finset.range (n + 1), hNegHalf k) -
          ∑ q ∈ Finset.range (Q + 1), C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) +
        (∑ k ∈ Finset.range (n + 1), hNegHalf k) +
        (∑ q ∈ Finset.range (Q + 1), C3 p q * ∑ r ∈ Finset.range (m + 1), hNegHalf (q * p + r)) := by ring
    rw [this]; exact (hdec.add hp hg2).add hp hCsum
  exact PDiv.nat_dvd_of_pdiv hp ha2

end OMA.P_oeis_a108628_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a108628_c3.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨OMA.P_oeis_a108628_c3.crystal_eq_a n, OMA.P_oeis_a108628_c3.a_eq_bala n⟩
  · intro p hp hp4; exact OMA.P_oeis_a108628_c3.conj1 hp hp4
  · intro p hp hp4; exact OMA.P_oeis_a108628_c3.conj2 hp hp4
  · intro p hp hp4; exact OMA.P_oeis_a108628_c3.conj3 hp hp4
  · intro p hp hp5; exact OMA.P_oeis_a108628_c3.conj4 hp hp5
