import OMAStatements.S_oeis_a187430_c3

/-!
Proof of the OEIS A187430 formal power series conjecture (`OMA.S_oeis_a187430_c3.main`).

We reuse the walk-table recurrence `walks` and support bound `2 * n < h → walks n h = 0`
from `oeis-a187430-c2` and prove that `a n = walks n 0` by induction on `n` via an explicit
equivalence splitting each length-(n+1) walk at its penultimate height.

For the power series identity, let `catS = ∑_{n≥0} catalan(n) X^n` satisfy `X * catS^2 - catS + 1 = 0`.
Define `e : ℕ → ℚ⟦X⟧` by `e 0 = 1`, `e 1 = 0`, and `e (h + 2) = -(X * catS) * e (h + 1) - (X * catS^2) * e h`.
Every `e h` annihilates the scaled walk kernel:
`(1 - X)^2 * e (h + 2) + X * (e h + e (h + 1) + e (h + 3) + e (h + 4)) = 0`.
Setting `T n = ∑_{h=0}^{2n} walks n h * e (h + 2)` yields `T 0 = 1 - catS` and
`X * T (n + 1) + (1 - X)^2 * T n = -X * walks n 0`.
Multiplying by `((1 - X)⁻¹)^2` and setting `u = -(X * ((1 - X)⁻¹)^2)` gives
`T n - u * T (n + 1) = u * walks n 0`, which telescopes to
`1 + (-u) * subst u A - catS ∈ (X^(m+1))` for every `m : ℕ`, proving equality in `ℚ⟦X⟧`.
-/

namespace OMA.P_oeis_a187430_c3

open PowerSeries

/-- Walk-table recurrence (reused from `oeis-a187430-c2`): number of nonnegative walks of `n` steps
with step sizes `1` and `2`, starting at `0` and ending at `h`. -/
def walks : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | n + 1, h =>
      walks n (h + 1) + walks n (h + 2) +
      (if h = 0 then 0 else walks n (h - 1)) +
      (if h < 2 then 0 else walks n (h - 2))

lemma walks_zero_of_lt : ∀ {n h : ℕ}, 2 * n < h → walks n h = 0
  | 0, h, hh => by
      simp [walks]
      omega
  | n + 1, h, hh => by
      simp only [walks]
      have h1 : walks n (h + 1) = 0 := walks_zero_of_lt (by omega)
      have h2 : walks n (h + 2) = 0 := walks_zero_of_lt (by omega)
      have h3 : (if h = 0 then 0 else walks n (h - 1)) = 0 := by
        split_ifs with hz
        · rfl
        · exact walks_zero_of_lt (by omega)
      have h4 : (if h < 2 then 0 else walks n (h - 2)) = 0 := by
        split_ifs with hlt
        · rfl
        · exact walks_zero_of_lt (by omega)
      omega

/-- A nonnegative walk of `n` steps with step sizes `1` and `2`, starting at `0` and ending at `h`. -/
def IsWalkTo (n h : ℕ) (p : Fin (n + 1) → ℕ) : Prop :=
  p 0 = 0 ∧ p (Fin.last n) = h ∧
  ∀ i : Fin n,
    p i.succ = p i.castSucc + 1 ∨
    p i.succ = p i.castSucc + 2 ∨
    p i.castSucc = p i.succ + 1 ∨
    p i.castSucc = p i.succ + 2

abbrev WalkTo (n h : ℕ) := { p : Fin (n + 1) → ℕ // IsWalkTo n h p }

lemma walkTo_le_two_mul {n h : ℕ} {p : Fin (n + 1) → ℕ} (hp : IsWalkTo n h p) :
    ∀ k : Fin (n + 1), p k ≤ 2 * k.val := by
  intro k
  induction k using Fin.induction with
  | zero =>
      simp [hp.1]
  | succ i ih =>
      have hstep := hp.2.2 i
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ]
      rcases hstep with h1 | h2 | h3 | h4 <;> omega

lemma finite_walkTo (n h : ℕ) : Finite (WalkTo n h) := by
  let f : WalkTo n h → (Fin (n + 1) → Fin (2 * n + 1)) := fun x k =>
    ⟨x.1 k, by
      have hk := walkTo_le_two_mul x.2 k
      have hk' : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
      omega⟩
  refine Finite.of_injective f ?_
  intro x y hxy
  apply Subtype.ext
  funext k
  have hk := congrFun hxy k
  exact congrArg Fin.val hk

lemma isWalkTo_init {n h : ℕ} {p : Fin (n + 2) → ℕ} (hp : IsWalkTo (n + 1) h p) :
    IsWalkTo n (p (Fin.last n).castSucc) (Fin.init p) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Fin.init] using hp.1
  · rfl
  · intro i
    have hi := hp.2.2 i.castSucc
    rw [Fin.succ_castSucc] at hi
    exact hi

lemma isWalkTo_snoc {n h h' : ℕ} {q : Fin (n + 1) → ℕ} (hq : IsWalkTo n h' q)
    (hstep : h = h' + 1 ∨ h = h' + 2 ∨ h' = h + 1 ∨ h' = h + 2) :
    IsWalkTo (n + 1) h (Fin.snoc (α := fun _ => ℕ) q h) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    exact hq.1
  · rw [Fin.snoc_last]
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · have h1 : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [h1, Fin.snoc_last, Fin.snoc_castSucc, hq.2.1]
      exact hstep
    · intro j
      have h1 : j.castSucc.succ = j.succ.castSucc := Fin.succ_castSucc j
      rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hq.2.2 j

abbrev SplitWalk (n h : ℕ) :=
  (WalkTo n (h + 1) ⊕ WalkTo n (h + 2)) ⊕
  ({ _q : WalkTo n (h - 1) // h ≠ 0 } ⊕ { _q : WalkTo n (h - 2) // ¬ h < 2 })

def walkStepEquiv (n h : ℕ) : WalkTo (n + 1) h ≃ SplitWalk n h where
  toFun x :=
    let p := x.1
    let hp := x.2
    let h' := p (Fin.last n).castSucc
    let hq := isWalkTo_init hp
    have hlast : h = h' + 1 ∨ h = h' + 2 ∨ h' = h + 1 ∨ h' = h + 2 := by
      have hi := hp.2.2 (Fin.last n)
      have hsucc : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [hsucc, hp.2.1] at hi
      exact hi
    if h1 : h' = h + 1 then
      Sum.inl (Sum.inl ⟨Fin.init p, h1 ▸ hq⟩)
    else if h2 : h' = h + 2 then
      Sum.inl (Sum.inr ⟨Fin.init p, h2 ▸ hq⟩)
    else if h3 : h = h' + 1 then
      Sum.inr (Sum.inl ⟨⟨Fin.init p, (by omega : h' = h - 1) ▸ hq⟩, by omega⟩)
    else
      Sum.inr (Sum.inr ⟨⟨Fin.init p, (by omega : h' = h - 2) ▸ hq⟩, by omega⟩)
  invFun s :=
    match s with
    | Sum.inl (Sum.inl q) => ⟨Fin.snoc q.1 h, isWalkTo_snoc q.2 (by omega)⟩
    | Sum.inl (Sum.inr q) => ⟨Fin.snoc q.1 h, isWalkTo_snoc q.2 (by omega)⟩
    | Sum.inr (Sum.inl q) => ⟨Fin.snoc q.1.1 h, isWalkTo_snoc q.1.2 (by have := q.2; omega)⟩
    | Sum.inr (Sum.inr q) => ⟨Fin.snoc q.1.1 h, isWalkTo_snoc q.1.2 (by have := q.2; omega)⟩
  left_inv x := by
    rcases x with ⟨p, hp⟩
    dsimp only
    split_ifs <;> apply Subtype.ext <;> simpa [hp.2.1] using Fin.snoc_init_self p
  right_inv s := by
    rcases s with (q | q) | (q | q)
    · have hval : (Fin.snoc q.1 h : Fin (n + 2) → ℕ) (Fin.last n).castSucc = h + 1 := by
        rw [Fin.snoc_castSucc]
        exact q.2.2.1
      dsimp only
      rw [dif_pos hval]
      congr 2
      apply Subtype.ext
      funext i
      simp [Fin.init]
    · have hval : (Fin.snoc q.1 h : Fin (n + 2) → ℕ) (Fin.last n).castSucc = h + 2 := by
        rw [Fin.snoc_castSucc]
        exact q.2.2.1
      dsimp only
      rw [dif_neg (by omega), dif_pos hval]
      congr 2
      apply Subtype.ext
      funext i
      simp [Fin.init]
    · have hval : (Fin.snoc q.1.1 h : Fin (n + 2) → ℕ) (Fin.last n).castSucc = h - 1 := by
        rw [Fin.snoc_castSucc]
        exact q.1.2.2.1
      have hne : h ≠ 0 := q.2
      dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      congr 2
      apply Subtype.ext
      apply Subtype.ext
      funext i
      simp [Fin.init]
    · have hval : (Fin.snoc q.1.1 h : Fin (n + 2) → ℕ) (Fin.last n).castSucc = h - 2 := by
        rw [Fin.snoc_castSucc]
        exact q.1.2.2.1
      have hge : ¬ h < 2 := q.2
      dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      congr 2
      apply Subtype.ext
      apply Subtype.ext
      funext i
      simp [Fin.init]

lemma natCard_subtype_const {α : Type*} (P : Prop) [Decidable P] :
    Nat.card { _x : α // P } = if P then Nat.card α else 0 := by
  by_cases hP : P
  · rw [if_pos hP]
    exact Nat.card_congr ⟨Subtype.val, fun a => ⟨a, hP⟩, fun _ => rfl, fun _ => rfl⟩
  · rw [if_neg hP]
    have : IsEmpty { _x : α // P } := ⟨fun x => hP x.2⟩
    exact Nat.card_of_isEmpty

lemma card_walkTo : ∀ (n h : ℕ), Nat.card (WalkTo n h) = walks n h
  | 0, h => by
      simp only [walks]
      by_cases hh : h = 0
      · subst hh
        rw [if_pos rfl]
        have huniq : Unique (WalkTo 0 0) :=
          { default := ⟨fun _ => 0, ⟨rfl, rfl, fun i => Fin.elim0 i⟩⟩
            uniq := fun x => by
              apply Subtype.ext
              funext k
              have hk : k = 0 := Fin.ext (by omega)
              rw [hk]
              exact x.2.1 }
        exact Nat.card_unique
      · rw [if_neg hh]
        have : IsEmpty (WalkTo 0 h) := ⟨fun x => hh (x.2.2.1.symm.trans x.2.1)⟩
        exact Nat.card_of_isEmpty
  | n + 1, h => by
      have := finite_walkTo n (h + 1)
      have := finite_walkTo n (h + 2)
      have := finite_walkTo n (h - 1)
      have := finite_walkTo n (h - 2)
      rw [Nat.card_congr (walkStepEquiv n h), Nat.card_sum, Nat.card_sum, Nat.card_sum]
      rw [natCard_subtype_const (h ≠ 0), natCard_subtype_const (¬ h < 2)]
      rw [card_walkTo n (h + 1), card_walkTo n (h + 2),
        card_walkTo n (h - 1), card_walkTo n (h - 2)]
      simp only [walks]
      by_cases h0 : h = 0 <;> by_cases h2 : h < 2 <;> (simp [h0, h2]; try omega)

lemma a_eq_walks (n : ℕ) : OMA.S_oeis_a187430_c3.a n = walks n 0 :=
  card_walkTo n 0

/-- The Catalan generating function in `ℚ⟦X⟧`. -/
noncomputable def catS : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (catalan n : ℚ)

lemma catS_eq_map : catS = PowerSeries.map (Nat.castRingHom ℚ) PowerSeries.catalanSeries := by
  ext n
  simp [catS, PowerSeries.coeff_map, PowerSeries.catalanSeries_coeff]

lemma catS_eq : X * catS ^ 2 - catS + 1 = 0 := by
  have h0 := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) PowerSeries.catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h0
  rw [← catS_eq_map] at h0
  linear_combination h0

/-- Auxiliary sequence `e h ∈ ℚ⟦X⟧` annihilating the scaled walk kernel. -/
noncomputable def e : ℕ → ℚ⟦X⟧
  | 0 => 1
  | 1 => 0
  | h + 2 => -(X * catS) * e (h + 1) - (X * catS ^ 2) * e h

lemma e_kernel (h : ℕ) :
    (1 - X : ℚ⟦X⟧) ^ 2 * e (h + 2) + X * (e h + e (h + 1) + e (h + 3) + e (h + 4)) = 0 := by
  have he2 : e (h + 2) = -(X * catS) * e (h + 1) - (X * catS ^ 2) * e h := rfl
  have he3 : e (h + 3) = -(X * catS) * e (h + 2) - (X * catS ^ 2) * e (h + 1) := rfl
  have he4 : e (h + 4) = -(X * catS) * e (h + 3) - (X * catS ^ 2) * e (h + 2) := rfl
  rw [he4, he3, he2]
  linear_combination
    ((catS ^ 2 * (-X ^ 3 + X ^ 2) + catS * X + X) * e h +
      (catS * (-X ^ 3 + 2 * X ^ 2) + X) * e (h + 1)) * catS_eq

/-- Weighted walk sum `T n = ∑_{h=0}^{2n} walks n h * e (h + 2)`. -/
noncomputable def T (n : ℕ) : ℚ⟦X⟧ :=
  ∑ h ∈ Finset.range (2 * n + 1), (walks n h : ℚ⟦X⟧) * e (h + 2)

lemma T_eq_sum_range {n M : ℕ} (hM : 2 * n + 1 ≤ M) :
    T n = ∑ h ∈ Finset.range M, (walks n h : ℚ⟦X⟧) * e (h + 2) := by
  unfold T
  refine Finset.sum_subset (Finset.range_mono hM) ?_
  intro h _ hh
  rw [Finset.mem_range] at hh
  rw [walks_zero_of_lt (by omega)]
  simp

lemma sum_walks_eq_range {n M : ℕ} (hM : 2 * n + 1 ≤ M) (g : ℕ → ℚ⟦X⟧) :
    ∑ h ∈ Finset.range M, (walks n h : ℚ⟦X⟧) * g h =
      ∑ h ∈ Finset.range (2 * n + 1), (walks n h : ℚ⟦X⟧) * g h := by
  symm
  refine Finset.sum_subset (Finset.range_mono hM) ?_
  intro h _ hh
  rw [Finset.mem_range] at hh
  rw [walks_zero_of_lt (by omega)]
  simp

lemma T_zero : T 0 = 1 - catS := by
  simp only [T, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    walks, ↓reduceIte, Nat.cast_one, one_mul, e, mul_zero, zero_sub, mul_one]
  linear_combination -catS_eq

lemma T_succ (n : ℕ) :
    X * T (n + 1) + (1 - X : ℚ⟦X⟧) ^ 2 * T n = -X * (walks n 0 : ℚ⟦X⟧) := by
  let N := 2 * n + 3
  have hT1 : T (n + 1) = ∑ h ∈ Finset.range N, (walks (n + 1) h : ℚ⟦X⟧) * e (h + 2) :=
    T_eq_sum_range (by omega)
  have hsplit :
      ∑ h ∈ Finset.range N, (walks (n + 1) h : ℚ⟦X⟧) * e (h + 2) =
        (∑ h ∈ Finset.range N, (walks n (h + 1) : ℚ⟦X⟧) * e (h + 2)) +
        (∑ h ∈ Finset.range N, (walks n (h + 2) : ℚ⟦X⟧) * e (h + 2)) +
        (∑ h ∈ Finset.range N, ((if h = 0 then 0 else walks n (h - 1) : ℕ) : ℚ⟦X⟧) * e (h + 2)) +
        (∑ h ∈ Finset.range N, ((if h < 2 then 0 else walks n (h - 2) : ℕ) : ℚ⟦X⟧) * e (h + 2)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [walks, Nat.cast_add]
    ring
  have hs1 :
      ∑ h ∈ Finset.range N, (walks n (h + 1) : ℚ⟦X⟧) * e (h + 2) =
        ∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * e (j + 1) := by
    have h1 := Finset.sum_range_succ' (fun j => (walks n j : ℚ⟦X⟧) * e (j + 1)) N
    have h0 : (walks n 0 : ℚ⟦X⟧) * e 1 = 0 := by simp [e]
    have htop : ∑ j ∈ Finset.range (N + 1), (walks n j : ℚ⟦X⟧) * e (j + 1) =
        ∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * e (j + 1) :=
      sum_walks_eq_range (by omega) _
    rw [h0, add_zero] at h1
    rw [← h1, htop]
  have hs2 :
      ∑ h ∈ Finset.range N, (walks n (h + 2) : ℚ⟦X⟧) * e (h + 2) =
        (∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * e j) - (walks n 0 : ℚ⟦X⟧) := by
    have h1 := Finset.sum_range_succ' (fun j => (walks n j : ℚ⟦X⟧) * e j) (N + 1)
    have h2 := Finset.sum_range_succ' (fun j => (walks n (j + 1) : ℚ⟦X⟧) * e (j + 1)) N
    have he0 : (walks n 0 : ℚ⟦X⟧) * e 0 = (walks n 0 : ℚ⟦X⟧) := by simp [e]
    have he1 : (walks n 1 : ℚ⟦X⟧) * e 1 = 0 := by simp [e]
    have htop : ∑ j ∈ Finset.range (N + 2), (walks n j : ℚ⟦X⟧) * e j =
        ∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * e j :=
      sum_walks_eq_range (by omega) _
    rw [he1, add_zero] at h2
    rw [h2, he0] at h1
    rw [← htop, h1]
    ring
  have hs3 :
      ∑ h ∈ Finset.range N, ((if h = 0 then 0 else walks n (h - 1) : ℕ) : ℚ⟦X⟧) * e (h + 2) =
        ∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * e (j + 3) := by
    have hN : N = (2 * n + 2) + 1 := rfl
    rw [hN, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.cast_zero, zero_mul, add_zero, Nat.succ_ne_zero,
      Nat.add_sub_cancel]
    exact sum_walks_eq_range (by omega) (fun j => e (j + 3))
  have hs4 :
      ∑ h ∈ Finset.range N, ((if h < 2 then 0 else walks n (h - 2) : ℕ) : ℚ⟦X⟧) * e (h + 2) =
        ∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * e (j + 4) := by
    have hN : N = ((2 * n + 1) + 1) + 1 := rfl
    rw [hN, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.zero_lt_two, Nat.zero_add, Nat.one_lt_two, ↓reduceIte, Nat.cast_zero,
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlt : ¬ (j + 1 + 1 < 2) := by omega
    rw [if_neg hlt]
    have hsub : j + 1 + 1 - 2 = j := by omega
    rw [hsub]
  rw [hT1, hsplit, hs1, hs2, hs3, hs4]
  unfold T
  calc
    X * ((∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * e (j + 1)) +
        ((∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * e j) - (walks n 0 : ℚ⟦X⟧)) +
        (∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * e (j + 3)) +
        (∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * e (j + 4))) +
      (1 - X : ℚ⟦X⟧) ^ 2 *
        (∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * e (j + 2))
      = (∑ j ∈ Finset.range (2 * n + 1),
          (walks n j : ℚ⟦X⟧) *
            ((1 - X : ℚ⟦X⟧) ^ 2 * e (j + 2) + X * (e j + e (j + 1) + e (j + 3) + e (j + 4)))) -
        X * (walks n 0 : ℚ⟦X⟧) := by
          have hsub_eq :
              ∀ (s1 s2 s3 s4 s5 a0 : ℚ⟦X⟧),
                X * (s1 + (s2 - a0) + s3 + s4) + (1 - X) ^ 2 * s5 =
                  (X * s1 + X * s2 + X * s3 + X * s4 + (1 - X) ^ 2 * s5) - X * a0 := fun _ _ _ _ _ _ => by ring
          rw [hsub_eq]
          congr 1
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ j ∈ Finset.range (2 * n + 1), (walks n j : ℚ⟦X⟧) * 0) - X * (walks n 0 : ℚ⟦X⟧) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [e_kernel j]
    _ = -X * (walks n 0 : ℚ⟦X⟧) := by
          simp

lemma series_split (f : ℕ → ℚ) (m : ℕ) :
    PowerSeries.mk f =
      (∑ n ∈ Finset.range (m + 1), PowerSeries.C (f n) * X ^ n) +
      X ^ (m + 1) * PowerSeries.mk (fun k => f (k + (m + 1))) := by
  ext d
  simp only [PowerSeries.coeff_mk, map_add, map_sum, PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_X_pow_mul']
  by_cases hd : d < m + 1
  · have hmem : d ∈ Finset.range (m + 1) := Finset.mem_range.mpr hd
    rw [Finset.sum_ite_eq, if_pos hmem, if_neg (by omega), add_zero]
  · have hnot : d ∉ Finset.range (m + 1) := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_ite_eq, if_neg hnot, zero_add, if_pos (by omega)]
    congr 1
    omega

end OMA.P_oeis_a187430_c3

open PowerSeries OMA.P_oeis_a187430_c3 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187430_c3.main := by
  let u : ℚ⟦X⟧ := -(X * ((1 - X : ℚ⟦X⟧)⁻¹) ^ 2)
  let A : ℚ⟦X⟧ := PowerSeries.mk fun n => (OMA.S_oeis_a187430_c3.a n : ℚ)
  suffices hgoal : 1 + (-u) * PowerSeries.subst u A = catS by
    simpa [u, A, catS] using hgoal
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hinv : (1 - X : ℚ⟦X⟧) * (1 - X : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hstep : ∀ n : ℕ, T n - u * T (n + 1) = u * (walks n 0 : ℚ⟦X⟧) := by
    intro n
    have hTn := T_succ n
    have hsq : ((1 - X : ℚ⟦X⟧)⁻¹) ^ 2 * (1 - X : ℚ⟦X⟧) ^ 2 = 1 := by
      linear_combination (((1 - X : ℚ⟦X⟧)⁻¹) * (1 - X : ℚ⟦X⟧) + 1) * hinv
    have hux : ((1 - X : ℚ⟦X⟧)⁻¹) ^ 2 * X = -u := by
      dsimp only [u]
      ring
    linear_combination ((1 - X : ℚ⟦X⟧)⁻¹) ^ 2 * hTn - T n * hsq + (T (n + 1) + (walks n 0 : ℚ⟦X⟧)) * hux
  have htelescope : ∀ m : ℕ,
      T 0 - u ^ (m + 1) * T (m + 1) =
        u * ∑ n ∈ Finset.range (m + 1), (walks n 0 : ℚ⟦X⟧) * u ^ n := by
    intro m
    induction m with
    | zero =>
        simp only [Nat.zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero,
          mul_one]
        exact hstep 0
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hs := hstep (m + 1)
        linear_combination ih + u ^ (m + 1) * hs
  ext m
  have hsplit := congrArg (PowerSeries.substAlgHom hu)
    (series_split (fun n => (OMA.S_oeis_a187430_c3.a n : ℚ)) m)
  simp only [map_add, map_sum, map_mul, map_pow, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at hsplit
  have hCcast : ∀ n : ℕ,
      PowerSeries.subst u (PowerSeries.C (OMA.S_oeis_a187430_c3.a n : ℚ)) =
        (walks n 0 : ℚ⟦X⟧) := by
    intro n
    have h1 : PowerSeries.C (OMA.S_oeis_a187430_c3.a n : ℚ) =
        ((OMA.S_oeis_a187430_c3.a n : ℚ⟦X⟧)) := by
      simp [map_natCast]
    rw [h1, ← PowerSeries.coe_substAlgHom hu, map_natCast, a_eq_walks]
  have hsum_eq :
      ∑ n ∈ Finset.range (m + 1),
          PowerSeries.subst u (PowerSeries.C (OMA.S_oeis_a187430_c3.a n : ℚ)) * u ^ n =
        ∑ n ∈ Finset.range (m + 1), (walks n 0 : ℚ⟦X⟧) * u ^ n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hCcast n]
  rw [hsum_eq] at hsplit
  have hdiff :
      1 + (-u) * PowerSeries.subst u A - catS =
        u ^ (m + 1) * (T (m + 1) - u * PowerSeries.subst u
          (PowerSeries.mk fun k => (OMA.S_oeis_a187430_c3.a (k + (m + 1)) : ℚ))) := by
    have htel := htelescope m
    rw [T_zero] at htel
    linear_combination htel - u * hsplit
  have hdvd : (X : ℚ⟦X⟧) ^ (m + 1) ∣ 1 + (-u) * PowerSeries.subst u A - catS := by
    rw [hdiff]
    refine dvd_mul_of_dvd_left ?_ _
    have hXu : (X : ℚ⟦X⟧) ∣ u := ⟨-((1 - X : ℚ⟦X⟧)⁻¹) ^ 2, by dsimp only [u]; ring⟩
    exact pow_dvd_pow_of_dvd hXu (m + 1)
  have hcoeff0 : PowerSeries.coeff m (1 + (-u) * PowerSeries.subst u A - catS) = 0 :=
    (PowerSeries.X_pow_dvd_iff.mp hdvd) m (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at hcoeff0
  exact hcoeff0
